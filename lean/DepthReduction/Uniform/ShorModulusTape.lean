module

public import DepthReduction.Uniform.ShorUniform
public import DepthReduction.Uniform.ShorRemainderRows
public import DepthReduction.Uniform.ShorCRTBankRank

/-! # Reading the public modulus from the supplied-square tape -/

@[expose] public section

namespace DepthReduction.Uniform.ShorUniform

open CircuitCode SerializedScan

def Source.modulusBits (src : Source) : List Bool :=
  List.ofFn (fun j : Fin (src.residueWidth+1) => src.modulus.getLsbD j.val)

def Source.tapeBeforeModulus (src : Source) : List Bool :=
  putNat src.exponentWidth ++ putNat src.residueWidth ++
    List.ofFn (src.squares ∘ finProdFinEquiv.symm)

theorem Source.tapeBeforeModulus_length (src : Source) :
    src.tapeBeforeModulus.length =
      src.exponentWidth+src.residueWidth+2+src.exponentWidth*src.residueWidth := by
  simp [Source.tapeBeforeModulus,putNat]
  omega

theorem Source.tape_split_modulus (src : Source) :
    src.tape = Input.ofList (src.tapeBeforeModulus ++ src.modulusBits ++
      List.replicate (2*(src.exponentWidth*src.residueWidth+4)) false) := by
  simp [Source.tape,Source.modulusBits,Source.tapeBeforeModulus,ShorPowerTape.factorTape,List.append_assoc]

theorem Source.tape_read_modulus (src : Source) (j : Fin (src.residueWidth+1)) :
    src.tape.read (src.tapeBeforeModulus.length+j.val) = src.modulus.getLsbD j.val := by
  rw [src.tape_split_modulus,List.append_assoc]
  let before := src.tapeBeforeModulus
  let word := src.modulusBits
  let tail := List.replicate (2*(src.exponentWidth*src.residueWidth+4)) false
  have inside : j.val < word.length := by simpa [word,Source.modulusBits] using j.isLt
  have jtail : j.val < (word++tail).length := inside.trans_le (by simp)
  have full : before.length+j.val < (before++(word++tail)).length := by
    simp only [List.length_append] at *
    omega
  rw [Input.read,dite_eq_left (show before.length+j.val <
    (Input.ofList (before++(word++tail))).length from full)]
  change (before++(word++tail))[before.length+j.val]'full = _
  rw [List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  rw [List.getElem_append_left inside]
  simp only [word,Source.modulusBits,List.getElem_ofFn]

def readDimensions : Code 8 := .seq (unary 0 1) (unary 0 2)

def modulusLength : Query :=
  .counter ⟨7,1,.seq readDimensions (.set 0 (.arith .add (.reg 2) (.const 1)))⟩

def modulusBit : Query :=
  .counter ⟨7,1,.seq readDimensions (.set 0 (.bit
    (.arith .add (.arith .add (.reg 0) (.arith .mul (.reg 1) (.reg 2))) .position)))⟩

def modulusTransducer : Transducer := ⟨modulusLength,modulusBit⟩

private theorem readDimensions_correct (src : Source) (pos : ℕ) :
    let t := src.tape
    let cap := (t.length+2)^2
    let hp : 0 < cap := by positivity
    let u := readDimensions.run hp t pos (fun _ => ⟨0,hp⟩)
    (u 0).val = src.exponentWidth+src.residueWidth+2 ∧
      (u 1).val = src.exponentWidth ∧ (u 2).val = src.residueWidth := by
  let t := src.tape
  let cap := (t.length+2)^2
  have fit : t.length+1 < cap := by change t.length+1 < (t.length+2)^2; nlinarith
  have hp : 0 < cap := by omega
  let z : Fin 8 → Fin cap := fun _ => ⟨0,hp⟩
  let a := (unary 0 1).run hp t pos z
  let b := (unary 0 2).run hp t pos a
  let rest := List.ofFn (src.squares ∘
    (finProdFinEquiv : (Fin src.exponentWidth × Fin src.residueWidth) ≃
      Fin (src.exponentWidth*src.residueWidth)).symm) ++
    src.modulusBits ++ List.replicate (2*(src.exponentWidth*src.residueWidth+4)) false
  have first : t = Input.ofList ([] ++ putNat src.exponentWidth ++
      (putNat src.residueWidth ++ rest)) := by
    rw [show t = src.tape from rfl,src.tape_split_modulus]
    simp [rest,Source.tapeBeforeModulus,List.append_assoc]
  have second : t = Input.ofList (putNat src.exponentWidth ++ putNat src.residueWidth ++ rest) := by
    simpa [List.append_assoc] using first
  obtain ⟨a0,a1,_⟩ := unary_correct t pos (by omega : 1 < cap) z 0 1 (by decide)
    [] _ src.exponentWidth first (by omega) rfl
  obtain ⟨b0,b2,bf⟩ := unary_correct t pos (by omega : 1 < cap) a 0 2 (by decide)
    (putNat src.exponentWidth) rest src.residueWidth second (by omega)
    (by simpa only [List.length_nil, Nat.zero_add] using a0)
  change (b 0).val = _ ∧ (b 1).val = _ ∧ (b 2).val = _
  refine ⟨?_,(congrArg Fin.val (bf 1 (by decide) (by decide))).trans a1,b2⟩
  rw [b0]
  simp [putNat]
  omega

theorem modulusLength_eval (src : Source) :
    modulusLength.eval src.tape 0 = src.residueWidth+1 := by
  let cap := (src.tape.length+2)^2
  let hp : 0 < cap := by positivity
  let u := readDimensions.run hp src.tape 0 (fun _ => ⟨0,hp⟩)
  have w : (u 2).val = src.residueWidth := (readDimensions_correct src 0).2.2
  have fit : src.tape.length+1 < cap := by change _ < (src.tape.length+2)^2; nlinarith
  have len := src.tape_length
  change (((u 2).val+1%cap)%cap) = _
  rw [w,Nat.mod_eq_of_lt (by omega : 1 < cap),Nat.mod_eq_of_lt (by omega : src.residueWidth+1 < cap)]

theorem modulusBit_eval (src : Source) (j : Fin (src.residueWidth+1)) :
    (modulusBit.eval src.tape j.val).testBit 0 = src.modulus.getLsbD j.val := by
  let t := src.tape
  let cap := (t.length+2)^2
  let hp : 0 < cap := by positivity
  let u := readDimensions.run hp t j.val (fun _ => ⟨0,hp⟩)
  obtain ⟨head,hrow,hwidth⟩ := readDimensions_correct src j.val
  have fit : t.length+1 < cap := by change _ < (t.length+2)^2; nlinarith
  have len : t.length = _ := src.tape_length
  have hj := j.isLt
  let a := src.exponentWidth+src.residueWidth+2+src.exponentWidth*src.residueWidth
  have h1 : src.exponentWidth*src.residueWidth < cap := by omega
  have h2 : a < cap := by dsimp [a]; omega
  have h3 : a+j.val < cap := by dsimp [a]; omega
  have h4 : j.val < cap := by omega
  change ((t.read ((((u 0).val+((u 1).val*(u 2).val)%cap)%cap+j.val%cap)%cap)).toNat%cap).testBit 0 = _
  rw [head,hrow,hwidth,Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h4,Nat.mod_eq_of_lt h3]
  dsimp only [a,t]
  rw [← src.tapeBeforeModulus_length,src.tape_read_modulus j]
  cases src.modulus.getLsbD j.val <;> simp [Nat.mod_eq_of_lt (show 1 < cap by omega)]

/-- Extraction uses only the dimensions and position in the prescribed
tape. The matrix between the header and modulus is skipped by an index. -/
theorem modulusTransducer_output (src : Source) :
    modulusTransducer.output src.tape = Input.ofList src.modulusBits := by
  have len : (modulusTransducer.output src.tape).length = src.residueWidth+1 :=
    modulusLength_eval src
  apply Input.eq_of_read (by simpa [Source.modulusBits,Input.ofList] using len)
  intro i
  by_cases h : i < src.residueWidth+1
  · have ht : i < (modulusTransducer.output src.tape).length := by rwa [len]
    have hr : i < (Input.ofList src.modulusBits).length := by
      simpa [Source.modulusBits,Input.ofList] using h
    rw [Input.read,dite_eq_left ht,Input.read,dite_eq_left hr]
    change (modulusBit.eval src.tape i).testBit 0 = src.modulusBits[i]'hr
    rw [modulusBit_eval src ⟨i,h⟩]
    simp only [Source.modulusBits,List.getElem_ofFn]
  · have ht : ¬ i < (modulusTransducer.output src.tape).length := by rwa [len]
    have hr : ¬ i < (Input.ofList src.modulusBits).length := by
      simpa [Source.modulusBits,Input.ofList] using h
    rw [Input.read,dite_eq_right ht,Input.read,dite_eq_right hr]

theorem modulusTransducer_compute (src : Source) :
    modulusTransducer.compute src.tape.toList = src.modulusBits := by
  rw [Transducer.compute,Input.ofList_toList,modulusTransducer_output,Input.toList_ofList]

theorem modulusTransducer_workspace (n : ℕ) :
    modulusTransducer.workspaceBits n ≤
      (modulusLength.workWords*modulusLength.workDegree+
        modulusBit.workWords*modulusBit.workDegree+modulusLength.outputDegree)*Nat.clog 2 (n+2) :=
  modulusTransducer.workspaceBits_le n

open ShorRemainderRows DepthReduction.Exact.ShorModExp

/-- Zero padding is generated from input length by two fixed queries.
No suffix data are read from the source. -/
def zeroPadding : Transducer :=
  ⟨.counter ⟨0,1,.set 0 .length⟩,.counter ⟨0,1,.skip⟩⟩

theorem zeroPadding_output (t : Input) :
    zeroPadding.output t = Input.ofList (List.replicate t.length false) := by
  have bound : t.length < (t.length+2)^2 := by nlinarith
  have len : (zeroPadding.output t).length = t.length := by
    change (t.length % (t.length+2)^2) = _
    exact Nat.mod_eq_of_lt bound
  apply Input.eq_of_read (by simpa [Input.ofList] using len)
  intro i
  by_cases h : i < t.length
  · have a : i < (zeroPadding.output t).length := by rwa [len]
    have b : i < (Input.ofList (List.replicate t.length false)).length := by
      simpa [Input.ofList] using h
    rw [Input.read,dite_eq_left a, Input.read,dite_eq_left b]
    simp [Input.ofList,zeroPadding,Transducer.output,Query.eval,CounterMachine.eval,Code.run]
  · have a : ¬ i < (zeroPadding.output t).length := by rwa [len]
    have b : ¬ i < (Input.ofList (List.replicate t.length false)).length := by
      simpa [Input.ofList] using h
    rw [Input.read,dite_eq_right a,Input.read,dite_eq_right b]

def Source.paddedWidth (src : Source) : ℕ := src.residueWidth+1+src.tape.length

def paddedModulus : Transducer := modulusTransducer.append zeroPadding

theorem paddedModulus_output (src : Source) :
    paddedModulus.output src.tape = wordInput (src.modulus.setWidth src.paddedWidth) [] := by
  unfold paddedModulus
  rw [Transducer.append_output,modulusTransducer_output, zeroPadding_output,Input.append_ofList]
  have len : (Input.ofList (src.modulusBits ++ List.replicate src.tape.length false)).length =
      (wordInput (src.modulus.setWidth src.paddedWidth) []).length := by
    simp [Input.ofList,Source.modulusBits,wordInput_length,Source.paddedWidth]
    omega
  apply Input.eq_of_read len
  intro i
  by_cases h : i < src.paddedWidth
  · let j : Fin src.paddedWidth := ⟨i,h⟩
    rw [show (wordInput (src.modulus.setWidth src.paddedWidth) []).read i =
        (wordInput (src.modulus.setWidth src.paddedWidth) []).read j.val from rfl,
      wordInput_read,BitVec.getLsbD_setWidth]
    simp only [j,h,decide_true,Bool.true_and]
    have u : i < (src.modulusBits ++ List.replicate src.tape.length false).length := by
      simp only [Source.modulusBits,List.length_append,List.length_ofFn,List.length_replicate]
      unfold Source.paddedWidth at h
      omega
    rw [Input.read, dite_eq_left (show i <
        (Input.ofList (src.modulusBits ++ List.replicate src.tape.length false)).length from u)]
    change (src.modulusBits ++ List.replicate src.tape.length false)[i]'u = src.modulus.getLsbD i
    by_cases lo : i < src.residueWidth+1
    · have inside : i < src.modulusBits.length := by simpa [Source.modulusBits] using lo
      rw [List.getElem_append_left inside]
      simp only [Source.modulusBits,List.getElem_ofFn]
    · have ip : src.modulusBits.length ≤ i := by simpa [Source.modulusBits] using Nat.le_of_not_gt lo
      rw [List.getElem_append_right ip]
      simp only [List.getElem_replicate]
      exact (BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt lo)).symm
  · have r : ¬ i < (wordInput (src.modulus.setWidth src.paddedWidth) []).length := by
      simpa [wordInput_length] using h
    have l : ¬ i < (Input.ofList (src.modulusBits ++ List.replicate src.tape.length false)).length := by
      rwa [len]
    rw [Input.read,dite_eq_right l,Input.read,dite_eq_right r]

/-- Read a low bit of a comparison endpoint `k * N` in the final
remainder interval bank. The multiplier is a bounded interval index. -/
def sourceEndpointBit : Query :=
  .pullback (multiplyBit false) paddedModulus.lengthQuery paddedModulus.bitQuery

theorem sourceEndpointBit_eval (src : Source) (w k : ℕ) (j : Fin w)
    (width : w ≤ src.paddedWidth) (small : k ≤ src.paddedWidth) :
    (sourceEndpointBit.eval src.tape (k*(src.paddedWidth+1)+j.val)).testBit 0 =
      (k*src.modulus.toNat).testBit j.val := by
  let x := src.modulus.setWidth src.paddedWidth
  let b : Fin src.paddedWidth := ⟨j.val,j.isLt.trans_le width⟩
  change ((multiplyBit false).eval (paddedModulus.output src.tape)
    (k*(src.paddedWidth+1)+j.val)).testBit 0 = _
  rw [paddedModulus_output]
  have key : multiplierPosition (wordInput x []) k b.val =
      k*(src.paddedWidth+1)+j.val := by
    simp [multiplierPosition,wordInput_length,b]
  have face : x.toNat = src.modulus.toNat := by
    have le : src.residueWidth+1 ≤ src.paddedWidth := by simp [Source.paddedWidth]
    rw [show x = _ from rfl,BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
    exact src.modulus.isLt.trans_le (Nat.pow_le_pow_right (by decide) le)
  rw [← key,positiveProductBit x [] k b (by simpa [wordInput_length] using small),face]

theorem sourceEndpointBit_workspace (n : ℕ) :
    sourceEndpointBit.workspaceBits n ≤
      (sourceEndpointBit.workWords*sourceEndpointBit.workDegree)*Nat.clog 2 (n+2) :=
  sourceEndpointBit.workspaceBits_le n

/-- The last subtraction-row membership query now reads the modulus
from the agreed source tape, addressing zero padding virtually. -/
def sourceRemainderBit : Query :=
  .pullback (multiplyBit true) paddedModulus.lengthQuery paddedModulus.bitQuery

theorem sourceRemainderBit_eval (src : Source) (s w : ℕ) (j : Fin w) (k : Fin (s+1))
    (width : w ≤ src.paddedWidth) (count : s ≤ src.paddedWidth) :
    (sourceRemainderBit.eval src.tape (k.val*(src.paddedWidth+1)+j.val)).testBit 0 =
      decide (k ∈ correctionSupport s w src.modulus.toNat j) := by
  let x := src.modulus.setWidth src.paddedWidth
  let b : Fin src.paddedWidth := ⟨j.val,j.isLt.trans_le width⟩
  change ((multiplyBit true).eval (paddedModulus.output src.tape)
    (k.val*(src.paddedWidth+1)+j.val)).testBit 0 = _
  rw [paddedModulus_output]
  have small : k.val ≤ (wordInput x []).length := by
    rw [wordInput_length]
    have := k.isLt
    omega
  have key : multiplierPosition (wordInput x []) k.val b.val =
      k.val*(src.paddedWidth+1)+j.val := by
    simp [multiplierPosition,wordInput_length,b]
  rw [← key,negativeProductBit x [] k.val b small]
  have xEq : x = BitVec.ofNat src.paddedWidth src.modulus.toNat := by
    rw [BitVec.ofNat_toNat]
  rw [xEq,← BitVec.ofNat_mul]
  have low : (-(BitVec.ofNat src.paddedWidth (k.val*src.modulus.toNat))).getLsbD b.val =
      (-(BitVec.ofNat w (k.val*src.modulus.toNat))).getLsbD j.val := by
    have h := congrArg (fun u : BitVec w => u.getLsbD j.val)
      (BitVec.setWidth_neg_of_le (x := BitVec.ofNat src.paddedWidth (k.val*src.modulus.toNat)) width)
    simpa only [BitVec.getLsbD_setWidth,j.isLt,decide_true,Bool.true_and,
      BitVec.setWidth_ofNat_of_le width, b] using h
  rw [low]
  simp [correctionSupport]

theorem sourceRemainderBit_workspace (n : ℕ) :
    sourceRemainderBit.workspaceBits n ≤
      (sourceRemainderBit.workWords*sourceRemainderBit.workDegree)*Nat.clog 2 (n+2) :=
  sourceRemainderBit.workspaceBits_le n

/-- Count the final threshold row's incoming wires directly from the
source modulus, using the same virtual tape as the membership query. -/
def sourceRemainderCount : Query :=
  .pullback supportCount paddedModulus.lengthQuery paddedModulus.bitQuery

theorem sourceRemainderCount_eval (src : Source) (s w : ℕ) (j : Fin w)
    (width : w ≤ src.paddedWidth) (count : s ≤ src.paddedWidth) :
    sourceRemainderCount.eval src.tape (s*(src.paddedWidth+1)+j.val) =
      (correctionSupport s w src.modulus.toNat j).card := by
  let x := src.modulus.setWidth src.paddedWidth
  let b : Fin src.paddedWidth := ⟨j.val,j.isLt.trans_le width⟩
  change supportCount.eval (paddedModulus.output src.tape)
    (s*(src.paddedWidth+1)+j.val) = _
  rw [paddedModulus_output]
  have xEq : x = BitVec.ofNat src.paddedWidth src.modulus.toNat := by
    rw [BitVec.ofNat_toNat]
  have key : multiplierPosition (wordInput (BitVec.ofNat src.paddedWidth src.modulus.toNat) [])
      s b.val =
      s*(src.paddedWidth+1)+j.val := by
    simp [multiplierPosition,wordInput_length,b]
  rw [show src.modulus.setWidth src.paddedWidth = _ from xEq, ← key,
    supportCount_eval_on s src.paddedWidth src.modulus.toNat [] b
      (by simpa [wordInput_length] using count)]
  congr 1
  ext k
  have low : (-(BitVec.ofNat src.paddedWidth (k.val*src.modulus.toNat))).getLsbD b.val =
      (-(BitVec.ofNat w (k.val*src.modulus.toNat))).getLsbD j.val := by
    have h := congrArg (fun u : BitVec w => u.getLsbD j.val)
      (BitVec.setWidth_neg_of_le (x := BitVec.ofNat src.paddedWidth (k.val*src.modulus.toNat)) width)
    simpa only [BitVec.getLsbD_setWidth,j.isLt,decide_true,Bool.true_and,
      BitVec.setWidth_ofNat_of_le width, b] using h
  simp only [correctionSupport,Finset.mem_filter,Finset.mem_univ,true_and,low]

theorem sourceRemainderCount_workspace (n : ℕ) :
    sourceRemainderCount.workspaceBits n ≤
      (sourceRemainderCount.workWords*sourceRemainderCount.workDegree)*Nat.clog 2 (n+2) :=
  sourceRemainderCount.workspaceBits_le n

open ShorCRTBankRank ShorCRTBankQuery
open DepthReduction.Exact.ShorModExp DepthReduction.Exact.CatalyticQFT

/-- The CRT index bound is determined entirely by the source dimensions. -/
def Source.crtBound (src : Source) : ℕ := 2*(src.exponentWidth*src.residueWidth+4)

def sourceCRTBound : Query :=
  .counter ⟨7,1,.seq readDimensions (.set 0
    (.arith .mul (.const 2) (.arith .add (.arith .mul (.reg 1) (.reg 2)) (.const 4))))⟩

theorem sourceCRTBound_eval (src : Source) : sourceCRTBound.eval src.tape 0 = src.crtBound := by
  let cap := (src.tape.length+2)^2
  let hp : 0 < cap := by positivity
  let u := readDimensions.run hp src.tape 0 (fun _ => ⟨0,hp⟩)
  obtain ⟨_,hr,hn⟩ := readDimensions_correct src 0
  have len := src.tape_length
  have hc : src.tape.length+4 < cap := by change _ < (src.tape.length+2)^2; nlinarith
  have fit : src.crtBound < cap := by unfold Source.crtBound; omega
  change ((2%cap)*((((u 1).val*(u 2).val)%cap+4%cap)%cap))%cap = _
  rw [hr,hn,Nat.mod_eq_of_lt (by omega : 2 < cap),Nat.mod_eq_of_lt (by omega : 4 < cap),
    Nat.mod_eq_of_lt (by omega : src.exponentWidth*src.residueWidth < cap),
    Nat.mod_eq_of_lt (by omega : src.exponentWidth*src.residueWidth+4 < cap)]
  exact Nat.mod_eq_of_lt fit

/-- A virtual tape whose length is the checked CRT bank bound. -/
def sourceCRTPadding : Transducer := ⟨sourceCRTBound,.counter ⟨0,1,.skip⟩⟩

theorem sourceCRTPadding_output (src : Source) :
    sourceCRTPadding.output src.tape = padding src.crtBound := by
  apply Input.eq_of_read (sourceCRTBound_eval src)
  intro i
  by_cases h : i < src.crtBound <;>
    simp [Transducer.output,Input.read,sourceCRTPadding,padding, Query.eval,CounterMachine.eval,
      Code.run,h]

def sourceCRTCount : Query :=
  .pullback oddPrimeCount sourceCRTPadding.lengthQuery sourceCRTPadding.bitQuery

def sourceCRTPrime : Query :=
  .pullback primeAtRank sourceCRTPadding.lengthQuery sourceCRTPadding.bitQuery

def sourceCRTModulus : Query :=
  .pullback maximalPowerQuery sourceCRTPadding.lengthQuery sourceCRTPadding.bitQuery

def sourceCRTExponent : Query :=
  .pullback maximalExponentQuery sourceCRTPadding.lengthQuery sourceCRTPadding.bitQuery

theorem sourceCRTCount_eval (src : Source) :
    sourceCRTCount.eval src.tape 0 = DepthReduction.Exact.ShorModExp.oddBankSize src.crtBound := by
  change oddPrimeCount.eval (sourceCRTPadding.output src.tape) 0 = _
  rw [sourceCRTPadding_output,oddPrimeCount_eval]

theorem sourceCRTPrime_eval (src : Source)
    (i : Fin (DepthReduction.Exact.ShorModExp.oddBankSize src.crtBound)) :
    sourceCRTPrime.eval src.tape i.val = sortedPrime src.crtBound i := by
  change primeAtRank.eval (sourceCRTPadding.output src.tape) i.val = _
  rw [sourceCRTPadding_output,primeAtRank_eval]

theorem sourceCRTFields_eval (src : Source)
    (i : Fin (DepthReduction.Exact.ShorModExp.oddBankSize src.crtBound)) :
    let p := sourceCRTPrime.eval src.tape i.val
    let j := sortedPermutation src.crtBound i
    p = DepthReduction.Exact.ShorModExp.oddBankPrime src.crtBound j ∧
      sourceCRTModulus.eval src.tape p = DepthReduction.Exact.ShorModExp.oddBankModulus src.crtBound j ∧
      sourceCRTExponent.eval src.tape p = DepthReduction.Exact.ShorModExp.oddBankExponent src.crtBound j := by
  rw [sourceCRTPrime_eval]
  change sortedPrime src.crtBound i = _ ∧
    maximalPowerQuery.eval (sourceCRTPadding.output src.tape) (sortedPrime src.crtBound i) = _ ∧
    maximalExponentQuery.eval (sourceCRTPadding.output src.tape) (sortedPrime src.crtBound i) = _
  rw [sourceCRTPadding_output]
  simpa only [primeAtRank_eval] using primeAtRank_fields src.crtBound i

/-- The moduli queried from the source tape give the actual full product
and cofactors used by the checked reconstruction, in sorted bank order. -/
theorem sourceCRTProducts_reindex (src : Source) :
    let queried (i : Fin (oddBankSize src.crtBound)) :=
      sourceCRTModulus.eval src.tape (sourceCRTPrime.eval src.tape i.val)
    let q := oddBankModulus src.crtBound
    (∏ i, queried i) = (∏ i, q i) ∧
      ∀ i, maskCRTWeight queried i = maskCRTWeight q (sortedPermutation src.crtBound i) := by
  let e := sortedPermutation src.crtBound
  have fields (i : Fin (oddBankSize src.crtBound)) := (sourceCRTFields_eval src i).2.1
  refine ⟨Fintype.prod_equiv e _ _ fields, fun i => ?_⟩
  unfold maskCRTWeight
  apply Finset.prod_equiv e _ (fun j _ => fields j)
  intro j
  change j ∈ Finset.univ.erase i ↔ e j ∈ Finset.univ.erase (e i)
  simp

/-- The dimensions of the final remainder circuit fit the source-index
queries, including the upper endpoint of the last interval. -/
theorem sourceRemainderParameters_fit (src : Source) :
    let s := DepthReduction.Exact.ShorModExp.oddBankSize src.crtBound
    s+1 ≤ src.paddedWidth ∧ src.residueWidth + Nat.clog 2 (s+1) ≤ src.paddedWidth := by
  dsimp only
  let s := DepthReduction.Exact.ShorModExp.oddBankSize src.crtBound
  have bank : s ≤ src.crtBound+1 := DepthReduction.Exact.ShorModExp.oddBankSize_bound _
  have log : Nat.clog 2 (s+1) ≤ s+1 :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := s+1)).le
  have len := src.tape_length
  change s+1 ≤ src.paddedWidth ∧ src.residueWidth + Nat.clog 2 (s+1) ≤ src.paddedWidth
  unfold Source.paddedWidth
  unfold Source.crtBound at bank
  omega

end DepthReduction.Uniform.ShorUniform

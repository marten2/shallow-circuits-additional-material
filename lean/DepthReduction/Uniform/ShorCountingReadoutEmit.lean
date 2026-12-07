module

public import DepthReduction.Uniform.ShorCRTTruthSiteEmit
public import DepthReduction.Uniform.ShorCRTEqualityComparisonAction
public import DepthReduction.Uniform.ShorManySumRadixFlagSupport

/-! # Source-emitted phase-one zero readout

For a short source address, an emitted comparison bank computes its
zero flag. That flag toggles a dirty target, and replay erases the entire
comparison bank. The length of the emitted clock list grows with the
balanced comparison tree.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountingReadoutEmit

open Circuit CircuitCode NativeBank ShorUniform ShorRawCRTArm
open ShorCRTEqualityFlags
open ShorCRTEqualityComparisonEmit (comparisonProgram comparisonProgram_basis comparisonProgram_depth)
open ShorCRTEqualityComparisonEmit (comparisonChart numberedState workState)
open ShorCRTEqualityLeavesEmit (localWidth)
open ShorCRTEqualityCopyEmit (sourceAddressWidth sourceAddressWidth_eval)
open ShorCRTTruthSiteEmit (compareWidthQuery compareWidthQuery_eval)
open ShorCRTEqualityComparisonEmit (comparisonChart_flag)
open ShorFrameSerial ShorIntervalSource ShorParityEmit TerminalSeedSerialize
open ShorResidueSource (residuePlaced_basis residueScatter_basis)
open ShorWideCorrectionTape (blankLength emitUnary emitUnary_output)
open Exact.SmallArithmetic (Logical zeroWord zeroTest toggleWord)
open Exact.PlacedReversibleRows
open Exact.VasconcelosWideCircuit (relabel_basis)
open DepthReduction.Exact.DyadicCatalysis (wordValue wordEquiv)

noncomputable section

set_option synthInstance.maxSize 4096

def flagZero (n : ℕ) : Candidate n := ⟨0,Nat.pow_pos (by decide)⟩

def origin (n : ℕ) (_ : Fin 1) : Option (Fin (localWidth n)) :=
  some (comparisonChart n (.inl (.inr (flagZero n))))

def extendChart (n : ℕ) : Fin (localWidth n) ⊕ Fin 1 ≃ Fin (localWidth n+1) :=
  finSumFinEquiv

def compare (n : ℕ) : Program (Fin (localWidth n+1)) :=
  (comparisonProgram n).map (Layer.rename
    ((Function.Embedding.inl : Fin (localWidth n) ↪ Fin (localWidth n) ⊕ Fin 1).trans
      (extendChart n).toEmbedding))

def toggle (n : ℕ) : Program (Fin (localWidth n+1)) :=
  [(TerminalSource.generatedLayer (origin n)).rename (extendChart n).toEmbedding]

def program (n : ℕ) : Program (Fin (localWidth n+1)) :=
  compare n ++ toggle n ++ compare n

private def one := smallQuery 1
private def controlQuery : Query := Query.arithAt .add sourceAddressWidth one
private def emitToggle : Transducer := emitScatter compareWidthQuery one controlQuery
private def emitCompare : Transducer :=
  parallelFrame ShorCRTEqualityComparisonEmit.emit (idleFrame one)

/-- A read-only tape transducer for the native comparison/copy/uncompute
schedule. The target is the final wire. -/
@[no_expose] def emit : Transducer := serialGen (serialGen emitCompare emitToggle) emitCompare

private theorem compare_encode (n : ℕ) :
    parallelCode (encode (comparisonProgram n)) (encode ([] : Program (Fin 1))) =
      encode (compare n) := by
  have parallel_nil (xs : List (List GateCode)) : parallelRows xs [] = xs := by cases xs <;> rfl
  have on_layer (l : Layer (Fin (localWidth n))) :
      ((l.rename ((Function.Embedding.inl : Fin (localWidth n) ↪ Fin (localWidth n) ⊕ Fin 1).trans
          (extendChart n).toEmbedding)).gates.map GateCode.encode) = l.gates.map GateCode.encode := by
    simp only [Layer.rename,List.map_map]
    apply List.map_congr_left
    intro g _
    have h := TerminalMiddleBank.encode_rename_offset 0
      ((Function.Embedding.inl : Fin (localWidth n) ↪ Fin (localWidth n) ⊕ Fin 1).trans
        (extendChart n).toEmbedding) (fun i => (Nat.zero_add i.val).symm) g
    simp only [Nat.zero_add] at h
    cases hg : GateCode.encode g <;> simpa [hg, GateCode.mapWires] using h
  simp only [parallelCode,encode,List.map_nil,parallel_nil,compare,List.map_map,Function.comp_def,on_layer]

private theorem emitCompare_output (src : Source) :
    emitCompare.output src.tape = Input.ofList (encode (compare (addressWidth src))).bits := by
  have idle := idleFrame_output one src.tape
  rw [show one.eval src.tape 0 = 1 from smallQuery_eval 1 _ _] at idle
  rw [emitCompare,parallelFrame_output _ _ _ _ _ (ShorCRTEqualityComparisonEmit.emit_output src) idle]
  exact congrArg (Input.ofList ∘ CircuitCode.bits) (compare_encode (addressWidth src))

private theorem emitToggle_output (src : Source) :
    emitToggle.output src.tape = Input.ofList (encode (toggle (addressWidth src))).bits := by
  refine emitScatter_output _ _ _ _ _ (compareWidthQuery_eval src 0)
    (smallQuery_eval 1 _ _) (fun i => ?_)
  rw [origin,Option.elim_some,comparisonChart_flag]
  simp [controlQuery,Query.eval,Arith.eval,sourceAddressWidth_eval,one,smallQuery_eval,flagZero]

private theorem serial_output {w : ℕ} (l r : Transducer) (t : Input)
    (p q : Program (Fin w)) (hl : l.output t = Input.ofList (encode p).bits)
    (hr : r.output t = Input.ofList (encode q).bits) :
    (serialGen l r).output t = Input.ofList (encode (p++q)).bits := by
  rw [serialGen_output l r t (encode p) (encode q) rfl hl hr]
  simp only [encode,List.map_append]

theorem emit_output (src : Source) :
    emit.output src.tape = Input.ofList (encode (program (addressWidth src))).bits := by
  exact serial_output _ _ _ _ _ (serial_output _ _ _ _ _
    (emitCompare_output src) (emitToggle_output src)) (emitCompare_output src)

theorem emit_read (src : Source) :
    read (emit.output src.tape).toList =
      some ⟨localWidth (addressWidth src)+1,program (addressWidth src)⟩ := by
  rw [emit_output,Input.toList_ofList,read_encode_bits]

theorem emit_workspace : ∃ C, ∀ n, emit.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emit.workspaceBits_le⟩

theorem program_depth (n : ℕ) : depth (program n) = 40*ShorCountingReadout.height n+59 := by
  simp only [program,compare,toggle,depth,List.length_append,List.length_map,List.length_singleton]
  rw [← show depth (comparisonProgram n) = (comparisonProgram n).length from rfl,
    comparisonProgram_depth]
  omega

def readoutState {n : ℕ} (x : Address n → Bool) (f : Candidate n → Bool)
    (b : Bool) : Fin (localWidth n+1) → Bool :=
  Sum.elim (numberedState x f (fun _ => false) (fun _ _ => false))
    (fun _ => b) ∘ (extendChart n).symm

private theorem compare_basis {n : ℕ} (x : Address n → Bool) (f : Candidate n → Bool)
    (b : Bool) :
    run (compare n) (basis (readoutState x f b)) =
      basis (readoutState x (fun r => xor (f r) (flag x r)) b) := by
  rw [compare, ← Manuscript.Pair.placeProg_eq]
  apply residuePlaced_basis
  · simpa only [readoutState, Function.comp_def, Function.Embedding.trans_apply,
      Function.Embedding.inl_apply, Equiv.toEmbedding_apply, Equiv.symm_apply_apply, Sum.elim_inl] using
      comparisonProgram_basis x f
  · intro j off
    obtain ⟨j,rfl⟩ := (extendChart n).surjective j
    rcases j with i|i
    · exact (off ⟨i,rfl⟩).elim
    · simp [readoutState]

private theorem toggle_basis {n : ℕ} (x : Address n → Bool) (f : Candidate n → Bool)
    (b : Bool) :
    run (toggle n) (basis (readoutState x f b)) =
      basis (readoutState x f (xor b (f (flagZero n)))) := by
  let raw := fun c =>
    (Sum.elim (numberedState x f (fun _ => false) (fun _ _ => false)) (fun _ : Fin 1 => c))
  have lift (c : Bool) : relabel (extendChart n) (basis (raw c)) = basis (readoutState x f c) :=
    relabel_basis _ _
  have act : run [TerminalSource.generatedLayer (origin n)] (basis (raw b)) =
      basis (raw (xor b (f (flagZero n)))) := by
    rw [TerminalSource.generatedLayer_action, residueScatter_basis]
    congr 1
    funext j
    rcases j with j|j
    · rfl
    · simp [raw, Scatter.copyWord, origin, numberedState, Function.comp_def, workState]
  rw [← lift b, ← lift (xor b (f (flagZero n)))]
  exact (rename_run (extendChart n) [TerminalSource.generatedLayer (origin n)] (basis (raw b))).trans
    (congrArg (relabel (extendChart n)) act)

private theorem flag_zero {n : ℕ} (x : Address n → Bool) :
    flag x (flagZero n) = decide (∀ j, x j = false) := by
  unfold flag
  apply Bool.decide_congr
  change (wordValue x).toNat = 0 ↔ _
  rw [show (wordValue x).toNat = 0 ↔ wordValue x = 0#n by rw [← BitVec.toNat_inj]; simp,
    wordValue,← (wordEquiv n).injective.eq_iff,Equiv.apply_symm_apply]
  constructor
  · intro h j
    exact (congrFun h j).trans (by simp [wordEquiv])
  · intro h
    funext j
    exact (h j).trans (by simp [wordEquiv])

/-- Phase-one action with an arbitrary dirty target, and all comparison
ancillas back to zero. -/
theorem program_basis {n : ℕ} (x : Address n → Bool) (b : Bool) :
    run (program n) (basis (readoutState x (fun _ => false) b)) =
      basis (readoutState x (fun _ => false) (xor b (decide (∀ j, x j = false)))) := by
  rw [program,run_append,run_append,compare_basis,toggle_basis,compare_basis,flag_zero]
  simp

abbrev Work (n : ℕ) := Candidate n ⊕ Scratch n

def separate (n : ℕ) : Logical n ⊕ Work n ≃ Wires n ⊕ Fin 1 where
  toFun
    | .inl (.inl j) => .inl (.inl (.inl j))
    | .inl (.inr _) => .inr 0
    | .inr (.inl j) => .inl (.inl (.inr j))
    | .inr (.inr j) => .inl (.inr j)
  invFun
    | .inl (.inl (.inl j)) => .inl (.inl j)
    | .inr _ => .inl (.inr ())
    | .inl (.inl (.inr j)) => .inr (.inl j)
    | .inl (.inr j) => .inr (.inr j)
  left_inv := by
    rintro ((j|j)|(j|j)) <;> rfl
  right_inv := by
    rintro (((j|j)|j)|j) <;> try rfl
    exact congrArg Sum.inr (Subsingleton.elim _ _)

def chart (n : ℕ) : Logical n ⊕ Work n ≃ Fin (localWidth n+1) :=
  (separate n).trans ((Equiv.sumCongr (comparisonChart n) (Equiv.refl _)).trans (extendChart n))

private theorem chart_basis (n : ℕ) (x : Logical n → Bool) :
    relabel (chart n) (cleanInput (A := Work n) (basis x)) =
      basis (readoutState (x ∘ Sum.inl) (fun _ => false) (x (.inr ()))) := by
  rw [clean_basis,relabel_basis]
  congr 1
  funext j
  obtain ⟨j,rfl⟩ := (chart n).surjective j
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rcases j with (j|j)|(j|j)
  · simp [readoutState,chart,separate,numberedState,workState,zeroExtend,Function.comp_def]
  · cases j
    simp [readoutState,chart,separate,numberedState,workState,zeroExtend,Function.comp_def]
  · simp [readoutState,chart,separate,numberedState,workState,zeroExtend,Function.comp_def]
  · rcases j with j|j <;>
      simp [readoutState,chart,separate,numberedState,workState,zeroExtend,Function.comp_def]

/-- Phase-one exact action on arbitrary logical kets. The entire
comparison workspace is returned to zero. -/
theorem program_clean {n : ℕ} (ψ : Ket (Logical n)) :
    run (program n) (relabel (chart n) (cleanInput (A := Work n) ψ)) =
      relabel (chart n) (cleanInput (zeroTest ψ)) := by
  let e := chart n
  let p := (program n).map (Layer.rename e.symm.toEmbedding)
  have cancel {A B : Type} (eq : A ≃ B) (φ : Ket A) : relabel eq.symm (relabel eq φ) = φ := by
    funext u
    simp [relabel, Function.comp_def]
  have model (φ : Ket (Logical n ⊕ Work n)) :
      run p φ = relabel e.symm (run (program n) (relabel e φ)) := by
    have h := rename_run e.symm (program n) (relabel e φ)
    rw [cancel] at h
    exact h
  let move := ShorManySumRadixFlagReadout.zeroPerm n
  have act : run p (cleanInput ψ) = cleanInput (ψ ∘ move.symm) := by
    refine of_basis p move (fun x => ?_) ψ
    rw [model,chart_basis,program_basis]
    have hx := chart_basis n (move x)
    change relabel e (cleanInput (basis (move x))) =
      basis (readoutState (x ∘ Sum.inl) (fun _ => false)
        (xor (x (.inr ())) (decide (∀ j : Address n, (x ∘ Sum.inl) j = false)))) at hx
    rw [← hx,cancel]

  rw [model] at act
  have lift := congrArg (relabel e) act
  simpa only [show ∀ φ, relabel e (relabel e.symm φ) = φ from
    fun φ => cancel e.symm φ, show ψ ∘ move.symm = zeroTest ψ by rfl] using lift

/-- Since one address row exists for every bit pattern, width is linear
in their count and in the address length. For supplied sources both are
controlled by the original tape size. -/
theorem source_width (src : Source) :
    localWidth (addressWidth src)+1 ≤
      addressWidth src + 10*(src.crtBound+1)*(addressWidth src+1)+1 := by
  have h := ShorCRTEqualityFlags.sourceWidth_bound src
  rw [show localWidth (addressWidth src) = ShorCRTEqualityFlags.width (addressWidth src) by
    unfold ShorCRTEqualityFlags.width
    simp only [localWidth, ShorCRTEqualityLeavesEmit.prefixWidth, ShorCRTEqualityLeavesEmit.treeWidth]
    omega]
  exact Nat.add_le_add_right h 1

/-- The arithmetic tape below only determines the comparator width.
Its modulus and square rows are all zero and are never used as advice. -/
def dimensionSource (u : ℕ) : Source :=
  ⟨u/2-4,1,0,fun _ => false⟩

theorem dimensionSource_width (u : ℕ) (large : 8 ≤ u) :
    addressWidth (dimensionSource u) = ShorManySumRadixFlagScatter.probes u := by
  change Nat.clog 2 ((dimensionSource u).crtBound+1) = Nat.clog 2 (u+1)
  have crt : (dimensionSource u).crtBound = 2*(u/2) := by
    change 2*((u/2-4)*1+4) = _
    omega
  rw [crt]
  by_cases even : u%2 = 0
  · rw [show 2*(u/2)+1 = u+1 by omega]
  · rw [show 2*(u/2)+1 = u by omega]
    apply (Nat.clog_eq_clog_succ_iff (by decide : 1 < 2)).mpr
    have pos := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < u)
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.clog 2 u ≠ 0 by omega)
    rw [ha,pow_succ]
    omega

private def rowsAt (u : Query) : Query :=
  .arithAt .sub (.arithAt .div u (smallQuery 2)) (smallQuery 4)

private def zeroCount (u : Query) : Query :=
  .arithAt .add (.arithAt .mul (smallQuery 3) (rowsAt u)) (smallQuery 10)

private def dimensionTape (u : Query) : Transducer :=
  (emitUnary (rowsAt u)).append ((emitUnary one).append (blankLength (zeroCount u)))

private theorem blankLength_bits (q : Query) (t : Input) :
    (blankLength q).output t = Input.ofList (List.replicate (q.eval t 0) false) := by
  apply Input.eq_of_read (by simp [blankLength,Transducer.output,Input.ofList])
  intro i
  have len : ((blankLength q).output t).length = q.eval t 0 := rfl
  by_cases h : i < q.eval t 0
  · have fit : i < (Input.ofList (List.replicate (q.eval t 0) false)).length := by simpa [Input.ofList] using h
    rw [Input.read,dite_eq_left (len ▸ h),Input.read,dite_eq_left fit]
    simp [blankLength,Transducer.output,Input.ofList,Query.eval,CounterMachine.eval,Code.run]
  · have far : ¬ i < (Input.ofList (List.replicate (q.eval t 0) false)).length := by simpa [Input.ofList] using h
    rw [Input.read,dite_eq_right (len ▸ h),Input.read,dite_eq_right far]

private theorem dimensionSource_tape (u : ℕ) :
    (dimensionSource u).tape =
      Input.ofList (putNat (u/2-4) ++ (putNat 1 ++ List.replicate (3*(u/2-4)+10) false)) := by
  let e := u/2-4
  have modulus : (List.ofFn (fun j : Fin 2 => (0 : BitVec 2).getLsbD j.val)) =
      List.replicate 2 false := by decide
  have tail : List.replicate (e*1) false ++ (List.replicate 2 false ++ List.replicate (2*(e*1+4)) false) =
      List.replicate (3*e+10) false := by
    rw [← List.replicate_add,← List.replicate_add]
    exact congrArg (List.replicate · false) (by omega)
  change Input.ofList (putNat e ++ putNat 1 ++ List.ofFn (fun _ : Fin (e*1) => false) ++
    (List.ofFn (fun j : Fin 2 => (0 : BitVec 2).getLsbD j.val) ++ List.replicate (2*(e*1+4)) false)) = _
  simp only [List.append_assoc]
  rw [List.ofFn_const,modulus,tail]

private theorem dimensionTape_output (u : Query) (t : Input) (a : ℕ) (dim : u.eval t 0 = a) :
    (dimensionTape u).output t = (dimensionSource a).tape := by
  have rows : (rowsAt u).eval t 0 = a/2-4 := by
    simp [rowsAt,Query.eval,Arith.eval,smallQuery_eval,dim]
  have zeros : (zeroCount u).eval t 0 = 3*(a/2-4)+10 := by
    simp [zeroCount,Query.eval,Arith.eval,smallQuery_eval,rows]
  rw [dimensionTape,Transducer.append_output,Transducer.append_output,emitUnary_output,emitUnary_output,
    blankLength_bits,zeros,rows,show one.eval t 0 = 1 from smallQuery_eval 1 _ _,
    Input.append_ofList,Input.append_ofList,dimensionSource_tape]

/-- Numbered zero readout at the actual probe-word length of a growing
count site. Only a source query for the arity is used. -/
@[no_expose] def emitCount (u : Query) : Transducer := emit.comp (dimensionTape u)

theorem emitCount_output (u : Query) (t : Input) (a : ℕ) (dim : u.eval t 0 = a)
    (large : 8 ≤ a) :
    let m := ShorManySumRadixFlagScatter.probes a
    (emitCount u).output t = Input.ofList (encode (program m)).bits := by
  rw [emitCount,Transducer.comp_output,dimensionTape_output u t a dim,emit_output,
    dimensionSource_width a large]

theorem emitCount_read (u : Query) (t : Input) (a : ℕ) (dim : u.eval t 0 = a)
    (large : 8 ≤ a) :
    let m := ShorManySumRadixFlagScatter.probes a
    read ((emitCount u).output t).toList = some ⟨localWidth m+1,program m⟩ := by
  rw [emitCount,Transducer.comp_output,dimensionTape_output u t a dim,emit_read,
    dimensionSource_width a large]

theorem count_readout_width (a : ℕ) (large : 8 ≤ a) :
    localWidth (ShorManySumRadixFlagScatter.probes a)+1 ≤ 11*(a+2)^2 := by
  let src := dimensionSource a
  let m := ShorManySumRadixFlagScatter.probes a
  have addr : addressWidth src = m := dimensionSource_width a large
  have bits : m ≤ a+1 := Nat.clog_le_of_le_pow (Nat.le_of_lt Nat.lt_two_pow_self)
  have crt : src.crtBound+1 ≤ a+1 := by
    change 2*((a/2-4)*1+4)+1 ≤ a+1
    omega
  have bound := source_width src
  rw [addr] at bound
  refine bound.trans ?_
  have mb : m+1 ≤ a+2 := Nat.add_le_add_right bits 1
  have cb : src.crtBound+1 ≤ a+2 := crt.trans (Nat.le_succ _)
  calc
    m+10*(src.crtBound+1)*(m+1)+1 = (m+1)+10*(src.crtBound+1)*(m+1) := by omega
    _ ≤ (a+2)+10*(a+2)*(a+2) :=
      Nat.add_le_add mb (Nat.mul_le_mul (Nat.mul_le_mul_left 10 cb) mb)
    _ ≤ 11*(a+2)^2 := by nlinarith

theorem emitCount_workspace (u : Query) :
    ∃ C, ∀ n, (emitCount u).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitCount u).workspaceBits_le⟩

def siteProgram (n : ℕ) : Program (Logical n ⊕ Work n) :=
  (program n).map (Layer.rename (chart n).symm.toEmbedding)

theorem siteProgram_clean {n : ℕ} (ψ : Ket (Logical n)) :
    run (siteProgram n) (cleanInput ψ) = cleanInput (zeroTest ψ) := by
  let e := chart n
  have undo (φ : Ket (Logical n ⊕ Work n)) : relabel e.symm (relabel e φ) = φ := by
    funext j
    simp [relabel,Function.comp_def]
  have h := rename_run e.symm (program n) (relabel e (cleanInput (A := Work n) ψ))
  rw [undo,program_clean,undo] at h
  exact h

open ShorManySumRadixFlagScatter (probes)
open ShorManySumRadixFlagReadout (Frame Tests)
open ShorManySumRadixFlagSupport (Supported markWord)

def bank (u : ℕ) : Program (Frame u ⊕ (Σ _ : Tests u, Work (probes u))) :=
  ShorManySumRadixFlagReadout.program
    ⟨Work (probes u),inferInstance,inferInstance⟩ (siteProgram (probes u))

theorem bank_depth (u : ℕ) :
    depth (bank u) ≤ 40*ShorCountingReadout.height (probes u)+59 := by
  have h := ShorManySumRadixFlagReadout.program_depth (u := u)
    ⟨Work (probes u),inferInstance,inferInstance⟩ (siteProgram (probes u))
  have siteD : depth (siteProgram (probes u)) = 40*ShorCountingReadout.height (probes u)+59 := by
    simpa only [siteProgram,depth,List.length_map] using program_depth (probes u)
  exact h.trans siteD.le

theorem bank_work_width (u : ℕ) (large : 8 ≤ u) :
    Fintype.card (Σ _ : Tests u, Work (probes u)) ≤ 11*(u+2)^3 := by
  have card := Fintype.card_congr (chart (probes u))
  rw [Fintype.card_sum,Fintype.card_fin] at card
  have localW : Fintype.card (Work (probes u)) ≤ 11*(u+2)^2 :=
    (Nat.le_add_left _ _).trans (card.le.trans (count_readout_width u large))
  rw [Fintype.card_sigma,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  calc
    (u+1)*Fintype.card (Work (probes u)) ≤ (u+2)*(11*(u+2)^2) :=
      Nat.mul_le_mul (Nat.le_succ _) localW
    _ = _ := by ring

/-- The placed readout is one parallel bank. On the verified output
support of the probes it toggles the requested weight flag exactly. -/
theorem bank_marks_weight {u : ℕ} (ψ : Ket (Frame u)) (h : Supported ψ) :
    run (bank u) (cleanInput ψ) = cleanInput (ψ ∘ markWord) := by
  simpa only [bank,one_smul,List.prod_replicate,List.map_const',one_pow] using
    (ShorManySumRadixFlagSupport.program_marks_weight (u := u)
      ⟨Work (probes u),inferInstance,inferInstance⟩ (siteProgram (probes u)) 1
      (fun φ => by rw [siteProgram_clean,one_smul]) ψ h)

end

end DepthReduction.Uniform.ShorCountingReadoutEmit

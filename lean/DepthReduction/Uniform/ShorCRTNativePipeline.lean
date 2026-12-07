module

public import DepthReduction.Uniform.ShorCRTReconstructionCircuit
public import DepthReduction.Uniform.ShorCRTTruthBank
public import DepthReduction.Uniform.ShorResidueBankPhysicalSemantics

/-! # The supplied-square native CRT circuit with a clean workspace -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTNativePipeline

open Circuit NativeBank ShorUniform ShorManySum ShorCRTBankRank
open ShorResidueSource ShorRawCRTArm
open ShorSubtotalReconstruction (bankAddress rounded_table_selected wide_table_selected unsigned rows)
open ShorSubtotalRemainderBridge (ArmInput sumW remW)
open ShorCRTReconstructionCircuit (Round Tail roundedRows withoutCorrection tailWord tailRowWire correctionColumn)
open Exact.ShorModExp
open Manuscript.Pair (placeProg placeProg_depth)

set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

noncomputable section

abbrev Answer (src : Source) := Fin src.residueWidth
abbrev Recon (src : Source) := ShorCRTReconstructionCircuit.Wires src
abbrev Selector (wide : Bool) (src : Source) := ShorCRTTruthBank.BankWires wide src
abbrev BankSelectors (src : Source) :=
  ShorCRTTruthBank.BankWork false src ⊕ ShorCRTTruthBank.BankWork true src
abbrev Wires (src : Source) := BankFrame src ⊕ (Recon src ⊕ BankSelectors src)

set_option synthInstance.maxHeartbeats 200000 in
instance wireDecidableEq (src : Source) : DecidableEq (Wires src) := by
  letI : DecidableEq (BankFrame src) := inferInstance
  letI : DecidableEq (Recon src) := inferInstance
  letI : DecidableEq (ShorCRTTruthBank.BankWork false src) := inferInstance
  letI : DecidableEq (ShorCRTTruthBank.BankWork true src) := inferInstance
  exact (inferInstance : DecidableEq (BankFrame src ⊕ (Recon src ⊕ BankSelectors src)))

def residuePorts (src : Source) : Fin (residueNumberedWidth src) ↪ Wires src :=
  (residueBankNumbering src).symm.toEmbedding.trans Function.Embedding.inl
def reconPorts (src : Source) : Recon src ↪ Wires src :=
  Function.Embedding.inl.trans Function.Embedding.inr

def roundPorts (src : Source) : Selector false src ↪ Wires src where
  toFun
    | .inl (.inl i) => .inl (.inl (.inr i))
    | .inl (.inr i) => .inr (.inl (.inl (input i.1 i.2)))
    | .inr w => .inr (.inr (.inl w))
  inj' := by
    rintro ((i|i)|i) ((j|j)|j) h <;> simp [input] at h ⊢ <;> exact h

theorem tailRowWire_injective (src : Source) : Function.Injective (tailRowWire src) := by
  intro i j h
  have e := finSumFinEquiv.injective h
  have f := (chart _ _).injective (Sum.inl.inj e)
  exact Sum.inl.inj (Sum.inl.inj f)

def widePorts (src : Source) : Selector true src ↪ Wires src where
  toFun
    | .inl (.inl i) => .inl (.inl (.inr i))
    | .inl (.inr i) => .inr (.inl (.inr (.inl (tailRowWire src (i.1.succ,correctionColumn src i.2)))))
    | .inr w => .inr (.inr (.inr w))
  inj' := by
    rintro ((i|i)|i) ((j|j)|j) h
    · exact congrArg (fun z => Sum.inl (Sum.inl z)) (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj h)))
    · cases h
    · cases h
    · cases h
    · have e := tailRowWire_injective src (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj (Sum.inr.inj h))))
      have site := Fin.succ_injective _ (congrArg Prod.fst e)
      have v := congrArg (fun u : ArmInput src => u.2.val) e
      have col : i.2 = j.2 := Fin.ext v
      exact congrArg (fun z => Sum.inl (Sum.inr z)) (Prod.ext site col)
    · cases Sum.inr.inj h
    · cases h
    · cases Sum.inr.inj h
    · exact congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h)))

def residueStage (src : Source) : Program (Wires src) :=
  placeProg (residuePorts src) (physicalResidueBankProgram src)
def roundStage (src : Source) : Program (Wires src) :=
  placeProg (roundPorts src) (ShorCRTTruthBank.program false src)
def wideStage (src : Source) : Program (Wires src) :=
  placeProg (widePorts src) (ShorCRTTruthBank.program true src)
def reconStage (src : Source) : Program (Wires src) :=
  placeProg (reconPorts src) (ShorCRTReconstructionCircuit.program src)

def program (src : Source) : Program (Wires src) :=
  residueStage src ++ roundStage src ++ wideStage src ++ reconStage src ++
    wideStage src ++ roundStage src ++ residueStage src

def frame (src : Source) (x : Fin src.exponentWidth → Bool) (rs : ResidueOutput src → Bool)
    (r : Inputs (sourceArms src) (roundedWordWidth src) → Bool)
    (w : ArmInput src → Bool) (out : Answer src → Bool) : Wires src → Bool :=
  Sum.elim (bankWord src x rs (fun _ => false))
    (Sum.elim (Sum.elim (ShorManySum.state r (fun _ => false) (fun _ => false))
      (Sum.elim (tailWord src w out) (fun _ => false))) (fun _ => false))

theorem residue_basis (src : Source) (x : Fin src.exponentWidth → Bool) (rs : ResidueOutput src → Bool)
    (r : Inputs (sourceArms src) (roundedWordWidth src) → Bool) (w : ArmInput src → Bool)
    (out : Answer src → Bool) :
    run (residueStage src) (basis (frame src x rs r w out)) =
      basis (frame src x (fun i => xor (rs i) (residueBankBit src x i)) r w out) := by
  unfold residueStage
  apply residuePlaced_basis
  · exact physicalResidueBankProgram_basis src x rs
  · rintro (i|i) hi
    · apply False.elim
      apply hi
      exact ⟨residueBankNumbering src i,by
        change Sum.inl ((residueBankNumbering src).symm (residueBankNumbering src i)) = Sum.inl i
        rw [Equiv.symm_apply_apply]⟩
    · rfl

private theorem bankIndex (src : Source) (x : Fin src.exponentWidth → Bool) (i : Fin (sourceArms src)) :
    ShorCRTTruthSelect.index (ShorCRTTruthBank.low src (residueBankBit src x) i) = bankAddress src x i := by
  apply Fin.ext
  change (Exact.DyadicCatalysis.wordValue _).toNat = (Exact.DyadicCatalysis.wordValue _).toNat
  congr 1
  congr 1
  funext j
  simp only [ShorCRTTruthBank.low,lowBank,Equiv.symm_apply_apply]

theorem round_basis (src : Source) (x : Fin src.exponentWidth → Bool)
    (r : Inputs (sourceArms src) (roundedWordWidth src) → Bool) (w : ArmInput src → Bool)
    (out : Answer src → Bool) :
    let rs := residueBankBit src x
    run (roundStage src) (basis (frame src x rs r w out)) =
      basis (frame src x rs (fun i => xor (r i) (roundedRows src x i)) w out) := by
  dsimp only
  let rs := residueBankBit src x
  unfold roundStage
  apply residuePlaced_basis
  · have restrict (y : Inputs (sourceArms src) (roundedWordWidth src) → Bool) :
        frame src x rs y w out ∘ roundPorts src =
          Sum.elim (Sum.elim rs y) (fun _ => false) := by
      funext i
      rcases i with (i|i)|i <;> rfl
    rw [restrict,restrict,ShorCRTTruthBank.program_basis]
    have selected (i : Inputs (sourceArms src) (roundedWordWidth src)) :
        ShorCRTTruthBank.result false src rs i = roundedRows src x i := by
      unfold ShorCRTTruthBank.result
      rw [bankIndex]
      exact rounded_table_selected src x i.1 i.2
    simp only [selected]
    rfl
  · rintro (i|((i|i)|i)) off
    · rfl
    · rcases i with (i|i)|i
      · exact (off ⟨.inl (.inr i),rfl⟩).elim
      · rfl
      · rfl
    · rfl
    · rfl

/-- Place the source-derived wide row functions on the low bits of rows 1 to s.
The correction row and the padded high suffix are initialized to zero. -/

def expanded (src : Source) (w : ShorCRTTruthBank.Output true src → Bool) (j : ArmInput src) : Bool :=
  Fin.cases (motive := fun _ => Bool) false
    (fun a => if h : j.2.val < src.residueWidth then w (a,⟨j.2.val,h⟩) else false) j.1

private theorem expanded_port (src : Source) (w : ShorCRTTruthBank.Output true src → Bool)
    (i : ShorCRTTruthBank.Output true src) :
    expanded src w (i.1.succ,correctionColumn src i.2) = w i := by
  obtain ⟨a,j⟩ := i
  simp [expanded,correctionColumn]

theorem expanded_selected (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (x : Fin src.exponentWidth → Bool) :
    expanded src (ShorCRTTruthBank.result true src (residueBankBit src x)) = withoutCorrection src x := by
  funext i
  obtain ⟨k,j⟩ := i
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [expanded,withoutCorrection]
  · simp only [expanded,Fin.cases_succ,withoutCorrection,Fin.succ_ne_zero,ite_false]
    by_cases h : j.val < src.residueWidth
    · rw [dite_eq_left h]
      have e : correctionColumn src (⟨j.val,h⟩ : Answer src) = j := Fin.ext rfl
      calc
        _ = rows src x (k.succ,correctionColumn src (⟨j.val,h⟩ : Answer src)) := by
          unfold ShorCRTTruthBank.result
          rw [bankIndex]
          exact wide_table_selected src a valid x k ⟨j.val,h⟩
        _ = _ := congrArg (fun col => rows src x (k.succ,col)) e
    · rw [dite_eq_right h]
      symm
      apply Nat.testBit_eq_false_of_lt
      exact ((Nat.mod_lt _ valid.1).trans_le valid.2.1).trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h))

theorem expanded_zero (src : Source) :
    expanded src (fun _ => false) = fun _ => false := by
  funext i
  obtain ⟨k,j⟩ := i
  refine Fin.cases rfl (fun k => ?_) k
  simp [expanded]

private theorem expandedTailOff (src : Source)
    (before after : ShorCRTTruthBank.Output true src → Bool) (out : Answer src → Bool) (u : Tail src)
    (off : ∀ i : ShorCRTTruthBank.Output true src,
      tailRowWire src (i.1.succ,correctionColumn src i.2) ≠ u) :
    tailWord src (expanded src after) out u = tailWord src (expanded src before) out u := by
  obtain ⟨t,rfl⟩ := finSumFinEquiv.surjective u
  rcases t with t|t
  · obtain ⟨i,rfl⟩ := (chart (sourceArms src+1) (subtotalWordWidth src)).surjective t
    simp only [tailWord,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,
      ShorSubtotalRemainderBridge.sumWord]
    rcases i with (i|i)|i
    · obtain ⟨k,j⟩ := i
      change expanded src after (k,j) = expanded src before (k,j)
      cases k using Fin.cases with
      | zero => rfl
      | succ k =>
        by_cases h : j.val < src.residueWidth
        · let i : ShorCRTTruthBank.Output true src := (k,⟨j.val,h⟩)
          have e : correctionColumn src i.2 = j := Fin.ext rfl
          exact (off i (by unfold tailRowWire; rw [e]; rfl)).elim
        · simp [expanded,h]
    · rfl
    · rfl
  · simp only [tailWord,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr]

theorem wide_basis (src : Source) (x : Fin src.exponentWidth → Bool)
    (r : Inputs (sourceArms src) (roundedWordWidth src) → Bool)
    (w : ShorCRTTruthBank.Output true src → Bool) (out : Answer src → Bool) :
    let rs := residueBankBit src x
    run (wideStage src) (basis (frame src x rs r (expanded src w) out)) =
      basis (frame src x rs r
        (expanded src (fun i => xor (w i) (ShorCRTTruthBank.result true src rs i))) out) := by
  dsimp only
  let rs := residueBankBit src x
  unfold wideStage
  apply residuePlaced_basis
  · have restrict (y : ShorCRTTruthBank.Output true src → Bool) :
        frame src x rs r (expanded src y) out ∘ widePorts src =
          Sum.elim (Sum.elim rs y) (fun _ => false) := by
      funext i
      rcases i with (i|i)|i
      · rfl
      · change tailWord src (expanded src y) out (tailRowWire src _) = y i
        rw [ShorCRTReconstructionCircuit.tailWord_row,expanded_port]
      · rfl
    rw [restrict,restrict,ShorCRTTruthBank.program_basis]
  · rintro (i|((i|(i|i))|i)) off
    · simp only [frame,Sum.elim_inl]
    · simp only [frame,Sum.elim_inl,Sum.elim_inr]
    · simp only [frame,Sum.elim_inl,Sum.elim_inr]
      apply expandedTailOff
      intro j eq
      apply off
      exact ⟨.inl (.inr j),congrArg (fun t => Sum.inr (Sum.inl (Sum.inr (Sum.inl t)))) eq⟩
    · simp only [frame,Sum.elim_inr,Sum.elim_inl]
    · simp only [frame,Sum.elim_inr]

private theorem recon_basis (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (x : Fin src.exponentWidth → Bool) (out : Answer src → Bool) :
    let f := frame src x (residueBankBit src x) (roundedRows src x) (withoutCorrection src x)
    run (reconStage src) (basis (f out)) =
      basis (f (fun j => xor (out j) (modExpBits src.residueWidth src.modulus.toNat a x j))) := by
  dsimp only
  unfold reconStage
  apply residuePlaced_basis
  · exact ShorCRTReconstructionCircuit.program_basis src a valid x out
  · rintro (i|(i|i)) off
    · rfl
    · exact (off ⟨i,rfl⟩).elim
    · rfl

def inputFrame (src : Source) (x : Fin src.exponentWidth → Bool) (out : Answer src → Bool) : Wires src → Bool :=
  frame src x (fun _ => false) (fun _ => false) (fun _ => false) out

/-- Load both CRT arms, update the dirty target, then clean the residue bank,
all reconstruction rows, and every selector ancilla. -/
theorem program_basis (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (x : Fin src.exponentWidth → Bool) (out : Answer src → Bool) :
    run (program src) (basis (inputFrame src x out)) =
      basis (inputFrame src x (fun j => xor (out j) (modExpBits src.residueWidth src.modulus.toNat a x j))) := by
  let z := fun j => xor (out j) (modExpBits src.residueWidth src.modulus.toNat a x j)
  let f := ShorCRTTruthBank.result true src (residueBankBit src x)
  have loadWide := wide_basis src x (roundedRows src x) (fun _ => false) out
  have eraseWide := wide_basis src x (roundedRows src x) f z
  have selected : expanded src f = withoutCorrection src x := expanded_selected src a valid x
  have loadWide := wide_basis src x (roundedRows src x) (fun _ => false) out
  dsimp only at loadWide
  simp only [Bool.false_xor,expanded_zero] at loadWide
  rw [show (fun i => ShorCRTTruthBank.result true src (residueBankBit src x) i) = f from rfl,
    selected] at loadWide
  have eraseWide := wide_basis src x (roundedRows src x) f z
  dsimp only at eraseWide
  have erase : (fun i => xor (f i) (ShorCRTTruthBank.result true src (residueBankBit src x) i)) =
      fun _ => false := by
    funext i
    exact Bool.xor_self (f i)
  rw [erase,expanded_zero,selected] at eraseWide
  unfold program inputFrame
  simp only [run_append]
  rw [residue_basis]
  simp only [Bool.false_xor]
  rw [round_basis]
  simp only [Bool.false_xor]
  rw [loadWide,recon_basis src a valid]
  change run _ (run _ (run _ (basis (frame src x _ _ _ z)))) = _
  rw [eraseWide,round_basis]
  simp only [Bool.xor_self]
  rw [residue_basis]
  simp only [Bool.xor_self]
  rfl

abbrev Logical (src : Source) := Fin src.exponentWidth ⊕ Answer src

def logicalPorts (src : Source) : Logical src ↪ Wires src where
  toFun
    | .inl i => .inl (.inl (.inl i))
    | .inr j => .inr (.inl (.inr (.inl (finSumFinEquiv
        (.inr (ShorRemainderAdd.chart src.paddedWidth src.residueWidth (.inr j)))))))
  inj' := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h)))
    · cases h
    · cases h
    · have k := finSumFinEquiv.injective (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj (Sum.inr.inj h))))
      exact congrArg Sum.inr (Sum.inr.inj ((ShorRemainderAdd.chart _ _).injective (Sum.inr.inj k)))

theorem inputFrame_logical (src : Source) (x : Fin src.exponentWidth → Bool) (out : Answer src → Bool) :
    inputFrame src x out ∘ logicalPorts src = Sum.elim x out := by
  funext i
  rcases i with i|i
  · rfl
  · change tailWord src (fun _ => false) out _ = out i
    simp only [tailWord,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr,
      ShorSubtotalRemainderBridge.remWord,ShorRemainderAdd.stageWord]

open ShorIntervalSource ShorCorrectionSchedule in
private theorem emptyRemainderBase (src : Source) (b : ShorRemainderAdd.Base src.paddedWidth) :
    ShorIntervalSource.sourceRemainderBase src (fun _ => false) (fun _ => false) b = false := by
  obtain ⟨t,rfl⟩ := (finSumFinEquiv : Fin (frameWidth src.paddedWidth) ⊕
    Fin (ShorFlagBroadcast.width (src.paddedWidth+1)) ≃
      Fin (ShorRemainderAdd.baseWidth src.paddedWidth)).surjective b
  simp only [ShorIntervalSource.sourceRemainderBase,Function.comp_apply,Equiv.symm_apply_apply]
  rcases t with t|t
  · simp only [Sum.elim_inl,coldIntervalWord,Function.comp_apply]
    generalize (frameChart src.paddedWidth).symm t = u
    rcases u with u|(u|u)
    · simp only [Sum.elim_inl,coldRails,Function.comp_apply]
      generalize (railCellsChart src.paddedWidth).symm u = v
      rcases v with v|v
      · simp [padIntervalData]
      · rfl
    · rcases u with (u|u)|u <;> rfl
    · rfl
  · simp only [Sum.elim_inr,flagFrameWord,Function.comp_apply]
    let p := ShorParityEmit.bankSide src
    generalize (ShorParityEmit.layout (p*p) p p).symm t = u
    rcases u with u|(u|u)
    · simp [flagRowWord]
    · rfl
    · rfl

/-- Only exponent and dirty target wires can be populated in the boundary
frame. In particular the physical equality returns every auxiliary bit to zero. -/
theorem inputFrame_work (src : Source) (x : Fin src.exponentWidth → Bool) (out : Answer src → Bool)
    (w : Wires src) (off : w ∉ Set.range (logicalPorts src)) : inputFrame src x out w = false := by
  rcases w with (((i|i)|i)|((i|(i|i))|i))
  · exact (off ⟨.inl i,rfl⟩).elim
  · rfl
  · rcases i with i|i <;> rfl
  · rcases i with (i|i)|(i|i) <;> rfl
  · obtain ⟨t,rfl⟩ := finSumFinEquiv.surjective i
    change tailWord src (fun _ => false) out (finSumFinEquiv t) = false
    simp only [tailWord,Function.comp_apply,Equiv.symm_apply_apply]
    rcases t with t|t
    · simp only [Sum.elim_inl,ShorSubtotalRemainderBridge.sumWord,Function.comp_apply]
      rcases (chart (sourceArms src+1) (subtotalWordWidth src)).symm t with (j|j)|(j|j) <;> rfl
    · obtain ⟨u,rfl⟩ := (ShorRemainderAdd.chart src.paddedWidth src.residueWidth).surjective t
      simp only [Sum.elim_inr,ShorSubtotalRemainderBridge.remWord,Function.comp_apply,
        Equiv.symm_apply_apply,ShorRemainderAdd.stageWord]
      rcases u with (u|u)|u
      · exact emptyRemainderBase src u
      · rfl
      · exact (off ⟨.inr u,rfl⟩).elim
  · rfl
  · rfl

/-- The linear extension of the initialized physical frame. -/
def embed (src : Source) (ψ : Ket (Logical src)) : Ket (Wires src) :=
  ∑ q : (Fin src.exponentWidth → Bool) × (Answer src → Bool),
    ψ (Sum.elim q.1 q.2) • basis (inputFrame src q.1 q.2)

def outputMove (src : Source) (a : ℕ) (x : Logical src → Bool) : Logical src → Bool :=
  Sum.elim (x ∘ Sum.inl)
    (fun j => xor (x (.inr j)) (modExpBits src.residueWidth src.modulus.toNat a (x ∘ Sum.inl) j))

/-- Exact phase-one semantics on arbitrary logical kets, with the output
register allowed to be dirty and entangled with the exponent. -/
theorem program_exact (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (ψ : Ket (Logical src)) :
    run (program src) (embed src ψ) = embed src (ψ ∘ outputMove src a) := by
  classical
  let flip (q : (Fin src.exponentWidth → Bool) × (Answer src → Bool)) :=
    (q.1, fun j => xor (q.2 j) (modExpBits src.residueWidth src.modulus.toNat a q.1 j))
  have twice : Function.Involutive flip := by
    intro q
    refine Prod.ext (by rfl) ?_
    funext j
    change xor (xor (q.2 j) (modExpBits _ _ _ q.1 j)) (modExpBits _ _ _ q.1 j) = q.2 j
    simp
  let e := twice.toPerm
  conv_lhs => rw [embed,← linearRun_apply,map_sum]
  simp only [map_smul,linearRun_apply,program_basis src a valid]
  conv_rhs => rw [embed,← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro q _
  change ψ (Sum.elim q.1 q.2) • basis (inputFrame src (flip q).1 (flip q).2) =
    ψ (outputMove src a (Sum.elim (flip q).1 (flip q).2)) • basis (inputFrame src (flip q).1 (flip q).2)
  have h : outputMove src a (Sum.elim (flip q).1 (flip q).2) =
      Sum.elim (flip (flip q)).1 (flip (flip q)).2 := rfl
  rw [h,twice q]

theorem program_depth_exact (src : Source) :
    depth (program src) = 2*depth (physicalResidueBankProgram src)+
      2*depth (ShorCRTTruthBank.program false src)+2*depth (ShorCRTTruthBank.program true src)+
      depth (ShorCRTReconstructionCircuit.program src) := by
  have hr : (residueStage src).length = depth (physicalResidueBankProgram src) :=
    placeProg_depth _ _
  have h₀ : (roundStage src).length = depth (ShorCRTTruthBank.program false src) :=
    placeProg_depth _ _
  have h₁ : (wideStage src).length = depth (ShorCRTTruthBank.program true src) :=
    placeProg_depth _ _
  have hc : (reconStage src).length = depth (ShorCRTReconstructionCircuit.program src) :=
    placeProg_depth _ _
  change (program src).length = _
  simp only [program,List.length_append,hr,h₀,h₁,hc]
  omega

theorem program_depth (src : Source) :
    depth (program src) ≤
      2*(46+130*Nat.clog 2 (src.tape.length+2)) + 4*(40*ShorCountingReadout.height (addressWidth src)+65) +
      (2*(126*sourceArms src*roundedWordWidth src+1)+
        2*(40*ShorCountingReadout.height (ShorCRTCorrectionSelect.quotientWidth src)+65)+
        depth (ShorSubtotalRemainderBridge.program src)) := by
  have res : (residueStage src).length ≤ 46+130*Nat.clog 2 (src.tape.length+2) := by
    change depth (residueStage src) ≤ _
    rw [residueStage,placeProg_depth]
    exact (physicalResidueBankProgram_resources src).1
  have round : (roundStage src).length ≤ 40*ShorCountingReadout.height (addressWidth src)+65 := by
    change depth (roundStage src) ≤ _
    rw [roundStage,placeProg_depth]
    exact ShorCRTTruthBank.program_depth false src
  have wide : (wideStage src).length ≤ 40*ShorCountingReadout.height (addressWidth src)+65 := by
    change depth (wideStage src) ≤ _
    rw [wideStage,placeProg_depth]
    exact ShorCRTTruthBank.program_depth true src
  have recon : (reconStage src).length ≤
      2*(126*sourceArms src*roundedWordWidth src+1)+
      2*(40*ShorCountingReadout.height (ShorCRTCorrectionSelect.quotientWidth src)+65)+
      depth (ShorSubtotalRemainderBridge.program src) := by
    change depth (reconStage src) ≤ _
    rw [reconStage,placeProg_depth]
    exact ShorCRTReconstructionCircuit.program_depth src
  change (program src).length ≤ _
  simp only [program,List.length_append]
  omega

theorem program_width (src : Source) :
    Fintype.card (Wires src) ≤ 2200*(src.tape.length+2)^21 := by
  let B := src.tape.length+2
  have bpos : 3 ≤ B := by dsimp [B]; rw [src.tape_length]; omega
  have scale : src.crtBound+1 ≤ src.tape.length := by
    have h := src.tape_length
    unfold Source.crtBound
    omega
  have se : sourceArms src ≤ B := (oddBankSize_bound _).trans (by dsimp [B]; omega)
  have se' : sourceArms src+1 ≤ B := (Nat.succ_le_succ (oddBankSize_bound _)).trans (by dsimp [B]; omega)
  have cols : lookupColumns src ≤ B := by rw [lookupColumns]; dsimp [B]; omega
  have e : src.exponentWidth ≤ B := by dsimp [B]; rw [src.tape_length]; omega
  have d : src.residueWidth ≤ B := by dsimp [B]; rw [src.tape_length]; omega
  have log : sourceLog src ≤ B := (Nat.clog_le_of_le_pow
    (Nat.lt_two_pow_self (n := sourceArms src+1)).le).trans se'
  have rwidth : roundedWordWidth src ≤ 3*B := by dsimp [roundedWordWidth]; omega
  have ad : addressWidth src ≤ B := (addressWidth_le src).trans cols
  have ar : 2^addressWidth src ≤ 2*B := (addressRows_bound src).trans (by dsimp [B]; omega)
  have qu : ShorCRTCorrectionSelect.quotientWidth src ≤ 2*B := by
    dsimp [ShorCRTCorrectionSelect.quotientWidth]; omega
  have qr : 2^ShorCRTCorrectionSelect.quotientWidth src ≤ 4*B := by
    change 2^(sourceLog src+1) ≤ _
    rw [pow_succ]
    by_cases h : sourceArms src = 0
    · simp [sourceLog,h]
      omega
    · have big : 1 < sourceArms src+1 := by omega
      have p := Nat.pow_pred_clog_lt_self 2 big
      have pos : 0 < sourceLog src := Nat.clog_pos (by decide) big
      have two : 2^sourceLog src = 2^(sourceLog src-1)*2 := by
        rw [← pow_succ,show sourceLog src-1+1 = sourceLog src by omega]
      change 2^(sourceLog src-1) < sourceArms src+1 at p
      rw [two]
      omega
  have pad : src.paddedWidth+1 ≤ 2*B := by unfold Source.paddedWidth B; omega
  have circ := residueBank_width src
  have small : (2*src.tape.length+5)^2+1 ≤ 16*B^2 := by
    have l : 2*src.tape.length+5 ≤ 3*B := by dsimp [B] at *; omega
    have h := Nat.pow_le_pow_left l 2
    have b := Nat.pow_le_pow_left bpos 2
    nlinarith
  have round : Fintype.card (Round src) ≤ 16*B^2 := by
    have eq := Fintype.card_congr (chart (sourceArms src) (roundedWordWidth src))
    rw [Fintype.card_fin] at eq
    rw [eq]
    exact (sourceManySum_bounds src).1.trans small
  have tail : Fintype.card (Tail src) ≤ 170*B^3 := by
    rw [Fintype.card_fin]
    refine (ShorSubtotalRemainderBridge.program_width src).trans ?_
    have pad3 := Nat.pow_le_pow_left pad 3
    have scale := Nat.pow_le_pow_right (by omega : 0 < B) (by decide : 2 ≤ 3)
    nlinarith
  have corr : Fintype.card (ShorCRTCorrectionSelect.Scratch src) ≤ 70*B^2 := by
    have h := ShorCRTTruthSelect.program_width (ShorCRTCorrectionSelect.quotientWidth src) src.residueWidth
    change Fintype.card ((Fin (ShorCRTCorrectionSelect.quotientWidth src) ⊕ Fin src.residueWidth) ⊕
      ShorCRTCorrectionSelect.Scratch src) ≤ _ at h
    rw [Fintype.card_sum (β := ShorCRTCorrectionSelect.Scratch src),
      Fintype.card_sum (α := Fin (ShorCRTCorrectionSelect.quotientWidth src)),
      Fintype.card_fin,Fintype.card_fin] at h
    have qsmall : 5*(ShorCRTCorrectionSelect.quotientWidth src+1) ≤ 15*B := by omega
    have q1 := Nat.mul_le_mul qr qsmall
    have q2 := Nat.mul_le_mul qr d
    nlinarith
  have sel (wide : Bool) : Fintype.card (ShorCRTTruthBank.BankWork wide src) ≤ 40*B^3 := by
    let n := addressWidth src
    let w := ShorRawCRTArm.digits wide src
    have dw : w ≤ 3*B := by
      cases wide
      · exact rwidth
      · exact d.trans (by omega)
    have h := ShorCRTTruthSelect.program_width n w
    change Fintype.card ((Fin n ⊕ Fin w) ⊕ ShorCRTTruthSelect.Work n w) ≤ _ at h
    rw [Fintype.card_sum (β := ShorCRTTruthSelect.Work n w),
      Fintype.card_sum (α := Fin n),Fintype.card_fin,Fintype.card_fin] at h
    have b1 : 5*(n+1) ≤ 10*B := by dsimp [n]; omega
    have b2 := Nat.mul_le_mul ar b1
    have b3 := Nat.mul_le_mul ar dw
    have get : Fintype.card (ShorCRTTruthSelect.Work n w) ≤ 40*B^2 := by
      dsimp [n] at *
      nlinarith
    rw [Fintype.card_prod,Fintype.card_fin]
    have hprod := Nat.mul_le_mul se get
    nlinarith
  have bank : sourceArms src * lookupColumns src ≤ B^2 := by
    simpa only [pow_two] using Nat.mul_le_mul se cols
  have h1 : B ≤ B^21 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < B) (by decide : 1 ≤ 21)
  have h2 := Nat.pow_le_pow_right (by omega : 0 < B) (by decide : 2 ≤ 21)
  have h3 := Nat.pow_le_pow_right (by omega : 0 < B) (by decide : 3 ≤ 21)
  rw [Fintype.card_sum (α := BankFrame src),Fintype.card_sum (α := Recon src),
    Fintype.card_sum (α := BankLogical src) (β := BankPrivate src),
    Fintype.card_sum (α := Fin src.exponentWidth) (β := ResidueOutput src),
    Fintype.card_prod (α := SiteIndex src) (β := Fin (lookupColumns src)),
    Fintype.card_sum (α := Round src),
    Fintype.card_sum (α := Tail src) (β := ShorCRTCorrectionSelect.Scratch src),
    Fintype.card_sum (α := ShorCRTTruthBank.BankWork false src) (β := ShorCRTTruthBank.BankWork true src)]
  simp only [Fintype.card_fin]
  have big : src.tape.length+2 = B := rfl
  rw [big] at circ ⊢
  have sy := sel false
  have sz := sel true
  have bankCard : oddBankSize src.crtBound * lookupColumns src ≤ B^2 := bank
  have tailCard : sumW src+remW src ≤ 170*B^3 := by
    simpa only [Tail,Fintype.card_fin] using tail
  omega

end

end DepthReduction.Uniform.ShorCRTNativePipeline

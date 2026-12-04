module

public import DepthReduction.Efficient.FastChoi
public import DepthReduction.Efficient.RelayCleanup
public import DepthReduction.Efficient.ScheduleGlues

/-! # Two coherent Clifford relays around a native middle -/

@[expose] public section
namespace DepthReduction.Efficient.Relay

open Circuit NativeBank Seed Seed.Native GeneralClifford
noncomputable section
set_option synthInstance.maxSize 4096

private theorem relabel_smul {A B : Type} (e : A ≃ B) (a : ℂ) (φ : Ket A) :
    relabel e (a • φ) = a • relabel e φ := rfl

private theorem relabel_twice {A B : Type} (e : A ≃ B) (ψ : Ket B) :
    relabel e (relabel e.symm ψ) = ψ := by
  funext x
  apply congrArg ψ
  funext j
  simp [Function.comp_def]

private theorem relabel_seq {A B C : Type} (e : A ≃ B) (f : B ≃ C) (ψ : Ket A) :
    relabel (e.trans f) ψ = relabel f (relabel e ψ) := rfl

private theorem relabel_pair {A B C D : Type} (e : A ≃ C) (f : B ≃ D) (ψ : Ket A) (φ : Ket B) :
    relabel (Equiv.sumCongr e f) (tensor ψ φ) = tensor (relabel e ψ) (relabel f φ) := rfl

private theorem relabel_identity {A : Type} (ψ : Ket A) : relabel (Equiv.refl A) ψ = ψ := rfl

private theorem tensor_scalar {A B : Type} (a b : ℂ) (ψ : Ket A) (φ : Ket B) :
    tensor (a • ψ) (b • φ) = (a*b) • tensor ψ φ := by
  funext x
  simp only [tensor,Pi.smul_apply,smul_eq_mul]
  ring

/-- The all-zero state on a register, before any Choi preparation. -/
def vacuum (A : Type) [Fintype A] : Ket A := basis (fun _ => false)

private theorem vacuum_sum (A B : Type) [Fintype A] [Fintype B] :
    vacuum (A ⊕ B) = tensor (vacuum A) (vacuum B) := by
  rw [vacuum,vacuum,vacuum,← tensor_basis]
  congr 1
  funext j
  cases j <;> rfl

private theorem vacuum_relabel {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) :
    relabel e (vacuum A) = vacuum B := by
  classical
  funext x
  have test : x ∘ e = (fun _ => false) ↔ x = (fun _ => false) := by
    simp only [funext_iff,Function.comp_apply]
    constructor
    · intro h j; simpa only [Equiv.apply_symm_apply] using h (e.symm j)
    · intro h j; exact h (e j)
  simp [relabel,vacuum,basis,test]

private theorem assoc_tensor {A B C : Type} (ψ : Ket A) (φ : Ket B) (χ : Ket C) :
    relabel (Equiv.sumAssoc A B C) (tensor (tensor ψ φ) χ) = tensor ψ (tensor φ χ) := by
  funext x
  simp only [relabel,tensor,Function.comp_def,Equiv.sumAssoc_apply_inl_inl,Equiv.sumAssoc_apply_inl_inr,
    Equiv.sumAssoc_apply_inr,mul_assoc]

variable {n : ℕ}

abbrev RelayResource (n : ℕ) := Register n ⊕ RetiredCore n

/-- The input placement preserves all three Bell tensor factors. -/
def relayInputLayout : Fin n ⊕ RelayResource n ≃ RelayRegister n where
  toFun
    | .inl j => .inl (.inl j)
    | .inr (.inl (.inl j)) => .inl (.inr j)
    | .inr (.inl (.inr j)) => .inr (.inl (.inl j))
    | .inr (.inr (.inl a)) => .inr (.inl (.inr a))
    | .inr (.inr (.inr a)) => .inr (.inr a)
  invFun
    | .inl (.inl j) => .inl j
    | .inl (.inr j) => .inr (.inl (.inl j))
    | .inr (.inl (.inl j)) => .inr (.inl (.inr j))
    | .inr (.inl (.inr a)) => .inr (.inr (.inl a))
    | .inr (.inr a) => .inr (.inr (.inr a))
  left_inv := by rintro (j|((j|j)|(a|a))) <;> rfl
  right_inv := by rintro ((j|j)|((j|a)|a)) <;> rfl

def resourceKet (p : Program (Fin n)) : Ket (RelayResource n) := cleanInput (choiState p)

private theorem relay_input (p : Program (Fin n)) (ψ : Ket (Fin n)) :
    relabel relayInputLayout (tensor ψ (resourceKet p)) = correctionInput (Spread.attach p ψ) := by
  classical
  funext w
  let x := w ∘ Sum.inr
  have ready : (∀ a : RetiredCore n, x (retiredEmbed a) = false) ↔ x = unfilled (live x) := by
    constructor
    · intro h
      funext j
      rcases j with (v|z)|t
      · rfl
      · exact h (.inl z)
      · exact h (.inr t)
    · intro h a
      rw [h]
      cases a <;> rfl
  have copy (a : RetiredCore n) : (w ∘ relayInputLayout) (.inr (.inr a)) = x (retiredEmbed a) := by
    cases a <;> rfl
  have choi : ((w ∘ relayInputLayout) ∘ Sum.inr) ∘ Sum.inl =
      Sum.elim (fun j => w (.inl (.inr j))) (live x) := by
    funext j; cases j <;> rfl
  change ψ (fun j => w (.inl (.inl j))) *
    (if ∀ a : RetiredCore n, (w ∘ relayInputLayout) (.inr (.inr a)) = false then
      choiState p (((w ∘ relayInputLayout) ∘ Sum.inr) ∘ Sum.inl) else 0) =
    if x = unfilled (live x) then Spread.attach p ψ (Sum.elim (records w) (live x)) else 0
  simp only [copy,ready,choi]
  split_ifs
  · congr 1
    congr 1
    funext j
    cases j <;> rfl
  · exact mul_zero _

/-- The seven-clock relay on a data register and a prepared physical resource. -/
def relayProgram (p : Program (Fin n)) : Program (Fin n ⊕ RelayResource n) :=
  (liveProgram p).map (Layer.rename relayInputLayout.symm.toEmbedding)

def relayResultLayout : (Fin n ⊕ RelayResource n) ≃ Fin n ⊕ Retired n :=
  relayInputLayout.trans retiredLayout

theorem relayProgram_depth (p : Program (Fin n)) : depth (relayProgram p) = 7 := by
  simpa only [relayProgram,depth,List.length_map] using liveProgram_depth p

theorem relayProgram_exact (p : Program (Fin n)) (cl : IsClifford p) (ψ : Ket (Fin n)) :
    relabel relayResultLayout (run (relayProgram p) (tensor ψ (resourceKet p))) =
      tensor (run p ψ) (retiredState p) := by
  conv_lhs => arg 2; arg 2; rw [← relabel_twice relayInputLayout.symm (tensor ψ (resourceKet p))]
  rw [relayProgram,rename_run,relayResultLayout,relabel_seq,relabel_twice,Equiv.symm_symm,
    relay_input,live_factorization p cl]

abbrev RelaySlot (p : Program (Fin n)) (cl : IsClifford p) := RelayResource n ⊕ ChoiWork p cl

instance relaySlotDecidable (p : Program (Fin n)) (cl : IsClifford p) : DecidableEq (RelaySlot p cl) :=
  inferInstanceAs (DecidableEq (RelayResource n ⊕ ChoiWork p cl))

def prepLayout (p : Program (Fin n)) (cl : IsClifford p) :
    RelaySlot p cl ≃ ((Register n ⊕ ChoiWork p cl) ⊕ RetiredCore n) where
  toFun
    | .inl (.inl j) => .inl (.inl j)
    | .inl (.inr a) => .inr a
    | .inr w => .inl (.inr w)
  invFun
    | .inl (.inl j) => .inl (.inl j)
    | .inl (.inr w) => .inr w
    | .inr a => .inl (.inr a)
  left_inv := by rintro ((j|a)|w) <;> rfl
  right_inv := by rintro ((j|w)|a) <;> rfl

def preparedSlot (p : Program (Fin n)) (cl : IsClifford p) : Ket (RelaySlot p cl) :=
  tensor (resourceKet p) (vacuum (ChoiWork p cl))

/-- The Choi preparation does not use the later relay's correction workspace. -/
def prepareSlot (p : Program (Fin n)) (cl : IsClifford p) : Program (RelaySlot p cl) :=
  ScheduleGlues.overlap (prepLayout p cl) (prepareChoi p cl) []

theorem prepareSlot_depth (p : Program (Fin n)) (cl : IsClifford p) : depth (prepareSlot p cl) = 36 := by
  rw [prepareSlot,ScheduleGlues.overlap_depth,prepareChoi_depth]
  rfl

theorem prepareSlot_exact (p : Program (Fin n)) (cl : IsClifford p) :
    ∃ α : ℂ, ‖α‖ = 1 ∧ run (prepareSlot p cl) (vacuum (RelaySlot p cl)) = α • preparedSlot p cl := by
  obtain ⟨α,unit,h⟩ := prepareChoi_exact p cl
  refine ⟨α,unit,?_⟩
  have input : relabel (prepLayout p cl).symm
      (tensor (vacuum (Register n ⊕ ChoiWork p cl)) (vacuum (RetiredCore n))) = vacuum (RelaySlot p cl) := by
    rw [← vacuum_sum,vacuum_relabel]
  have runP : run (prepareChoi p cl) (vacuum (Register n ⊕ ChoiWork p cl)) =
      α • cleanInput (choiState p) := by
    rw [vacuum_sum]
    simpa only [vacuum,clean_tensor] using h
  rw [← input,prepareSlot,ScheduleGlues.overlap_exact,runP,run_nil,clean_tensor (choiState p),
    ← one_smul ℂ (vacuum (RetiredCore n)),tensor_scalar,mul_one,relabel_smul]
  apply congrArg (α • ·)
  funext x
  simp only [preparedSlot,resourceKet,clean_tensor,relabel,tensor,vacuum]
  change (choiState p (x ∘ Sum.inl ∘ Sum.inl) * basis (fun _ => false) (x ∘ Sum.inr)) *
    basis (fun _ => false) (x ∘ Sum.inl ∘ Sum.inr) = _
  simp only [Function.comp_assoc]
  ring

/-! ## Layout of the two relay interactions -/

/-- Move the first resource next to its data input. -/
def splitFirst (A B C D : Type) : A ⊕ ((B ⊕ C) ⊕ D) ≃ (A ⊕ B) ⊕ (C ⊕ D) where
  toFun
    | .inl a => .inl (.inl a)
    | .inr (.inl (.inl b)) => .inl (.inr b)
    | .inr (.inl (.inr c)) => .inr (.inl c)
    | .inr (.inr d) => .inr (.inr d)
  invFun
    | .inl (.inl a) => .inl a
    | .inl (.inr b) => .inr (.inl (.inl b))
    | .inr (.inl c) => .inr (.inl (.inr c))
    | .inr (.inr d) => .inr (.inr d)
  left_inv := by rintro (a|((b|c)|d)) <;> rfl
  right_inv := by rintro ((a|b)|(c|d)) <;> rfl

private theorem splitFirst_tensor {A B C D : Type} (a : Ket A) (b : Ket B) (c : Ket C) (d : Ket D) :
    relabel (splitFirst A B C D) (tensor a (tensor (tensor b c) d)) = tensor (tensor a b) (tensor c d) := by
  funext x
  simp [splitFirst,relabel,tensor,Function.comp_def]
  ring

/-- Move the first relay's retired wires away from the middle. -/
def splitMiddle (A R C D : Type) : (A ⊕ R) ⊕ (C ⊕ D) ≃ ((A ⊕ D) ⊕ C) ⊕ R where
  toFun
    | .inl (.inl a) => .inl (.inl (.inl a))
    | .inl (.inr r) => .inr r
    | .inr (.inl c) => .inl (.inr c)
    | .inr (.inr d) => .inl (.inl (.inr d))
  invFun
    | .inl (.inl (.inl a)) => .inl (.inl a)
    | .inl (.inl (.inr d)) => .inr (.inr d)
    | .inl (.inr c) => .inr (.inl c)
    | .inr r => .inl (.inr r)
  left_inv := by rintro ((a|r)|(c|d)) <;> rfl
  right_inv := by rintro (((a|d)|c)|r) <;> rfl

private theorem splitMiddle_tensor {A R C D : Type} (a : Ket A) (r : Ket R) (c : Ket C) (d : Ket D) :
    relabel (splitMiddle A R C D) (tensor (tensor a r) (tensor c d)) = tensor (tensor (tensor a d) c) r := by
  funext x
  simp [splitMiddle,relabel,tensor,Function.comp_def]
  ring

/-- The second Choi state waits alongside the middle and becomes the next relay input. -/
def splitSecond (A B C D R : Type) : ((A ⊕ (B ⊕ D)) ⊕ C) ⊕ R ≃ (A ⊕ B) ⊕ (D ⊕ (C ⊕ R)) where
  toFun
    | .inl (.inl (.inl a)) => .inl (.inl a)
    | .inl (.inl (.inr (.inl b))) => .inl (.inr b)
    | .inl (.inl (.inr (.inr d))) => .inr (.inl d)
    | .inl (.inr c) => .inr (.inr (.inl c))
    | .inr r => .inr (.inr (.inr r))
  invFun
    | .inl (.inl a) => .inl (.inl (.inl a))
    | .inl (.inr b) => .inl (.inl (.inr (.inl b)))
    | .inr (.inl d) => .inl (.inl (.inr (.inr d)))
    | .inr (.inr (.inl c)) => .inl (.inr c)
    | .inr (.inr (.inr r)) => .inr r
  left_inv := by rintro (((a|(b|d))|c)|r) <;> rfl
  right_inv := by rintro ((a|b)|(d|(c|r))) <;> rfl

private theorem splitSecond_tensor {A B C D R : Type} (a : Ket A) (b : Ket B)
    (c : Ket C) (d : Ket D) (r : Ket R) :
    relabel (splitSecond A B C D R) (tensor (tensor (tensor a (tensor b d)) c) r) =
      tensor (tensor a b) (tensor d (tensor c r)) := by
  funext x
  simp [splitSecond,relabel,tensor,Function.comp_def]
  ring

abbrev ReturnScratch (n : ℕ) (C D : Type) := (Fin n ⊕ RetiredCore n) ⊕ (C ⊕ D)

/-- Group the original and final data registers for one swap while the second relay retires. -/
def splitReturn (n : ℕ) (C D : Type) : (Fin n ⊕ Retired n) ⊕ (D ⊕ (C ⊕ Retired n)) ≃
    ((Fin n ⊕ Fin n) ⊕ ReturnScratch n C D) ⊕ Retired n where
  toFun
    | .inl (.inl a) => .inl (.inl (.inr a))
    | .inl (.inr r) => .inr r
    | .inr (.inl d) => .inl (.inr (.inr (.inr d)))
    | .inr (.inr (.inl c)) => .inl (.inr (.inr (.inl c)))
    | .inr (.inr (.inr (.inl (.inl a)))) => .inl (.inl (.inl a))
    | .inr (.inr (.inr (.inl (.inr a)))) => .inl (.inr (.inl (.inl a)))
    | .inr (.inr (.inr (.inr x))) => .inl (.inr (.inl (.inr x)))
  invFun
    | .inl (.inl (.inl a)) => .inr (.inr (.inr (.inl (.inl a))))
    | .inl (.inl (.inr a)) => .inl (.inl a)
    | .inl (.inr (.inl (.inl a))) => .inr (.inr (.inr (.inl (.inr a))))
    | .inl (.inr (.inl (.inr x))) => .inr (.inr (.inr (.inr x)))
    | .inl (.inr (.inr (.inl c))) => .inr (.inr (.inl c))
    | .inl (.inr (.inr (.inr d))) => .inr (.inl d)
    | .inr r => .inl (.inr r)
  left_inv := by rintro ((a|r)|(d|(c|((j|k)|x)))) <;> rfl
  right_inv := by rintro (((a|b)|((j|x)|(c|d)))|r) <;> rfl

private theorem splitReturn_tensor {C D : Type} [Fintype C] [Fintype D]
    (ψ : Ket (Fin n)) (r : Ket (Retired n)) :
    relabel (splitReturn n C D) (tensor (tensor ψ r)
      (tensor (vacuum D) (tensor (vacuum C) (vacuum (Retired n))))) =
      tensor (tensor (tensor (vacuum (Fin n)) ψ) (vacuum (ReturnScratch n C D))) r := by
  rw [vacuum_sum (Register n) (RetiredCore n),vacuum_sum (Fin n) (Fin n),
    vacuum_sum (Fin n ⊕ RetiredCore n) (C ⊕ D),vacuum_sum (Fin n) (RetiredCore n),vacuum_sum C D]
  funext x
  simp [splitReturn,relabel,tensor,Function.comp_def]
  ring

private theorem clean_relabel_fixed {A B C : Type} [Fintype B] [Fintype C] (e : (A ⊕ B) ≃ A ⊕ C)
    (onData : ∀ j, e (.inl j) = .inl j) (ψ : Ket A) : relabel e (cleanInput ψ) = cleanInput ψ := by
  classical
  have invData (j : A) : e.symm (.inl j) = .inl j := (e.symm_apply_eq).mpr (onData j).symm
  funext x
  have data : (x ∘ e) ∘ Sum.inl = x ∘ Sum.inl := by funext j; simp [Function.comp_def,onData]
  have blank : (∀ j : B, x (e (.inr j)) = false) ↔ ∀ j : C, x (.inr j) = false := by
    constructor
    · intro h j
      cases eq : e.symm (.inr j) with
      | inl a => have bad := congrArg e eq; simp [onData] at bad
      | inr a =>
        have image := congrArg e eq
        simp only [Equiv.apply_symm_apply] at image
        rw [image]
        exact h a
    · intro h j
      cases eq : e (.inr j) with
      | inl a => have bad := congrArg e.symm eq; simp [invData] at bad
      | inr a => exact h a
  simp only [relabel,cleanInput,data,Function.comp_apply,blank]

/-- Each exterior may be any Clifford on the same live register. -/
structure Exterior (n : ℕ) where
  first : Program (Fin n)
  first_clifford : IsClifford first
  last : Program (Fin n)
  last_clifford : IsClifford last

namespace Exterior

variable (s : Exterior n)

abbrev InWork := ChoiWork s.first s.first_clifford
abbrev OutWork := ChoiWork s.last s.last_clifford
abbrev Scratch := RelaySlot s.first s.first_clifford ⊕ RelaySlot s.last s.last_clifford
abbrev Physical := Fin n ⊕ s.Scratch
abbrev Middle := (Fin n ⊕ RelaySlot s.last s.last_clifford) ⊕ s.InWork
abbrev Finish := (Fin n ⊕ Fin n) ⊕ ReturnScratch n s.InWork s.OutWork

instance : DecidableEq s.Scratch := inferInstanceAs
  (DecidableEq (RelaySlot s.first s.first_clifford ⊕ RelaySlot s.last s.last_clifford))

instance : DecidableEq s.Physical := inferInstanceAs (DecidableEq (Fin n ⊕ s.Scratch))

instance : DecidableEq s.Middle := inferInstanceAs
  (DecidableEq ((Fin n ⊕ RelaySlot s.last s.last_clifford) ⊕ s.InWork))

instance : DecidableEq s.Finish := inferInstanceAs
  (DecidableEq ((Fin n ⊕ Fin n) ⊕ ReturnScratch n s.InWork s.OutWork))

def entryLayout : s.Physical ≃ (Fin n ⊕ RelayResource n) ⊕ (s.InWork ⊕ RelaySlot s.last s.last_clifford) :=
  splitFirst ..

def middleLayout : s.Physical ≃ s.Middle ⊕ Retired n := s.entryLayout.trans
  ((Equiv.sumCongr relayResultLayout (Equiv.refl _)).trans (splitMiddle ..))

def exitLayout : s.Physical ≃ (Fin n ⊕ RelayResource n) ⊕ (s.OutWork ⊕ (s.InWork ⊕ Retired n)) :=
  s.middleLayout.trans (splitSecond ..)

def finishLayout : s.Physical ≃ s.Finish ⊕ Retired n := s.exitLayout.trans
  ((Equiv.sumCongr relayResultLayout (Equiv.refl _)).trans (splitReturn ..))

def prepared (ψ : Ket (Fin n)) : Ket s.Physical :=
  tensor ψ (tensor (preparedSlot s.first s.first_clifford) (preparedSlot s.last s.last_clifford))

def middleState (ψ : Ket (Fin n)) : Ket s.Middle :=
  tensor (tensor ψ (preparedSlot s.last s.last_clifford)) (vacuum s.InWork)

def finishState (ψ : Ket (Fin n)) : Ket s.Finish :=
  tensor (tensor (vacuum (Fin n)) ψ) (vacuum (ReturnScratch n s.InWork s.OutWork))

def prepare : Program s.Physical := parallel []
  (parallel (prepareSlot s.first s.first_clifford) (prepareSlot s.last s.last_clifford))

def enter : Program s.Physical := ScheduleGlues.overlap s.entryLayout (relayProgram s.first) []

def middle (m : Program (Fin n)) : Program s.Middle := parallel (parallel m []) []

def leave : Program s.Physical := ScheduleGlues.overlap s.exitLayout (relayProgram s.last) []

def finish : Program s.Finish := parallel Reversible.swapRegisters []

theorem prepare_depth : depth s.prepare = 36 := by
  rw [prepare,parallel_depth,parallel_depth,prepareSlot_depth,prepareSlot_depth]
  rfl

theorem enter_depth : depth s.enter = 7 := by rw [enter,ScheduleGlues.overlap_depth,relayProgram_depth]; rfl

theorem middle_depth (m : Program (Fin n)) : depth (s.middle m) = depth m := by
  rw [middle,parallel_depth,parallel_depth]
  simp [depth]

theorem leave_depth : depth s.leave = 7 := by rw [leave,ScheduleGlues.overlap_depth,relayProgram_depth]; rfl

theorem finish_depth : depth s.finish = 3 := rfl

/-- Parallel preparation contributes just one input-independent unit phase. -/
theorem prepare_exact : ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∀ ψ : Ket (Fin n),
    run s.prepare (cleanInput ψ) = γ • s.prepared ψ := by
  obtain ⟨α,ha,e₁⟩ := prepareSlot_exact s.first s.first_clifford
  obtain ⟨β,hb,e₂⟩ := prepareSlot_exact s.last s.last_clifford
  refine ⟨α*β,by simp [ha,hb],fun ψ => ?_⟩
  have combine : basis (fun _ : s.Scratch => false) =
      tensor (vacuum (RelaySlot s.first s.first_clifford)) (vacuum (RelaySlot s.last s.last_clifford)) := vacuum_sum ..
  rw [prepare,clean_tensor,combine,parallel_run,parallel_run,run_nil,e₁,e₂,tensor_scalar,
    ← one_smul ℂ ψ,tensor_scalar,one_mul,prepared,one_smul]

theorem enter_exact (ψ : Ket (Fin n)) : relabel s.middleLayout (run s.enter (s.prepared ψ)) =
    tensor (s.middleState (run s.first ψ)) (retiredState s.first) := by
  have ready : relabel s.entryLayout (s.prepared ψ) = tensor (tensor ψ (resourceKet s.first))
      (tensor (vacuum s.InWork) (preparedSlot s.last s.last_clifford)) := splitFirst_tensor ..
  rw [enter,← relabel_twice s.entryLayout.symm (s.prepared ψ),Equiv.symm_symm,ready,
    ScheduleGlues.overlap_exact,run_nil,
    middleLayout,relabel_seq,relabel_seq,relabel_twice,relabel_pair,relabel_identity,
    relayProgram_exact s.first s.first_clifford]
  exact splitMiddle_tensor ..

theorem middle_exact (m : Program (Fin n)) (ψ : Ket (Fin n)) :
    run (s.middle m) (s.middleState ψ) = s.middleState (run m ψ) := by
  simp only [middle,middleState,parallel_run,run_nil]

theorem leave_exact (ψ : Ket (Fin n)) : relabel s.finishLayout
    (run s.leave (relabel s.middleLayout.symm (cleanInput (s.middleState ψ)))) =
      tensor (s.finishState (run s.last ψ)) (retiredState s.last) := by
  let φ := relabel s.middleLayout.symm (cleanInput (s.middleState ψ))
  have ready : relabel s.exitLayout φ = tensor (tensor ψ (resourceKet s.last))
      (tensor (vacuum s.OutWork) (tensor (vacuum s.InWork) (vacuum (Retired n)))) := by
    rw [exitLayout,relabel_seq]
    change relabel (splitSecond ..) (relabel s.middleLayout
      (relabel s.middleLayout.symm (cleanInput (s.middleState ψ)))) = _
    rw [relabel_twice,clean_tensor]
    exact splitSecond_tensor ..
  change relabel s.finishLayout (run s.leave φ) = _
  rw [leave,← relabel_twice s.exitLayout.symm φ,Equiv.symm_symm,ready,ScheduleGlues.overlap_exact,run_nil,
    finishLayout,relabel_seq,relabel_seq,relabel_twice,relabel_pair,relabel_identity,
    relayProgram_exact s.last s.last_clifford]
  exact splitReturn_tensor ..

theorem finished (ψ : Ket (Fin n)) : relabel s.finishLayout.symm (cleanInput (run s.finish (s.finishState ψ))) =
    cleanInput ψ := by
  have swap : run (Reversible.swapRegisters (A := Fin n)) (tensor (vacuum (Fin n)) ψ) =
      tensor ψ (vacuum (Fin n)) := by
    funext x
    rw [Reversible.swap_action]
    exact mul_comm ..
  rw [finish,finishState,parallel_run,swap,run_nil,clean_tensor]
  let o := (Equiv.sumAssoc (Fin n ⊕ Fin n) (ReturnScratch n s.InWork s.OutWork) (Retired n)).trans
    (Equiv.sumAssoc (Fin n) (Fin n) (ReturnScratch n s.InWork s.OutWork ⊕ Retired n))
  let e := s.finishLayout.trans o
  let v := tensor (tensor (tensor ψ (vacuum (Fin n))) (vacuum (ReturnScratch n s.InWork s.OutWork))) (vacuum (Retired n))
  have flat : relabel o v = cleanInput ψ := by
    rw [relabel_seq]
    simp only [v,assoc_tensor]
    rw [clean_tensor]
    change _ = tensor ψ (vacuum (Fin n ⊕ (ReturnScratch n s.InWork s.OutWork ⊕ Retired n)))
    rw [vacuum_sum (Fin n) (ReturnScratch n s.InWork s.OutWork ⊕ Retired n),
      vacuum_sum (ReturnScratch n s.InWork s.OutWork) (Retired n)]
  have onData (j : Fin n) : e (.inl j) = .inl j := rfl
  have reverseData (j : Fin n) : e.symm (.inl j) = .inl j := (e.symm_apply_eq).mpr (onData j).symm
  have result := clean_relabel_fixed e.symm reverseData ψ
  rw [← flat] at result
  change relabel (o.symm.trans s.finishLayout.symm) (relabel o v) = cleanInput ψ at result
  have back : relabel o.symm (relabel o v) = v := relabel_twice o.symm v
  rw [relabel_seq,back] at result
  exact result

/-- Prepares the two Choi resources concurrently, then restores the first relay
during the native middle and restores the second relay during the final swap. -/
def cycle (m : Program (Fin n)) : Program s.Physical :=
  ScheduleGlues.schedule s.middleLayout s.finishLayout [] s.enter (s.middle m) (cleanup s.first)
    s.leave s.finish (cleanup s.last)

def compile (m : Program (Fin n)) : Program s.Physical := s.prepare ++ s.cycle m

theorem cycle_depth (m : Program (Fin n)) : depth (s.cycle m) = 7 + max (depth m) 5 + 7 + 5 := by
  rw [cycle,ScheduleGlues.schedule_clocks,enter_depth,middle_depth,cleanup_depth,leave_depth,
    finish_depth,cleanup_depth]
  rfl

theorem compile_depth (m : Program (Fin n)) : depth (s.compile m) = 55 + max (depth m) 5 := by
  simp only [compile,depth,List.length_append]
  change depth s.prepare + depth (s.cycle m) = 55 + max (depth m) 5
  rw [prepare_depth,cycle_depth]
  omega

theorem cycle_exact (m : Program (Fin n)) (ψ : Ket (Fin n)) :
    run (s.cycle m) (s.prepared ψ) = cleanInput (run s.last (run m (run s.first ψ))) := by
  let χ := run m (run s.first ψ)
  have move := ScheduleGlues.schedule_exact s.middleLayout s.finishLayout [] s.enter (s.middle m) (cleanup s.first)
    s.leave s.finish (cleanup s.last) (s.prepared ψ) (s.middleState (run s.first ψ)) (retiredState s.first)
    (s.finishState (run s.last χ)) (retiredState s.last) (s.enter_exact ψ)
    (by rw [middle_exact]; exact s.leave_exact χ) (cleanup_exact s.first) (cleanup_exact s.last)
  exact move.trans (s.finished (run s.last χ))

theorem compile_exact (m : Program (Fin n)) : Clean (s.compile m) (run (s.first ++ m ++ s.last)) := by
  obtain ⟨γ,hγ,prep⟩ := s.prepare_exact
  refine ⟨γ,hγ,fun ψ => ?_⟩
  rw [compile,run_append,prep,← linearRun_apply,map_smul,linearRun_apply,cycle_exact,run_append,run_append]

/-- Stop after the second relay so a later job can share its cleanup clocks. -/
def handoff (m : Program (Fin n)) : Program s.Physical :=
  s.enter ++ ScheduleGlues.overlap s.middleLayout (s.middle m) (cleanup s.first) ++ s.leave

theorem handoff_depth (m : Program (Fin n)) : depth (s.handoff m) = 14 + max (depth m) 5 := by
  have overlap := ScheduleGlues.overlap_depth s.middleLayout (s.middle m) (cleanup s.first)
  rw [middle_depth,cleanup_depth] at overlap
  have enter := s.enter_depth
  have leave := s.leave_depth
  simp only [handoff,depth,List.length_append] at *
  omega

theorem handoff_exact (m : Program (Fin n)) (ψ : Ket (Fin n)) :
    relabel s.finishLayout (run (s.handoff m) (s.prepared ψ)) =
      tensor (s.finishState (run s.last (run m (run s.first ψ)))) (retiredState s.last) := by
  rw [handoff,run_append,ScheduleGlues.after_cleanup s.middleLayout s.enter _ _ _ _ _
    (s.enter_exact ψ) (cleanup_exact s.first),middle_exact]
  exact s.leave_exact _

/-- The first copy of a swap acts trivially when its control register is
zero. The other two layers move the live state and erase its old copy. -/
def returnData : Program s.Finish :=
  parallel (Reversible.swapRegisters.drop 1) []

theorem return_data_depth : depth s.returnData = 2 := rfl

private theorem zero_copy (ψ : Ket (Fin n)) :
    run [Scatter.layer (some : Fin n → Option (Fin n))] (tensor (vacuum (Fin n)) ψ) =
      tensor (vacuum (Fin n)) ψ := by
  classical
  funext x
  rw [run_singleton, Scatter.layer_act]
  by_cases h : (x ∘ Sum.inl) = fun _ => false
  · have hx : Scatter.copyWord (some : Fin n → Option (Fin n)) x = x := by
      funext j
      cases j with
      | inl i => rfl
      | inr i =>
        have hi : x (.inl i) = false := congrFun h i
        simp [Scatter.copyWord, hi]
    rw [hx]
  · simp [tensor, vacuum, basis, Scatter.copyWord, Function.comp_def] at h ⊢
    simp [h]

theorem return_data_exact (ψ : Ket (Fin n)) :
    run s.returnData (s.finishState ψ) =
      tensor (tensor ψ (vacuum (Fin n))) (vacuum (ReturnScratch n s.InWork s.OutWork)) := by
  rw [returnData, finishState, parallel_run, run_nil]
  congr 1
  have same : Reversible.swapRegisters (A := Fin n) =
      [Scatter.layer (some : Fin n → Option (Fin n))] ++ Reversible.swapRegisters.drop 1 := rfl
  have body := funext (Reversible.swap_action (tensor (vacuum (Fin n)) ψ))
  conv_lhs => rw [← zero_copy ψ, ← run_append, ← same]
  rw [body]
  funext x
  exact mul_comm ..

def flattenReturn : s.Finish ⊕ Retired n ≃
    Fin n ⊕ ((Fin n ⊕ ReturnScratch n s.InWork s.OutWork) ⊕ Retired n) where
  toFun
    | .inl (.inl (.inl a)) => .inl a
    | .inl (.inl (.inr a)) => .inr (.inl (.inl a))
    | .inl (.inr a) => .inr (.inl (.inr a))
    | .inr a => .inr (.inr a)
  invFun
    | .inl a => .inl (.inl (.inl a))
    | .inr (.inl (.inl a)) => .inl (.inl (.inr a))
    | .inr (.inl (.inr a)) => .inl (.inr a)
    | .inr (.inr a) => .inr a
  left_inv := by rintro (((a|b)|c)|d) <;> rfl
  right_inv := by rintro (a|((b|c)|d)) <;> rfl

end Exterior

theorem fixed_right {A B C : Type} (e : A ⊕ B ≃ A ⊕ C)
    (onData : ∀ a, e (.inl a) = .inl a) (b : B) : ∃ c, e (.inr b) = .inr c := by
  cases h : e (.inr b) with
  | inr c => exact ⟨c, rfl⟩
  | inl a => cases e.injective (h.trans (onData a).symm)

def scratchPart {A B C : Type} (e : A ⊕ B ≃ A ⊕ C) (onData : ∀ a, e (.inl a) = .inl a) :
    B ≃ C := by
  let f (b : B) := Classical.choose (fixed_right e onData b)
  have right (b : B) : e (.inr b) = .inr (f b) := Classical.choose_spec (fixed_right e onData b)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro b₁ b₂ h
    exact Sum.inr.inj (e.injective (by rw [right, right, h]))
  · intro c
    cases h : e.symm (.inr c) with
    | inl a =>
      have bad := congrArg e h
      simp [onData] at bad
    | inr b =>
      refine ⟨b, Sum.inr.inj (α := A) ?_⟩
      rw [← right, ← h, Equiv.apply_symm_apply]

private theorem scratch_part_eq {A B C : Type} (e : A ⊕ B ≃ A ⊕ C)
    (onData : ∀ a, e (.inl a) = .inl a) :
    Equiv.sumCongr (Equiv.refl A) (scratchPart e onData) = e := by
  apply Equiv.ext
  rintro (a|b)
  · exact (onData a).symm
  · exact (Classical.choose_spec (fixed_right e onData b)).symm

namespace Exterior

variable (s : Exterior n)

def returnLayout : s.Physical ≃
    Fin n ⊕ ((Fin n ⊕ ReturnScratch n s.InWork s.OutWork) ⊕ Retired n) :=
  s.finishLayout.trans s.flattenReturn

def scratchReturnLayout : s.Scratch ≃ (Fin n ⊕ ReturnScratch n s.InWork s.OutWork) ⊕ Retired n :=
  scratchPart s.returnLayout (fun _ => rfl)

private theorem return_layout_eq :
    Equiv.sumCongr (Equiv.refl (Fin n)) s.scratchReturnLayout = s.returnLayout :=
  scratch_part_eq s.returnLayout (fun _ => rfl)

private theorem return_tensor (ψ : Ket (Fin n)) (r : Ket (Retired n)) :
    relabel s.flattenReturn
      (tensor (tensor (tensor ψ (vacuum (Fin n))) (vacuum (ReturnScratch n s.InWork s.OutWork))) r) =
      tensor ψ (tensor (tensor (vacuum (Fin n)) (vacuum (ReturnScratch n s.InWork s.OutWork))) r) := by
  funext x
  let a := ψ (x ∘ Sum.inl)
  let b := vacuum (Fin n) (x ∘ Sum.inr ∘ Sum.inl ∘ Sum.inl)
  let c := vacuum (ReturnScratch n s.InWork s.OutWork) (x ∘ Sum.inr ∘ Sum.inl ∘ Sum.inr)
  let d := r (x ∘ Sum.inr ∘ Sum.inr)
  change (a*b)*c*d = a*((b*c)*d)
  rw [mul_assoc a b c, mul_assoc a (b*c) d]

/-- Return to the original wire names after two layers of the last
cleanup, so the remaining retired wires can clear during a later job. -/
def earlyReturn (m : Program (Fin n)) : Program s.Physical :=
  s.handoff m ++ ScheduleGlues.overlap s.finishLayout s.returnData ((cleanup s.last).take 2)

theorem early_return_depth (m : Program (Fin n)) : depth (s.earlyReturn m) = 16 + max (depth m) 5 := by
  have overlap := ScheduleGlues.overlap_depth s.finishLayout s.returnData ((cleanup s.last).take 2)
  rw [return_data_depth, show depth ((cleanup s.last).take 2) = 2 from rfl] at overlap
  have hand := s.handoff_depth m
  simp only [earlyReturn,depth,List.length_append] at *
  omega

def returnedRecords : Ket s.Scratch :=
  relabel s.scratchReturnLayout.symm (tensor
    (tensor (vacuum (Fin n)) (vacuum (ReturnScratch n s.InWork s.OutWork)))
    (run ((cleanup s.last).take 2) (retiredState s.last)))

def retireRemainder : Program s.Scratch :=
  ScheduleGlues.overlap s.scratchReturnLayout [] ((cleanup s.last).drop 2)

theorem retire_remainder_depth : depth s.retireRemainder = 3 := by
  rw [retireRemainder, ScheduleGlues.overlap_depth]
  rfl

theorem retire_remainder_exact : run s.retireRemainder s.returnedRecords = vacuum s.Scratch := by
  rw [retireRemainder,returnedRecords,ScheduleGlues.overlap_exact,run_nil,← run_append,
    List.take_append_drop,cleanup_exact]
  change relabel s.scratchReturnLayout.symm
    (tensor (tensor (vacuum (Fin n)) (vacuum (ReturnScratch n s.InWork s.OutWork))) (vacuum (Retired n))) = _
  rw [← vacuum_sum, ← vacuum_sum, vacuum_relabel]

theorem early_return_exact (m : Program (Fin n)) (ψ : Ket (Fin n)) :
    run (s.earlyReturn m) (s.prepared ψ) =
      tensor (run s.last (run m (run s.first ψ))) s.returnedRecords := by
  let χ := run s.last (run m (run s.first ψ))
  rw [earlyReturn,ScheduleGlues.after_factorized _ _ _ _ _ _ _ (s.handoff_exact m ψ),return_data_exact]
  let v := tensor (tensor (tensor χ (vacuum (Fin n))) (vacuum (ReturnScratch n s.InWork s.OutWork)))
    (run ((cleanup s.last).take 2) (retiredState s.last))
  change relabel s.finishLayout.symm v = tensor χ s.returnedRecords
  rw [← relabel_twice s.flattenReturn.symm v, ← relabel_seq]
  change relabel s.returnLayout.symm (relabel s.flattenReturn v) = _
  rw [← s.return_layout_eq, return_tensor, Equiv.sumCongr_symm, relabel_pair]
  rfl

theorem total_width : Fintype.card s.Physical ≤ 200*n^2+47*n := by
  have rel := Fintype.card_congr (relayInputLayout (n := n))
  rw [Fintype.card_sum,Fintype.card_fin,relay_width] at rel
  have left : Fintype.card s.InWork ≤ 14*n+88*n^2 := prepareChoi_width s.first s.first_clifford
  have right : Fintype.card s.OutWork ≤ 14*n+88*n^2 := prepareChoi_width s.last s.last_clifford
  change Fintype.card (Fin n ⊕ ((RelayResource n ⊕ s.InWork) ⊕ (RelayResource n ⊕ s.OutWork))) ≤ _
  rw [Fintype.card_sum (α := Fin n),Fintype.card_fin,
    Fintype.card_sum (α := RelayResource n ⊕ s.InWork) (β := RelayResource n ⊕ s.OutWork),
    Fintype.card_sum (α := RelayResource n) (β := s.InWork),
    Fintype.card_sum (α := RelayResource n) (β := s.OutWork)]
  omega

end Exterior

end
end DepthReduction.Efficient.Relay

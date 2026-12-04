module

public import DepthReduction.PassComposition
public import DepthReduction.CliffordInverse
public import DepthReduction.GeneratedMiddle
public import DepthReduction.Spectator

/-! # Native resource and restoration bound for a certified bank reduction

The two accumulated exteriors and the zero-flag boundary are synthesized as
general Cliffords. The last banks use their native clean compiler. The
physical one-pass action and fresh preparation still have to be supplied by
the source and pairing constructions.
-/

@[expose] public section

namespace DepthReduction.Paper.Composition
open Circuit Restoration TerminalChain Circuit.Spectator

noncomputable abbrev banks (r : Register) (ss : List (Step r.Wire)) : Active := {r with op := execute ss}

theorem CliffordProgram.general {I : Type} [DecidableEq I] {p : Program I} (h : CliffordProgram p) :
    GeneralClifford.IsClifford p := by
  intro l hl g hg i e
  have impossible := h l hl g hg
  rw [e] at impossible
  contradiction

theorem zero_clifford {I : Type} [DecidableEq I] (p : Program I) :
    GeneralClifford.IsClifford (cliffordPart p) := by
  intro l hl g hg i eq
  obtain ⟨source,_,rfl⟩ := List.mem_map.mp hl
  exact (by simpa [FlagEncoding.keep,FlagEncoding.tWire,eq] using (List.mem_filter.mp hg).2 : False)

variable {L F : Type} [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]

/-- The compiled exteriors, terminal chain in both directions, and flag turn. -/
def compiledDepthBound (limit : ℕ) :=
  6 + 2 * (GeneralClifford.depthBound + GeneralClifford.inverseDepthBound) +
    max GeneralClifford.depthBound 6 +
    2 * (limit * TerminalChain.bankDepthBound)

/-- Retain the exact terminal bank budget when restoring the full native circuit. -/
theorem certified_reduction_banks (label : L → Flags F) (p : Program L) (r : Register)
    (ss : List (Step r.Wire)) (limit : ℕ) (count : ss.length ≤ limit) (arity : ∀ st ∈ ss, Bank.degreeLE st.bank 12)
    (hall : ∀ st ∈ ss, st.HadamardOnly)
    (s : Chain (flagged label p) (banks r ss)) (cliff : s.cliffords) :
    let n := Fintype.card L
    let m := Fintype.card r.Wire
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (run p) ∧
      depth q ≤ s.prepDepths.foldr max 0 + s.unprepDepths.foldr max 0 + compiledDepthBound limit ∧
      Fintype.card (L ⊕ a.Wire) ≤ 69*n+86*n^2 + Fintype.card F+1 + s.resourceWidths.sum +
        2*(68*m+86*m^2) + 25*(ss.map (fun st => st.bank.length)).sum := by
  let n := Fintype.card L
  let m := Fintype.card r.Wire
  let u := s.fold
  have exts := s.fold_cliffords cliff
  have left := GeneralClifford.finite_depth_reduction u.before exts.1.general
  have right := GeneralClifford.finite_depth_reduction u.after exts.2.general
  have outer := GeneralClifford.finite_depth_reduction (cliffordPart p) (zero_clifford p)
  let a : Register := ⟨GeneralClifford.WorkW u.before exts.1.general,inferInstance,inferInstance⟩
  let b : Register := ⟨TerminalChain.Aux ss,inferInstance,inferInstance⟩
  let c : Register := ⟨GeneralClifford.WorkW u.after exts.2.general,inferInstance,inferInstance⟩
  let l := GeneralClifford.compileW u.before exts.1.general
  let mid := TerminalChain.compile ss
  let post := GeneralClifford.compileW u.after exts.2.general
  let exterior := GeneralClifford.compileW (cliffordPart p) (zero_clifford p)
  have hmid (φ : Ket r.Wire) := TerminalChain.exact_action ss φ
  let unleft := GeneralClifford.uncompileW u.before exts.1.general
  let unright := GeneralClifford.uncompileW u.after exts.2.general
  let undo := onSharedDataReverse unleft
    (onSharedDataReverse (TerminalChain.uncompile ss) unright)
  have leftClean (φ : Ket r.Wire) :
      run l (cleanInput φ) = cleanInput (left.1.choose • run u.before φ) := by
    rw [left.1.choose_spec.2]
    funext x
    by_cases h : ∀ i, x (Sum.inr i) = false <;> simp [cleanInput,h]
  have middleCancel := onSharedDataReverse_cancel mid (TerminalChain.uncompile ss) post unright
    (execute ss) hmid (TerminalChain.uncompile_cancel ss hall)
    (GeneralClifford.uncompileW_cancel u.after exts.2.general)
  have cancel := onSharedDataReverse_cancel l unleft
    (onSharedData mid post) (onSharedDataReverse (TerminalChain.uncompile ss) unright)
    (fun φ => left.1.choose • run u.before φ) leftClean
    (GeneralClifford.uncompileW_cancel u.before exts.1.general) middleCancel
  obtain ⟨act,dep,wid⟩ :=
    restore_compiled label p s a b c l mid post left.1 hmid right.1 undo cancel exterior outer.1
  let reduced := s.fold.lower a b c l mid post left.1 hmid right.1
  let aux : Register := ⟨GeneralClifford.WorkW (cliffordPart p) (zero_clifford p) ⊕ Flags F ⊕ reduced.resource.Wire,
    inferInstance,inferInstance⟩
  exact ⟨aux,_,act,by
    rw [dep]
    have hd : depth mid ≤ limit * bankDepthBound := (depth_bound ss arity).trans (Nat.mul_le_mul_right _ count)
    have el : depth l ≤ GeneralClifford.depthBound := left.2.1
    have er : depth post ≤ GeneralClifford.depthBound := right.2.1
    have e₀ : depth exterior ≤ GeneralClifford.depthBound := outer.2.1
    have outerDepth : max (depth exterior) 6 ≤ max GeneralClifford.depthBound 6 :=
      max_le_max e₀ (le_refl _)
    have li : depth unleft ≤ GeneralClifford.inverseDepthBound :=
      GeneralClifford.uncompileW_depth u.before exts.1.general
    have ri : depth unright ≤ GeneralClifford.inverseDepthBound :=
      GeneralClifford.uncompileW_depth u.after exts.2.general
    have udep : depth undo = depth unleft + depth mid + depth unright := by
      unfold undo
      rw [onSharedDataReverse_depth,onSharedDataReverse_depth,TerminalChain.uncompile_depth]
      change depth unright + depth mid + depth unleft = _
      omega
    rw [udep]
    unfold compiledDepthBound
    omega,by
    apply wid.le.trans
    have ml : m + Fintype.card a.Wire ≤ 69*m+86*m^2 := by
      have h := left.2.2
      rw [Fintype.card_sum] at h; exact h
    have mr : m + Fintype.card c.Wire ≤ 69*m+86*m^2 := by
      have h := right.2.2
      rw [Fintype.card_sum] at h; exact h
    have m₀ := outer.2.2
    rw [Fintype.card_sum] at m₀
    have mb : Fintype.card b.Wire ≤ _ := width_bound ss arity
    dsimp only [n,m] at *; omega⟩

/-- The paper construction stops at four terminal banks. -/
theorem certified_reduction (label : L → Flags F) (p : Program L) (r : Register)
    (ss : List (Step r.Wire)) (count : ss.length ≤ 4) (arity : ∀ st ∈ ss, Bank.degreeLE st.bank 12)
    (hall : ∀ st ∈ ss, st.HadamardOnly)
    (s : Chain (flagged label p) (banks r ss)) (cliff : s.cliffords) :
    let n := Fintype.card L
    let m := Fintype.card r.Wire
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (run p) ∧
      depth q ≤ s.prepDepths.foldr max 0 + s.unprepDepths.foldr max 0 + compiledDepthBound 4 ∧
      Fintype.card (L ⊕ a.Wire) ≤ 69*n+86*n^2 + Fintype.card F+1 + s.resourceWidths.sum +
        2*(68*m+86*m^2) + 25*(ss.map (fun st => st.bank.length)).sum :=
  certified_reduction_banks label p r ss 4 count arity hall s cliff

/-- The final ambient register is exactly the initial flag and data registers
plus the fresh registers of the physical passes. -/
theorem final_width {y : Active} (label : L → Flags F) (p : Program L)
    (s : Chain (flagged label p) y) :
    Fintype.card y.Wire = Fintype.card L+Fintype.card F+1+s.resourceWidths.sum := by
  have eq := (Fintype.card_congr s.fold.layout).symm
  rw [Fintype.card_sum,s.resource_width] at eq
  change Fintype.card y.Wire = Fintype.card (L ⊕ (Unit ⊕ F)) + s.resourceWidths.sum at eq
  simp only [Fintype.card_sum,Fintype.card_unit] at eq
  omega

abbrev terminalRegister (c : ActiveChain) : Register := ⟨c.Register,inferInstance,inferInstance⟩

/-- Use the active names on the left of the terminal register. Logical and
resource wires absent from those names can still be present on the right. -/
def retain {I : Type} [DecidableEq I] (v : Register) (st : Step I) : Step (I ⊕ v.Wire) :=
  ⟨st.bank.map (List.map Sum.inl),parallelLayer st.boundary idle⟩

theorem retain_hadamard {I : Type} [DecidableEq I] (v : Register) (st : Step I) (h : st.HadamardOnly) :
    (retain v st).HadamardOnly := st.hadamardOnly_pad h (retain v st).bank

private theorem retained_phase {I : Type} (v : Register) (p : Bank.Poly I)
    (x : I ⊕ v.Wire → Bool) :
    Bank.eval (p.map (List.map Sum.inl)) x = Bank.eval p (x ∘ Sum.inl) := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    change xor _ (Bank.eval (p.map (List.map Sum.inl)) x) = xor _ (Bank.eval p _)
    rw [ih]; simp [List.all_map]

private theorem retained_step {I : Type} [DecidableEq I] (v : Register) (st : Step I)
    (ψ : Ket I) (η : Ket v.Wire) : action (retain v st) (tensor ψ η) = tensor (action st ψ) η := by
  have phase : NativeBank.action (retain v st).bank (tensor ψ η) = tensor (NativeBank.action st.bank ψ) η := by
    funext x; simp only [retain,NativeBank.action,tensor,retained_phase,mul_assoc]
  rw [action,phase]
  change run (parallel [st.boundary] ([] : Program v.Wire)) _ = _
  rw [parallel_run,run_nil]; rfl

/-- Each terminal bank and boundary acts on its active coordinates and
preserves any extra state carried on spectator wires. -/
theorem retained_action {I : Type} [DecidableEq I] (v : Register) (ss : List (Step I))
    (ψ : Ket I) (η : Ket v.Wire) : execute (ss.map (retain v)) (tensor ψ η) = tensor (execute ss ψ) η := by
  induction ss generalizing ψ with
  | nil => rfl
  | cons st ss ih =>
    change execute _ (action (retain v st) (tensor ψ η)) = _
    rw [retained_step,ih]; rfl

/-- The slice identity on every joint amplitude explicitly permits entangled
spectators, even across arbitrarily many retained terminal banks. -/
theorem retained_slices {I : Type} [DecidableEq I] (v : Register) (ss : List (Step I))
    (ψ : Ket (I ⊕ v.Wire)) (b : v.Wire → Bool) :
    (fun x => execute (ss.map (retain v)) ψ (Sum.elim x b)) =
      execute ss (fun x => ψ (Sum.elim x b)) := by
  change slice (execute _ ψ) b = execute ss (slice ψ b)
  induction ss generalizing ψ with
  | nil => rfl
  | cons st ss ih =>
    change slice (execute _ (action (retain v st) ψ)) b = execute ss (action st (slice ψ b))
    rw [ih]
    apply congrArg (execute ss)
    change slice (run (parallel [st.boundary] ([] : Program v.Wire)) (NativeBank.action _ ψ)) b = _
    rw [parallel_slice]
    apply congrArg (run [st.boundary])
    funext x
    simp only [slice,NativeBank.action,retain,retained_phase]
    rfl

/-- A concrete terminal instance retaining all old physical registers. The
pass layout identifies its last ambient alphabet with the finite active
support plus v. Only its active support is charged against emitted sites. -/
theorem certified_retained_banks (label : L → Flags F) (p : Program L) (c : ActiveChain) (hc : c.Bounded)
    (limit : ℕ) (terminal : c.banks.length ≤ limit) (v : Register) (s : Chain (flagged label p)
      (banks ((terminalRegister c).sum v) (c.steps.map (retain v)))) (cliff : s.cliffords) :
    let size := 12*c.sites + Fintype.card v.Wire
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (run p) ∧
      depth q ≤ s.prepDepths.foldr max 0 + s.unprepDepths.foldr max 0 + compiledDepthBound limit ∧
      Fintype.card (L ⊕ a.Wire) ≤ 205*size+258*size^2+25*c.sites := by
  have arity : ∀ st ∈ c.steps.map (retain v), Bank.degreeLE st.bank 12 := by
    intro st hs t ht
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hs
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    simpa only [List.length_map] using c.steps_degree hc z hz u hu
  have count : (c.steps.map (retain v)).length ≤ limit := by simpa only [List.length_map,c.steps_length] using terminal
  have hall : ∀ st ∈ c.steps.map (retain v), st.HadamardOnly := by
    intro st hs
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hs
    exact retain_hadamard v z (c.steps_hadamard z hz)
  obtain ⟨a,q,act,dep,wid⟩ := certified_reduction_banks label p _ _ limit count arity hall s cliff
  refine ⟨a,q,act,dep,wid.trans ?_⟩
  let m := Fintype.card (c.Register ⊕ v.Wire)
  change 69*Fintype.card L+86*(Fintype.card L)^2 + Fintype.card F+1 + s.resourceWidths.sum +
    2*(68*m+86*m^2) + 25*((c.steps.map (retain v)).map (fun st => st.bank.length)).sum ≤ _
  have copied : ((c.steps.map (retain v)).map (fun st => st.bank.length)).sum = c.sites := by
    simpa only [retain,List.map_map,Function.comp_def,List.length_map] using c.steps_sites
  rw [copied]
  have eq : m = Fintype.card L + Fintype.card F+1+s.resourceWidths.sum := final_width label p s
  have old : Fintype.card L ≤ m := by omega
  have bound : m ≤ 12*c.sites + Fintype.card v.Wire := by
    rw [show m = _ from Fintype.card_sum (α := c.Register) (β := v.Wire)]
    exact Nat.add_le_add_right (c.register_width hc) _
  have hs := Nat.pow_le_pow_left old 2
  have hm := Nat.pow_le_pow_left bound 2
  omega

theorem certified_retained (label : L → Flags F) (p : Program L) (c : ActiveChain) (hc : c.Bounded)
    (v : Register) (s : Chain (flagged label p)
      (banks ((terminalRegister c).sum v) (c.steps.map (retain v)))) (cliff : s.cliffords) :
    let size := 12*c.sites + Fintype.card v.Wire
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (run p) ∧
      depth q ≤ s.prepDepths.foldr max 0 + s.unprepDepths.foldr max 0 + compiledDepthBound 4 ∧
      Fintype.card (L ⊕ a.Wire) ≤ 205*size+258*size^2+25*c.sites :=
  certified_retained_banks label p c hc 4 hc.1 v s cliff

end DepthReduction.Paper.Composition

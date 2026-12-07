module

public import DepthReduction.Exact.VasconcelosWideFamily
public import DepthReduction.Exact.VasconcelosWidePlan
public import DepthReduction.Exact.VasconcelosWideComparison
public import DepthReduction.Exact.VasconcelosWideLeaf
public import DepthReduction.Exact.VasconcelosWideMerge
public import DepthReduction.Exact.ContinuousPlacement

/-! # Parallel wide comparison tree -/

@[expose] public section

namespace DepthReduction.Exact.VasconcelosWideTree

open Circuit Manuscript LocalParallel
open VasconcelosWideCircuit VasconcelosWidePlan VasconcelosWideComparison
open NativeBank (basis)
open SmallRegister.IntervalFlags (addressValue)

noncomputable section

/-- The low-order bits lie in child zero. -/
abbrev width (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => branch r d * width r d

theorem width_eq (r d : ℕ) : width r d = blockSize r d := by
  induction d with
  | zero => simp [width, blockSize, exponent]
  | succ d ih => rw [width, ih, blockSize_succ, Nat.mul_comm]

/-- All copy and clause banks have distinct wires. They can therefore
be kept in the layout, even when they are reused in the adjoint. -/
abbrev Arena (r : ℕ) : ℕ → Type
  | 0 => Fin 1 ⊕ Bool
  | d+1 => (Fin (branch r d) × Arena r d) ⊕ (Bool ⊕ VasconcelosWideMerge.Work (branch r d))

instance arenaFinite (r : ℕ) : (d : ℕ) → Fintype (Arena r d)
  | 0 => inferInstanceAs (Fintype (Fin 1 ⊕ Bool))
  | d+1 =>
    letI := arenaFinite r d
    inferInstanceAs (Fintype ((Fin (branch r d) × Arena r d) ⊕
      (Bool ⊕ VasconcelosWideMerge.Work (branch r d))))

instance arenaDecidableEq (r : ℕ) : (d : ℕ) → DecidableEq (Arena r d)
  | 0 => inferInstanceAs (DecidableEq (Fin 1 ⊕ Bool))
  | d+1 =>
    letI := arenaDecidableEq r d
    inferInstanceAs (DecidableEq ((Fin (branch r d) × Arena r d) ⊕
      (Bool ⊕ VasconcelosWideMerge.Work (branch r d))))

def root (r : ℕ) : (d : ℕ) → Bool ↪ Arena r d
  | 0 => Function.Embedding.inr
  | _+1 => Function.Embedding.inl.trans Function.Embedding.inr

def dataPort (r : ℕ) : (d : ℕ) → Fin (width r d) ↪ Arena r d
  | 0 => Function.Embedding.inl
  | d+1 => finProdFinEquiv.symm.toEmbedding.trans
      ((Function.Embedding.refl _).prodMap (dataPort r d) |>.trans Function.Embedding.inl)

theorem root_ne_data (r d : ℕ) (f : Bool) (j : Fin (width r d)) :
    root r d f ≠ dataPort r d j := by
  cases d with
  | zero => exact Sum.inr_ne_inl
  | succ d => exact Sum.inr_ne_inl

def mergeWire (r d : ℕ) :
    VasconcelosWideMerge.Wire (branch r d) → Arena r (d+1)
  | .inl (.inl (j,f)) => .inl (j,root r d f)
  | .inl (.inr f) => .inr (.inl f)
  | .inr w => .inr (.inr w)

def mergePort (r d : ℕ) : VasconcelosWideMerge.Wire (branch r d) ↪ Arena r (d+1) :=
  ⟨mergeWire r d, by
    rintro ((⟨i,f⟩|f)|a) ((⟨j,g⟩|g)|b) h <;> simp [mergeWire] at h
    · exact congrArg (fun jf => Sum.inl (Sum.inl jf))
        (Prod.ext h.1 h.2)
    · rw [h]
    · rw [h]⟩

def childPort (r d : ℕ) : (Fin (branch r d) × Arena r d) ↪ Arena r (d+1) :=
  Function.Embedding.inl

def compute (r : ℕ) : (d : ℕ) → (Fin (width r d) → Bool) → CProgram (Arena r d)
  | 0, z => VasconcelosWideLeaf.program z
  | d+1, z =>
    cplace (childPort r d)
      (family (branch r d) (fun j => compute r d (blockWord z j))) ++
    cplace (mergePort r d) (VasconcelosWideMerge.program (branch r d))

theorem compute_cost (r d : ℕ) (hr : 1 ≤ r) (z : Fin (width r d) → Bool)
    {fan cap : ℝ} (hc : 1 ≤ cap)
    (fits : ∀ i < d, (branch r i : ℝ) ≤ fan ∧ (branch r i : ℝ) + 1 ≤ cap) :
    cdepth (compute r d z) ≤ 3+8*d ∧
    cgateCount (compute r d z) ≤ (3+15*d)*width r d ∧ Allowed fan cap (compute r d z) := by
  induction d with
  | zero =>
    obtain ⟨hd,hg,ha⟩ := VasconcelosWideLeaf.program_spec z (fan := fan) hc
    simpa [compute,width,Allowed,Gatewise] using And.intro hd (And.intro hg ha)
  | succ d ih =>
    let b := branch r d
    let child (j : Fin b) := compute r d (blockWord z j)
    have children (j : Fin b) := ih (blockWord z j) (fun i hi => fits i (by omega))
    obtain ⟨md,mc,_,ma⟩ := VasconcelosWideMerge.program_cost b
    have fo := fits d (Nat.lt_succ_self _)
    have bpos : 1 ≤ b := Nat.one_le_pow _ _ hr
    constructor
    · rw [compute]
      have app (p q : CProgram (Arena r (d+1))) : cdepth (p++q) = cdepth p+cdepth q :=
        List.length_append
      rw [app, cplace_depth, cplace_depth, md]
      exact (Nat.add_le_add_right (family_depth_le b (3+8*d) child (fun j => (children j).1)) 8).trans
        (by omega)
    constructor
    · rw [compute, cgateCount_append, count_place, count_place, mc, family_count]
      have h : (∑ j : Fin b, cgateCount (child j)) ≤ b*((3+15*d)*width r d) := by
        simpa [Nat.mul_comm] using Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => (children j).2.1)
      change (∑ j : Fin b, cgateCount (child j)) + (8*b+7) ≤ (3+15*(d+1))*(b*width r d)
      have wpos : 1 ≤ width r d := by rw [width_eq]; exact Nat.one_le_pow _ _ hr
      have m : 8*b+7 ≤ 15*(b*width r d) := calc
        _ ≤ 15*b := by omega
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ wpos)
      calc
        _ ≤ b*((3+15*d)*width r d) + 15*(b*width r d) := Nat.add_le_add h m
        _ = _ := by ring
    · rw [compute]
      exact VasconcelosWideCircuit.allowed_append
        (allowed_place _ (family_allowed b child (fun j => (children j).2.2)))
        (allowed_place _ (allowed_weaken ma fo.1 fo.2))

/-- The physical layout contains one radix factor beyond the padded input.
The factor (d+1) accounts for retaining all level workspaces. -/
theorem arena_card_le (r d : ℕ) (hr : 1 ≤ r) :
    Fintype.card (Arena r d) ≤ (d+1)*(r+3)*width r d := by
  induction d with
  | zero =>
    change Fintype.card (Fin 1 ⊕ Bool) ≤ (0+1)*(r+3)*1
    simp
  | succ d ih =>
    let b := branch r d
    have hcard : Fintype.card (Arena r (d+1)) =
        b*Fintype.card (Arena r d)+(2+(b*b+b)) := by
      change Fintype.card ((Fin b × Arena r d) ⊕ (Bool ⊕ VasconcelosWideMerge.Work b)) = _
      simp
    rw [hcard]
    have wpos : 1 ≤ width r d := by rw [width_eq]; exact Nat.one_le_pow _ _ hr
    have bpos : 1 ≤ b := Nat.one_le_pow _ _ hr
    have bval : b = width r d*r := by
      rw [width_eq,blockSize,←pow_succ]
      have hp := Nat.two_pow_pos d
      have he : exponent d+1 = 2^d := by unfold exponent; omega
      rw [he]
      rfl
    have h1 : b ≤ b*width r d := Nat.le_mul_of_pos_right _ wpos
    have h2 : 2 ≤ 2*(b*width r d) := Nat.le_mul_of_pos_right _ (Nat.mul_pos bpos wpos)
    have h3 : b*b = r*(b*width r d) := by
      nth_rw 2 [bval]
      ring
    have node : 2+(b*b+b) ≤ (r+3)*(b*width r d) := by
      rw [h3, Nat.add_mul, show (3 : ℕ)* (b*width r d) = 2*(b*width r d)+b*width r d by ring]
      omega
    change b*Fintype.card (Arena r d)+(2+(b*b+b)) ≤ (d+1+1)*(r+3)*(b*width r d)
    calc
      _ ≤ b*((d+1)*(r+3)*width r d)+(r+3)*(b*width r d) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ih) node
      _ = _ := by ring

/-- Fresh comparison input with every summary and clause wire zero. -/
def initWord (r : ℕ) : (d : ℕ) → (Fin (width r d) → Bool) → Arena r d → Bool
  | 0, x => Sum.elim x (fun _ => false)
  | d+1, x => Sum.elim (fun j => initWord r d (blockWord x j.1) j.2) (fun _ => false)

/-- Computed word before reversibly erasing the tree. Each child
summary is retained; each temporary merge bank is already zero. -/
def resultWord (r : ℕ) : (d : ℕ) →
    (Fin (width r d) → Bool) → (Fin (width r d) → Bool) → Arena r d → Bool
  | 0, x, z => Sum.elim x (VasconcelosWideLeaf.leafValue z x)
  | d+1, x, z =>
    let flag (f : Bool) :=
      if f then decide (addressValue (width r (d+1)) x = addressValue (width r (d+1)) z)
      else decide (addressValue (width r (d+1)) x < addressValue (width r (d+1)) z)
    Sum.elim (fun j => resultWord r d (blockWord x j.1) (blockWord z j.1) j.2)
      (Sum.elim flag (fun _ => false))

private theorem xor_involutive {A B : Type} (f : (A → Bool) → B → Bool) :
    Function.Involutive (Manuscript.Classical.xorWrite f) := by
  intro x
  funext j
  rcases j with a|b
  · rfl
  · change xor (xor (x (.inr b)) (f (x ∘ Sum.inl) b)) (f (x ∘ Sum.inl) b) = _
    cases f (x ∘ Sum.inl) b <;> cases x (.inr b) <;> rfl

private theorem xor_basis {A B : Type} (f : (A → Bool) → B → Bool) (x : A ⊕ B → Bool) :
    (basis x ∘ Manuscript.Classical.xorWrite f) =
      basis (Manuscript.Classical.xorWrite f x) :=
  Manuscript.permuteKet_ket (xor_involutive f) x

private theorem clean_basis {A B : Type} [Fintype B] (x : A → Bool) :
    cleanInput (A := B) (basis x) = basis (Sum.elim x fun _ => false) := by
  classical
  funext w
  have e : w = Sum.elim x (fun _ => false) ↔ (∀ b, w (.inr b) = false) ∧ w ∘ Sum.inl = x := by
    constructor
    · rintro rfl
      exact ⟨fun _ => rfl,rfl⟩
    · rintro ⟨h,z⟩
      funext j
      rcases j with j|j
      · exact congrFun z j
      · exact h j
  by_cases h : ∀ b, w (.inr b) = false <;> simp [cleanInput,basis,e,h]

theorem result_root (r d : ℕ) (x z : Fin (width r d) → Bool) (f : Bool) :
    resultWord r d x z (root r d f) =
      if f then decide (addressValue (width r d) x = addressValue (width r d) z)
      else decide (addressValue (width r d) x < addressValue (width r d) z) := by
  cases d with
  | zero =>
    change VasconcelosWideLeaf.leafValue z x f = _
    cases f <;> cases hx : x 0 <;> cases hz : z 0 <;>
      simp [VasconcelosWideLeaf.leafValue,addressValue,hx,hz]
  | succ d => rfl

theorem init_data (r d : ℕ) (x : Fin (width r d) → Bool) :
    initWord r d x ∘ dataPort r d = x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    funext j
    obtain ⟨v,rfl⟩ := finProdFinEquiv.surjective j
    change initWord r d (blockWord x (finProdFinEquiv.symm (finProdFinEquiv v)).1)
      (dataPort r d (finProdFinEquiv.symm (finProdFinEquiv v)).2) = _
    rw [Equiv.symm_apply_apply]
    exact congrFun (ih (blockWord x v.1)) v.2

theorem init_off_data (r d : ℕ) (x : Fin (width r d) → Bool) (j : Arena r d)
    (off : j ∉ Set.range (dataPort r d)) : initWord r d x j = false := by
  induction d with
  | zero =>
    rcases j with j|j
    · exact (off ⟨j,rfl⟩).elim
    · rfl
  | succ d ih =>
    rcases j with ⟨s,j⟩|w
    · apply ih (blockWord x s)
      intro hj
      obtain ⟨j',rfl⟩ := hj
      apply off
      refine ⟨finProdFinEquiv (s,j'), ?_⟩
      change Sum.inl ((finProdFinEquiv.symm (finProdFinEquiv (s,j'))).1,
        dataPort r d (finProdFinEquiv.symm (finProdFinEquiv (s,j'))).2) = _
      rw [Equiv.symm_apply_apply]
    · rfl

/-- The parallel tree computes the two numerical comparison bits by exact
phase-one basis transitions. The deepest merge does not serialize its children. -/
theorem compute_basis (r d : ℕ) (x z : Fin (width r d) → Bool) :
    crun (compute r d z) (basis (initWord r d x)) = basis (resultWord r d x z) := by
  induction d with
  | zero =>
    rw [compute, VasconcelosWideLeaf.program_action, xor_basis]
    apply congrArg basis
    funext j
    rcases j with i|f
    · rfl
    · change xor false (VasconcelosWideLeaf.leafValue z x f) =
        VasconcelosWideLeaf.leafValue z x f
      exact Bool.false_xor _
  | succ d ih =>
    let b := branch r d
    let mid : Arena r (d+1) → Bool :=
      Sum.elim (fun j => resultWord r d (blockWord x j.1) (blockWord z j.1) j.2)
        (fun _ => false)
    rw [compute, crun_append]
    have first : crun (cplace (childPort r d)
        (family b (fun j => compute r d (blockWord z j)))) (basis (initWord r (d+1) x)) =
          basis mid := by
      apply place_basis
      · apply family_basis
        intro j
        have hx : (fun w => (initWord r (d+1) x ∘ childPort r d) (j,w)) =
            initWord r d (blockWord x j) := by funext w; rfl
        have hy : (fun w => (mid ∘ childPort r d) (j,w)) =
            resultWord r d (blockWord x j) (blockWord z j) := by funext w; rfl
        rw [hx,hy]
        exact ih _ _
      · intro j off
        rcases j with j|j
        · exact (off ⟨j,rfl⟩).elim
        · rfl
    rw [first]
    apply place_basis
    · let child : Fin b × Bool → Bool := fun jf =>
        resultWord r d (blockWord x jf.1) (blockWord z jf.1) (root r d jf.2)
      let localIn : VasconcelosWideMerge.Logic b → Bool := Sum.elim child (fun _ => false)
      have restrict : mid ∘ mergePort r d = Sum.elim localIn (fun _ => false) := by
        funext j
        rcases j with ((⟨i,f⟩|f)|w) <;> rfl
      rw [restrict, ← clean_basis, VasconcelosWideMerge.program_clean, xor_basis, clean_basis]
      apply congrArg basis
      funext j
      rcases j with ((⟨i,f⟩|f)|w)
      · rfl
      · change xor false (VasconcelosWideMerge.mergeValue b child f) =
          resultWord r (d+1) x z (root r (d+1) f)
        rw [Bool.false_xor, result_root]
        cases f
        · simp only [Bool.false_eq_true, ite_false]
          rw [merge_lt]
          simp [VasconcelosWideMerge.mergeValue,child,result_root,lessFlag,equalFlag,b]
        · simp only [ite_true]
          rw [merge_eq]
          simp [VasconcelosWideMerge.mergeValue,child,result_root,equalFlag,b]
      · rfl
    · intro j off
      rcases j with j|(f|w)
      · rfl
      · exact (off ⟨.inl (.inr f), rfl⟩).elim
      · rfl

end
end DepthReduction.Exact.VasconcelosWideTree

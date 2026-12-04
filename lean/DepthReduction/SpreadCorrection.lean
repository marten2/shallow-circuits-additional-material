module

public import DepthReduction.SpreadTeleport

/-! # Sparse coherent Pauli correction for an arbitrary Clifford boundary -/

@[expose] public section
namespace DepthReduction.Seed.Native.Spread
open Circuit NativeBank Slots CoherentWrite
noncomputable section
variable {n : ℕ} (p : Program (Fin n))

abbrev Edges (ax : Axis) := (i : Fin n) × ↥(support p (i,ax))

instance (ax : Axis) : DecidableEq (Edges p ax) := Classical.decEq _
instance edgesFin (ax : Axis) : Fintype (Edges p ax) := Sigma.instFintype

def raw : Coord n ≃ Register n where
  toFun := fun (i,a) => if a = .X then .inr i else .inl i
  invFun := Sum.elim (fun i => (i,.Z)) (fun i => (i,.X))
  left_inv z := by rcases z with ⟨q,u⟩; cases u <;> rfl
  right_inv z := by cases z <;> rfl

def u (ax : Axis) (e : Edges p ax) : Triple n := .inr e.1
def v (ax : Axis) (e : Edges p ax) : Triple n := .inl (raw e.2.val)

def mask (ax : Axis) (r : Register n → Bool) (i : Fin n) := rowBits (transfers p) (r ∘ raw) (i,ax)

private theorem parity_phase (s : List (Coord n)) (r : Coord n → Bool) (b : Bool) :
    (s.map (fun i => Slots.phase (r i && b))).prod = Slots.phase (b && Junction.parity (s.map r)) := by
  induction s with
  | nil => simp [Junction.parity,Slots.phase]
  | cons a s ih =>
    change Slots.phase (r a && b) * (s.map (fun i => Slots.phase (r i && b))).prod = Slots.phase (b && xor (r a) (Junction.parity (s.map r)))
    rw [ih]
    cases b <;> cases r a <;> cases Junction.parity (s.map r) <;> norm_num [Slots.phase]

theorem graph_sign (ax : Axis) (x : Triple n → Bool) :
    GraphPhase.phase (u p ax) (v p ax) x = signs (mask p ax) controls x := by
  simp only [GraphPhase.phase,Fintype.prod_sigma,controls,signs,Finset.prod_map_toList]
  apply Finset.prod_congr rfl; intro i _
  let f (j : Coord n) := Slots.phase (x (.inl (raw j)) && x (.inr i))
  change (∏ j : ↥(support p (i,ax)), f j.val) = _
  rw [Finset.prod_coe_sort,←Finset.prod_map_toList]
  exact parity_phase (support p (i,ax)).toList ((x ∘ Sum.inl) ∘ raw) (x (.inr i))

def kick (ax : Axis) := GraphPhase.compile (u p ax) (v p ax)

def flip : Program (Triple n ⊕ Edges p .X) :=
  let bs := controls (B := Fin n)
  let nd := Finset.nodup_toList (Finset.univ : Finset (Fin n))
  parallel [boundary bs nd] [] ++ kick p .X ++ parallel [boundary bs.reverse (List.nodup_reverse.mpr nd)] []

theorem flip_exact (φ : Ket (Triple n)) : run (flip p) (cleanInput φ) =
    cleanInput (fun y => φ (move (mask p .X) controls y)) := by
  rw [flip,run_append,run_append,logical_action,kick,GraphPhase.exact_action,logical_action]
  apply congrArg cleanInput; funext y
  simp only [run_singleton,graph_sign]
  exact conjugate (mask p .X) controls (Finset.nodup_toList _) φ y

def correct := onSharedData (flip p) (kick p .Z)

def correctedState (φ : Ket (Triple n)) : Ket (Triple n) := fun y =>
  signs (mask p .Z) controls y * φ (move (mask p .X) controls y)

theorem correct_exact (φ : Ket (Triple n)) :
    run (correct p) (cleanInput φ) = cleanInput (correctedState p φ) := by
  apply (onSharedData_exact (flip p) (kick p .Z) _ _ (flip_exact p) (GraphPhase.exact_action (u p .Z) (v p .Z)) φ).trans
  simp only [graph_sign]
  rfl

theorem corrected_slice (φ : Ket (Triple n)) (μ ν : Word n) :
    let r := Sum.elim ν μ
    let f := rowBits (transfers p) (bellBits μ ν)
    (fun o => correctedState p φ (Sum.elim r o)) = pauliAct f (fun o => φ (Sum.elim r o)) := by
  intro r f
  have bits : r ∘ raw = bellBits μ ν := by funext a; rcases a with ⟨i,t⟩; cases t <;> rfl
  have rd (t : Word n) : Sum.elim r t ∘ Sum.inl = r := rfl
  funext o
  apply congrArg₂ (· * ·)
  · simp [signs,sign,controls,rd,mask,bits,signWeight,Bool.and_comm,f]
  · apply congrArg φ
    funext i; cases i <;> simp [move,controls,rd,mask,bits,shiftedBits,f]

/-- Twelve native clocks correct both Pauli components using one scratch
wire per nonzero symplectic entry. -/
theorem cost : depth (correct p) = 12 ∧
    Fintype.card (Edges p .X ⊕ Edges p .Z) =
      (∑ i : Fin n, (support p (i,.X)).card) + ∑ i : Fin n, (support p (i,.Z)).card := by
  refine ⟨?_,by simp [Edges,Fintype.card_sigma,Fintype.card_sum]⟩
  rw [correct,onSharedData_depth]
  rfl

theorem scratch_bound (b : ℕ) (h : Sparse p b) : Fintype.card (Edges p .X ⊕ Edges p .Z) ≤ 2*n*b := by
  rw [(cost p).2]
  have bound (a : Axis) : (∑ i : Fin n, (support p (i,a)).card) ≤ n*b := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      using Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin n) _ => h.1 (i,a))
  have both := Nat.add_le_add (bound .X) (bound .Z)
  simpa only [two_mul,Nat.add_mul] using both

/-- Bell measurement and full online Pauli correction, using the supplied
Choi resource and clean graph work. The transaction has one common
transcript independent of the entire logical input. -/
def online : Program (Triple n ⊕ (Edges p .X ⊕ Edges p .Z)) :=
  parallel (parallel (bellProgram id) []) [] ++ correct p

theorem online_action (cl : GeneralClifford.IsClifford p) :
    ∃ χ : Ket (Register n), ∀ ψ : Ket (Fin n),
      run (online p) (cleanInput (attach p ψ)) = cleanInput (tensor χ (run p ψ)) := by
  classical
  choose c hc using corrected p cl
  let χ : Ket (Register n) := fun r => c (r ∘ Sum.inr) (r ∘ Sum.inl)
  refine ⟨χ,fun ψ => ?_⟩
  rw [online,run_append,logical_action,correct_exact]
  apply congrArg cleanInput
  funext y
  let r := y ∘ Sum.inl
  let μ := r ∘ Sum.inr
  let ν := r ∘ Sum.inl
  let o := y ∘ Sum.inr
  have view : Sum.elim (Sum.elim ν μ) o = y := by funext i; rcases i with (a|a)|a <;> rfl
  calc
    _ = correctedState p (run (parallel (bellProgram id) []) (attach p ψ)) (Sum.elim (Sum.elim ν μ) o) := by rw [view]
    _ = _ := (congrFun (corrected_slice p _ μ ν) o).trans (congrFun (hc μ ν ψ) o)

theorem online_depth : depth (online p) = 14 := by
  rw [online,show ∀ (x y : Program (Triple n ⊕ (Edges p .X ⊕ Edges p .Z))), depth (x++y) = depth x + depth y from
    fun _ _ => List.length_append,(cost p).1]
  rfl

end
end DepthReduction.Seed.Native.Spread

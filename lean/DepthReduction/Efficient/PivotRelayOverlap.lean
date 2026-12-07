module

public import DepthReduction.Efficient.PivotNumbered
public import DepthReduction.Efficient.RelayEntrancePrefill

/-! # Overlapping relay boundaries with the pivot middle (Cuts 2 and 3)

For any pivot graph `g : Pivots.Graph V (q + 1)` with `q ≥ 1` embedded into a
register `W`, paired with partner rails on the second copy of `W`:
- **Cut 2** absorbs `CNOT(m → y)` (the deferred final flip of the first relay)
  into the first five clocks of `Pivots.middle g`, saving 1 layer.
- **Cut 3** absorbs `CNOT(ν → μ)` (the leading Bell CNOT of the second relay)
  into the last five clocks of `Pivots.middle g`, saving 1 layer.
-/

@[expose] public section

namespace DepthReduction.Efficient.PivotRelayOverlap

open Circuit Slots Pivots
open DepthReduction.Efficient.Relay
open DepthReduction.Efficient.Relay.EntrancePrefill
  (layer_eq rename_trans rename_layer_trans sweep_exchange disjoint_gates_commute split_copy_univ)

noncomputable section

set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-! ## Merging disjoint layers and commuting disjoint site programs -/

section Helpers

variable {A : Type} [DecidableEq A]

def mergeLayers (l₁ l₂ : Layer A)
    (dis : ∀ f ∈ l₁.gates, ∀ g ∈ l₂.gates, Disjoint f.support g.support) : Layer A :=
  ⟨l₁.gates ++ l₂.gates, List.pairwise_append.mpr ⟨l₁.disjoint, l₂.disjoint, dis⟩⟩

theorem mergeLayers_sweep (l₁ l₂ : Layer A)
    (dis : ∀ f ∈ l₁.gates, ∀ g ∈ l₂.gates, Disjoint f.support g.support) (ψ : Ket A) :
    sweep (mergeLayers l₁ l₂ dis).gates ψ = sweep l₂.gates (sweep l₁.gates ψ) := by
  simp [mergeLayers, sweep, List.foldl_append]

theorem sweep_disjoint_comm (p q : List (Gate A))
    (dis : ∀ f ∈ p, ∀ g ∈ q, Disjoint f.support g.support) (ψ : Ket A) :
    sweep p (sweep q ψ) = sweep q (sweep p ψ) :=
  sweep_exchange p q ψ (fun f hf g hg φ => disjoint_gates_commute f g (dis f hf g hg) φ)

def evalProg (layers : List (List (Gate A))) (ψ : Ket A) : Ket A :=
  layers.foldl (fun φ gs => sweep gs φ) ψ

theorem evalProg_nil (ψ : Ket A) : evalProg [] ψ = ψ := rfl

theorem evalProg_cons (gs : List (Gate A)) (rest : List (List (Gate A))) (ψ : Ket A) :
    evalProg (gs :: rest) ψ = evalProg rest (sweep gs ψ) := rfl

private theorem evalProg_comm_sweep (layers : List (List (Gate A))) (gs : List (Gate A))
    (dis : ∀ l ∈ layers, ∀ f ∈ l, ∀ g ∈ gs, Disjoint f.support g.support) (ψ : Ket A) :
    evalProg layers (sweep gs ψ) = sweep gs (evalProg layers ψ) := by
  induction layers generalizing ψ with
  | nil => rfl
  | cons l ls ih =>
    rw [evalProg_cons, evalProg_cons]
    rw [sweep_disjoint_comm l gs (dis l (by simp))]
    exact ih (fun m hm => dis m (by simp [hm])) _

private theorem evalProg_zip (k : ℕ) (xs ys : List (List (Gate A)))
    (hx : xs.length = k) (hy : ys.length = k)
    (dis : ∀ l₁ ∈ xs, ∀ l₂ ∈ ys, ∀ f ∈ l₁, ∀ g ∈ l₂, Disjoint f.support g.support)
    (ψ : Ket A) :
    evalProg ((List.range k).map fun t => xs.getD t [] ++ ys.getD t []) ψ =
      evalProg ys (evalProg xs ψ) := by
  induction k generalizing xs ys ψ with
  | zero =>
    cases xs with
    | nil => cases ys with
      | nil => rfl
      | cons _ _ => simp at hy
    | cons _ _ => simp at hx
  | succ k ih =>
    cases xs with
    | nil => simp at hx
    | cons a xs =>
      cases ys with
      | nil => simp at hy
      | cons b ys =>
        have hx' : xs.length = k := by simpa using hx
        have hy' : ys.length = k := by simpa using hy
        have stepRange :
            (List.range (k + 1)).map (fun t => (a :: xs).getD t [] ++ (b :: ys).getD t []) =
            (a ++ b) :: (List.range k).map (fun t => xs.getD t [] ++ ys.getD t []) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          rfl
        rw [stepRange, evalProg_cons]
        have sweepApp : sweep (a ++ b) ψ = sweep b (sweep a ψ) := by
          simp [sweep, List.foldl_append]
        rw [sweepApp]
        rw [ih xs ys hx' hy' (fun l₁ hl₁ l₂ hl₂ => dis l₁ (by simp [hl₁]) l₂ (by simp [hl₂]))]
        rw [evalProg_cons, evalProg_cons]
        congr 1
        exact evalProg_comm_sweep xs b (fun l hl f hf g hg => dis l (by simp [hl]) b (by simp) f hf g hg) _

private theorem evalProg_replicate_nil (k : ℕ) (ψ : Ket A) :
    evalProg ((List.range k).map fun _ => ([] : List (Gate A))) ψ = ψ := by
  induction k generalizing ψ with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    exact ih ψ

/-- Stacking site-local gate-list programs across a nodup list of disjointly
supported sites preserves exact semantics. -/
theorem parallel_site_programs_eq {I : Type} [DecidableEq I]
    (S : I → Finset A) (disj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (kL kR : ℕ) (lhs rhs : I → List (List (Gate A)))
    (hL : ∀ i, ∀ gs ∈ lhs i, ∀ g ∈ gs, g.support ⊆ S i)
    (hR : ∀ i, ∀ gs ∈ rhs i, ∀ g ∈ gs, g.support ⊆ S i)
    (sameLenL : ∀ i, (lhs i).length = kL)
    (sameLenR : ∀ i, (rhs i).length = kR)
    (siteEq : ∀ i ψ, evalProg (lhs i) ψ = evalProg (rhs i) ψ)
    (is : List I) (nd : is.Nodup) (ψ : Ket A) :
    evalProg ((List.range kL).map fun t => is.flatMap fun i => (lhs i).getD t []) ψ =
    evalProg ((List.range kR).map fun t => is.flatMap fun i => (rhs i).getD t []) ψ := by
  induction is generalizing ψ with
  | nil =>
    simp only [List.flatMap_nil]
    rw [evalProg_replicate_nil, evalProg_replicate_nil]
  | cons i is ih =>
    obtain ⟨hi, nd'⟩ := List.nodup_cons.mp nd
    let stackL := (List.range kL).map fun t => is.flatMap fun j => (lhs j).getD t []
    let stackR := (List.range kR).map fun t => is.flatMap fun j => (rhs j).getD t []
    have getStackL (t : ℕ) (ht : t < kL) : stackL.getD t [] = is.flatMap fun j => (lhs j).getD t [] := by
      simp [stackL, List.getD_eq_getElem?_getD, ht]
    have getStackR (t : ℕ) (ht : t < kR) : stackR.getD t [] = is.flatMap fun j => (rhs j).getD t [] := by
      simp [stackR, List.getD_eq_getElem?_getD, ht]
    have mapL : ((List.range kL).map fun t => (i :: is).flatMap fun j => (lhs j).getD t []) =
        (List.range kL).map fun t => (lhs i).getD t [] ++ stackL.getD t [] := by
      apply List.map_congr_left
      intro t ht
      rw [List.mem_range] at ht
      rw [List.flatMap_cons, getStackL t ht]
    have mapR : ((List.range kR).map fun t => (i :: is).flatMap fun j => (rhs j).getD t []) =
        (List.range kR).map fun t => (rhs i).getD t [] ++ stackR.getD t [] := by
      apply List.map_congr_left
      intro t ht
      rw [List.mem_range] at ht
      rw [List.flatMap_cons, getStackR t ht]
    have getD_mem {α : Type} (xs : List α) (d : α) (t : ℕ) (h : xs.getD t d ≠ d) : xs.getD t d ∈ xs := by
      rw [List.getD_eq_getElem?_getD] at h ⊢
      cases hx : xs[t]? with
      | none => simp [hx] at h
      | some a => exact List.mem_of_getElem? hx
    have disL : ∀ l₁ ∈ lhs i, ∀ l₂ ∈ stackL, ∀ f ∈ l₁, ∀ g ∈ l₂, Disjoint f.support g.support := by
      intro l₁ hl₁ l₂ hl₂ f hf g hg
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hl₂
      obtain ⟨j, hj, hgj⟩ := List.mem_flatMap.mp hg
      have neq : i ≠ j := fun eq => hi (eq ▸ hj)
      have hne : (lhs j).getD t [] ≠ [] := fun emp => by rw [emp] at hgj; cases hgj
      have hsub1 : f.support ⊆ S i := hL i l₁ hl₁ f hf
      have hsub2 : g.support ⊆ S j := hL j _ (getD_mem (lhs j) [] t hne) g hgj
      exact Disjoint.mono hsub1 hsub2 (disj i j neq)
    have disR : ∀ l₁ ∈ rhs i, ∀ l₂ ∈ stackR, ∀ f ∈ l₁, ∀ g ∈ l₂, Disjoint f.support g.support := by
      intro l₁ hl₁ l₂ hl₂ f hf g hg
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hl₂
      obtain ⟨j, hj, hgj⟩ := List.mem_flatMap.mp hg
      have neq : i ≠ j := fun eq => hi (eq ▸ hj)
      have hne : (rhs j).getD t [] ≠ [] := fun emp => by rw [emp] at hgj; cases hgj
      have hsub1 : f.support ⊆ S i := hR i l₁ hl₁ f hf
      have hsub2 : g.support ⊆ S j := hR j _ (getD_mem (rhs j) [] t hne) g hgj
      exact Disjoint.mono hsub1 hsub2 (disj i j neq)
    rw [mapL, mapR, evalProg_zip kL (lhs i) stackL (sameLenL i) (by simp [stackL]) disL,
      evalProg_zip kR (rhs i) stackR (sameLenR i) (by simp [stackR]) disR, siteEq i ψ]
    exact ih nd' _

end Helpers

/-! ## Single-site algebraic identities for Cut 2 and Cut 3 -/

section SingleSite

variable {A : Type} [DecidableEq A]

private def flipSet (ps : Finset A) (c : Bool) (x : A → Bool) (j : A) : Bool :=
  if j ∈ ps then xor (x j) c else x j

private theorem flipTargets_eq_flipSet (c : A) (ps : Finset A) (x : A → Bool) :
    flipTargets c ps x = flipSet ps (x c) x := rfl

private theorem flipSet_singleton (t : A) (c : Bool) (x : A → Bool) :
    flipSet {t} c x = Function.update x t (xor (x t) c) := by
  funext j
  by_cases jt : j = t
  · subst j; simp [flipSet]
  · simp [flipSet, jt]

private theorem flipSet_flipSet (ps : Finset A) (c₁ c₂ : Bool) (x : A → Bool) :
    flipSet ps c₁ (flipSet ps c₂ x) = flipSet ps (xor c₂ c₁) x := by
  funext j
  by_cases hj : j ∈ ps <;> simp [flipSet, hj]

private theorem flipSet_false (ps : Finset A) (x : A → Bool) : flipSet ps false x = x := by
  funext j
  by_cases hj : j ∈ ps <;> simp [flipSet, hj]

private theorem flipSet_not_mem {ps : Finset A} {q : A} (hq : q ∉ ps) (c : Bool) (x : A → Bool) :
    flipSet ps c x q = x q := by
  simp [flipSet, hq]

private theorem update_flipSet {ps : Finset A} {q : A} (hq : q ∉ ps) (c u : Bool) (x : A → Bool) :
    Function.update (flipSet ps c x) q u = flipSet ps c (Function.update x q u) := by
  funext j
  by_cases jq : j = q
  · subst j; simp [flipSet, hq]
  · by_cases hj : j ∈ ps <;> simp [flipSet, jq, hj]

private theorem scale_cube : Slots.scale * Slots.scale * Slots.scale = Slots.scale / 2 := by
  rw [Slots.scale_sq]
  ring

/-- **Cut 2 single-site algebraic identity**:
`H(b) · CNOT(b→a) · fanout(a→ps) · fanout(b→ps) · H(a) · H(b) · T(a)`
`= fanout(a→ps) · H(a) · T(a) · CNOT(a→b)`. -/
theorem cut2_one_exact (a b : A) (hab : a ≠ b) (ps : Finset A) (ha : a ∉ ps) (hb : b ∉ ps)
    (ψ : Ket A) :
    evalProg
      [[.T a, .H b],
       [.H a, .fanout b ps hb],
       [.fanout a ps ha],
       [.cnot b a hab.symm],
       [.H b]] ψ =
    evalProg
      [[.cnot a b hab],
       [.T a],
       [.H a],
       [.fanout a ps ha]] ψ := by
  funext x
  let f : Bool → Bool → ℂ := fun u v =>
    ψ (flipSet ps (x a) (Function.update (Function.update x a u) b v))
  have uba (u v : Bool) : Function.update (Function.update x b v) a u =
      Function.update (Function.update x a u) b v := Function.update_comm hab.symm ..
  have lhs_eval :
      evalProg [[.T a, .H b], [.H a, .fanout b ps hb], [.fanout a ps ha], [.cnot b a hab.symm], [.H b]] ψ x =
        Slots.scale * (
          (Slots.scale * (Slots.scale * (f false false + f false true) +
            phase (x a) * (eighthRoot * Slots.scale * (f true false + f true true)))) +
          phase (x b) * (Slots.scale * (Slots.scale * (f false false - f false true) +
            phase (!x a) * (eighthRoot * Slots.scale * (f true false - f true true))))) := by
    simp only [evalProg, List.foldl_cons, List.foldl_nil, sweep_cons, sweep_nil]
    simp only [Gate.act, Slots.H, flipTargets_eq_flipSet, flipSet_singleton,
      Function.update_self, Function.update_of_ne hab, Function.update_of_ne hab.symm,
      Function.update_idem, flipSet_not_mem ha, flipSet_not_mem hb,
      update_flipSet ha, update_flipSet hb, flipSet_flipSet]
    have xor_f : xor (x a) false = x a := Bool.xor_false _
    have xor_t : xor (x a) true = !x a := Bool.xor_true _
    have cancel_t : xor (!x a) true = x a := by cases x a <;> rfl
    simp only [xor_f, xor_t, cancel_t, uba, Function.update_idem, phase,
      Bool.false_eq_true, ite_false, ite_true]
    dsimp only [f]
    ring
  have rhs_eval :
      evalProg [[.cnot a b hab], [.T a], [.H a], [.fanout a ps ha]] ψ x =
        Slots.scale * (f false (x b) + phase (x a) * (eighthRoot * f true (!x b))) := by
    simp only [evalProg, List.foldl_cons, List.foldl_nil, sweep_cons, sweep_nil]
    simp only [Gate.act, Slots.H, flipTargets_eq_flipSet, flipSet_singleton,
      Function.update_self, Function.update_of_ne hab.symm,
      flipSet_not_mem ha, flipSet_not_mem hb, update_flipSet ha, update_flipSet hb]
    have upd_id : Function.update (Function.update x a false) b (xor (x b) false) =
        Function.update (Function.update x a false) b (x b) := by simp
    have upd_not : Function.update (Function.update x a true) b (xor (x b) true) =
        Function.update (Function.update x a true) b (!x b) := by simp
    simp only [upd_id, upd_not, Bool.false_eq_true, ite_false, ite_true]
    dsimp only [f]
    ring
  rw [lhs_eval, rhs_eval]
  cases x a <;> cases x b <;> simp only [phase, Bool.not_false, Bool.not_true, ite_true, ite_false,
    Bool.false_eq_true]
  · ring_nf; rw [show Slots.scale ^ 3 = Slots.scale * Slots.scale * Slots.scale by ring, scale_cube]; ring
  · ring_nf; rw [show Slots.scale ^ 3 = Slots.scale * Slots.scale * Slots.scale by ring, scale_cube]; ring
  · ring_nf; rw [show Slots.scale ^ 3 = Slots.scale * Slots.scale * Slots.scale by ring, scale_cube]; ring
  · ring_nf; rw [show Slots.scale ^ 3 = Slots.scale * Slots.scale * Slots.scale by ring, scale_cube]; ring

/-- **Cut 3 single-site algebraic identity** (time-reverse of Cut 2):
`T(a) · H(b) · fanout(b→ps) · H(a) · fanout(a→ps) · CNOT(b→a) · H(b)`
`= CNOT(a→b) · T(a) · H(a) · fanout(a→ps)`. -/
theorem cut3_one_exact (a b : A) (hab : a ≠ b) (ps : Finset A) (ha : a ∉ ps) (hb : b ∉ ps)
    (ψ : Ket A) :
    evalProg
      [[.H b],
       [.cnot b a hab.symm],
       [.fanout a ps ha],
       [.H a, .fanout b ps hb],
       [.T a, .H b]] ψ =
    evalProg
      [[.fanout a ps ha],
       [.H a],
       [.T a],
       [.cnot a b hab]] ψ := by
  funext x
  let f : Bool → Bool → ℂ := fun u v =>
    ψ (flipSet ps u (Function.update (Function.update x a u) b v))
  have uba (u v : Bool) : Function.update (Function.update x b v) a u =
      Function.update (Function.update x a u) b v := Function.update_comm hab.symm ..
  have lhs_eval :
      evalProg [[.H b], [.cnot b a hab.symm], [.fanout a ps ha], [.H a, .fanout b ps hb], [.T a, .H b]] ψ x =
        (if x a then eighthRoot else 1) * (Slots.scale * (
          (Slots.scale * (Slots.scale * (f false false + f false true) +
            phase (x a) * (Slots.scale * (f true false + f true true)))) +
          phase (x b) * (Slots.scale * (Slots.scale * (f true false - f true true) +
            phase (x a) * (Slots.scale * (f false false - f false true)))))) := by
    simp only [evalProg, List.foldl_cons, List.foldl_nil, sweep_cons, sweep_nil]
    simp only [Gate.act, Slots.H, flipTargets_eq_flipSet, flipSet_singleton,
      Function.update_self, Function.update_of_ne hab, Function.update_of_ne hab.symm,
      Function.update_idem, flipSet_not_mem ha, flipSet_not_mem hb,
      update_flipSet ha, update_flipSet hb, flipSet_flipSet]
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, uba,
      Function.update_idem, phase, Bool.false_eq_true, ite_false, ite_true]
    dsimp only [f]
    ring
  have rhs_eval :
      evalProg [[.fanout a ps ha], [.H a], [.T a], [.cnot a b hab]] ψ x =
        (if x a then eighthRoot else 1) * (Slots.scale *
          (f false (xor (x b) (x a)) + phase (x a) * f true (xor (x b) (x a)))) := by
    simp only [evalProg, List.foldl_cons, List.foldl_nil, sweep_cons, sweep_nil]
    simp only [Gate.act, Slots.H, flipTargets_eq_flipSet, flipSet_singleton,
      Function.update_self, Function.update_of_ne hab, uba]
    dsimp only [f]
  rw [lhs_eval, rhs_eval]
  cases x a <;> cases x b <;> simp only [phase, Bool.xor_false, Bool.xor_true, Bool.not_false,
    Bool.not_true, ite_true, ite_false, Bool.false_eq_true]
  · ring_nf; rw [show Slots.scale ^ 3 = Slots.scale * Slots.scale * Slots.scale by ring, scale_cube]; ring
  · ring_nf; rw [show Slots.scale ^ 3 = Slots.scale * Slots.scale * Slots.scale by ring, scale_cube]; ring
  · ring_nf; rw [show Slots.scale ^ 3 = Slots.scale * Slots.scale * Slots.scale by ring, scale_cube]; ring
  · ring_nf; rw [show Slots.scale ^ 3 = Slots.scale * Slots.scale * Slots.scale by ring, scale_cube]; ring

end SingleSite

/-! ## Splitting `Pivots.middle g` into Front (5), Center (6q - 9), Back (5) -/

section MiddleSplit

variable {q : ℕ} {V : Type} [Fintype V] [DecidableEq V]

def middleFront (g : Graph V (q + 1)) : Program (Wires g) :=
  [pivotLayer g 0 false, pivotLayer g 0 true, stars g 0 true, portH g 1, stars g 1 false]

def middleCenter (g : Graph V (q + 1)) : Program (Wires g) :=
  [pivotLayer g 1 true, pivotLayer g 1 false] ++
    (List.range' 1 (q - 2)).flatMap (transition g) ++
    [pivotLayer g (q - 1) true]

def middleBack (g : Graph V (q + 1)) : Program (Wires g) :=
  [stars g (q - 1) true, portH g q, stars g q false, pivotLayer g q true, pivotLayer g q false]

theorem middleFront_depth (g : Graph V (q + 1)) : depth (middleFront g) = 5 := rfl

theorem middleBack_depth (g : Graph V (q + 1)) : depth (middleBack g) = 5 := rfl

theorem middleCenter_depth (g : Graph V (q + 1)) (hq : 2 ≤ q) :
    depth (middleCenter g) = 6 * q - 9 := by
  have flatLen (ss : List ℕ) : (ss.flatMap (transition g)).length = 6 * ss.length := by
    induction ss with
    | nil => rfl
    | cons s ss ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
      change 6 + 6 * ss.length = 6 * (ss.length + 1)
      omega
  unfold middleCenter depth
  simp only [List.length_append, List.length_cons, List.length_nil, flatLen, List.length_range']
  omega

private theorem range_split_two {k : ℕ} (hk : 2 ≤ k) :
    List.range k = [0] ++ List.range' 1 (k - 2) ++ [k - 1] := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [List.range_eq_range', show m + 2 = (m + 1) + 1 by omega, List.range'_succ]
  have hc : List.range' 1 (m + 1) 1 = List.range' 1 m 1 ++ [1 + 1 * m] := List.range'_concat
  simp only [Nat.one_mul, Nat.add_comm 1 m, show m + 2 - 2 = m by omega,
    show m + 2 - 1 = m + 1 by omega] at hc ⊢
  simpa [List.cons_append] using congrArg (0 :: ·) hc

theorem middle_split_ge_two (g : Graph V (q + 1)) (hq : 2 ≤ q) :
    Pivots.middle g = middleFront g ++ middleCenter g ++ middleBack g := by
  have hq' : q - 1 + 1 = q := by omega
  rw [Pivots.middle, range_split_two hq, List.flatMap_append, List.flatMap_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, transition, hq',
    middleFront, middleCenter, middleBack, List.cons_append, List.nil_append, List.append_assoc]

end MiddleSplit

/-! ## Multi-site Cut 2 and Cut 3 on `W ⊕ W` -/

section GraphCuts

variable {q : ℕ} {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

abbrev piv {g : Graph V (q + 1)} (ι : Wires g ↪ W) (v : V) : W := ι (.inl v)
abbrev ιL {g : Graph V (q + 1)} (ι : Wires g ↪ W) : Wires g ↪ W ⊕ W := ι.trans Function.Embedding.inl
abbrev pivEmb {g : Graph V (q + 1)} (ι : Wires g ↪ W) : V ↪ W := Function.Embedding.inl.trans ι
abbrev prtEmbL {g : Graph V (q + 1)} (ι : Wires g ↪ W) : Port g ↪ W ⊕ W :=
  (Function.Embedding.inr.trans ι).trans Function.Embedding.inl

variable (g : Graph V (q + 1)) (ι : Wires g ↪ W)

def stageSet (s : ℕ) : Finset V := Finset.univ.filter fun v : V => (g.stage v).val = s

def stageW (s : ℕ) : Finset W := (stageSet g s).map (pivEmb ι)

def outPortsW (v : V) : Finset (W ⊕ W) :=
  (Finset.univ.filter fun e : Port g => e.val.1 = v).map (prtEmbL ι)

def inPortsW (v : V) : Finset (W ⊕ W) :=
  (Finset.univ.filter fun e : Port g => e.val.2 = v).map (prtEmbL ι)

omit [Fintype W] [DecidableEq W] in
theorem piv_inl_not_mem_out (v : V) : Sum.inl (piv ι v) ∉ outPortsW g ι v := by
  simp only [outPortsW, prtEmbL, Finset.mem_map, Function.Embedding.trans_apply,
    Function.Embedding.inr_apply, Function.Embedding.inl_apply]
  rintro ⟨e, _, h⟩
  have h' := ι.injective (Sum.inl.inj h)
  cases h'

omit [Fintype W] [DecidableEq W] in
theorem piv_inr_not_mem_out (v : V) : Sum.inr (piv ι v) ∉ outPortsW g ι v := by
  simp only [outPortsW, prtEmbL, Finset.mem_map, Function.Embedding.trans_apply,
    Function.Embedding.inr_apply, Function.Embedding.inl_apply]
  rintro ⟨e, _, h⟩
  cases h

omit [Fintype W] [DecidableEq W] in
theorem piv_inl_not_mem_in (v : V) : Sum.inl (piv ι v) ∉ inPortsW g ι v := by
  simp only [inPortsW, prtEmbL, Finset.mem_map, Function.Embedding.trans_apply,
    Function.Embedding.inr_apply, Function.Embedding.inl_apply]
  rintro ⟨e, _, h⟩
  have h' := ι.injective (Sum.inl.inj h)
  cases h'

omit [Fintype W] [DecidableEq W] in
theorem piv_inr_not_mem_in (v : V) : Sum.inr (piv ι v) ∉ inPortsW g ι v := by
  simp only [inPortsW, prtEmbL, Finset.mem_map, Function.Embedding.trans_apply,
    Function.Embedding.inr_apply, Function.Embedding.inl_apply]
  rintro ⟨e, _, h⟩
  cases h

def siteSuppOut (v : V) : Finset (W ⊕ W) :=
  insert (.inl (piv ι v)) (insert (.inr (piv ι v)) (outPortsW g ι v))

def siteSuppIn (v : V) : Finset (W ⊕ W) :=
  insert (.inl (piv ι v)) (insert (.inr (piv ι v)) (inPortsW g ι v))

omit [Fintype W] in
theorem siteSuppOut_disjoint (u v : V) (hne : u ≠ v) :
    Disjoint (siteSuppOut g ι u) (siteSuppOut g ι v) := by
  refine Finset.disjoint_left.mpr fun x hxu hxv => ?_
  simp only [siteSuppOut, outPortsW, prtEmbL, Finset.mem_insert, Finset.mem_map,
    Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
    Function.Embedding.inr_apply, Function.Embedding.inl_apply] at hxu hxv
  rcases hxu with rfl | rfl | ⟨e₁, he₁, rfl⟩ <;> rcases hxv with h | h | ⟨e₂, he₂, h⟩
  · exact hne (Sum.inl.inj (ι.injective (Sum.inl.inj h)))
  · cases h
  · cases ι.injective (Sum.inl.inj h)
  · cases h
  · exact hne (Sum.inl.inj (ι.injective (Sum.inr.inj h)))
  · cases h
  · cases ι.injective (Sum.inl.inj h)
  · cases h
  · have ee : e₁ = e₂ := Sum.inr.inj (ι.injective (Sum.inl.inj h)).symm
    exact hne (he₁.symm.trans (ee ▸ he₂))

omit [Fintype W] in
theorem siteSuppIn_disjoint (u v : V) (hne : u ≠ v) :
    Disjoint (siteSuppIn g ι u) (siteSuppIn g ι v) := by
  refine Finset.disjoint_left.mpr fun x hxu hxv => ?_
  simp only [siteSuppIn, inPortsW, prtEmbL, Finset.mem_insert, Finset.mem_map,
    Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
    Function.Embedding.inr_apply, Function.Embedding.inl_apply] at hxu hxv
  rcases hxu with rfl | rfl | ⟨e₁, he₁, rfl⟩ <;> rcases hxv with h | h | ⟨e₂, he₂, h⟩
  · exact hne (Sum.inl.inj (ι.injective (Sum.inl.inj h)))
  · cases h
  · cases ι.injective (Sum.inl.inj h)
  · cases h
  · exact hne (Sum.inl.inj (ι.injective (Sum.inr.inj h)))
  · cases h
  · cases ι.injective (Sum.inl.inj h)
  · cases h
  · have ee : e₁ = e₂ := Sum.inr.inj (ι.injective (Sum.inl.inj h)).symm
    exact hne (he₁.symm.trans (ee ▸ he₂))

theorem flatMap_pairwise_disjoint {I : Type} [DecidableEq I] {B : Type} [DecidableEq B]
    (S : I → Finset B) (disj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (f : I → List (Gate B))
    (localDisj : ∀ i, (f i).Pairwise (fun g h => Disjoint g.support h.support))
    (inside : ∀ i, ∀ g ∈ f i, g.support ⊆ S i)
    (is : List I) (nd : is.Nodup) :
    (is.flatMap f).Pairwise (fun g h => Disjoint g.support h.support) := by
  rw [List.pairwise_flatMap]
  refine ⟨fun i _ => localDisj i, ?_⟩
  exact nd.imp fun {i j} neq g hg h hh =>
    Disjoint.mono (inside i g hg) (inside j h hh) (disj i j neq)

/-- Helper: build a disjoint layer from site-local gate pairs `(T/H)` on a stage. -/
def stageTHLayer (s : ℕ) : Layer (W ⊕ W) :=
  ⟨(stageSet g s).toList.flatMap fun v => [.T (.inl (piv ι v)), .H (.inr (piv ι v))],
    flatMap_pairwise_disjoint (siteSuppOut g ι) (siteSuppOut_disjoint g ι)
      (fun v => [.T (.inl (piv ι v)), .H (.inr (piv ι v))])
      (fun v => by simp [Gate.support])
      (fun v g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> simp [Gate.support, siteSuppOut])
      _ (Finset.nodup_toList _)⟩

def stageHFanOutLayer (s : ℕ) : Layer (W ⊕ W) :=
  ⟨(stageSet g s).toList.flatMap fun v =>
      [.H (.inl (piv ι v)), .fanout (.inr (piv ι v)) (outPortsW g ι v) (piv_inr_not_mem_out g ι v)],
    flatMap_pairwise_disjoint (siteSuppOut g ι) (siteSuppOut_disjoint g ι)
      (fun v => [.H (.inl (piv ι v)), .fanout (.inr (piv ι v)) (outPortsW g ι v) (piv_inr_not_mem_out g ι v)])
      (fun v => by
        simp [Gate.support, piv_inl_not_mem_out g ι v])
      (fun v g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · intro x hx; simp [Gate.support] at hx; subst hx; simp [siteSuppOut]
        · intro x hx
          simp only [Gate.support, Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · simp [siteSuppOut]
          · simp [siteSuppOut, hx])
      _ (Finset.nodup_toList _)⟩

def stageHFanInLayer (s : ℕ) : Layer (W ⊕ W) :=
  ⟨(stageSet g s).toList.flatMap fun v =>
      [.H (.inl (piv ι v)), .fanout (.inr (piv ι v)) (inPortsW g ι v) (piv_inr_not_mem_in g ι v)],
    flatMap_pairwise_disjoint (siteSuppIn g ι) (siteSuppIn_disjoint g ι)
      (fun v => [.H (.inl (piv ι v)), .fanout (.inr (piv ι v)) (inPortsW g ι v) (piv_inr_not_mem_in g ι v)])
      (fun v => by
        simp [Gate.support, piv_inl_not_mem_in g ι v])
      (fun v g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · intro x hx; simp [Gate.support] at hx; subst hx; simp [siteSuppIn]
        · intro x hx
          simp only [Gate.support, Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · simp [siteSuppIn]
          · simp [siteSuppIn, hx])
      _ (Finset.nodup_toList _)⟩

def stageRevCnotLayer (s : ℕ) : Layer (W ⊕ W) :=
  ⟨(stageSet g s).toList.map fun v => .cnot (.inr (piv ι v)) (.inl (piv ι v)) (by simp), by
    apply List.Pairwise.map _ _ (Finset.nodup_toList _)
    intro u v neq
    refine Finset.disjoint_left.mpr fun x hxu hxv => ?_
    simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton] at hxu hxv
    rcases hxu with rfl | rfl <;> rcases hxv with h | h
    · exact neq (Sum.inl.inj (ι.injective (Sum.inr.inj h)))
    · cases h
    · cases h
    · exact neq (Sum.inl.inj (ι.injective (Sum.inl.inj h)))⟩

def stageRightHLayer (s : ℕ) : Layer (W ⊕ W) :=
  ⟨(stageSet g s).toList.map fun v => .H (.inr (piv ι v)), by
    apply List.Pairwise.map _ _ (Finset.nodup_toList _)
    intro u v neq
    simp only [Gate.support, Finset.disjoint_singleton]
    intro h
    exact neq (Sum.inl.inj (ι.injective (Sum.inr.inj h)))⟩

theorem th_disjoint_copyComp (s : ℕ) :
    ∀ f ∈ (RailDelay.copyLayer (stageW g ι s)ᶜ).gates,
      ∀ h ∈ (stageTHLayer g ι s).gates, Disjoint f.support h.support := by
  intro f hf h hh
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hf
  have hw' : w ∉ stageW g ι s := by simpa using Finset.mem_toList.mp hw
  obtain ⟨v, hv, hh'⟩ := List.mem_flatMap.mp hh
  have hvW : piv ι v ∈ stageW g ι s :=
    Finset.mem_map.mpr ⟨v, Finset.mem_toList.mp hv, rfl⟩
  have hne : w ≠ piv ι v := fun eq => hw' (eq ▸ hvW)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh'
  rcases hh' with rfl | rfl <;> simp [RailDelay.copyGate, Gate.support, hne.symm]

omit [Fintype W] in
theorem portH_disjoint_revCnot (t s : ℕ) :
    ∀ f ∈ ((portH g t).rename (ιL ι)).gates,
      ∀ h ∈ (stageRevCnotLayer g ι s).gates, Disjoint f.support h.support := by
  intro f hf h hh
  obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf
  obtain ⟨f₁, hf₁, rfl⟩ := List.mem_map.mp hf₀
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hf₁
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hh
  simp only [ite_true, Gate.rename, Gate.support, Finset.disjoint_singleton_left,
    Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨by simp, fun eq => ?_⟩
  cases ι.injective (Sum.inl.inj eq)

omit [Fintype W] in
theorem inl_layer_disjoint_rightH (l : Layer (Wires g)) (s : ℕ) :
    ∀ f ∈ (l.rename (ιL ι)).gates, ∀ h ∈ (stageRightHLayer g ι s).gates,
      Disjoint f.support h.support := by
  intro f hf h hh
  obtain ⟨f₀, _, rfl⟩ := List.mem_map.mp hf
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hh
  rw [Gate.support_rename]
  simp only [Gate.support, Finset.disjoint_singleton_right, Finset.mem_map]
  rintro ⟨_, _, eq⟩
  cases eq

/-- **Cut 2** (5 layers on `W ⊕ W`): absorbs `CNOT(m → y)` on all wires into
the first five clocks of `Pivots.middle g`. -/
def cut2Front : Program (W ⊕ W) :=
  [mergeLayers (RailDelay.copyLayer (stageW g ι 0)ᶜ) (stageTHLayer g ι 0)
      (th_disjoint_copyComp g ι 0),
   stageHFanOutLayer g ι 0,
   (stars g 0 true).rename (ιL ι),
   mergeLayers (stageRevCnotLayer g ι 0) ((portH g 1).rename (ιL ι))
      (fun f hf h hh => (portH_disjoint_revCnot g ι 1 0 h hh f hf).symm),
   mergeLayers ((stars g 1 false).rename (ιL ι)) (stageRightHLayer g ι 0)
      (inl_layer_disjoint_rightH g ι (stars g 1 false) 0)]

theorem cut2Front_depth : depth (cut2Front g ι) = 5 := rfl

/-- **Cut 3** (5 layers on `W ⊕ W`): absorbs `CNOT(ν → μ)` on all wires into
the last five clocks of `Pivots.middle g`. -/
def cut3Back : Program (W ⊕ W) :=
  [mergeLayers ((stars g (q - 1) true).rename (ιL ι)) (stageRightHLayer g ι q)
      (inl_layer_disjoint_rightH g ι (stars g (q - 1) true) q),
   mergeLayers ((portH g q).rename (ιL ι)) (stageRevCnotLayer g ι q)
      (portH_disjoint_revCnot g ι q q),
   (stars g q false).rename (ιL ι),
   stageHFanInLayer g ι q,
   mergeLayers (stageTHLayer g ι q) (RailDelay.copyLayer (stageW g ι q)ᶜ)
      (fun f hf h hh => (th_disjoint_copyComp g ι q h hh f hf).symm)]

theorem cut3Back_depth : depth (cut3Back g ι) = 5 := rfl

/-! ### Relating site-list sweeps to `copyLayer`, `pivotLayer`, and `stars` -/

omit [Fintype W] in
private theorem sweep_copy_stage (s : ℕ) (ψ : Ket (W ⊕ W)) :
    sweep ((stageSet g s).toList.map fun v =>
      Gate.cnot (.inl (piv ι v)) (.inr (piv ι v)) (by simp)) ψ =
    sweep (RailDelay.copyLayer (stageW g ι s)).gates ψ := by
  have h1 : ∀ (vs : List V), vs.Nodup → ∀ (φ : Ket (W ⊕ W)) (x : W ⊕ W → Bool),
      sweep (vs.map fun v => Gate.cnot (.inl (piv ι v)) (.inr (piv ι v)) (by simp)) φ x =
        φ (RailDelay.copyWord (vs.toFinset.map (pivEmb ι)) x) := by
    intro vs nd
    induction vs with
    | nil =>
      intro φ x
      simp only [List.map_nil, sweep_nil, List.toFinset_nil, Finset.map_empty]
      apply congrArg φ
      funext w
      cases w <;> simp [RailDelay.copyWord]
    | cons v vs ih =>
      intro φ x
      obtain ⟨hv, nd'⟩ := List.nodup_cons.mp nd
      rw [List.map_cons, sweep_cons, ih nd']
      change φ (flipTargets (.inl (piv ι v)) {.inr (piv ι v)}
        (RailDelay.copyWord (vs.toFinset.map (pivEmb ι)) x)) = _
      apply congrArg φ
      funext w
      cases w with
      | inl a => simp [flipTargets, RailDelay.copyWord]
      | inr a =>
        by_cases ha : a = piv ι v
        · subst a
          simp [flipTargets, RailDelay.copyWord, hv]
        · simp [flipTargets, RailDelay.copyWord, ha]
  funext x
  rw [h1 _ (Finset.nodup_toList _), RailDelay.copy_action]
  congr 2
  ext w
  simp [stageW]

private theorem sweep_stars_out_stage (s : ℕ) (ψ : Ket (W ⊕ W)) :
    sweep ((stageSet g s).toList.map fun v =>
      Gate.fanout (.inl (piv ι v)) (outPortsW g ι v) (piv_inl_not_mem_out g ι v)) ψ =
    sweep ((stars g s true).rename (ιL ι)).gates ψ := by
  let src (e : Port g) : Option V := if (g.stage e.val.1).val = s then some e.val.1 else none
  have gateEq (v : V) (hv : v ∈ stageSet g s) :
      Gate.fanout (.inl (piv ι v)) (outPortsW g ι v) (piv_inl_not_mem_out g ι v) =
        (Scatter.gate src v).rename (ιL ι) := by
    have hvs : (g.stage v).val = s := (Finset.mem_filter.mp hv).2
    simp only [Scatter.gate, Gate.rename, ιL, piv, outPortsW, prtEmbL, Function.Embedding.trans_apply]
    congr 1
    ext x
    simp only [Scatter.targets, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.trans_apply, Function.Embedding.inr_apply, Function.Embedding.inl_apply]
    constructor
    · rintro ⟨e, he, rfl⟩
      refine ⟨.inr e, ⟨e, ?_, rfl⟩, rfl⟩
      simp [src, he, hvs]
    · rintro ⟨w, ⟨e, he, rfl⟩, rfl⟩
      refine ⟨e, ?_, rfl⟩
      by_cases h1 : (g.stage e.val.1).val = s
      · simp [src, h1] at he; exact he
      · simp [src, h1] at he
  have mapEq :
      ((stageSet g s).toList.map fun v =>
        Gate.fanout (.inl (piv ι v)) (outPortsW g ι v) (piv_inl_not_mem_out g ι v)) =
      ((stageSet g s).toList.map (Scatter.gate src)).map (Gate.rename (ιL ι)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro v hv
    exact gateEq v (Finset.mem_toList.mp hv)
  let L₁ : Layer (Wires g) := ⟨(stageSet g s).toList.map (Scatter.gate src), by
    apply List.Pairwise.map _ _ (Finset.nodup_toList _)
    intro a b h
    exact Finset.disjoint_left.mpr fun _ ha hb =>
      h (Option.some.inj ((Scatter.covers src _ _ |>.mp ha).symm.trans ((Scatter.covers src _ _).mp hb)))⟩
  have localEq (φ : Ket (Wires g)) : run [L₁] φ = run [stars g s true] φ := by
    funext x
    rw [run_singleton, run_singleton]
    change sweep ((stageSet g s).toList.map (Scatter.gate src)) φ x =
      sweep (Scatter.layer src).gates φ x
    rw [Scatter.sweep_copies src _ (Finset.nodup_toList _), Scatter.layer_act]
    apply congrArg φ
    funext w
    cases w with
    | inl v => rfl
    | inr e =>
      by_cases h1 : (g.stage e.val.1).val = s
      · have mem : e.val.1 ∈ stageSet g s := by simp [stageSet, h1]
        simp [Scatter.toggle, Scatter.copyWord, src, h1, Option.filter, mem]
      · simp [Scatter.toggle, Scatter.copyWord, src, h1]
  have placed := RailDelay.run_renamed_eq (ιL ι) [L₁] [stars g s true] localEq ψ
  simpa only [List.map_cons, List.map_nil, run_singleton, Layer.rename, L₁, mapEq] using placed

private theorem sweep_stars_in_stage (s : ℕ) (ψ : Ket (W ⊕ W)) :
    sweep ((stageSet g s).toList.map fun v =>
      Gate.fanout (.inl (piv ι v)) (inPortsW g ι v) (piv_inl_not_mem_in g ι v)) ψ =
    sweep ((stars g s false).rename (ιL ι)).gates ψ := by
  let src (e : Port g) : Option V := if (g.stage e.val.2).val = s then some e.val.2 else none
  have gateEq (v : V) (hv : v ∈ stageSet g s) :
      Gate.fanout (.inl (piv ι v)) (inPortsW g ι v) (piv_inl_not_mem_in g ι v) =
        (Scatter.gate src v).rename (ιL ι) := by
    have hvs : (g.stage v).val = s := (Finset.mem_filter.mp hv).2
    simp only [Scatter.gate, Gate.rename, ιL, piv, inPortsW, prtEmbL, Function.Embedding.trans_apply]
    congr 1
    ext x
    simp only [Scatter.targets, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.trans_apply, Function.Embedding.inr_apply, Function.Embedding.inl_apply]
    constructor
    · rintro ⟨e, he, rfl⟩
      refine ⟨.inr e, ⟨e, ?_, rfl⟩, rfl⟩
      simp [src, he, hvs]
    · rintro ⟨w, ⟨e, he, rfl⟩, rfl⟩
      refine ⟨e, ?_, rfl⟩
      by_cases h2 : (g.stage e.val.2).val = s
      · simp [src, h2] at he; exact he
      · simp [src, h2] at he
  have mapEq :
      ((stageSet g s).toList.map fun v =>
        Gate.fanout (.inl (piv ι v)) (inPortsW g ι v) (piv_inl_not_mem_in g ι v)) =
      ((stageSet g s).toList.map (Scatter.gate src)).map (Gate.rename (ιL ι)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro v hv
    exact gateEq v (Finset.mem_toList.mp hv)
  let L₁ : Layer (Wires g) := ⟨(stageSet g s).toList.map (Scatter.gate src), by
    apply List.Pairwise.map _ _ (Finset.nodup_toList _)
    intro a b h
    exact Finset.disjoint_left.mpr fun _ ha hb =>
      h (Option.some.inj ((Scatter.covers src _ _ |>.mp ha).symm.trans ((Scatter.covers src _ _).mp hb)))⟩
  have localEq (φ : Ket (Wires g)) : run [L₁] φ = run [stars g s false] φ := by
    funext x
    rw [run_singleton, run_singleton]
    change sweep ((stageSet g s).toList.map (Scatter.gate src)) φ x =
      sweep (Scatter.layer src).gates φ x
    rw [Scatter.sweep_copies src _ (Finset.nodup_toList _), Scatter.layer_act]
    apply congrArg φ
    funext w
    cases w with
    | inl v => rfl
    | inr e =>
      by_cases h2 : (g.stage e.val.2).val = s
      · have mem : e.val.2 ∈ stageSet g s := by simp [stageSet, h2]
        simp [Scatter.toggle, Scatter.copyWord, src, h2, Option.filter, mem]
      · simp [Scatter.toggle, Scatter.copyWord, src, h2]
  have placed := RailDelay.run_renamed_eq (ιL ι) [L₁] [stars g s false] localEq ψ
  simpa only [List.map_cons, List.map_nil, run_singleton, Layer.rename, L₁, mapEq] using placed

omit [Fintype W] in
private theorem pivotLayer_renamed_gates (s : ℕ) (had : Bool) :
    ((pivotLayer g s had).rename (ιL ι)).gates =
      (stageSet g s).toList.map fun v => if had then .H (.inl (piv ι v)) else .T (.inl (piv ι v)) := by
  cases had <;>
    simp [pivotLayer, Pivots.singleLayer, Layer.rename, List.map_map, Function.comp_def, Gate.rename,
      stageSet, ιL, piv]

private theorem flatMap_singleton {α β : Type} (xs : List α) (f : α → β) :
    xs.flatMap (fun a => [f a]) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.flatMap_cons, ih]

/-- **Cut 2 exactness theorem**: the 5-layer overlapped front equals `copyLayer univ`
followed by the first 5 clocks of `Pivots.middle g`, on any ket `ψ : Ket (W ⊕ W)`. -/
theorem cut2Front_exact (ψ : Ket (W ⊕ W)) :
    run (cut2Front g ι) ψ =
      run (RailDelay.copyLayer Finset.univ :: (middleFront g).map (Layer.rename (ιL ι))) ψ := by
  let lhs : V → List (List (Gate (W ⊕ W))) := fun v =>
    [[.T (.inl (piv ι v)), .H (.inr (piv ι v))],
     [.H (.inl (piv ι v)), .fanout (.inr (piv ι v)) (outPortsW g ι v) (piv_inr_not_mem_out g ι v)],
     [.fanout (.inl (piv ι v)) (outPortsW g ι v) (piv_inl_not_mem_out g ι v)],
     [.cnot (.inr (piv ι v)) (.inl (piv ι v)) (by simp)],
     [.H (.inr (piv ι v))]]
  let rhs : V → List (List (Gate (W ⊕ W))) := fun v =>
    [[.cnot (.inl (piv ι v)) (.inr (piv ι v)) (by simp)],
     [.T (.inl (piv ι v))],
     [.H (.inl (piv ι v))],
     [.fanout (.inl (piv ι v)) (outPortsW g ι v) (piv_inl_not_mem_out g ι v)]]
  have hL : ∀ v, ∀ gs ∈ lhs v, ∀ f ∈ gs, f.support ⊆ siteSuppOut g ι v := by
    intro v gs hgs f hf
    simp only [lhs, List.mem_cons, List.not_mem_nil, or_false] at hgs
    rcases hgs with rfl | rfl | rfl | rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp [Gate.support, siteSuppOut]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · simp [Gate.support, siteSuppOut]
      · intro x hx; simp only [Gate.support, Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · simp [siteSuppOut]
        · simp [siteSuppOut, hx]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      subst hf
      intro x hx; simp only [Gate.support, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · simp [siteSuppOut]
      · simp [siteSuppOut, hx]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      subst hf; simp [Gate.support, siteSuppOut, Finset.insert_subset_iff]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      subst hf; simp [Gate.support, siteSuppOut]
  have hR : ∀ v, ∀ gs ∈ rhs v, ∀ f ∈ gs, f.support ⊆ siteSuppOut g ι v := by
    intro v gs hgs f hf
    simp only [rhs, List.mem_cons, List.not_mem_nil, or_false] at hgs
    rcases hgs with rfl | rfl | rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; subst hf; simp [Gate.support, siteSuppOut]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; subst hf; simp [Gate.support, siteSuppOut]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; subst hf; simp [Gate.support, siteSuppOut]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; subst hf
      intro x hx; simp only [Gate.support, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · simp [siteSuppOut]
      · simp [siteSuppOut, hx]
  have siteEq (v : V) (φ : Ket (W ⊕ W)) : evalProg (lhs v) φ = evalProg (rhs v) φ := by
    dsimp only [lhs, rhs]
    exact cut2_one_exact (Sum.inl (piv ι v)) (Sum.inr (piv ι v)) (by simp) (outPortsW g ι v)
      (piv_inl_not_mem_out g ι v) (piv_inr_not_mem_out g ι v) φ
  have multi := parallel_site_programs_eq (siteSuppOut g ι) (siteSuppOut_disjoint g ι) 5 4 lhs rhs
    hL hR (fun _ => rfl) (fun _ => rfl) siteEq (stageSet g 0).toList (Finset.nodup_toList _)
    (sweep (RailDelay.copyLayer (stageW g ι 0)ᶜ).gates ψ)
  have r5 : List.range 5 = [0, 1, 2, 3, 4] := rfl
  have r4 : List.range 4 = [0, 1, 2, 3] := rfl
  have gl0 (v : V) : (lhs v).getD 0 [] = [.T (.inl (piv ι v)), .H (.inr (piv ι v))] := rfl
  have gl1 (v : V) : (lhs v).getD 1 [] =
      [.H (.inl (piv ι v)), .fanout (.inr (piv ι v)) (outPortsW g ι v) (piv_inr_not_mem_out g ι v)] := rfl
  have gl2 (v : V) : (lhs v).getD 2 [] =
      [.fanout (.inl (piv ι v)) (outPortsW g ι v) (piv_inl_not_mem_out g ι v)] := rfl
  have gl3 (v : V) : (lhs v).getD 3 [] = [.cnot (.inr (piv ι v)) (.inl (piv ι v)) (by simp)] := rfl
  have gl4 (v : V) : (lhs v).getD 4 [] = [.H (.inr (piv ι v))] := rfl
  have gr0 (v : V) : (rhs v).getD 0 [] = [.cnot (.inl (piv ι v)) (.inr (piv ι v)) (by simp)] := rfl
  have gr1 (v : V) : (rhs v).getD 1 [] = [.T (.inl (piv ι v))] := rfl
  have gr2 (v : V) : (rhs v).getD 2 [] = [.H (.inl (piv ι v))] := rfl
  have gr3 (v : V) : (rhs v).getD 3 [] =
      [.fanout (.inl (piv ι v)) (outPortsW g ι v) (piv_inl_not_mem_out g ι v)] := rfl
  rw [r5, r4] at multi
  simp only [List.map_cons, List.map_nil, evalProg_cons, evalProg_nil,
    gl0, gl1, gl2, gl3, gl4, gr0, gr1, gr2, gr3, flatMap_singleton] at multi
  rw [sweep_stars_out_stage g ι 0, sweep_stars_out_stage g ι 0, sweep_copy_stage g ι 0] at multi
  have hT : ((stageSet g 0).toList.map fun v => Gate.T (.inl (piv ι v))) =
      ((pivotLayer g 0 false).rename (ιL ι)).gates := by
    simpa using (pivotLayer_renamed_gates g ι 0 false).symm
  have hH : ((stageSet g 0).toList.map fun v => Gate.H (.inl (piv ι v))) =
      ((pivotLayer g 0 true).rename (ιL ι)).gates := by
    simpa using (pivotLayer_renamed_gates g ι 0 true).symm
  rw [hT, hH] at multi
  have commPortH (φ : Ket (W ⊕ W)) :
      sweep (stageRightHLayer g ι 0).gates (sweep ((portH g 1).rename (ιL ι)).gates φ) =
        sweep ((portH g 1).rename (ιL ι)).gates (sweep (stageRightHLayer g ι 0).gates φ) :=
    sweep_disjoint_comm _ _ (fun f hf h hh =>
      (inl_layer_disjoint_rightH g ι (portH g 1) 0 h hh f hf).symm) φ
  have commStars1 (φ : Ket (W ⊕ W)) :
      sweep (stageRightHLayer g ι 0).gates (sweep ((stars g 1 false).rename (ιL ι)).gates φ) =
        sweep ((stars g 1 false).rename (ιL ι)).gates (sweep (stageRightHLayer g ι 0).gates φ) :=
    sweep_disjoint_comm _ _ (fun f hf h hh =>
      (inl_layer_disjoint_rightH g ι (stars g 1 false) 0 h hh f hf).symm) φ
  have copyCombine :
      sweep (RailDelay.copyLayer (stageW g ι 0)).gates
        (sweep (RailDelay.copyLayer (stageW g ι 0)ᶜ).gates ψ) =
      sweep (RailDelay.copyLayer Finset.univ).gates ψ := by
    funext x
    simp only [RailDelay.copy_action, Function.comp_apply]
    apply congrArg ψ
    funext w
    cases w with
    | inl a => rfl
    | inr a => by_cases ha : a ∈ stageW g ι 0 <;> simp [RailDelay.copyWord, ha]
  simp only [cut2Front, middleFront, List.map_cons, List.map_nil, run_cons, run_nil,
    mergeLayers_sweep]
  rw [commStars1, commPortH]
  dsimp only [stageRightHLayer, stageRevCnotLayer, stageHFanOutLayer, stageTHLayer]
  rw [multi, copyCombine]

/-- **Cut 3 exactness theorem**: the 5-layer overlapped back equals the last 5
clocks of `Pivots.middle g` followed by `copyLayer univ`, on any ket `ψ : Ket (W ⊕ W)`. -/
theorem cut3Back_exact (ψ : Ket (W ⊕ W)) :
    run (cut3Back g ι) ψ =
      run ((middleBack g).map (Layer.rename (ιL ι)) ++ [RailDelay.copyLayer Finset.univ]) ψ := by
  let lhs : V → List (List (Gate (W ⊕ W))) := fun v =>
    [[.H (.inr (piv ι v))],
     [.cnot (.inr (piv ι v)) (.inl (piv ι v)) (by simp)],
     [.fanout (.inl (piv ι v)) (inPortsW g ι v) (piv_inl_not_mem_in g ι v)],
     [.H (.inl (piv ι v)), .fanout (.inr (piv ι v)) (inPortsW g ι v) (piv_inr_not_mem_in g ι v)],
     [.T (.inl (piv ι v)), .H (.inr (piv ι v))]]
  let rhs : V → List (List (Gate (W ⊕ W))) := fun v =>
    [[.fanout (.inl (piv ι v)) (inPortsW g ι v) (piv_inl_not_mem_in g ι v)],
     [.H (.inl (piv ι v))],
     [.T (.inl (piv ι v))],
     [.cnot (.inl (piv ι v)) (.inr (piv ι v)) (by simp)]]
  have hL : ∀ v, ∀ gs ∈ lhs v, ∀ f ∈ gs, f.support ⊆ siteSuppIn g ι v := by
    intro v gs hgs f hf
    simp only [lhs, List.mem_cons, List.not_mem_nil, or_false] at hgs
    rcases hgs with rfl | rfl | rfl | rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; subst hf; simp [Gate.support, siteSuppIn]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; subst hf; simp [Gate.support, siteSuppIn, Finset.insert_subset_iff]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; subst hf
      intro x hx; simp only [Gate.support, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · simp [siteSuppIn]
      · simp [siteSuppIn, hx]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · simp [Gate.support, siteSuppIn]
      · intro x hx; simp only [Gate.support, Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · simp [siteSuppIn]
        · simp [siteSuppIn, hx]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp [Gate.support, siteSuppIn]
  have hR : ∀ v, ∀ gs ∈ rhs v, ∀ f ∈ gs, f.support ⊆ siteSuppIn g ι v := by
    intro v gs hgs f hf
    simp only [rhs, List.mem_cons, List.not_mem_nil, or_false] at hgs
    rcases hgs with rfl | rfl | rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; subst hf
      intro x hx; simp only [Gate.support, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · simp [siteSuppIn]
      · simp [siteSuppIn, hx]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; subst hf; simp [Gate.support, siteSuppIn]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; subst hf; simp [Gate.support, siteSuppIn]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; subst hf; simp [Gate.support, siteSuppIn]
  have siteEq (v : V) (φ : Ket (W ⊕ W)) : evalProg (lhs v) φ = evalProg (rhs v) φ := by
    dsimp only [lhs, rhs]
    exact cut3_one_exact (Sum.inl (piv ι v)) (Sum.inr (piv ι v)) (by simp) (inPortsW g ι v)
      (piv_inl_not_mem_in g ι v) (piv_inr_not_mem_in g ι v) φ
  let φ₀ := sweep ((portH g q).rename (ιL ι)).gates
    (sweep ((stars g (q - 1) true).rename (ιL ι)).gates ψ)
  have multi := parallel_site_programs_eq (siteSuppIn g ι) (siteSuppIn_disjoint g ι) 5 4 lhs rhs
    hL hR (fun _ => rfl) (fun _ => rfl) siteEq (stageSet g q).toList (Finset.nodup_toList _) φ₀
  have r5 : List.range 5 = [0, 1, 2, 3, 4] := rfl
  have r4 : List.range 4 = [0, 1, 2, 3] := rfl
  have gl0 (v : V) : (lhs v).getD 0 [] = [.H (.inr (piv ι v))] := rfl
  have gl1 (v : V) : (lhs v).getD 1 [] = [.cnot (.inr (piv ι v)) (.inl (piv ι v)) (by simp)] := rfl
  have gl2 (v : V) : (lhs v).getD 2 [] =
      [.fanout (.inl (piv ι v)) (inPortsW g ι v) (piv_inl_not_mem_in g ι v)] := rfl
  have gl3 (v : V) : (lhs v).getD 3 [] =
      [.H (.inl (piv ι v)), .fanout (.inr (piv ι v)) (inPortsW g ι v) (piv_inr_not_mem_in g ι v)] := rfl
  have gl4 (v : V) : (lhs v).getD 4 [] = [.T (.inl (piv ι v)), .H (.inr (piv ι v))] := rfl
  have gr0 (v : V) : (rhs v).getD 0 [] =
      [.fanout (.inl (piv ι v)) (inPortsW g ι v) (piv_inl_not_mem_in g ι v)] := rfl
  have gr1 (v : V) : (rhs v).getD 1 [] = [.H (.inl (piv ι v))] := rfl
  have gr2 (v : V) : (rhs v).getD 2 [] = [.T (.inl (piv ι v))] := rfl
  have gr3 (v : V) : (rhs v).getD 3 [] = [.cnot (.inl (piv ι v)) (.inr (piv ι v)) (by simp)] := rfl
  rw [r5, r4] at multi
  simp only [List.map_cons, List.map_nil, evalProg_cons, evalProg_nil,
    gl0, gl1, gl2, gl3, gl4, gr0, gr1, gr2, gr3, flatMap_singleton] at multi
  rw [sweep_stars_in_stage g ι q, sweep_stars_in_stage g ι q, sweep_copy_stage g ι q] at multi
  have hT : ((stageSet g q).toList.map fun v => Gate.T (.inl (piv ι v))) =
      ((pivotLayer g q false).rename (ιL ι)).gates := by
    simpa using (pivotLayer_renamed_gates g ι q false).symm
  have hH : ((stageSet g q).toList.map fun v => Gate.H (.inl (piv ι v))) =
      ((pivotLayer g q true).rename (ιL ι)).gates := by
    simpa using (pivotLayer_renamed_gates g ι q true).symm
  rw [hT, hH] at multi
  have commPortH (φ : Ket (W ⊕ W)) :
      sweep ((portH g q).rename (ιL ι)).gates (sweep (stageRightHLayer g ι q).gates φ) =
        sweep (stageRightHLayer g ι q).gates (sweep ((portH g q).rename (ιL ι)).gates φ) :=
    sweep_disjoint_comm _ _ (inl_layer_disjoint_rightH g ι (portH g q) q) φ
  have copyCombine (φ : Ket (W ⊕ W)) :
      sweep (RailDelay.copyLayer (stageW g ι q)ᶜ).gates
        (sweep (RailDelay.copyLayer (stageW g ι q)).gates φ) =
      sweep (RailDelay.copyLayer Finset.univ).gates φ := by
    funext x
    simp only [RailDelay.copy_action, Function.comp_apply]
    apply congrArg φ
    funext w
    cases w with
    | inl a => rfl
    | inr a => by_cases ha : a ∈ stageW g ι q <;> simp [RailDelay.copyWord, ha]
  simp only [cut3Back, middleBack, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    run_cons, run_nil, mergeLayers_sweep]
  rw [commPortH]
  dsimp only [stageRightHLayer, stageRevCnotLayer, stageHFanInLayer, stageTHLayer]
  rw [multi, copyCombine]

end GraphCuts

/-! ## Extracting the underlying pivot graph embedding from `NamedClocks.middlePivot` -/

section NamedClocksEmbed

variable {A : Type} [Fintype A] [DecidableEq A] {q : ℕ} (c : NamedClocks A (q + 1))

def namedPivotEmbed : Wires c.number.normalize.graph ↪ A ⊕ c.Workspace :=
  ((Function.Embedding.inl.trans (jointLayout c.number.normalize.graph).toEmbedding).trans
    c.number.normalize.layout.toEmbedding).trans c.restoreNames.toEmbedding

theorem named_middlePivot_eq :
    c.middlePivot = (Pivots.middle c.number.normalize.graph).map (Layer.rename (namedPivotEmbed c)) := by
  have pad {X Y : Type} [DecidableEq X] [DecidableEq Y] (p : Program X) :
      parallel p ([] : Program Y) = p.map (Layer.rename Function.Embedding.inl) := by
    have layerEq (l : Layer X) :
        parallelLayer l (idle : Layer Y) = l.rename Function.Embedding.inl := by
      apply layer_eq
      simp [parallelLayer, idle, Layer.rename]
    cases p with
    | nil => rfl
    | cons l p =>
      simp only [parallel, List.map_cons, layerEq]
  simp only [NamedClocks.middlePivot, ClockedSource.bodyFlat, ClockedSource.body, place, pad,
    List.map_map]
  apply List.map_congr_left
  intro l _
  simp only [Function.comp_apply, rename_layer_trans, namedPivotEmbed]

end NamedClocksEmbed

end
end DepthReduction.Efficient.PivotRelayOverlap

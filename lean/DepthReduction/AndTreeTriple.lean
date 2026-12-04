module

public import DepthReduction.AndTree

/-! A sign on three products needs only one CCZ after computing the products. -/

@[expose] public section

namespace DepthReduction.Circuit.AndTree
open NativeBank

variable {α : Type*}

structure Triple (α : Type*) where
  first : AndTree α
  second : AndTree α
  third : AndTree α

namespace Triple

/-- Distribute the remaining literals so the three trees differ in size
by at most two, with each tree nonempty. -/
def ofList (a b c : α) (t : List α) : Triple α :=
  let p := (t.length+2)/3
  ⟨AndTree.ofList a (t.take p), AndTree.ofList b ((t.drop p).take p),
    AndTree.ofList c ((t.drop p).drop p)⟩

abbrev Wires (s : Triple α) := (s.first.Wires ⊕ s.second.Wires) ⊕ s.third.Wires

def origin (s : Triple α) : s.Wires → Option α :=
  Sum.elim (Sum.elim s.first.origin s.second.origin) s.third.origin

def loaded (x : α → Bool) (s : Triple α) : s.Wires → Bool :=
  fun i => ((s.origin i).map x).getD false

private theorem loaded_eq (x : α → Bool) (s : Triple α) :
    s.loaded x = Sum.elim (Sum.elim (s.first.loaded x) (s.second.loaded x)) (s.third.loaded x) := by
  funext i
  rcases i with (i|i)|i <;> rfl

def all (s : Triple α) (x : α → Bool) := s.first.all x && s.second.all x && s.third.all x

theorem all_ofList (a b c : α) (t : List α) (x : α → Bool) :
    (ofList a b c t).all x = (a :: b :: c :: t).all x := by
  simp only [all, ofList, AndTree.all_ofList, List.all_cons]
  let p := (t.length+2)/3
  change ((x a && (t.take p).all x) && (x b && ((t.drop p).take p).all x) &&
    (x c && ((t.drop p).drop p).all x)) = _
  have parts := congrArg (fun v : List α => v.all x) (List.take_append_drop p (t.drop p))
  simp only [List.all_append] at parts
  have merged := congrArg (fun v : List α => v.all x) (List.take_append_drop p t)
  simp only [List.all_append] at merged
  calc
    _ = (x a && (x b && (x c && ((t.take p).all x &&
        (((t.drop p).take p).all x && ((t.drop p).drop p).all x))))) := by ac_rfl
    _ = _ := by rw [parts,merged]

def rootSign (s : Triple α) : Program s.Wires :=
  cczLayers (.inl (.inl s.first.root)) (.inl (.inr s.second.root)) (.inr s.third.root)
    (by simp) (by simp) (by simp)

def sign (s : Triple α) : Program s.Wires :=
  parallel (parallel s.first.up s.second.up) s.third.up ++ rootSign s ++
    parallel (parallel s.first.down s.second.down) s.third.down

private theorem rootSign_basis (s : Triple α) (x : α → Bool) :
    let v := Sum.elim (Sum.elim (s.first.raised x) (s.second.raised x)) (s.third.raised x)
    run (rootSign s) (basis v) = Slots.phase (s.all x) • basis v := by
  dsimp only
  funext y
  rw [rootSign, cczLayers_act]
  by_cases h : y = Sum.elim (Sum.elim (s.first.raised x) (s.second.raised x)) (s.third.raised x)
  · subst y
    simp [basis, all, raised_root]
  · simp [basis, h]

theorem sign_basis (s : Triple α) (x : α → Bool) :
    run s.sign (basis (s.loaded x)) = Slots.phase (s.all x) • basis (s.loaded x) := by
  rw [sign, run_append, run_append, loaded_eq, tensor_basis, tensor_basis, parallel_run,
    parallel_run, up_basis, up_basis, up_basis, ← tensor_basis, ← tensor_basis,
    rootSign_basis, ← linearRun_apply, map_smul, linearRun_apply, tensor_basis, tensor_basis,
    parallel_run, parallel_run, down_basis, down_basis, down_basis, ← tensor_basis, ← tensor_basis]

theorem depth_sign (s : Triple α) :
    depth s.sign = 2 * (toffoliDepth * max (max s.first.height s.second.height) s.third.height) + 9 := by
  have upDepth : depth (parallel (parallel s.first.up s.second.up) s.third.up) =
      toffoliDepth * max (max s.first.height s.second.height) s.third.height := by
    simp only [parallel_depth, depth_up, Nat.mul_max_mul_left]
  have downDepth : depth (parallel (parallel s.first.down s.second.down) s.third.down) =
      toffoliDepth * max (max s.first.height s.second.height) s.third.height := by
    simp only [parallel_depth, depth_down, Nat.mul_max_mul_left]
  have rootDepth : depth (rootSign s) = 9 := cczLayers_depth ..
  have append (p q : Program s.Wires) : depth (p ++ q) = depth p + depth q := List.length_append
  rw [sign, append, append, upDepth, rootDepth, downDepth]
  omega

theorem height_ofList (a b c : α) (t : List α) :
    max (max (ofList a b c t).first.height (ofList a b c t).second.height) (ofList a b c t).third.height ≤
      Nat.clog 2 (1 + (t.length+2)/3) := by
  have h (p : α) (v : List α) (hv : v.length ≤ (t.length+2)/3) :
      (AndTree.ofList p v).height ≤ Nat.clog 2 (1 + (t.length+2)/3) := by
    apply (height_le _ (balanced_ofList _ _)).trans
    rw [size_ofList]
    apply Nat.clog_mono_right 2
    omega
  simp only [ofList]
  exact max_le (max_le (h _ _ (by simp)) (h _ _ (by simp))) (h _ _ (by simp; omega))

/-- Arity at most twelve requires at most two Toffoli levels on either
side of the CCZ. -/
theorem depth_small (a b c : α) (t : List α) (h : t.length ≤ 9) :
    depth (ofList a b c t).sign ≤ 49 := by
  have small : 1 + (t.length+2)/3 ≤ 2^2 := by omega
  have dep := (height_ofList a b c t).trans (Nat.clog_le_of_le_pow small)
  rw [depth_sign]
  unfold toffoliDepth
  omega

theorem width_ofList (a b c : α) (t : List α) :
    Fintype.card (ofList a b c t).Wires + 3 = 2 * (t.length+3) := by
  have sz (p : α) (v : List α) := card_wires (AndTree.ofList p v)
  let k := (t.length+2)/3
  have first := sz a (t.take k)
  have second := sz b ((t.drop k).take k)
  have third := sz c ((t.drop k).drop k)
  simp only [size_ofList, List.length_take, List.length_drop] at first second third
  change Fintype.card (((AndTree.ofList a (t.take k)).Wires ⊕
    (AndTree.ofList b ((t.drop k).take k)).Wires) ⊕ (AndTree.ofList c ((t.drop k).drop k)).Wires) + 3 = _
  rw [Fintype.card_sum, Fintype.card_sum]
  omega

end Triple
end DepthReduction.Circuit.AndTree

module

public import DepthReduction.SeedConnections
public import DepthReduction.Spectator

/-! # Spatial matrix entries of the seed graph and interclock connections

Each Bell connection sums only over the old live word. Each initial
graph-basis program sums only over the input bits on the B endpoints of
the station graph. All other, possibly entangled, coordinates are fixed.
-/

@[expose] public section
namespace DepthReduction.Seed.Native.Spatial
open Circuit NativeBank Slots

noncomputable def overwrite {A B : Type} (e : A ↪ B) (y : B → Bool) (x : A → Bool) : B → Bool :=
  Sum.elim x (fun q : Outside e => y q.val) ∘ (complete e).symm

theorem overwrite_at {A B : Type} (e : A ↪ B) (y : B → Bool) (x : A → Bool) (i : A) :
    overwrite e y x (e i) = x i := by
  change Sum.elim _ _ ((complete e).symm (complete e (.inl i))) = _
  rw [Equiv.symm_apply_apply]; rfl

theorem overwrite_else {A B : Type} (e : A ↪ B) (y : B → Bool) (x : A → Bool) (i : B) (h : i ∉ Set.range e) :
    overwrite e y x i = y i := by
  change Sum.elim _ _ ((complete e).symm (complete e (.inr ⟨i,h⟩))) = _
  rw [Equiv.symm_apply_apply]; rfl

theorem placed_slice {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype B]
    (e : A ↪ B) (p : Program A) (φ : Ket B) (y : B → Bool) :
    run (placed e p) φ y = run p (fun a => φ (overwrite e y a)) (y ∘ e) := by
  classical
  let f := complete e
  let joint : Ket (A ⊕ Outside e) := relabel f.symm φ
  have back : relabel f joint = φ := by
    funext x; change φ ((x ∘ f) ∘ f.symm) = φ x
    congr 1; funext q; simp
  have split : Sum.elim (y ∘ e) (fun b : Outside e => y b.val) = y ∘ f := by
    funext i; cases i <;> rfl
  calc run (placed e p) φ y = run (placed e p) (relabel f joint) y := by rw [back]
       _ = run (parallel p ([] : Program (Outside e))) joint (y ∘ f) := by
        rw [placed,rename_run]; rfl
       _ = _ := by
        rw [←split]
        exact congrFun (Spectator.parallel_slice p joint (fun b => y b.val)) (y ∘ e)

private theorem applyH (ψ : Ket (Fin n)) (y : Word n) :
    run [allH n] ψ y = ∑ a : Word n, (scale^n * character a y) * ψ a := by
  have exp : ψ = ∑ a, ψ a • basis a := by
    funext z; simp [basis,Finset.sum_apply,mul_ite]
  conv_lhs => rw [← linearRun_apply,exp,map_sum]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,linearRun_apply,run_singleton,hadamard_basis]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

private theorem bell_sum (ψ : Ket (Pair n)) (y : Pair n → Bool) :
    run (bellProgram id) ψ y =
      ∑ a : Word n, (scale^n * character a (y ∘ Sum.inl)) *
        ψ (Sum.elim a (fun q => xor (y (.inr q)) (a q))) := by
  let m := y ∘ Sum.inr
  let z := y ∘ Sum.inl
  have split : Sum.elim z m = y := by funext i; cases i <;> rfl
  rw [bellProgram,run_append,run_singleton]
  let g := sweep (Scatter.layer (some ∘ (id : Fin n → Fin n))).gates ψ
  change run (parallel [allH n] []) g y = _
  calc _ = run [allH n] (Spectator.slice g m) z := by
             rw [← split]; exact congrFun (Spectator.parallel_slice _ _ _) z
       _ = _ := by
             rw [applyH]; apply Finset.sum_congr rfl; intro a _
             change _ * sweep (Scatter.layer _).gates ψ (Sum.elim a m) = _
             rw [Scatter.layer_act]; rfl

def xorPerm (a : Word n) : Equiv.Perm (Word n) where
  toFun b i := xor (b i) (a i)
  invFun b i := xor (b i) (a i)
  left_inv b := by funext i; simp
  right_inv b := by funext i; simp

private theorem xor_character (a b c : Word n) :
    character (xorPerm b a) c = character a c * character b c := by
  simp only [character,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro i _
  change Slots.phase (xor (a i) (b i) && c i) = _
  cases a i <;> cases b i <;> cases c i <;> norm_num [Slots.phase]

private theorem graph_sum (ψ : Ket (Pair n)) (y : Pair n → Bool) :
    run (graphBasis n) ψ y = character (y ∘ Sum.inl) (y ∘ Sum.inr) *
      ∑ b : Word n, (scale^n * character b (y ∘ Sum.inr)) * ψ (Sum.elim (y ∘ Sum.inl) b) := by
  let a := y ∘ Sum.inl
  let z := y ∘ Sum.inr
  have sz : Sum.elim a z = y := by funext i; cases i <;> rfl
  rw [graphBasis,run_append,run_singleton]
  let g := sweep (copy (n := n)).gates ψ
  change run (parallel [] [allH n]) g y = _
  calc _ = run [allH n] (Spectator.rightSlice g a) z := by
             rw [← sz]; exact congrFun (Spectator.parallel_right_slice _ _ _) z
       _ = ∑ b : Word n, (scale^n * character b z) * ψ (Sum.elim a ((xorPerm a) b)) := by
             rw [applyH]; apply Finset.sum_congr rfl; intro b _
             change _ * sweep (Scatter.layer _).gates ψ (Sum.elim a b) = _
             rw [Scatter.layer_act]; rfl
       _ = _ := by
             rw [← Equiv.sum_comp (xorPerm a) (fun b => (scale^n * character b z) * ψ (Sum.elim a (xorPerm a b))),Finset.mul_sum]
             apply Finset.sum_congr rfl; intro b _
             have inv : xorPerm a (xorPerm a b) = b := (xorPerm a).left_inv b
             rw [xor_character,inv]; ring

section Indexed
variable {I B : Type} [DecidableEq I] [Fintype I] [DecidableEq B] [Fintype B]

def chi (a b : I → Bool) : ℂ := ∏ i, Slots.phase (a i && b i)

noncomputable def toWord := (Fintype.equivFin I).arrowCongr (Equiv.refl Bool)

omit [DecidableEq I] in
private theorem char_word (a b : I → Bool) :
    character (toWord a) (toWord b) = chi a b := by
  unfold character chi
  exact (Fintype.equivFin I).symm.prod_comp (fun i => Slots.phase (a i && b i))

omit [DecidableEq I] [Fintype B] in
private theorem overwrite_numbered (e : I ⊕ I ↪ B) (y : B → Bool) (a b : I → Bool) :
    overwrite (numbered e) y (Sum.elim (toWord a) (toWord b)) = overwrite e y (Sum.elim a b) := by
  classical
  funext w
  by_cases h : w ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    cases i with
    | inl q =>
      have atq : numbered e (.inl (Fintype.equivFin I q)) = e (.inl q) := by simp [numbered]
      rw [← atq,overwrite_at,atq,overwrite_at]; simp [toWord]
    | inr q =>
      have atq : numbered e (.inr (Fintype.equivFin I q)) = e (.inr q) := by simp [numbered]
      rw [← atq,overwrite_at,atq,overwrite_at]; simp [toWord]
  · rw [overwrite_else _ _ _ _ h,overwrite_else]
    exact fun ⟨i,hi⟩ => h ⟨_,hi⟩

theorem placed_bell (e : I ⊕ I ↪ B) (ψ : Ket B) (y : B → Bool) :
    run (placed (numbered e) (bellProgram id)) ψ y =
      ∑ a : I → Bool, (scale^(Fintype.card I) * chi a (fun i => y (e (.inl i)))) *
        ψ (overwrite e y (Sum.elim a (fun i => xor (y (e (.inr i))) (a i)))) := by
  rw [placed_slice,bell_sum,← (toWord (I := I)).sum_comp]
  apply Finset.sum_congr rfl; intro a _
  change (scale^_ * character (toWord a) (toWord (fun i => y (e (.inl i))))) * ψ
    (overwrite (numbered e) y (Sum.elim (toWord a) (toWord (fun i => xor (y (e (.inr i))) (a i))))) = _
  rw [char_word,overwrite_numbered]

theorem placed_graph (e : I ⊕ I ↪ B) (ψ : Ket B) (y : B → Bool) :
    run (placed (numbered e) (graphBasis _)) ψ y =
      chi (fun i => y (e (.inl i))) (fun i => y (e (.inr i))) *
        ∑ b : I → Bool, (scale^(Fintype.card I) * chi b (fun i => y (e (.inr i)))) *
          ψ (overwrite e y (Sum.elim (fun i => y (e (.inl i))) b)) := by
  rw [placed_slice,graph_sum,← (toWord (I := I)).sum_comp]
  change character (toWord (fun i => y (e (.inl i)))) (toWord (fun i => y (e (.inr i)))) * _ = _
  rw [char_word]
  apply congrArg (_ * ·)
  apply Finset.sum_congr rfl; intro b _
  change (scale^_ * character (toWord b) (toWord (fun i => y (e (.inr i))))) *
    ψ (overwrite (numbered e) y (Sum.elim (toWord (fun i => y (e (.inl i)))) (toWord b))) = _
  rw [char_word,overwrite_numbered]

end Indexed

theorem connected (p : Program (Fin n)) (ψ : Ket (Physical n p.length)) (y : Physical n p.length → Bool) :
    run (connect p) ψ y = ∑ a : Link p → Bool,
      (scale^(Fintype.card (Link p)) * chi a (fun i => y (upstream p i))) *
        ψ (overwrite (linkPorts p) y (Sum.elim a (fun i => xor (y (downstream p i)) (a i)))) :=
  placed_bell _ _ _

theorem graph_resource (p : Program (Fin n)) (y : Fresh n p.length → Bool) :
    resource p y =
      chi (fun i => y (stationPort p true i)) (fun i => y (stationPort p false i)) *
        ∑ b : GraphPair p → Bool, (scale^(Fintype.card (GraphPair p)) * chi b (fun i => y (stationPort p false i))) *
          state p (overwrite (graphPorts p) y (Sum.elim (fun i => y (stationPort p true i)) b)) := by
  rw [← prepareAll_exact,prepareAll,run_append,prepare_exact]
  exact placed_graph _ _ _

end DepthReduction.Seed.Native.Spatial

module

public import DepthReduction.NativeBlockBasis
public import DepthReduction.SlotSupport
public import DepthReduction.SignConnection

/-! # Native contraction of one physical subset matching

The intermediate word ranges over all computational assignments, even for
an input with one occupied wire. The even-port delta and the odd-port
Hadamard together with the actual B or ABA matching give a normalized Bell
bra on every emitted pair.
-/

@[expose] public section
namespace DepthReduction.Pairing.Preparation.SiteBellReadout
open Circuit NativeBellMatching Slots SiteCompiler SlotSupport
noncomputable section

def oddPorts (n : ℕ) := Finset.univ.filter fun j : Fin n => j.val%2 == 1

def atNat (x : Fin n → Bool) (j : ℕ) := if h : j < n then x ⟨j,h⟩ else false

@[simp] theorem atNat_val (x : Fin n → Bool) (j : Fin n) : atNat x j.val = x j := by simp [atNat,j.isLt]

def path (n : ℕ) (odd flip : Bool) (x : Fin n → Bool) (out : ℕ → Bool) : ℂ :=
  ∑ z, CutKernel.entries (oddPorts n) x z *
    (phase (PreparationGraph.bit (matching n odd flip) (atNat z)) * coefficient z (fun j => out j.val))

private def had (x y : Bool) := scale * phase (x && y)
private def delta (x y : Bool) : ℂ := if y=x then 1 else 0

private def term (a b μ ν : Bool) (u : Bool → Bool) :=
  (delta a (u false) * had b (u true)) * (phase (u false && u true) * (had (u false) ν * had (u true) μ))

private theorem one (a b μ ν : Bool) :
    (∑ u : Bool → Bool, term a b μ ν u) = Teleportation.bra μ ν a b := by
  rw [← (Equiv.boolArrowEquivProd Bool).symm.sum_comp, Fintype.sum_prod_type]
  cases a <;> cases b <;> cases μ <;> cases ν <;>
    norm_num [term,delta,had,Equiv.boolArrowEquivProd,Teleportation.bra,phase,←mul_assoc,scale_sq] <;> ring

private theorem phEdges (es : List (ℕ × ℕ)) (f : ℕ → Bool) :
    phase (PreparationGraph.bit es f) = (es.map fun e => phase (f e.1 && f e.2)).prod := by
  induction es with
  | nil => simp [PreparationGraph.bit,Junction.parity,phase]
  | cons e es ih =>
    change phase (xor (f e.1 && f e.2) (PreparationGraph.bit es f)) = phase _ * (es.map fun d => phase (f d.1 && f d.2)).prod
    rw [←ih]
    cases f e.1 && f e.2 <;> cases PreparationGraph.bit es f <;> norm_num [phase]

/-- Exact subset matrix entry on every binary input and every transcript. -/
theorem generated (m : ℕ) (odd flip : Bool) (x : Fin (2*m) → Bool) (out : ℕ → Bool) :
    path (2*m) odd flip x out =
    ((matching (2*m) odd flip).map fun p =>
      Teleportation.bra (out p.2) (out p.1) (atNat x p.1) (atNat x p.2)).prod := by
  classical
  let π := siteMatching m odd flip
  let E : (Fin m → Bool → Bool) ≃ (Fin (2*m) → Bool) :=
    (Equiv.curry (Fin m) Bool Bool).symm.trans (Equiv.arrowCongr π (Equiv.refl Bool))
  have transport (u : Fin m → Bool → Bool) (i : Fin m) (b : Bool) : E u (π (i,b)) = u i b := by
    change (fun p : Fin m × Bool => u p.1 p.2) (π.symm (π (i,b))) = _
    rw [Equiv.symm_apply_apply]
  have side (i : Fin m) : ((π (i,false)).val%2 == 1) = false ∧ ((π (i,true)).val%2 == 1) = true := by
    apply BlockBasis.matched_ports (m := m) (odd := odd) (flip := flip) (edge := ((π (i,false)).val,(π (i,true)).val))
    rw [← generated_pairs]
    exact List.mem_map.mpr ⟨i, by simp, rfl⟩
  have decompose (f : Fin (2*m) → ℂ) :
      ∏ j, f j = ∏ i, f (π (i,false)) * f (π (i,true)) := by
    rw [← π.prod_comp f,Fintype.prod_prod_type]
    simp [mul_comm]
  let contributions (i : Fin m) := term (x (π (i,false))) (x (π (i,true)))
    (out (π (i,true)).val) (out (π (i,false)).val)
  unfold path
  rw [← E.sum_comp]
  have edges (u : Fin m → Bool → Bool) : phase (PreparationGraph.bit (matching (2*m) odd flip) (atNat (E u))) =
      ∏ i, phase (u i false && u i true) := by
    rw [phEdges,←generated_pairs,List.map_map,←List.ofFn_eq_map,List.prod_ofFn]
    apply Finset.prod_congr rfl; intro i _
    change phase (atNat _ (π (i,false)).val && atNat _ (π (i,true)).val) = _
    rw [atNat_val,atNat_val,transport,transport]
  calc
    _ = ∑ u : Fin m → Bool → Bool, ∏ i, contributions i (u i) := by
      apply Finset.sum_congr rfl; intro u _
      rw [edges,CutKernel.entries,coefficient,decompose,decompose (fun j => scale * phase (E u j && out j.val))]
      simp only [←Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro i _
      simp only [oddPorts,Finset.mem_filter,Finset.mem_univ,true_and,(side i).1,(side i).2,ite_true,ite_false,
        Bool.false_eq_true,transport]
      rfl
    _ = ∏ i, ∑ u, contributions i u := (Fintype.prod_sum _).symm
    _ = _ := by
      rw [←generated_pairs,List.map_map,←List.ofFn_eq_map,List.prod_ofFn]
      apply Finset.prod_congr rfl; intro i _
      simpa only [Function.comp_apply,atNat_val] using one (x (π (i,false))) (x (π (i,true))) (out (π (i,true)).val) (out (π (i,false)).val)

/-- All registered positions of a positive-arity sign site, including the
choice of conjugate matching made by its emitted incoming-flip bit. -/
theorem left_one_hot (l : Left α (k+1)) (v : α → Bool) (mask : LiveMask (k+1)) (q : ZMod (2^(k+1))) :
    let sub := maskPositions (k+1) mask.val
    path (2^(k+1)) (sub.length%2 == 1) (l.subsetFlip sub v)
      (fun j => decide ((j.val : ZMod (2^(k+1))) = q)) (fun j => v (l.bell sub j)) =
      Catalyst.SignResource.rawLeft l v mask q := by
  intro sub
  let odd := sub.length%2 == 1
  let flip := l.subsetFlip sub v
  let out := fun j => v (l.bell sub j)
  have hot (n m : ℕ) (h : n=2*m) (q : ZMod n) :
      path n odd flip (fun j => decide ((j.val : ZMod n)=q)) out =
        matchingBra (matching n odd flip) (fun p => out p.2) (fun p => out p.1) q := by
    subst n
    rw [generated,matchingBra]
    apply congrArg List.prod
    apply List.map_congr_left; intro p hp
    rw [← generated_pairs] at hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    simp only [atNat_val]
  exact hot _ _ (pow_succ' 2 k) q

end
end DepthReduction.Pairing.Preparation.SiteBellReadout

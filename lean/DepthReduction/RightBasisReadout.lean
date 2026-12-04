module

public import DepthReduction.RightBasisSupport
public import DepthReduction.RightPreparedLinks

/-! # Contract the actual post-copy basis layer against a right-site row -/

@[expose] public section
namespace DepthReduction.Pairing.Preparation.SiteReadout.Right
open Circuit NativeBank Slots SlotSupport
open Seed.Native.Spatial (complete Outside)
noncomputable section
variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A))
    (uniq : ((ls++rs).map OldSite.id).Nodup) (i : Fin rs.length)

abbrev signPort := signPorts cut ls rs (.inr i)
abbrev OtherSign := Outside (signPort cut ls rs i)

private def splitWord {T W : Type} [DecidableEq W] [DecidableEq T] (e : T ↪ W) :
    (T → Bool) × (Outside e → Bool) ≃ (W → Bool) where
  toFun u := Sum.elim u.1 u.2 ∘ (complete e).symm
  invFun z := (z ∘ e,fun q => z q.val)
  left_inv u := by
    apply Prod.ext
    · funext q
      change Sum.elim _ _ ((complete e).symm (complete e (.inl q))) = _
      rw [Equiv.symm_apply_apply]; rfl
    · funext q
      change Sum.elim _ _ ((complete e).symm (complete e (.inr q))) = _
      rw [Equiv.symm_apply_apply]; rfl
  right_inv z := by
    funext q; obtain ⟨y,rfl⟩ := (complete e).surjective q
    dsimp only [Function.comp_apply]; rw [Equiv.symm_apply_apply]; cases y <;> rfl

private theorem splitAt {T W : Type} [DecidableEq W] [DecidableEq T] (e : T ↪ W)
    (s : T → Bool) (t : Outside e → Bool) :
    splitWord e (s,t) ∘ e = s ∧ (fun q : Outside e => splitWord e (s,t) q.val) = t :=
  ⟨congrArg Prod.fst ((splitWord e).left_inv (s,t)),congrArg Prod.snd ((splitWord e).left_inv (s,t))⟩

include uniq in
theorem basis_split (x y : Ports cut ls rs i → Bool) :
    basisKernel cut ls rs false (.inr i) x y = CutKernel.entries (signPre (rs.get i))
      (x ∘ signPort cut ls rs i) (y ∘ signPort cut ls rs i) *
        basis (fun q : OtherSign cut ls rs i => x q.val) (fun q => y q.val) := by
  classical
  let e : SignPorts (rs.get i).axes.length ↪ Ports cut ls rs i := signPort cut ls rs i
  let _ : Fintype (Outside e) := Fintype.ofFinite _
  let factor (q : Ports cut ls rs i) : ℂ := if q.val ∈ BlockBasis.ports cut ls rs false then scale * phase (x q && y q)
    else if y q = x q then 1 else 0
  change (∏ q, factor q) = _
  rw [←(complete e).prod_comp factor,Fintype.prod_sum_type]
  apply congrArg₂ (· * ·)
  · unfold CutKernel.entries; apply Finset.prod_congr rfl; intro t _
    have same : (e t).val ∈ BlockBasis.ports cut ls rs false ↔ t ∈ signPre (rs.get i) := by
      rw [BlockBasis.mem_ports]
      change (BlockBasis.select false (paperName cut ls rs (signPorts cut ls rs (.inr i) t).val) = true) ↔ _
      rw [signPorts_name cut ls rs (.inr i) t]; simp only [signPre,Finset.mem_filter,Finset.mem_univ,true_and]; rfl
    change (if (e t).val ∈ _ then _ else _) = _
    simp only [same]; rfl
  · have off (q : Outside e) : q.val.val ∉ BlockBasis.ports cut ls rs false :=
      fun yes => q.property (basis_selected cut ls rs uniq i q.val yes)
    change (∏ q : Outside e, factor q.val) = _
    simp only [factor,off,ite_false]
    let a := fun q : Outside e => x q.val
    let b := fun q : Outside e => y q.val
    change (∏ q, if b q = a q then (1 : ℂ) else 0) = basis a b
    by_cases h : b=a
    · simp [h,basis]
    · obtain ⟨q,ne⟩ : ∃ q, b q ≠ a q := not_forall.mp (fun he => h (funext he))
      rw [basis,ite_eq_right h]
      apply Finset.prod_eq_zero (Finset.mem_univ q); simp [ne]

variable (unique : (rs.map OldSite.id).Nodup) (v out : Wire → Bool)

def otherRow (z : Ports cut ls rs i → Bool) :=
  (∏ j : Job cut ls rs i, routeRow cut ls rs i j (Adaptive.record v out)
    (fun p => z (pathPort cut ls rs i unique ⟨j,p⟩))) *
  coefficient (fun p : Remainder cut ls rs i unique => z p.val) (fun p => out (paperName cut ls rs p.val.val))

private theorem other_agree (x y : Ports cut ls rs i → Bool)
    (h : ∀ q : OtherSign cut ls rs i, x q.val = y q.val) :
    otherRow cut ls rs i unique v out x = otherRow cut ls rs i unique v out y := by
  have away (q : Paths cut ls rs i) : pathPort cut ls rs i unique q ∉ Set.range (signPort cut ls rs i) := by
    rintro ⟨p,h⟩
    have overlap : (sectors cut ls rs i unique) (.inl p) = (sectors cut ls rs i unique) (.inr q) := h
    cases (sectors cut ls rs i unique).injective overlap
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl; intro j _
    apply congrArg (routeRow cut ls rs i j _); funext p
    exact h ⟨_,away ⟨j,p⟩⟩
  · apply congrArg (coefficient · _); funext p
    apply h ⟨p.val,?_⟩
    rintro ⟨t,eq⟩; exact p.property ⟨.inl t,eq⟩

include uniq in
/-- The complete measured right-site column from the actual post-copy input.
The routed and unused coordinates take their input values; all odd hot
coordinates have been integrated in the native Bell columns. -/
theorem basis_row (x : Ports cut ls rs i → Bool) :
    let s := rs.get i
    let word := x ∘ signPort cut ls rs i
    (∑ z, row cut ls rs v out (.inr i) z * basisKernel cut ls rs false (.inr i) x z) =
      (∑ z, signRow cut ls rs i out z * CutKernel.entries (signPre s) word z) *
        otherRow cut ls rs i unique v out x := by
  classical
  intro s word
  let e : SignPorts (rs.get i).axes.length ↪ Ports cut ls rs i := signPort cut ls rs i
  let _ : Fintype (Outside e) := Fintype.ofFinite _
  let _ : Fintype (Outside e → Bool) := Fintype.ofFinite _
  let x' (q : Outside e) := x q.val
  let weight (a : SignPorts s.axes.length → Bool) := signRow cut ls rs i out a * CutKernel.entries (signPre s) word a
  refine ((splitWord e).sum_comp _).symm.trans ?_
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a _
  have slice (t : Outside e → Bool) :
      row cut ls rs v out (.inr i) (splitWord e (a,t)) * basisKernel cut ls rs false (.inr i) x (splitWord e (a,t)) =
      if t=x' then weight a * otherRow cut ls rs i unique v out x else 0 := by
    have eq := splitAt e a t
    have rowEq :
        row cut ls rs v out (.inr i) (splitWord e (a,t)) = signRow cut ls rs i out a *
          otherRow cut ls rs i unique v out (splitWord e (a,t)) := by
      calc
        _ = signRow cut ls rs i out ((splitWord e (a,t)) ∘ e) *
            otherRow cut ls rs i unique v out (splitWord e (a,t)) := by
          rw [partition cut ls rs i unique]; exact mul_assoc ..
        _ = _ := by rw [eq.1]
    rw [rowEq,basis_split cut ls rs uniq]
    change (_ * _) * (CutKernel.entries _ word (splitWord e (a,t) ∘ e) * basis x' (fun q : Outside e => splitWord e (a,t) q.val)) = _
    erw [eq.1,eq.2]
    by_cases same : t=x'
    · subst t
      have indep := other_agree cut ls rs i unique v out (splitWord e (a,x')) x (fun q => congrFun eq.2 q)
      simp only [indep,basis,ite_true,mul_one,weight,s]; ring_nf; congr!
    · simp [same,basis]
  simp only [slice,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl

end
end DepthReduction.Pairing.Preparation.SiteReadout.Right

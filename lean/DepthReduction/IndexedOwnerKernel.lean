module

public import DepthReduction.SiteProbeProduct

/-! # Actual right-owned program families, including the complement delta -/

@[expose] public section
namespace DepthReduction.Circuit.OwnerKernels
open NativeBank FamilyPreparation
noncomputable section

private theorem bundle_onto (W : G → Type) (gs : List G) (j : G) (hj : j ∈ gs) (w : W j) :
    ∃ p : Bundle W gs, index W gs p = ⟨j,w⟩ := by
  induction gs with
  | nil => contradiction
  | cons g gs ih =>
    rcases List.mem_cons.mp hj with rfl|later
    · exact ⟨.inl w,rfl⟩
    · obtain ⟨p,hp⟩ := ih later; exact ⟨.inr p,hp⟩

variable {L R B : Type} [Fintype L] [Fintype R] [DecidableEq R] [DecidableEq L] [DecidableEq B]
variable (F : L ⊕ R → Type) [∀ o, DecidableEq (F o)] [∀ o, Fintype (F o)] (e : ((o : L ⊕ R) × F o) ≃ B)
variable (J : R → Type) [∀ t, Fintype (J t)] [∀ t, DecidableEq (J t)]
variable (W : ((r : R) × J r) → Type) [∀ t, DecidableEq (W t)]
variable (addr : ((j : (r : R) × J r) × W j) ↪ B) (prog : (j : (r : R) × J r) → Program (W j))
variable (loc : (r : R) → ((j : J r) × W ⟨r,j⟩) ↪ F (.inr r))

omit [Fintype L] [DecidableEq B] [∀ o, DecidableEq (F o)] in
open scoped Classical in
/-- At one right site the physical family is the product of its own native
columns and identity deltas at every coordinate outside their union. -/
theorem right_piece (placed : ∀ r (j : J r) w, e ⟨.inr r,loc r ⟨j,w⟩⟩ = addr ⟨⟨r,j⟩,w⟩)
    (r : R) (x y : Bit (F (.inr r))) :
    piece F e W addr (Finset.univ : Finset ((t : R) × J t)).toList (Finset.nodup_toList _) prog
        (fun a => Sum.inr a.1) (.inr r) x y =
      (∏ j : J r, run (prog ⟨r,j⟩) (basis fun w => x (loc r ⟨j,w⟩)) (fun w => y (loc r ⟨j,w⟩))) *
        (∏ q : F (.inr r), if q ∈ Set.range (loc r) then 1 else if y q = x q then 1 else 0) := by
  classical
  let ids := (Finset.univ : Finset ((t : R) × J t)).toList
  let nd := Finset.nodup_toList (Finset.univ : Finset ((t : R) × J t))
  have extendAt (a : Bit (F (.inr r))) (j : J r) (w : W ⟨r,j⟩) :
      extend F e (.inr r) a (addr ⟨⟨r,j⟩,w⟩) = a (loc r ⟨j,w⟩) := by
    rw [←placed]
    have atPair (v : (o : L ⊕ R) × F o) (h : v = ⟨.inr r,loc r ⟨j,w⟩⟩) :
        (if h' : v.1 = .inr r then a (h' ▸ v.2) else false) = a (loc r ⟨j,w⟩) := by cases h; simp
    exact atPair _ (e.symm_apply_apply _)
  have range_eq (q : F (.inr r)) : e ⟨.inr r,q⟩ ∈ Set.range (embedding W addr ids nd) ↔ q ∈ Set.range (loc r) := by
    constructor
    · rintro ⟨p,h⟩
      change addr (index W ids p) = e ⟨.inr r,q⟩ at h
      generalize index W ids p = t at h
      obtain ⟨⟨s,j⟩,w⟩ := t
      rw [←placed] at h
      have eq := e.injective h
      have sr : s=r := Sum.inr.inj (congrArg Sigma.fst eq)
      subst s
      exact ⟨⟨j,w⟩,(Sigma.mk.inj_iff.mp eq).2.eq⟩
    · rintro ⟨⟨j,w⟩,rfl⟩
      obtain ⟨p,h⟩ := bundle_onto W ids ⟨r,j⟩ (by simp [ids]) w
      exact ⟨p,(congrArg addr h).trans (placed r j w).symm⟩
  unfold piece
  apply congrArg₂ (· * ·)
  · rw [← List.prod_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset,Fintype.prod_sigma]
    rw [Finset.prod_eq_single r]
    · simp [member,extendAt]
    · intro s _ ne; simp [ne]
    · simp
  · apply Finset.prod_congr rfl; intro q _
    by_cases h : q ∈ Set.range (loc r)
    · exact (ite_eq_left ((range_eq q).mpr h)).trans (ite_eq_left h).symm
    · exact (ite_eq_right (mt (range_eq q).mp h)).trans (ite_eq_right h).symm

end
end DepthReduction.Circuit.OwnerKernels

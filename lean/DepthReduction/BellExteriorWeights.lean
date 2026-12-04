module

public import DepthReduction.BellExterior

/-! # Reading entrance Bell measurements from a nonzero physical transcript -/

@[expose] public section
namespace DepthReduction.Pairing.BlockResidual
open Bank Circuit NativeBank Paper.Composition RoundLayout RoundEntrance.Placed NamedWriteMatrix RoundWriteClocks
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable (s : RoundState)

theorem read_bell_ports (e : Exterior s → Bool) (r : s.fresh.Wire → Bool)
    (nz : externalWeight s e r ≠ 0) (a : Axis s.chain.banks) {q : s.fresh.Wire}
    (bell : q ∈ (pair s.chain.banks s.chain.cut a).ports) : external s e q = r q := by
  have unread : q ∉ Set.range (address s) := by
    rintro ⟨v,rfl⟩
    apply RoundEntrance.Placed.pair_avoids s.chain.banks s.chain.cut a _ bell
    rw [←selected_eq]
    exact Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩
  let u : offWrite s := ⟨q,unread⟩
  have isExt : u ∉ Set.range (passivePlace s) := by
    rintro ⟨v,eq⟩
    exact outsideBell s q bell ⟨v,congrArg Subtype.val eq⟩
  let p : Passive s := ⟨u,isExt⟩
  have untouched : q ∉ internal s ∪ NamedWriteMatrix.terminal s := by
    have types : q = RoundEntrance.probePort s.chain.banks s.chain.cut a ∨ q = sourcePort s.chain.banks s.chain.cut a := by
      simpa [EntranceBell.Pair.ports,pair] using bell
    intro member
    rcases Finset.mem_union.mp member with hi|ht
    · obtain ⟨j,_,_,cut⟩ : ∃ j, 0 < j ∧ j ≤ (NamedWriteMatrix.banks s).length ∧ s.cutAt j (.inr q) := by
        simpa only [internal,seen,Finset.mem_filter,Finset.mem_univ,true_and] using hi
      rcases types with rfl|rfl <;> exact Bool.false_ne_true cut
    · have tag := (RoundWriteClocks.mem_targets _ _ _ q).mp ht
      rcases types with rfl|rfl <;> exact Bool.false_ne_true tag
  have bit := (Finset.prod_ne_zero_iff.mp nz) p (Finset.mem_univ p)
  change (if q ∈ internal s ∪ NamedWriteMatrix.terminal s then _
    else if r q = e (outside s p) then (1:ℂ) else 0) ≠ 0 at bit
  rw [ite_eq_right untouched] at bit
  by_cases equal : r q = e (outside s p)
  · exact (assemble_ext s e (zeroFields s) (outside s p)).trans equal.symm
  · exact False.elim (bit (ite_eq_right equal))


abbrev BellAxis := Axis s.chain.banks
abbrev BellBit := BellAxis s × Bool

def bellWire (q : BellBit s) : s.fresh.Wire := if q.2 then (pair _ s.chain.cut q.1).source else (pair _ s.chain.cut q.1).probe

theorem bellWire_mem (q : BellBit s) : bellWire s q ∈ (pair _ s.chain.cut q.1).ports := by
  cases q with | mk a b => cases b <;> simp [bellWire,EntranceBell.Pair.ports]

def bellInExterior : BellBit s ↪ Exterior s where
  toFun q := ⟨bellWire s q,outsideBell s _ (bellWire_mem s q)⟩
  inj' := by
    rintro ⟨a,i⟩ ⟨b,j⟩ eq
    have h := congrArg Subtype.val eq
    change bellWire s (a,i) = bellWire s (b,j) at h
    have ab : a = b := by
      by_contra ne
      exact Finset.disjoint_left.mp (pairs_apart _ s.chain.cut ne) (bellWire_mem s ⟨a,i⟩) (h.symm ▸ bellWire_mem s ⟨b,j⟩)
    subst b
    have distinct := (pair _ s.chain.cut a).diff
    cases i <;> cases j <;> first | rfl | exact False.elim (distinct h) | exact False.elim (distinct h.symm)

abbrev BellSpare := {q : Exterior s // q ∉ Set.range (bellInExterior s)}

def bellDecomp : BellBit s ⊕ BellSpare s ≃ Exterior s :=
  (Equiv.sumCongr (Equiv.ofInjective _ (bellInExterior s).injective) (Equiv.refl _)).trans (Equiv.sumCompl _)

def bellField (t : BellBit s → Bool) (z : BellSpare s → Bool) : Exterior s → Bool :=
  Sum.elim t z ∘ (bellDecomp s).symm

theorem bellField_read (t : BellBit s → Bool) (z : BellSpare s → Bool) (q : BellBit s) :
    external s (bellField s t z) (bellWire s q) = t q := by
  apply (assemble_ext s (bellField s t z) (zeroFields s) (bellInExterior s q)).trans
  change Sum.elim t z ((bellDecomp s).symm (bellDecomp s (.inl q))) = t q
  rw [Equiv.symm_apply_apply]; rfl

def outputBell (r : s.fresh.Wire → Bool) : BellBit s → Bool := r ∘ bellWire s

theorem externalWeight_delta (r : s.fresh.Wire → Bool) (t : BellBit s → Bool) (z : BellSpare s → Bool) :
    externalWeight s (bellField s t z) r = if t = outputBell s r then externalWeight s (bellField s (outputBell s r) z) r else 0 := by
  classical
  split
  · rename_i h; rw [h]
  · rename_i h
    by_contra nz; apply h; funext q
    exact (bellField_read s _ _ q).symm.trans (read_bell_ports s _ r nz q.1 (bellWire_mem s q))

def extAssignment : ((BellBit s → Bool) × (BellSpare s → Bool)) ≃ (Exterior s → Bool) where
  toFun z := bellField s z.1 z.2
  invFun f := (f ∘ bellInExterior s,f ∘ Subtype.val)
  left_inv z := by
    apply Prod.ext
    · funext q
      change Sum.elim _ _ ((bellDecomp s).symm (bellDecomp s (.inl q))) = _
      rw [Equiv.symm_apply_apply]; rfl
    · funext q
      change Sum.elim _ _ ((bellDecomp s).symm (bellDecomp s (.inr q))) = _
      rw [Equiv.symm_apply_apply]; rfl
  right_inv f := by
    funext w; obtain ⟨q,rfl⟩ := (bellDecomp s).surjective w
    simp only [bellField,Function.comp_apply,Equiv.symm_apply_apply]
    cases q <;> rfl

/-- The exterior output sum fixes all probe and native source bits to the
observed record. The remaining coordinates may still be entangled. -/
theorem sum_externalWeight (r : s.fresh.Wire → Bool) (f : (Exterior s → Bool) → ℂ) :
    (∑ e, externalWeight s e r * f e) =
      ∑ z : BellSpare s → Bool, externalWeight s (bellField s (outputBell s r) z) r *
        f (bellField s (outputBell s r) z) := by
  classical
  rw [← (extAssignment s).sum_comp (fun e => externalWeight s e r * f e),Fintype.sum_prod_type]
  change (∑ t : BellBit s → Bool, ∑ z : BellSpare s → Bool, externalWeight s (bellField s t z) r * f _) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro z _
  rw [Finset.sum_eq_single (outputBell s r)]
  · rfl
  · intro t _ ne; rw [externalWeight_delta,ite_eq_right ne,zero_mul]
  · simp

private theorem axes_complete : (allAxes s.chain.banks).toFinset = Finset.univ := by
  ext a
  obtain ⟨v,i⟩ := a
  simp [allAxes,List.mem_sigma,RoundEntrance.mem_sites]

/-- A single phase factor per old literal in the actual entrance Bell
column. The probe outcome and the source outcome are kept distinct. -/
def bellPhase (t u : BellBit s → Bool) (a : BellAxis s) :=
  Slots.scale^2 * Slots.phase (xor (t (a,false)) (u (a,false)) && xor (t (a,true)) (u (a,true)))

def bellIdle (f e : BellSpare s → Bool) :=
  EntranceBell.idleFactor (bellPairs s.chain.banks s.chain.cut)
    (external s (bellField s (fun _ => false) f)) (external s (bellField s (fun _ => false) e))

theorem external_clear (τ : BellBit s → Bool) (w : s.fresh.Wire) (f : BellSpare s → Bool)
    (off : ∀ p ∈ bellPairs s.chain.banks s.chain.cut, w ∉ p.ports) :
    external s (bellField s τ f) w = external s (bellField s (fun _ => false) f) w := by
  by_cases inside : w ∈ Set.range (place s)
  · obtain ⟨⟨b,q⟩,rfl⟩ := inside
    simp only [external,assemble_at]
  · let v : Exterior s := ⟨w,inside⟩
    have spare : v ∉ Set.range (bellInExterior s) := by
      rintro ⟨a,eq⟩
      have mem : pair _ s.chain.cut a.1 ∈ bellPairs s.chain.banks s.chain.cut :=
        List.mem_map.mpr ⟨a.1,(List.mem_toFinset.mp (axes_complete s ▸ Finset.mem_univ _)),rfl⟩
      have val : bellWire s a = w := congrArg Subtype.val eq
      exact off _ mem (val ▸ bellWire_mem s a)
    have one (σ : BellBit s → Bool) :
        external s (bellField s σ f) w = f ⟨v,spare⟩ := by
      rw [show external s _ w = bellField s σ f v from assemble_ext s _ _ v]
      change Sum.elim σ f ((bellDecomp s).symm (bellDecomp s (.inr ⟨v,spare⟩))) = _
      rw [Equiv.symm_apply_apply]; rfl
    exact (one τ).trans (one _).symm

theorem freshColumn_bell (t u : BellBit s → Bool) (f e : BellSpare s → Bool) :
    s.freshColumn (external s (bellField s t f)) (external s (bellField s u e)) =
      (∏ a : BellAxis s, bellPhase s t u a) * bellIdle s f e := by
  classical
  apply (bell_columns s.chain.banks s.chain.cut (external s (bellField s t f)) (external s (bellField s u e))).trans
  congr 1
  · simp only [bellPairs,List.map_map,←List.prod_toFinset _ (axes_unique s.chain.banks),axes_complete]
    apply Finset.prod_congr rfl
    intro a _
    change Slots.scale^2 * Slots.phase (xor (external s _ (bellWire s (a,false))) (external s _ (bellWire s (a,false))) &&
      xor (external s _ (bellWire s (a,true))) (external s _ (bellWire s (a,true)))) = _
    simp only [bellField_read,bellPhase]
  · unfold bellIdle EntranceBell.idleFactor
    congr 1
    apply propext
    constructor <;> intro h w off
    · rw [←external_clear s u _ e off,←external_clear s t _ f off]; exact h w off
    · rw [external_clear s u _ e off,external_clear s t _ f off]; exact h w off

end
end DepthReduction.Pairing.BlockResidual

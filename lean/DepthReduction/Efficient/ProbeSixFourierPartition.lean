module

public import DepthReduction.Efficient.ProbeSixLeftCut
public import DepthReduction.Efficient.ProbeSixFourierPorts

/-! # Disjoint Fourier coordinates of the optimized physical block -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix

open Circuit Pairing Pairing.Preparation SiteReadout ProbeProgram.Links
open CubicPreparation SlotSupport Slots

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A))
variable (unique : ((ls ++ rs).map OldSite.id).Nodup)

omit [DecidableEq A] in
include unique in
theorem right_unique : (rs.map OldSite.id).Nodup := by
  have h : (ls.map OldSite.id ++ rs.map OldSite.id).Nodup := by
    simpa only [List.map_append] using unique
  exact h.of_append_right

abbrev LeftFourier := (i : Fin ls.length) × Left.Ports cut ls rs i
abbrev RightFourier := RightPorts rs ⊕ (Jobs cut ls rs × Ports)

/-- The two coordinate embeddings are disjoint because their names belong
to different numbered sites of the same pair. -/
theorem left_right_fourier_disjoint (p : LeftFourier cut ls rs) (q : RightFourier cut ls rs) :
    sixLeftEmbedding cut ls rs unique p ≠
      rightFourierPorts cut ls rs (right_unique ls rs unique) q := by
  rintro same
  obtain ⟨i,p⟩ := p
  change sixLeftRaw cut ls rs unique i p =
    rightFourierPorts cut ls rs (right_unique ls rs unique) q at same
  have names := congrArg (sixName cut ls rs) same
  rw [six_left_raw_name, right_fourier_port_name] at names
  have hk (j : Fin rs.length) : (ls.get i).id ≠ (rs.get j).id := by
    intro h
    have impossible : (.inl i : Index ls rs) = .inr j := site_unique ls rs unique h
    cases impossible
  have owns := congrArg Pairing.owner names
  rw [p.property] at owns
  cases q with
  | inl r =>
    obtain ⟨j,d|⟨m,z⟩⟩ := r
    · exact hk j owns
    · exact hk j owns
  | inr r =>
    exact hk r.1.1 owns

/-- All left Bell, right sign and detector Fourier coordinates use their
native physical names in a single embedding. -/
def sixFourierPorts : (LeftFourier cut ls rs ⊕ RightFourier cut ls rs) ↪ SixRaw cut ls rs where
  toFun := Sum.elim (sixLeftEmbedding cut ls rs unique)
    (rightFourierPorts cut ls rs (right_unique ls rs unique))
  inj' := by
    rintro (p|p) (q|q) h
    · exact congrArg Sum.inl ((sixLeftEmbedding cut ls rs unique).injective h)
    · exact False.elim (left_right_fourier_disjoint cut ls rs unique p q h)
    · exact False.elim (left_right_fourier_disjoint cut ls rs unique q p h.symm)
    · exact congrArg Sum.inr ((rightFourierPorts cut ls rs (right_unique ls rs unique)).injective h)

abbrev SixFourierOther := {p : SixRaw cut ls rs // p ∉ Set.range (sixFourierPorts cut ls rs unique)}

instance : Fintype (SixFourierOther cut ls rs unique) := Fintype.ofFinite _

def sixFourierLayout :
    ((LeftFourier cut ls rs ⊕ RightFourier cut ls rs) ⊕ SixFourierOther cut ls rs unique) ≃ SixRaw cut ls rs :=
  (Equiv.sumCongr (Equiv.ofInjective _ (sixFourierPorts cut ls rs unique).injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range (sixFourierPorts cut ls rs unique)))

/-- An arbitrary raw-wire product, such as the normalized Hadamards or
the pre-Hadamard entries, factors over all of the physical coordinate
families and the complementary spectators. -/
theorem six_fourier_product (f : SixRaw cut ls rs → ℂ) :
    (∏ q, f q) =
      ((∏ i : Fin ls.length, ∏ p : Left.Ports cut ls rs i, f (sixLeftRaw cut ls rs unique i p)) *
       ((∏ i : Fin rs.length, ∏ p : SignPorts (rs.get i).axes.length,
          f (rightFourierPorts cut ls rs (right_unique ls rs unique) (.inl ⟨i,p⟩))) *
        ∏ j : Jobs cut ls rs, ∏ p : Ports,
          f (rightFourierPorts cut ls rs (right_unique ls rs unique) (.inr (j,p))))) *
        ∏ q : SixFourierOther cut ls rs unique, f q.val := by
  classical
  rw [← (sixFourierLayout cut ls rs unique).prod_comp f, Fintype.prod_sum_type,
    Fintype.prod_sum_type, Fintype.prod_sigma, Fintype.prod_sum_type, Fintype.prod_sigma, Fintype.prod_prod_type]
  rfl


/-- View any right or detector coordinate inside the physical complement
of the left sign sites. -/
def rightOutsideLeft (p : RightFourier cut ls rs) : OutsideSixLeft cut ls rs unique :=
  ⟨rightFourierPorts cut ls rs (right_unique ls rs unique) p, by
    rintro ⟨left,eq⟩
    exact left_right_fourier_disjoint cut ls rs unique left p eq⟩

/-- The legacy spectator coordinates are also in the complement of the
left sign sites. -/
def spareOutsideLeft (p : SixFourierOther cut ls rs unique) : OutsideSixLeft cut ls rs unique :=
  ⟨p.val, by
    rintro ⟨left,eq⟩
    exact p.property ⟨.inl left,eq⟩⟩

/-- The non-left coordinate word consists of exactly the right sign ports,
the detector ports, and the legacy spectators. -/
def outsideLeftLayout :
    RightFourier cut ls rs ⊕ SixFourierOther cut ls rs unique ≃ OutsideSixLeft cut ls rs unique :=
  Equiv.ofBijective (Sum.elim (rightOutsideLeft cut ls rs unique) (spareOutsideLeft cut ls rs unique)) (by
    constructor
    · rintro (p|p) (q|q) eq
      · exact congrArg Sum.inl ((rightFourierPorts cut ls rs (right_unique ls rs unique)).injective
          (congrArg Subtype.val eq))
      · exact False.elim (q.property ⟨.inr p,congrArg Subtype.val eq⟩)
      · exact False.elim (p.property ⟨.inr q,(congrArg Subtype.val eq).symm⟩)
      · have same : p.val = q.val :=
          congrArg (fun r : OutsideSixLeft cut ls rs unique => r.val) eq
        exact congrArg Sum.inr (Subtype.ext same)
    · intro q
      by_cases h : q.val ∈ Set.range (rightFourierPorts cut ls rs (right_unique ls rs unique))
      · obtain ⟨r,eq⟩ := h
        exact ⟨.inl r,Subtype.ext eq⟩
      · let p : SixFourierOther cut ls rs unique := ⟨q.val, by
          rintro ⟨r | r,eq⟩
          · exact q.property ⟨r,eq⟩
          · exact h ⟨r,eq⟩⟩
        exact ⟨.inr p,rfl⟩)

/-- Reindex an arbitrary assignment on the complement of the left sites by
its two physical coordinate families. -/
def outsideLeftWord :
    (OutsideSixLeft cut ls rs unique → Bool) ≃
      (RightFourier cut ls rs → Bool) × (SixFourierOther cut ls rs unique → Bool) :=
  (((outsideLeftLayout cut ls rs unique).arrowCongr (Equiv.refl Bool)).symm.trans
    (Equiv.sumArrowEquivProdArrow _ _ _))

@[simp] theorem outside_left_word_right (x : OutsideSixLeft cut ls rs unique → Bool) (q : RightFourier cut ls rs) :
    (outsideLeftWord cut ls rs unique x).1 q = x (rightOutsideLeft cut ls rs unique q) := rfl

@[simp] theorem outside_left_word_spare (x : OutsideSixLeft cut ls rs unique → Bool)
    (q : SixFourierOther cut ls rs unique) :
    (outsideLeftWord cut ls rs unique x).2 q = x (spareOutsideLeft cut ls rs unique q) := rfl

end

end DepthReduction.Efficient.ProbeSix

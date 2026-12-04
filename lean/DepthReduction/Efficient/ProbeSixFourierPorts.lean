module

public import DepthReduction.Efficient.ProbeSixReadoutFactors

/-! # The normalized Fourier entries on the raw receiving ports -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix

open Circuit Pairing Pairing.Preparation ProbeProgram.Links SiteCompiler
open Preparation.SiteReadout (SignPorts signWire signWire_inj)
open SlotSupport (coefficient)
open Slots (scale phase)
open CubicPreparation
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A))

abbrev RightPorts := (i : Fin rs.length) × SignPorts (rs.get i).axes.length

def rightPortName (p : RightPorts rs) : Wire := signWire (rs.get p.1) false p.2

omit [DecidableEq A] in
private theorem right_port_name_injective (unique : (rs.map OldSite.id).Nodup) :
    Function.Injective (rightPortName rs) := by
  rintro ⟨i,p⟩ ⟨j,q⟩ eq
  have owns (k : Fin rs.length) (d : SignPorts (rs.get k).axes.length) :
      Pairing.owner (signWire (rs.get k) false d) = (rs.get k).id := by
    rcases d with d|⟨m,z⟩ <;> rfl
  have own := congrArg Pairing.owner eq
  change Pairing.owner (signWire (rs.get i) false p) =
    Pairing.owner (signWire (rs.get j) false q) at own
  rw [owns,owns] at own
  let names := rs.map OldSite.id
  let a : Fin names.length := ⟨i,by simp [names]⟩
  let b : Fin names.length := ⟨j,by simp [names]⟩
  have equal : names.get a = names.get b := by simpa [names,a,b] using own
  have same : i = j := Fin.ext (congrArg (fun j : Fin names.length => j.val) (unique.get_inj_iff.mp equal))
  subst j
  exact congrArg (Sigma.mk i) (signWire_inj (rs.get i) false eq)

private theorem raw_name_exists (w : Wire)
    (mem : w ∈ PreparationGraph.names (Efficient.defaultEdges cut ls rs) ∪ sixReadouts cut ls rs) :
    ∃ p : SixRaw cut ls rs, sixName cut ls rs p = w := by
  by_cases early : w ∈ Shear.earlyNames (sixSwitches cut ls rs)
  · exact ⟨.inr ⟨w,early⟩,rfl⟩
  by_cases late : w ∈ Shear.lateNames (sixSwitches cut ls rs)
  · exact ⟨.inl (.inl ⟨w,late⟩),rfl⟩
  exact ⟨.inl (.inr ⟨w,Finset.mem_sdiff.mpr ⟨mem, by simp [early,late]⟩⟩),rfl⟩

private theorem right_port_mem (p : RightPorts rs) :
    rightPortName rs p ∈ PreparationGraph.names (Efficient.defaultEdges cut ls rs) ∪ sixReadouts cut ls rs := by
  obtain ⟨i,d|⟨m,j⟩⟩ := p
  · apply Finset.mem_union_right
    apply Finset.mem_union_left
    apply List.mem_toFinset.mpr
    apply List.mem_append_left
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨rs.get i,rs.get_mem i,?_⟩
    exact List.mem_map.mpr ⟨d,by simp,rfl⟩
  · apply Finset.mem_union_left
    let s := rs.get i
    let sub := maskPositions s.axes.length m.val
    have has : sub ∈ subsets s.axes.length := mask_emitted _ m.property
    have even : ∃ n : ℕ, 2^s.axes.length = 2*n := by
      have ne : sub ≠ [] := by simpa using (List.mem_filter.mp has).2
      obtain ⟨a,_⟩ := List.exists_mem_of_ne_nil sub ne
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt a.isLt))
      exact ⟨2^k,by rw [hk,pow_succ']⟩
    obtain ⟨n,size⟩ := even
    let odd := sub.length%2 == 1
    let π := NativeBellMatching.siteMatching n odd false
    obtain ⟨⟨k,b⟩,atPos⟩ := π.surjective (Fin.cast size j)
    let e : ℕ × ℕ := ((π (k,false)).val,(π (k,true)).val)
    have match_mem : e ∈ matching (2^s.axes.length) odd false := by
      rw [size, ← NativeBellMatching.generated_pairs]
      exact List.mem_map.mpr ⟨k,by simp,rfl⟩
    let R := right cut ls s
    have edge : (R.bell sub e.1,R.bell sub e.2) ∈ Efficient.defaultEdges cut ls rs := by
      apply List.mem_append_right
      refine List.mem_flatMap.mpr ⟨s,rs.get_mem i,List.mem_append_left _ ?_⟩
      exact List.mem_flatMap.mpr ⟨sub,has,List.mem_map.mpr ⟨e,match_mem,rfl⟩⟩
    have at_val := congrArg Fin.val atPos
    apply List.mem_toFinset.mpr
    refine List.mem_flatMap.mpr ⟨(R.bell sub e.1,R.bell sub e.2),edge,?_⟩
    change R.bell sub j.val ∈ [R.bell sub e.1,R.bell sub e.2]
    cases b with
    | false =>
      have he : e.1 = j.val := at_val
      rw [he]
      exact List.mem_cons_self ..
    | true =>
      have he : e.2 = j.val := at_val
      rw [he]
      exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

private theorem job_port_mem (z : Jobs cut ls rs × Ports) :
    jobAddress cut ls rs z.1 z.2 ∈ PreparationGraph.names (Efficient.defaultEdges cut ls rs) ∪ sixReadouts cut ls rs := by
  obtain ⟨⟨i,m,sw,t⟩,p⟩ := z
  obtain ⟨⟨rail,n⟩,rfl⟩ := portIndex.symm.surjective p
  rw [job_address_port]
  apply Finset.mem_union_right
  apply Finset.mem_union_right
  apply List.mem_toFinset.mpr
  obtain ⟨e,he,addr⟩ := List.mem_map.mp (List.mem_toFinset.mp sw.property)
  refine List.mem_flatMap.mpr ⟨rs.get i,rs.get_mem i,?_⟩
  refine List.mem_flatMap.mpr ⟨m.val,List.mem_toFinset.mp m.property,?_⟩
  refine List.mem_flatMap.mpr ⟨e,he,?_⟩
  refine List.mem_flatMap.mpr ⟨t,by simp,?_⟩
  change Wire.probeExit (rs.get i).id (m.val.map Fin.val) sw.val t rail n ∈ _
  change e.1 = sw.val at addr
  rw [← addr]
  cases rail <;> fin_cases n <;> simp [path]

private theorem right_port_ne_job (p : RightPorts rs) (q : Jobs cut ls rs × Ports) :
    rightPortName rs p ≠ jobAddress cut ls rs q.1 q.2 := by
  rintro eq
  obtain ⟨i,d|⟨m,j⟩⟩ := p
  · change Wire.dataExit (rs.get i).id d none = _ at eq
    cases eq
  · change Wire.lateBell (rs.get i).id ((maskPositions _ m.val).map Fin.val) j = _ at eq
    cases eq

private theorem fourier_port_name_injective (unique : (rs.map OldSite.id).Nodup) :
    Function.Injective (Sum.elim (rightPortName rs) (fun q : Jobs cut ls rs × Ports => jobAddress cut ls rs q.1 q.2)) := by
  rintro (p|p) (q|q) eq
  · exact congrArg Sum.inl (right_port_name_injective rs unique eq)
  · exact (right_port_ne_job cut ls rs p q eq).elim
  · exact (right_port_ne_job cut ls rs q p eq.symm).elim
  · exact congrArg Sum.inr (jobs_injective cut ls rs unique eq)

theorem right_fourier_port_exists (p : RightPorts rs ⊕ (Jobs cut ls rs × Ports)) :
    ∃ z : SixRaw cut ls rs,
      sixName cut ls rs z = p.elim (rightPortName rs) (fun q => jobAddress cut ls rs q.1 q.2) := by
  cases p with
  | inl q => exact raw_name_exists cut ls rs _ (right_port_mem cut ls rs q)
  | inr q => exact raw_name_exists cut ls rs _ (job_port_mem cut ls rs q)

/-- The right sign registers and the six-port detector registers are
disjoint subregisters of the physical raw Fourier word. -/
def rightFourierPorts (unique : (rs.map OldSite.id).Nodup) :
    (RightPorts rs ⊕ (Jobs cut ls rs × Ports)) ↪ SixRaw cut ls rs where
  toFun p := by exact (right_fourier_port_exists cut ls rs p).choose
  inj' := by
    intro p q eq
    apply fourier_port_name_injective cut ls rs unique
    exact (right_fourier_port_exists cut ls rs p).choose_spec.symm.trans
      ((congrArg (sixName cut ls rs) eq).trans (right_fourier_port_exists cut ls rs q).choose_spec)

theorem right_fourier_port_name (unique : (rs.map OldSite.id).Nodup)
    (p : RightPorts rs ⊕ (Jobs cut ls rs × Ports)) :
    sixName cut ls rs (rightFourierPorts cut ls rs unique p) =
      p.elim (rightPortName rs) (fun q => jobAddress cut ls rs q.1 q.2) := by
  exact (right_fourier_port_exists cut ls rs p).choose_spec

abbrev OtherFourierPorts (unique : (rs.map OldSite.id).Nodup) :=
  {p : SixRaw cut ls rs // p ∉ Set.range (rightFourierPorts cut ls rs unique)}

/-- Full normalization on the physical raw register, with no missing
Hadamard factor on the right one-hot, exit, or detector coordinates. -/
theorem raw_fourier_factors (unique : (rs.map OldSite.id).Nodup) (x y : Wire → Bool) :
    coefficient (x ∘ sixName cut ls rs) (y ∘ sixName cut ls rs) =
      ((∏ i : Fin rs.length,
        coefficient (x ∘ signWire (rs.get i) false) (y ∘ signWire (rs.get i) false)) *
        ∏ j : Jobs cut ls rs, coefficient (jobWord cut ls rs j x) (jobWord cut ls rs j y)) *
      ∏ p : OtherFourierPorts cut ls rs unique, scale *
        phase (x (sixName cut ls rs p.val) && y (sixName cut ls rs p.val)) := by
  let f (p : SixRaw cut ls rs) := scale * phase (x (sixName cut ls rs p) && y (sixName cut ls rs p))
  let e := rightFourierPorts cut ls rs unique
  let split := (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans (Equiv.sumCompl _)
  have join : (∏ p : SixRaw cut ls rs, f p) =
      (∏ p, f (e p)) * ∏ p : OtherFourierPorts cut ls rs unique, f p.val := by
    exact (Equiv.prod_comp split f).symm.trans (Fintype.prod_sum_type (f ∘ split))
  change (∏ p, f p) = _
  rw [join]
  apply congrArg (· * ∏ p : OtherFourierPorts cut ls rs unique, f p.val)
  have named (p : RightPorts rs ⊕ (Jobs cut ls rs × Ports)) :
      f (e p) = scale * phase
        (x (p.elim (rightPortName rs) (fun q => jobAddress cut ls rs q.1 q.2)) &&
          y (p.elim (rightPortName rs) (fun q => jobAddress cut ls rs q.1 q.2))) := by
    unfold f
    rw [right_fourier_port_name]
  simp only [named, coefficient, rightPortName, jobWord, Function.comp_apply, Fintype.prod_sum_type,
    Fintype.prod_sigma, Fintype.prod_prod_type, Sum.elim_inl, Sum.elim_inr]

/-- Split the normalized receiving-site Fourier entry into its data exits
and the full numbered Bell mask entries. -/
theorem right_site_fourier_factors (i : Fin rs.length) (x y : Wire → Bool) :
    let R := right cut ls (rs.get i)
    coefficient (x ∘ signWire (rs.get i) false) (y ∘ signWire (rs.get i) false) =
      coefficient (x ∘ R.exit) (y ∘ R.exit) *
        ∏ m : Masks (rs.get i), coefficient
          (fun j : Fin (2^(rs.get i).axes.length) => x (R.bell m.val j))
          (fun j => y (R.bell m.val j)) := by
  intro R
  let p := rs.get i
  let e : LiveMask p.axes.length ≃ Masks p :=
    ⟨SiteReadout.Right.maskId p,SiteReadout.Right.bitsMask rs i,
      SiteReadout.Right.bitsMask_id rs i,SiteReadout.Right.maskId_bits rs i⟩
  let mask (m : Masks p) : ℂ := coefficient
    (fun j : Fin (2^p.axes.length) => x (R.bell m.val j)) (fun j => y (R.bell m.val j))
  change _ = coefficient (x ∘ R.exit) (y ∘ R.exit) * ∏ m, mask m
  rw [coefficient, Fintype.prod_sum_type, Fintype.prod_prod_type, ← e.prod_comp]
  rfl

end
end DepthReduction.Efficient.ProbeSix

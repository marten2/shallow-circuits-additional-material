module

public import DepthReduction.Uniform.ShorResidueSource
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-! # A short bounded test for an odd-prime-power unit generator -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

/-- Checking a candidate requires only reductions modulo the CRT prime
power and a scan of exponents smaller than its unit-group order. -/
def GeneratorTest (p q g : ℕ) : Prop :=
  g < q ∧ g % p ≠ 0 ∧ ¬ ∃ j, 0 < j ∧ j < q-q/p ∧ g^j%q = 1

theorem primePower_unitCount {p e : ℕ} (hp : p.Prime) (ep : 0 < e) :
    let : NeZero (p^e) := ⟨pow_ne_zero _ hp.ne_zero⟩
    Fintype.card (ZMod (p^e))ˣ = p^e-p^e/p := by
  let : NeZero (p^e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  change Fintype.card (ZMod (p^e))ˣ = _
  rw [ZMod.card_units_eq_totient]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
  rw [Nat.totient_prime_pow_succ hp, pow_succ, Nat.mul_div_cancel _ hp.pos]
  simp [Nat.mul_sub_left_distrib]

private theorem power_residue {q g j : ℕ} (G : (ZMod q)ˣ) (hg : (G : ZMod q) = g) :
    ((G^j : (ZMod q)ˣ) : ZMod q).val = g^j%q := by
  rw [Units.val_pow_eq_pow_val,hg,← Nat.cast_pow,ZMod.val_natCast]

private theorem primePower_gt_one {p e : ℕ} (hp : p.Prime) (ep : 0 < e) : 1 < p^e := by
  simpa using Nat.pow_lt_pow_left hp.one_lt ep.ne'

theorem generatorTest_exists {p e : ℕ} (hp : p.Prime) (odd : p ≠ 2) (ep : 0 < e) :
    ∃ g, GeneratorTest p (p^e) g := by
  let q := p^e
  let : NeZero q := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : IsCyclic (ZMod q)ˣ := ZMod.isCyclic_units_of_prime_pow p hp odd e
  obtain ⟨G,hG⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have o : orderOf G = q-q/p := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hG,Nat.card_eq_fintype_card]
    exact primePower_unitCount hp ep
  let g := (G : ZMod q).val
  have gc : Nat.Coprime g q := ZMod.val_coe_unit_coprime G
  have ge : (G : ZMod q) = g := (ZMod.natCast_zmod_val _).symm
  refine ⟨g,ZMod.val_lt _,?_ ,?_⟩
  · intro h
    have dp : p ∣ q := dvd_pow_self _ ep.ne'
    have d : p ∣ g.gcd q := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) dp
    have one : p ∣ 1 := gc ▸ d
    exact hp.ne_one (Nat.dvd_one.mp one)
  · rintro ⟨j,jp,jlt,hj⟩
    have one : ((G^j : (ZMod q)ˣ) : ZMod q) = 1 := by
      apply ZMod.val_injective q
      rw [power_residue (j := j) G ge,ZMod.val_one'' (primePower_gt_one hp ep).ne']
      exact hj
    have orderDvd : orderOf G ∣ j := orderOf_dvd_of_pow_eq_one (Units.val_injective one)
    exact (Nat.not_dvd_of_pos_of_lt jp (o ▸ jlt)) orderDvd

theorem generatorTest_covers {p e g : ℕ} (hp : p.Prime) (ep : 0 < e)
    (Gtest : GeneratorTest p (p^e) g) (u : ℕ) (hu : u < p^e) (cop : ¬ p ∣ u) :
    ∃ b < p^e, g^b%(p^e) = u := by
  let q := p^e
  let : NeZero q := ⟨pow_ne_zero _ hp.ne_zero⟩
  have gc : Nat.Coprime g q := ((hp.coprime_iff_not_dvd.mpr
    (fun d => Gtest.2.1 (Nat.mod_eq_zero_of_dvd d))).symm).pow_right _
  have uc : Nat.Coprime u q := ((hp.coprime_iff_not_dvd.mpr cop).symm).pow_right _
  let G := ZMod.unitOfCoprime g gc
  have ge : (G : ZMod q) = g := ZMod.coe_unitOfCoprime g gc
  have card : Fintype.card (ZMod q)ˣ = q-q/p := primePower_unitCount hp ep
  have maxOrder : q-q/p ≤ orderOf G := by
    by_contra! short
    have one := power_residue (j := orderOf G) G ge
    rw [pow_orderOf_eq_one,Units.val_one,ZMod.val_one'' (primePower_gt_one hp ep).ne'] at one
    exact Gtest.2.2 ⟨orderOf G,orderOf_pos G,short,one.symm⟩
  have orderEq : orderOf G = Fintype.card (ZMod q)ˣ :=
    le_antisymm orderOf_le_card_univ (card ▸ maxOrder)
  let f : Fin (orderOf G) → (ZMod q)ˣ := fun j => G^j.val
  have inj : Function.Injective f := fun i j e =>
    Fin.ext (pow_injOn_Iio_orderOf i.isLt j.isLt e)
  have surj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simp [orderEq]⟩).2
  obtain ⟨j,hj⟩ := surj (ZMod.unitOfCoprime u uc)
  have hj' : G^j.val = ZMod.unitOfCoprime u uc := hj
  refine ⟨j.val,j.isLt.trans_le (orderEq.le.trans (card.le.trans (Nat.sub_le ..))),?_⟩
  have res := power_residue (j := j.val) G ge
  rw [hj',ZMod.coe_unitOfCoprime,ZMod.val_natCast_of_lt hu] at res
  exact res.symm

end DepthReduction.Uniform.ShorResidueSource

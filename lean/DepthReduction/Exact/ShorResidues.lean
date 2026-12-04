module

public import DepthReduction.Exact.ShorModExp
public import DepthReduction.Exact.CatalyticQFTCRTBank
public import DepthReduction.Exact.CatalyticQFTCRTArms
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-! # Selected products modulo an odd prime power using two weighted sums -/

@[expose] public section

namespace DepthReduction.Exact.ShorModExp

noncomputable section

private theorem factor_powers (p e n : ℕ) :
    ∃ v ≤ e, ∃ u, (v = e ∨ ¬ p ∣ u) ∧ n = p^v*u := by
  induction e generalizing n with
  | zero => exact ⟨0,le_rfl,n,Or.inl rfl,by simp⟩
  | succ e ih =>
    by_cases h : p ∣ n
    · obtain ⟨r,rfl⟩ := h
      obtain ⟨v,hv,u,hu,eq⟩ := ih r
      refine ⟨v+1,Nat.succ_le_succ hv,u,hu.imp (congrArg (·+1)) id,?_⟩
      rw [eq,pow_succ']
      exact (mul_assoc ..).symm
    · exact ⟨0,Nat.zero_le _,n,Or.inr h,by simp⟩

private theorem residue_factors (p e : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ∃ g : ZMod (p^e), ∀ n : ℕ, ∃ v ≤ e, ∃ b < p^e,
      (n : ZMod (p^e)) = (p : ZMod (p^e))^v*g^b := by
  let q := p^e
  let : NeZero q := ⟨pow_ne_zero _ hp.ne_zero⟩
  change ∃ g : ZMod q, _
  let : IsCyclic (ZMod q)ˣ := ZMod.isCyclic_units_of_prime_pow p hp odd e
  have card : Fintype.card (ZMod q)ˣ ≤ q := by
    simpa only [ZMod.card] using Fintype.card_le_of_injective
      (fun a : (ZMod q)ˣ => (a : ZMod q)) Units.val_injective
  obtain ⟨g,gen⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  refine ⟨g,fun n => ?_⟩
  obtain ⟨v,hv,u,hu,eq⟩ := factor_powers p e n
  rcases hu with rfl | coprime
  · have zero : (p : ZMod q)^v = 0 := by
      rw [← Nat.cast_pow]
      exact ZMod.natCast_self q
    refine ⟨v,hv,0,Nat.pow_pos hp.pos,?_⟩
    change (n : ZMod q) = (p : ZMod q)^v*(g : ZMod q)^0
    rw [eq,Nat.cast_mul,Nat.cast_pow,zero,zero_mul,zero_mul]
  · have cop : Nat.Coprime u q := by
      exact ((hp.coprime_iff_not_dvd.mpr coprime).symm).pow_right _
    let U := ZMod.unitOfCoprime u cop
    obtain ⟨b,hb⟩ := Subgroup.mem_zpowers_iff.mp (gen U)
    let k := Fintype.card (ZMod q)ˣ
    let r := b % (k : ℤ)
    have kp : 0 < k := Fintype.card_pos
    have kn : 0 < (k : ℤ) := by exact_mod_cast kp
    have pos : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt kn)
    have range : r < k := Int.emod_lt_of_pos _ kn
    have rr : (r.toNat : ℤ) = r := Int.toNat_of_nonneg pos
    have bound : r.toNat < k := by exact_mod_cast (show (r.toNat : ℤ) < k by rwa [rr])
    have unit : g^r.toNat = U := by
      rw [← zpow_natCast,rr,zpow_mod_card]
      exact hb
    refine ⟨v,hv,r.toNat,bound.trans_le card,?_⟩
    change (n : ZMod q) = (p : ZMod q)^v*(g : ZMod q)^r.toNat
    have coe := congrArg (fun z : (ZMod q)ˣ => (z : ZMod q)) unit
    simp only [Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime,U] at coe
    rw [eq,Nat.cast_mul,Nat.cast_pow,coe]

/-- The selected-factor residues are computed by two bounded weighted
sums and a fixed table. All constants are permitted to depend on the
given factors and modulus, as in the nonuniform arithmetic certificate. -/
theorem selected_product_odd_prime_power {r : ℕ} (a : Fin r → ℕ)
    (p e : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ∃ v b : Fin r → ℕ, (∀ i, v i ≤ e) ∧ (∀ i, b i < p^e) ∧
      ∃ table : ℕ → ℕ → ZMod (p^e), ∀ x : Fin r → Bool,
        let V := ∑ i, if x i then v i else 0
        let B := ∑ i, if x i then b i else 0
        V ≤ r*e ∧ B ≤ r*(p^e) ∧ (selectedProduct a x : ZMod (p^e)) = table V B := by
  classical
  obtain ⟨g,H⟩ := residue_factors p e hp odd
  choose v hv b hb hvb using fun i : Fin r => H (a i)
  refine ⟨v,b,hv,hb,fun V B => (p : ZMod (p^e))^V*g^B,fun x => ?_⟩
  dsimp only
  have bound (z : Fin r → ℕ) (c : ℕ) (hz : ∀ i, z i ≤ c) :
      (∑ i, if x i then z i else 0) ≤ r*c := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r)))
        (f := fun i => if x i then z i else 0) (g := fun _ => c) (fun i _ => by
          split
          · exact hz i
          · exact Nat.zero_le _))
  refine ⟨bound v e hv,bound b _ (fun i => (hb i).le),?_⟩
  rw [← Finset.prod_pow_eq_pow_sum,← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  unfold selectedProduct
  rw [Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases h : x i
  · simp
  · simpa only [h,ite_true] using hvb i

set_option maxHeartbeats 800000 in
open CatalyticQFT in
/-- Parallel clean production of all selected-product residues in an
odd-prime-power bank. Packing the two sums in radix (rQ+1) allows one
checked weighted-table stage. The bound is uniform in the factor values. -/
theorem selected_product_residue_bank_clean :
    ∃ C E P, ∀ {r : ℕ} (a : Fin r → ℕ) (s b Q : ℕ) (p e : Fin s → ℕ),
      (∀ i, (p i).Prime ∧ p i ≠ 2 ∧ p i^e i ≤ Q) →
      let h := Q+(r*Q+1)*Q
      DecoderOracle (fun (x : Fin r → Bool) (out : Fin s × Fin b) =>
          (selectedProduct a x % (p out.1^e out.1)).testBit out.2.val)
        (8*manySumDepth)
        (r+1+(r+1)*P+(3*(s*b)*(r*h+1)+s*b)*(1+C*(r*h+7)^E)) := by
  classical
  obtain ⟨C,E,P,H⟩ := maskVaryingTable_clean
  refine ⟨C,E,P,fun {r} a s b Q p e premises => ?_⟩
  let q (i : Fin s) := p i^e i
  have Ecap (i : Fin s) : e i ≤ Q :=
    (Nat.lt_two_pow_self (n := e i)).le.trans
      ((Nat.pow_le_pow_left (premises i).1.two_le _).trans (premises i).2.2)
  choose v u hv hu table h using fun i : Fin s =>
    selected_product_odd_prime_power a (p i) (e i) (premises i).1 (premises i).2.1
  let radix := r*Q+1
  let weight (i : Fin s × Fin b) (j : Fin r) := v i.1 j+radix*u i.1 j
  let truth (i : Fin s × Fin b) (value : ℕ) :=
    (table i.1 (value % radix) (value / radix)).val.testBit i.2.val
  let maxWeight := Q+radix*Q
  have weightCap (i : Fin s × Fin b) (j : Fin r) : weight i j ≤ maxWeight :=
    Nat.add_le_add ((hv i.1 j).trans (Ecap i.1))
      (Nat.mul_le_mul_left radix ((hu i.1 j).le.trans (premises i.1).2.2))
  obtain ⟨R,prog,dp,wp,hp⟩ := H maxWeight weight (fun _ j => j) truth weightCap
  refine ⟨R,prog,dp,?_,?_⟩
  · simpa only [Fintype.card_prod,Fintype.card_fin,radix,maxWeight] using wp
  · intro ψ
    rw [hp]
    have decode (x : Fin r → Bool) (i : Fin s × Fin b) :
        truth i (∑ j, weight i j*(x j).toNat) =
          (selectedProduct a x % (q i.1)).testBit i.2.val := by
      let V := ∑ j : Fin r, if x j then v i.1 j else 0
      let B := ∑ j : Fin r, if x j then u i.1 j else 0
      obtain ⟨leV,_,eq⟩ := h i.1 x
      have vle : V < radix :=
        (leV.trans (Nat.mul_le_mul_left r (Ecap i.1))).trans_lt (Nat.lt_succ_self _)
      have packed : (∑ j, weight i j*(x j).toNat) = V+radix*B := by
        dsimp only [V,B]
        rw [Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        cases x j <;> simp [weight]
      have radp : 0 < radix := Nat.succ_pos _
      have high : (V+radix*B)/radix = B := by
        rw [Nat.add_mul_div_left V B radp,Nat.div_eq_of_lt vle,Nat.zero_add]
      simp only [truth,packed,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt vle,high]
      rw [← (show (selectedProduct a x : ZMod (q i.1)) = table i.1 V B from eq),ZMod.val_natCast]
    have same : (fun x i => truth i (∑ j, weight i j*(x j).toNat)) =
        fun (x : Fin r → Bool) (out : Fin s × Fin b) =>
          (selectedProduct a x % (p out.1^e out.1)).testBit out.2.val :=
      funext fun x => funext (decode x)
    rw [same]

open CatalyticQFT in
/-- Removing the two-primary modulus leaves an odd bank large enough
for rounded reconstruction of products with a prescribed bit budget. -/
theorem odd_prime_power_product (m : ℕ) :
    let K := 2*(m+4)
    2^(m+4) ≤ ∏ p ∈ (Nat.primesLE K).erase 2, p^(p.log K) := by
  let K := 2*(m+4)
  let A := 2^(m+4)
  let f (p : ℕ) := p^(p.log K)
  have size : K ≤ A := by
    change 2*(m+4) ≤ 2^(m+4)
    induction m with
    | zero => decide
    | succ m ih =>
      rw [show m+1+4 = (m+4)+1 by omega,pow_succ]
      omega
  have two : 2 ∈ Nat.primesLE K := Nat.mem_primesLE.mpr ⟨by dsimp [K]; omega,Nat.prime_two⟩
  have ⟨cap,product⟩ := mask_prime_power_range K (by dsimp [K]; omega)
  rw [← Finset.mul_prod_erase _ f two] at product
  have lower : A*A ≤ f 2*(∏ p ∈ (Nat.primesLE K).erase 2, f p) := by
    simpa only [A,← pow_add,show m+4+(m+4) = K by dsimp [K]; omega] using product
  have upper : f 2 ≤ A := (cap 2 two).trans size
  exact Nat.le_of_mul_le_mul_left
    (lower.trans (Nat.mul_le_mul_right _ upper)) (Nat.pow_pos (by decide))

open CatalyticQFT in
/-- Rounded CRT also reconstructs modulo an arbitrary positive target
modulus. Each arm and the correction can be emitted as unsigned residues. -/
theorem rounded_crt_modulo {I : Type} [Fintype I] [DecidableEq I]
    (q u : I → ℕ) (D X N : ℕ) (npos : 0 < N)
    (qpos : ∀ i, 0 < q i) (dpos : 0 < D) (budget : 4*Fintype.card I ≤ D)
    (small : 2*X < ∏ i, q i)
    (congruent : (∑ i, u i * (∏ j ∈ Finset.univ.erase i, q j)) ≡ X [MOD ∏ i, q i]) :
    let M := ∏ i, q i
    let T := ∑ i, ⌈(D : ℝ)*(u i : ℝ)/(q i : ℝ)⌉₊
    let total := (∑ i, (u i * (∏ j ∈ Finset.univ.erase i, q j)) % N) +
      (-(T/D : ℕ) * (M : ZMod N)).val
    total < (Fintype.card I+1)*N ∧ total % N = X % N := by
  let : NeZero N := ⟨npos.ne'⟩
  let M := ∏ i, q i
  let T := ∑ i, ⌈(D : ℝ)*(u i : ℝ)/(q i : ℝ)⌉₊
  let arm (i : I) := u i * (∏ j ∈ Finset.univ.erase i, q j)
  let correction : ZMod N := (-(T/D : ℕ) : ZMod N) * (M : ZMod N)
  have rounded : T/D = (∑ i, arm i)/M :=
    mask_crt_ceil_quotient q u D X qpos dpos budget small congruent
  have split : (∑ i, arm i) = (T/D)*M+X := by
    rw [rounded]
    apply mask_crt_split
    · change X < ∏ i, q i
      omega
    · exact congruent
  constructor
  · have arms : (∑ i, arm i % N) ≤ Fintype.card I*N := by
      simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] using
        (Finset.sum_le_sum (s := (Finset.univ : Finset I))
          (g := fun _ => N) (fun i _ => (Nat.mod_lt (arm i) npos).le))
    have fix : correction.val < N := ZMod.val_lt _
    change (∑ i, arm i % N)+correction.val < (Fintype.card I+1)*N
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_lt_add_of_le_of_lt arms fix
  · change ((∑ i, arm i % N)+correction.val) % N = X % N
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_add,Nat.cast_sum,ZMod.natCast_zmod_val]
    have each (i : I) : ((arm i % N : ℕ) : ZMod N) = (arm i : ZMod N) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 (Nat.mod_modEq _ _)
    simp_rw [each,← Nat.cast_sum]
    rw [split,Nat.cast_add,Nat.cast_mul]
    dsimp only [correction]
    ring

/-- Primes in the reconstruction bank, omitting 2 so every unit group
of a prime-power factor has cyclic logarithms. -/
abbrev OddBankPrime (K : ℕ) := {p : ℕ // p ∈ (Nat.primesLE K).erase 2}

def oddBankSize (K : ℕ) := Fintype.card (OddBankPrime K)

def oddBankPrime (K : ℕ) (i : Fin (oddBankSize K)) : ℕ :=
  ((Fintype.equivFin (OddBankPrime K)).symm i).val

def oddBankExponent (K : ℕ) (i : Fin (oddBankSize K)) : ℕ := (oddBankPrime K i).log K

def oddBankModulus (K : ℕ) (i : Fin (oddBankSize K)) : ℕ :=
  (oddBankPrime K i)^(oddBankExponent K i)

theorem oddBankSize_bound (K : ℕ) : oddBankSize K ≤ K+1 := by
  rw [oddBankSize,Fintype.card_coe]
  have sub : (Nat.primesLE K).erase 2 ⊆ Finset.range (K+1) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.mem_primesLE.mp (Finset.mem_erase.mp hp).2).1)
  simpa only [Finset.card_range] using Finset.card_le_card sub

theorem oddBankPrime_properties {K : ℕ} (hK : 7 ≤ K) (i : Fin (oddBankSize K)) :
    (oddBankPrime K i).Prime ∧ oddBankPrime K i ≠ 2 ∧ oddBankModulus K i ≤ K := by
  have h := Finset.mem_erase.mp ((Fintype.equivFin (OddBankPrime K)).symm i).property
  exact ⟨(Nat.mem_primesLE.mp h.2).2,h.1,(CatalyticQFT.mask_prime_power_range K hK).1 _ h.2⟩

theorem oddBankModulus_coprime {K : ℕ} (hK : 7 ≤ K) : Pairwise fun i j : Fin (oddBankSize K) =>
    (oddBankModulus K i).Coprime (oddBankModulus K j) := by
  intro i j ne
  have diff : oddBankPrime K i ≠ oddBankPrime K j := fun h =>
    ne ((Fintype.equivFin (OddBankPrime K)).symm.injective (Subtype.ext h))
  exact ((Nat.coprime_primes (oddBankPrime_properties hK i).1
    (oddBankPrime_properties hK j).1).mpr diff).pow _ _

private theorem oddBank_volume (m : ℕ) :
    2^(m+4) ≤ ∏ i : Fin (oddBankSize (2*(m+4))), oddBankModulus (2*(m+4)) i := by
  let K := 2*(m+4)
  let f (p : ℕ) := p^(p.log K)
  change 2^(m+4) ≤ ∏ i : Fin (Fintype.card (OddBankPrime K)),
    f (((Fintype.equivFin (OddBankPrime K)).symm i).val)
  rw [((Fintype.equivFin (OddBankPrime K)).symm).prod_comp (fun j => f j.val)]
  rw [← Finset.prod_subtype ((Nat.primesLE K).erase 2) (fun _ => Iff.rfl) f]
  exact odd_prime_power_product m

/-- All arithmetic correctness for the concrete odd bank, from its residue
inputs through reconstruction modulo the requested target. The remaining
physical step is the bank of reconstruction tables and the final remainder. -/
theorem selected_product_crt_correct {r : ℕ} (a : Fin r → ℕ) (n N : ℕ)
    (npos : 0 < N) (factors : ∀ i, a i ≤ 2^n) (x : Fin r → Bool) :
    let K := 2*(r*n+4)
    let s := oddBankSize K
    let q := oddBankModulus K
    let D : ℕ := 2^(Nat.clog 2 (s+1)+2)
    let weight (i : Fin s) := CatalyticQFT.maskCRTWeight q i
    let u (i : Fin s) := CatalyticQFT.maskCRTTable (q i) (weight i) (selectedProduct a x % q i)
      (CatalyticQFT.maskCRTWeight_coprime q (oddBankModulus_coprime (by dsimp [K]; omega)) i)
    let M := ∏ i, q i
    let T := ∑ i, ⌈(D : ℝ)*(u i : ℝ)/(q i : ℝ)⌉₊
    let total := (∑ i, (u i*weight i)%N)+(-((T/D : ℕ) : ZMod N)*(M : ZMod N)).val
    T/D ≤ s ∧ total < (s+1)*N ∧ total % N = selectedProduct a x % N := by
  dsimp only
  let K := 2*(r*n+4)
  let s := oddBankSize K
  let q := oddBankModulus K
  let D : ℕ := 2^(Nat.clog 2 (s+1)+2)
  let X := selectedProduct a x
  have hK : 7 ≤ K := by dsimp [K]; omega
  have pairs := oddBankModulus_coprime hK
  let weight (i : Fin s) := CatalyticQFT.maskCRTWeight q i
  let u (i : Fin s) := CatalyticQFT.maskCRTTable (q i) (weight i) (X % q i)
    (CatalyticQFT.maskCRTWeight_coprime q pairs i)
  have qpos (i : Fin s) : 0 < q i := Nat.pow_pos (oddBankPrime_properties hK i).1.pos
  have budget : 4*Fintype.card (Fin s) ≤ D := by
    dsimp only [D]
    rw [Fintype.card_fin,pow_add,show (2 : ℕ)^2 = 4 from rfl,Nat.mul_comm 4]
    exact Nat.mul_le_mul_right _ ((Nat.le_succ s).trans (Nat.le_pow_clog (by decide) _))
  have xb : X ≤ 2^(r*n) := by
    change (∏ i : Fin r, if x i then a i else 1) ≤ _
    calc
      _ ≤ ∏ _i : Fin r, (2:ℕ)^n := Finset.prod_le_prod (fun i _ => by
        split
        · exact factors i
        · exact Nat.pow_pos (by decide))
      _ = _ := by simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul,Nat.mul_comm n]
  have small : 2*X < ∏ i : Fin s, q i := by
    calc
      _ ≤ 2*2^(r*n) := Nat.mul_le_mul_left _ xb
      _ < 2^(r*n+4) := by
        rw [pow_add,Nat.mul_comm 2]
        exact Nat.mul_lt_mul_of_pos_left (by decide) (Nat.pow_pos (by decide))
      _ ≤ _ := oddBank_volume (r*n)
  have congruent : (∑ i : Fin s, u i * weight i) ≡ X [MOD ∏ i : Fin s, q i] := by
    apply CatalyticQFT.mask_crt_sum_modEq
    · exact (Finset.nodup_toList _).imp (fun h => pairs h)
    · intro i _
      exact ((CatalyticQFT.maskCRTTable_modEq (q i) (weight i) (X % q i)
        (CatalyticQFT.maskCRTWeight_coprime q pairs i) (qpos i)).2).trans (Nat.mod_modEq _ _)
  have ucap (i : Fin s) : u i < q i :=
    (CatalyticQFT.maskCRTTable_modEq (q i) (weight i) (X % q i)
      (CatalyticQFT.maskCRTWeight_coprime q pairs i) (qpos i)).1
  have rounding : (∑ i : Fin s, ⌈(D : ℝ)*(u i : ℝ)/(q i : ℝ)⌉₊) ≤ s*D := by
    calc
      _ ≤ ∑ _i : Fin s, D := by
        apply Finset.sum_le_sum
        intro i _
        apply Nat.ceil_le.mpr
        have qp : (0 : ℝ) < q i := by exact_mod_cast qpos i
        have cap : (u i : ℝ) ≤ q i := by exact_mod_cast (ucap i).le
        exact (div_le_iff₀ qp).mpr (mul_le_mul_of_nonneg_left cap (by positivity))
      _ = _ := by simp
  have cap : (∑ i : Fin s, ⌈(D : ℝ)*(u i : ℝ)/(q i : ℝ)⌉₊)/D ≤ s := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide) : 0 < D)).mpr
    rw [Nat.succ_mul]
    exact rounding.trans_lt (Nat.lt_add_of_pos_right (Nat.pow_pos (by decide)))
  have result := rounded_crt_modulo q u D X N npos qpos (Nat.pow_pos (by decide)) budget small congruent
  let M := ∏ i : Fin s, q i
  let T := ∑ i : Fin s, ⌈(D : ℝ)*(u i : ℝ)/(q i : ℝ)⌉₊
  let total := (∑ i : Fin s, (u i*weight i)%N)+(-((T/D : ℕ) : ZMod N)*(M : ZMod N)).val
  change T/D ≤ s ∧ total < (s+1)*N ∧ total % N = X % N
  refine ⟨cap,?_,?_⟩
  · have bound := result.1
    change total < (Fintype.card (Fin s)+1)*N at bound
    rw [Fintype.card_fin] at bound
    exact bound
  · exact result.2

open CatalyticQFT DyadicCatalysis in
/-- Each residue word feeds the rounded quotient and unsigned target
modulus arms in parallel. The weight replication is bounded by the
small CRT modulus cap, independently of the final modulus. -/
theorem reconstruction_arms_clean :
    ∃ C E P, ∀ (s b h n Q D N : ℕ) (q : Fin s → ℕ),
      (∀ i, 0 < q i ∧ q i ≤ Q) →
      ∀ pair : Pairwise (fun i j => (q i).Coprime (q j)),
      let read (x : Fin s × Fin b → Bool) (o : Fin s × (Fin h ⊕ Fin n)) :=
        let a := (wordValue (fun i => x (o.1,i))).toNat
        let u := maskCRTTable (q o.1) (maskCRTWeight q o.1) (a % q o.1)
          (maskCRTWeight_coprime q pair o.1)
        let v : ℕ := ⌈(D : ℝ)*(u : ℝ)/(q o.1 : ℝ)⌉₊
        let w := (u*maskCRTWeight q o.1) % N
        Sum.elim (fun i : Fin h => v.testBit i.val) (fun i : Fin n => w.testBit i.val) o.2
      DecoderOracle read
        (8*manySumDepth)
        (s*b+1+(s*b+1)*P+(3*(s*(h+n))*(b*Q+1)+s*(h+n))*(1+C*(b*Q+7)^E)) := by
  obtain ⟨C,E,P,H⟩ := maskVaryingTable_clean
  refine ⟨C,E,P,?_⟩
  intro s b h n Q D N q sizes pair read
  let O := Fin s × (Fin h ⊕ Fin n)
  let weight (o : O) (j : Fin b) := 2^j.val % q o.1
  let port (o : O) (j : Fin b) : Fin s × Fin b := (o.1,j)
  let truth (o : O) (x : ℕ) :=
    let u := maskCRTTable (q o.1) (maskCRTWeight q o.1) (x%q o.1) (maskCRTWeight_coprime q pair o.1)
    let v : ℕ := ⌈(D : ℝ)*(u : ℝ)/(q o.1 : ℝ)⌉₊
    let w := (u*maskCRTWeight q o.1) % N
    Sum.elim (fun i : Fin h => v.testBit i.val) (fun i : Fin n => w.testBit i.val) o.2
  have cap (o : O) (j : Fin b) : weight o j ≤ Q :=
    (Nat.mod_lt _ (sizes o.1).1).le.trans (sizes o.1).2
  obtain ⟨R,p,d,w,act⟩ := H Q weight port truth cap
  refine ⟨R,p,d,?_,?_⟩
  · simpa only [O,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin] using w
  · intro ψ
    rw [act]
    have eq : (fun x o => truth o (∑ j, weight o j*(x (port o j)).toNat)) = read := by
      funext x o
      let a := wordValue (fun i => x (o.1,i))
      have bits (i : Fin b) : x (o.1,i) = a.toNat.testBit i.val :=
        (congrFun ((wordEquiv b).apply_symm_apply (fun i => x (o.1,i))) i).symm
      have numeric : (∑ j : Fin b, 2^j.val*(x (o.1,j)).toNat) = a.toNat := by
        conv_lhs => simp only [bits]
        exact maskBinary_weight b a.toNat a.isLt
      have modEq : (∑ j : Fin b, weight o j*(x (port o j)).toNat) ≡ a.toNat [MOD q o.1] := by
        rw [← numeric]
        exact Nat.ModEq.sum (fun j _ => (Nat.mod_modEq (2^j.val) (q o.1)).mul Nat.ModEq.rfl)
      change truth o _ = truth o a.toNat
      unfold truth
      rw [show (∑ j : Fin b, weight o j*(x (port o j)).toNat) % q o.1 = a.toNat % q o.1 from modEq]
    rw [eq]

open CatalyticQFT DyadicCatalysis in
/-- Look up the unsigned residue of the CRT correction. The table
is addressed only by the high bits of the rounded total. -/
theorem reconstruction_correction_clean :
    ∃ C E, ∀ b d n M N : ℕ,
      DecoderOracle (fun (x : Fin (b+d) → Bool) (j : Fin n) =>
        (-(((wordValue x).toNat/2^d : ℕ) : ZMod N)*(M : ZMod N)).val.testBit j.val)
        (6*manySumDepth) ((3*n*(b*2^b+1)+n)*(1+C*(b*2^b+7)^E)) := by
  obtain ⟨C,E,H⟩ := maskWeightedTable_clean
  refine ⟨C,E,fun b d n M N => ?_⟩
  let weight (i : Fin b) := 2^i.val
  let port (_ : Fin n) (i : Fin b) : Fin (b+d) := ⟨i.val+d,Nat.add_lt_add_right i.isLt _⟩
  let table (j : Fin n) (a : ℕ) := (-(a : ZMod N)*(M : ZMod N)).val.testBit j.val
  obtain ⟨R,p,dep,sz,act⟩ := H weight port table
  have fit : (∑ i : Fin b, weight i) ≤ b*2^b := by
    calc
      _ ≤ ∑ _ : Fin b, 2^b := Finset.sum_le_sum (fun i _ =>
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) i.isLt.le)
      _ = _ := by simp
  refine ⟨R,p,dep,?_,?_⟩
  · simp only [Fintype.card_fin] at sz
    exact sz.trans (by gcongr)
  · intro ψ
    rw [act]
    have eq : (fun (x : Fin (b+d) → Bool) j => table j (∑ i : Fin b, weight i*(x (port j i)).toNat)) =
        fun x j => table j ((wordValue x).toNat/2^d) := by
      funext x j
      let v := wordValue (maskCRTHighWord b d x)
      have bits (i : Fin b) : x (port j i) = v.toNat.testBit i.val :=
        (congrFun ((wordEquiv b).apply_symm_apply (maskCRTHighWord b d x)) i).symm
      have count : (∑ i : Fin b, weight i*(x (port j i)).toNat) = (wordValue x).toNat/2^d := by
        simp only [bits,weight]
        rw [maskBinary_weight _ _ v.isLt]
        exact maskCRTHighWord_value b d x
      rw [count]
    rw [eq]

/-- The disjoint interval flags select the correction for a total
bounded by (s+1)N. This is the numerical contract of the final selector. -/
theorem bounded_remainder_intervals (s N x : ℕ) (npos : 0 < N) (cap : x < (s+1)*N) :
    x - (∑ j : Fin (s+1), if j.val*N ≤ x ∧ x < (j.val+1)*N then j.val*N else 0) = x % N := by
  let k : Fin (s+1) := ⟨x/N,(Nat.div_lt_iff_lt_mul npos).mpr cap⟩
  have lower : k.val*N ≤ x := Nat.div_mul_le_self _ _
  have upper : x < (k.val+1)*N := (Nat.div_lt_iff_lt_mul npos).mp (Nat.lt_succ_self _)
  have read : (∑ j : Fin (s+1), if j.val*N ≤ x ∧ x < (j.val+1)*N then j.val*N else 0) = k.val*N := by
    rw [Finset.sum_eq_single k (fun j _ hj => ?_) (by simp)]
    · exact ite_eq_left ⟨lower,upper⟩
    · apply ite_eq_right
      intro ⟨le,lt⟩
      have jlower : j.val ≤ k.val := (Nat.le_div_iff_mul_le npos).mpr le
      have jupper : k.val < j.val+1 := (Nat.div_lt_iff_lt_mul npos).mpr lt
      exact hj (Fin.ext (by omega))
  rw [read]
  have e := Nat.mod_add_div x N
  change x-(x/N)*N = _
  rw [Nat.mul_comm]
  omega

end
end DepthReduction.Exact.ShorModExp

module

public import DepthReduction.Uniform.ShorTables
public import DepthReduction.Uniform.ShorColumnSum

/-! # Dyadic CRT ranks and basis extension

The comparison uses the fractional part of a sum of binary
approximants to short quotients. A large modulus product appears in
the semantic bounds, but its binary digits are unnecessary for the
comparison. See Hesse–Allender–Barrington, Lemmas 4.2–4.4.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductReconstruct

open DepthReduction.Exact.CatalyticQFT

def product {s : ℕ} (q : Fin s → ℕ) : ℕ := ∏ i, q i

def cofactor {s : ℕ} (q : Fin s → ℕ) (i : Fin s) : ℕ :=
  ∏ j ∈ Finset.univ.erase i, q j

def weighted {s : ℕ} (q u : Fin s → ℕ) : ℕ :=
  ∑ i, u i*cofactor q i

/-- The sum of dyadic lower approximants, shifted up by the worst-case
error in units of its least significant bit. -/
def grid {s : ℕ} (q u : Fin s → ℕ) (D : ℕ) : ℕ :=
  (∑ i, (D*u i)/q i)+s

def fraction {s : ℕ} (q u : Fin s → ℕ) (D : ℕ) : ℕ := grid q u D % D

theorem product_pos {s : ℕ} (q : Fin s → ℕ) (positive : ∀ i, 0 < q i) :
    0 < product q :=
  Finset.prod_pos fun i _ => positive i

private theorem intervals {s : ℕ} (q u : Fin s → ℕ) (D : ℕ) (positive : ∀ i, 0 < q i) :
    D*weighted q u ≤ product q*grid q u D ∧
      product q*grid q u D ≤ D*weighted q u+product q*s := by
  have perRow (i : Fin s) : product q*(D*u i/q i) ≤ D*(u i*cofactor q i) ∧
      D*(u i*cofactor q i) ≤ product q*(D*u i/q i+1) := by
    have eq : q i*cofactor q i = product q := Finset.mul_prod_erase _ _ (Finset.mem_univ i)
    have lo : (D*u i/q i)*q i ≤ D*u i := Nat.div_mul_le_self _ _
    have hi : D*u i ≤ (D*u i/q i+1)*q i :=
      ((Nat.div_lt_iff_lt_mul (positive i)).mp (Nat.lt_succ_self _)).le
    have h₁ := Nat.mul_le_mul_right (cofactor q i) lo
    have h₂ := Nat.mul_le_mul_right (cofactor q i) hi
    exact ⟨by simpa only [mul_assoc, eq, Nat.mul_comm (D*u i/q i) (product q)]
        using h₁,
      by simpa only [mul_assoc, eq, Nat.mul_comm (D*u i/q i+1) (product q)]
        using h₂⟩
  have lo := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (perRow i).1)
  have hi := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (perRow i).2)
  simp only [← Finset.mul_sum] at lo hi
  constructor
  · unfold weighted grid
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hi
    exact hi
  · unfold weighted grid
    rw [Nat.mul_add]
    exact Nat.add_le_add_right lo _

/-- Exact rank and sharp fractional grid bounds. The scale may be
exponentially large, represented by its precision index in a caller. -/
theorem rank_and_fraction {s : ℕ} (q u : Fin s → ℕ) (D X : ℕ)
    (positive : ∀ i, 0 < q i) (precision : s*product q < D)
    (range : X < product q) (repr : weighted q u ≡ X [MOD product q]) :
    grid q u D / D = weighted q u / product q ∧
      D*X ≤ product q * fraction q u D ∧
      product q * fraction q u D ≤ D*X + product q*s := by
  let P := product q
  let S := weighted q u
  let G := grid q u D
  let t := S/P
  have Ppos : 0 < P := product_pos q positive
  have Dpos : 0 < D := by omega
  have eq : S = t*P+X := mask_crt_split S P X range repr
  obtain ⟨gl, gh⟩ := intervals q u D positive
  change D*S ≤ P*G at gl
  change P*G ≤ D*S+P*s at gh
  change s*P < D at precision
  have scaled : D*S = P*(t*D)+D*X := by rw [eq]; ring
  have step := Nat.mul_le_mul_left D (Nat.succ_le_of_lt range)
  change D*(X+1) ≤ D*P at step
  rw [Nat.mul_add, Nat.mul_one] at step
  have lower : t*D ≤ G := by
    apply Nat.le_of_mul_le_mul_left (c := P) _ Ppos
    rw [scaled] at gl
    omega
  have upper : G < (t+1)*D := by
    apply Nat.lt_of_mul_lt_mul_left (a := P)
    have eq₁ : P*((t+1)*D) = P*(t*D)+D*P := by ring
    rw [scaled] at gh
    rw [eq₁]
    have ps : P*s < D := by simpa only [Nat.mul_comm] using precision
    omega
  have rank : G/D = t := by
    have l := (Nat.le_div_iff_mul_le Dpos).mpr lower
    have h := (Nat.div_lt_iff_lt_mul Dpos).mpr upper
    omega
  have coords : P*G = P*(t*D)+P*fraction q u D := by
    have decomp := Nat.mod_add_div G D
    rw [rank] at decomp
    change P*G = P*(t*D)+P*(G%D)
    calc
      P*G = P*(G%D+D*t) := congrArg (P*·) decomp.symm
      _ = _ := by ring
  rw [scaled, coords] at gl gh
  change G/D = t ∧ D*X ≤ P*fraction q u D ∧ P*fraction q u D ≤ D*X+P*s
  exact ⟨rank, by omega, by omega⟩

/-- Comparison in the same CRT basis using only the fractional grid.
The strict separation follows from a one-unit difference in the
original represented integers. -/
theorem fraction_lt_iff {s : ℕ} (q u v : Fin s → ℕ) (D X Y : ℕ)
    (positive : ∀ i, 0 < q i) (precision : s*product q < D)
    (hx : X < product q) (hy : Y < product q)
    (ux : weighted q u ≡ X [MOD product q])
    (vy : weighted q v ≡ Y [MOD product q]) (coherent : X = Y → u = v) :
    fraction q u D < fraction q v D ↔ X < Y := by
  obtain ⟨_, xl, xh⟩ := rank_and_fraction q u D X positive precision hx ux
  obtain ⟨_, yl, yh⟩ := rank_and_fraction q v D Y positive precision hy vy
  have step : product q*s < D := by simpa only [Nat.mul_comm] using precision
  constructor
  · intro lt
    by_contra! bigger
    have d := Nat.mul_le_mul_left D bigger
    have pq := Nat.mul_lt_mul_of_pos_left lt (product_pos q positive)
    by_cases eq : X = Y
    · rw [coherent eq] at lt
      exact (lt_irrefl _ lt)
    · have strict : Y+1 ≤ X := by omega
      have h := Nat.mul_le_mul_left D strict
      rw [Nat.mul_add, Nat.mul_one] at h
      omega
  · intro lt
    apply Nat.lt_of_mul_lt_mul_left (a := product q)
    have h := Nat.mul_le_mul_left D (show X+1 ≤ Y by omega)
    rw [Nat.mul_add, Nat.mul_one] at h
    omega

/-- A polynomial precision index from a bound on the bit size of the
short moduli, without forming their product. -/
theorem dyadic_precision {s b : ℕ} (q : Fin s → ℕ) (small : ∀ i, q i ≤ 2^b) :
    s*product q < 2^(b*s+s) := by
  have P : product q ≤ 2^(b*s) := by
    calc
      _ ≤ ∏ _ : Fin s, 2^b := Finset.prod_le_prod fun i _ => small i
      _ = _ := by simp [← pow_mul]
  have h := Nat.lt_two_pow_self (n := s)
  rw [pow_add]
  calc
    _ ≤ s*2^(b*s) := Nat.mul_le_mul_left s P
    _ < 2^s*2^(b*s) := Nat.mul_lt_mul_of_pos_right h (by positivity)
    _ = _ := Nat.mul_comm ..

/-- Canonical CRT coefficients from short observations, with the
coprimality proof retained as a semantic index. -/
noncomputable def coefficients {s : ℕ} (q : Fin s → ℕ)
    (pair : Pairwise (fun i j => (q i).Coprime (q j))) (obs : Fin s → ℕ) : Fin s → ℕ :=
  fun i => maskCRTTable (q i) (cofactor q i) (obs i) (maskCRTWeight_coprime q pair i)

theorem coefficients_repr {s : ℕ} (q : Fin s → ℕ)
    (pair : Pairwise (fun i j => (q i).Coprime (q j))) (positive : ∀ i, 0 < q i)
    (obs : Fin s → ℕ) (X : ℕ) (agrees : ∀ i, obs i ≡ X [MOD q i]) :
    weighted q (coefficients q pair obs) ≡ X [MOD product q] := by
  apply mask_crt_sum_modEq
  · exact (Finset.nodup_toList _).imp (fun h => pair h)
  · intro i _
    exact (maskCRTTable_modEq _ _ _ (maskCRTWeight_coprime q pair i) (positive i)).2.trans (agrees i)

/-- Numeric comparison on canonical residues, so equality produces
the same finite list of quotient approximants. -/
theorem fraction_compare {s : ℕ} (q : Fin s → ℕ)
    (pair : Pairwise (fun i j => (q i).Coprime (q j))) (positive : ∀ i, 0 < q i)
    (D X Y : ℕ) (precision : s*product q < D) (hx : X < product q) (hy : Y < product q) :
    fraction q (coefficients q pair (fun i => X%q i)) D <
      fraction q (coefficients q pair (fun i => Y%q i)) D ↔ X < Y :=
  fraction_lt_iff q _ _ D X Y positive precision hx hy
    (coefficients_repr q pair positive _ X (fun i => Nat.mod_modEq X (q i)))
    (coefficients_repr q pair positive _ Y (fun i => Nat.mod_modEq Y (q i)))
    (fun h => by rw [h])

/-- The candidate represented by old residues and a trial residue in
the added modulus. This is a semantic witness for the short candidate
scan. Evaluating the definition is unnecessary for the comparison. -/
def candidate (M p : ℕ) (coprime : M.Coprime p) (X : ℕ) (c : Fin p) : ℕ :=
  (Nat.chineseRemainder coprime X c.val).val

theorem candidate_lt_iff (M p X : ℕ) (coprime : M.Coprime p)
    (range : X < M) (pPositive : 0 < p) (c : Fin p) :
    candidate M p coprime X c < M ↔ c.val = X % p := by
  let C := candidate M p coprime X c
  have cm : C ≡ X [MOD M] := (Nat.chineseRemainder coprime X c.val).prop.1
  have cp : C ≡ c.val [MOD p] := (Nat.chineseRemainder coprime X c.val).prop.2
  constructor
  · intro h
    have equal : C = X := cm.eq_of_lt_of_lt h range
    exact (Nat.mod_eq_of_lt c.isLt).symm.trans (equal ▸ cp).symm
  · intro h
    have xp : X ≡ c.val [MOD p] := by rw [h]; exact (Nat.mod_modEq X p).symm
    have xc : X ≡ C [MOD M*p] :=
      Nat.chineseRemainder_modEq_unique coprime Nat.ModEq.rfl xp
    have cb : C < M*p :=
      Nat.chineseRemainder_lt_mul coprime X c.val (by omega) pPositive.ne'
    have xb := range.trans_le (Nat.le_mul_of_pos_right M pPositive)
    change C < M
    rw [← xc.eq_of_lt_of_lt xb cb]
    exact range

def extensionModuli {s : ℕ} (q : Fin s → ℕ) (p : ℕ) : Fin (s+1) → ℕ := Fin.cases p q

theorem extensionProduct {s : ℕ} (q : Fin s → ℕ) (p : ℕ) :
    product (extensionModuli q p) = product q*p := by
  simp [product, extensionModuli, Fin.prod_univ_succ, Nat.mul_comm]

/-- HAB's small-candidate test. The old residue vector is held fixed,
and the extra coordinate is scanned over its short range. The unique
candidate passing the fractional comparison yields the new residue. -/
theorem basis_extension_test {s : ℕ} (q : Fin s → ℕ) (p D X : ℕ)
    (pair : Pairwise (fun i j => (extensionModuli q p i).Coprime (extensionModuli q p j)))
    (positive : ∀ i, 0 < extensionModuli q p i)
    (precision : (s+1)*product (extensionModuli q p) < D)
    (proper : 1 < p) (coprime : (product q).Coprime p) (range : X < product q)
    (c : Fin p) :
    let q' := extensionModuli q p
    let obs : Fin (s+1) → ℕ := Fin.cases c.val (fun i => X%q i)
    let reference : Fin (s+1) → ℕ := Fin.cases (product q%p) (fun _ => 0)
    fraction q' (coefficients q' pair obs) D < fraction q' (coefficients q' pair reference) D
      ↔ c.val = X%p := by
  dsimp only
  let M := product q
  let C := candidate M p coprime X c
  let q' := extensionModuli q p
  have productEq : product q' = M*p := extensionProduct q p
  have cFit : C < product q' := by
    rw [productEq]
    exact Nat.chineseRemainder_lt_mul coprime X c.val (by omega) (by omega)
  have mFit : M < product q' := by
    rw [productEq]
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left proper (show 0 < M by omega)
  have cm : C ≡ X [MOD M] := (Nat.chineseRemainder coprime X c.val).prop.1
  have cp : C ≡ c.val [MOD p] := (Nat.chineseRemainder coprime X c.val).prop.2
  have cObs : (fun i : Fin (s+1) => C % q' i) = Fin.cases c.val (fun i => X%q i) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change C % p = c.val
      change C % p = c.val % p at cp
      exact cp.trans (Nat.mod_eq_of_lt c.isLt)
    · change C % q j = X % q j
      exact cm.of_dvd (Finset.dvd_prod_of_mem q (Finset.mem_univ j))
  have mObs : (fun i : Fin (s+1) => M % q' i) = Fin.cases (M%p) (fun _ => 0) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact Nat.mod_eq_zero_of_dvd (Finset.dvd_prod_of_mem q (Finset.mem_univ j))
  have iff := fraction_compare q' pair positive D C M precision cFit mFit
  rw [cObs, mObs] at iff
  exact iff.trans (candidate_lt_iff M p X coprime range (by omega) c)


/-- The CRT coefficient depends only on the cofactor's short residue,
so reading it never requires the cofactor's binary representation. -/
theorem coefficient_reduced (q Q a : ℕ) (h : Q.Coprime q) :
    ∃ reduced : (Q%q).Coprime q,
      maskCRTTable q (Q%q) a reduced = maskCRTTable q Q a h := by
  have hc : (Q%q).Coprime q := by
    change (Q%q).gcd q = 1
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact h
  refine ⟨hc, ?_⟩
  have units : ZMod.unitOfCoprime (Q%q) hc = ZMod.unitOfCoprime Q h := by
    apply Units.ext
    rw [ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, ZMod.natCast_mod]
  unfold maskCRTTable
  rw [units]

/-- Once the bounded rank is known, base extension to any short
modulus needs only the residues of the modulus product and cofactors. -/
theorem small_modulus_product {s : ℕ} (q u : Fin s → ℕ) (D X p : ℕ)
    (positive : ∀ i, 0 < q i) (precision : s*product q < D)
    (range : X < product q) (repr : weighted q u ≡ X [MOD product q]) :
    (∑ i, (u i : ZMod p)*((cofactor q i % p : ℕ) : ZMod p)) -
      (grid q u D/D : ℕ)*((product q%p : ℕ) : ZMod p) = (X : ZMod p) := by
  have parts := (rank_and_fraction q u D X positive precision range repr).1
  have split := congrArg (fun a : ℕ => (a : ZMod p))
    (mask_crt_split (weighted q u) (product q) X range repr)
  simp only [ZMod.natCast_mod, parts]
  push_cast at split
  have w : (weighted q u : ZMod p) = ∑ i, (u i : ZMod p)*(cofactor q i : ℕ) := by
    unfold weighted
    push_cast
    rfl
  rw [← w, split]
  ring

/-- HAB Lemma 4.2 in the more general form with a short numerator.
The parity of the remainder equals the parity of the quotient when
the numerator is even and the divisor is odd. -/
theorem quotient_parity (q u e : ℕ) (odd : q%2 = 1) (positive : 0 < e) :
    ((2^e*u)/q).testBit 0 = ((2^e*u)%q).testBit 0 := by
  let A := 2^e*u
  have ae : A%2 = 0 := by
    obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
    dsimp [A]
    rw [pow_succ, Nat.mul_right_comm]
    omega
  have split := congrArg (· % 2) (Nat.mod_add_div A q)
  rw [Nat.add_mod, Nat.mul_mod q, odd, one_mul, Nat.mod_mod, ae] at split
  have a := Nat.mod_lt (A%q) (by decide : 0 < (2 : ℕ))
  have b := Nat.mod_lt (A/q) (by decide : 0 < (2 : ℕ))
  have equal : (A/q)%2 = (A%q)%2 := by omega
  change (A/q).testBit 0 = (A%q).testBit 0
  rw [Nat.testBit_zero, Nat.testBit_zero, equal]

/-- Each bit below the binary scale of a truncated quotient can be
read by a modular powering computation on a short odd modulus. -/
theorem quotient_grid_bit (q u d j : ℕ) (odd : q%2 = 1) (low : j < d) :
    ((2^d*u)/q).testBit j = ((2^(d-j)*u)%q).testBit 0 := by
  have shift : ((2^d*u)/q)/2^j = (2^(d-j)*u)/q := by
    rw [Nat.div_div_eq_div_mul, show 2^d*u = (2^(d-j)*u)*2^j by
      calc
        _ = 2^(d-j+j)*u := by rw [Nat.sub_add_cancel low.le]
        _ = _ := by rw [pow_add]; ring,
      Nat.mul_div_mul_right _ _ (by positivity)]
  have h := congrArg (fun a : ℕ => a.testBit 0) shift
  rw [Nat.testBit_div_two_pow, Nat.zero_add] at h
  exact h.trans (quotient_parity q u (d-j) odd (by omega))

open CircuitCode SerializedScan

/-- Unary short divisor and numerator; the trailer may provide a
polynomial budget for the precision index in a composing query. -/
def quotientTape (q u : ℕ) (tail : List Bool) : Input :=
  Input.ofList (putNat q ++ putNat u ++ tail)

private def doubleResidue : Code 4 :=
  .set 2 (.arith .mod (.arith .add (.reg 2) (.reg 2)) (.reg 1))

/-- Read bit zero of `floor(2^position * u/q)` for odd q and
positive position. Only the bounded residue is doubled. -/
@[no_expose] def quotientDigit : Query :=
  .counter ⟨3, 1, .seq (unary 0 1) (.seq (unary 0 2)
    (.seq (.set 2 (.arith .mod (.reg 2) (.reg 1)))
      (.seq (.repeat .position doubleResidue) (.set 0 (.arith .mod (.reg 2) (.const 2))))))⟩

private theorem doubleResidue_correct {cap : ℕ} (input : Input) (pos q : ℕ)
    (small : 2*q < cap) (positive : 0 < q) (s : Fin 4 → Fin cap)
    (modulus : (s 1).val = q) (current : (s 2).val < q) :
    let t := doubleResidue.run (by omega : 0 < cap) input pos s
    (t 1).val = q ∧ (t 2).val = (2*(s 2).val)%q := by
  have bound : 2*(s 2).val < cap := by omega
  have modulo : (2*(s 2).val)%q < cap := (Nat.mod_lt _ positive).trans (by omega)
  simp [doubleResidue, Code.run, Expr.eval, Arith.eval, modulus,
    ← two_mul, Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt modulo]

/-- A fixed counter query for every requested short quotient digit. -/
theorem quotientDigit_eval (q u e : ℕ) (tail : List Bool)
    (odd : q%2 = 1) (prec : 0 < e) (small : e < ((quotientTape q u tail).length+2)^2) :
    (quotientDigit.eval (quotientTape q u tail) e).testBit 0 =
      ((2^e*u)/q).testBit 0 := by
  let input := quotientTape q u tail
  let L := input.length
  let cap := (L+2)^2
  have len : L = q+u+2+tail.length := by
    simp [L,input, quotientTape, Input.ofList, putNat]
    omega
  have fit : 2*L+2 < cap := by dsimp [cap]; nlinarith
  have qpos : 0 < q := by omega
  have hp : 0 < cap := by omega
  have hcap : 2 < cap := by omega
  let z : Fin 4 → Fin cap := fun _ => ⟨0,hp⟩
  let a := (unary (0 : Fin 4) 1).run hp input e z
  let b := (unary (0 : Fin 4) 2).run hp input e a
  have ha := unary_correct input e (by omega) z 0 1 (by decide) [] (putNat u ++ tail) q
    (by simp [input, quotientTape, List.append_assoc]) (by change L < cap; omega) rfl
  have hb := unary_correct input e (by omega) a 0 2 (by decide) (putNat q) tail u
    rfl (by change L < cap; omega) (by simpa using ha.1)
  have bq : (b 1).val = q :=
    (congrArg Fin.val (hb.2.2 1 (by decide) (by decide))).trans ha.2.1
  have bu : (b 2).val = u := hb.2.1
  let c := (Code.set 2 (.arith .mod (.reg 2) (.reg 1))).run hp input e b
  have cq : (c 1).val = q := bq
  have cu : (c 2).val = u%q := by
    simp [c, Code.run, Expr.eval, Arith.eval, bu, bq,
      Nat.mod_eq_of_lt ((Nat.mod_lt u qpos).trans (by omega : q < cap))]
  let step := doubleResidue.run hp input e
  have run (j : ℕ) :
      let x := step^[j] c
      (x 1).val = q ∧ (x 2).val = (2^j*u)%q := by
    induction j with
    | zero => simp [cq, cu]
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨m,r⟩ := doubleResidue_correct input e q (by omega) qpos (step^[j] c) ih.1
        (by rw [ih.2]; exact Nat.mod_lt _ qpos)
      refine ⟨m,r.trans ?_⟩
      rw [ih.2, pow_succ]
      have eq : 2^j*2*u = 2*(2^j*u) := by ring
      rw [eq]
      exact (Nat.ModEq.refl 2).mul (Nat.mod_modEq (2^j*u) q)
  have count : (Expr.position.eval hp input e c).val = e := Nat.mod_eq_of_lt small
  let v := step^[(Expr.position.eval hp input e c).val] c
  change ((Function.update v 0 ((Expr.arith .mod (.reg 2) (.const 2)).eval hp input e v) 0).val).testBit 0 = _
  have vv : (v 2).val = (2^e*u)%q := by
    change (step^[(Expr.position.eval hp input e c).val] c 2).val = _
    rw [count]
    exact (run e).2
  simp only [Function.update_self, Expr.eval, Arith.eval, vv, Nat.mod_eq_of_lt hcap,
    Nat.mod_eq_of_lt ((Nat.mod_lt _ (by decide : 0 < (2 : ℕ))).trans hcap)]
  rw [Nat.testBit_zero, Nat.mod_mod, ← Nat.testBit_zero]
  exact (quotient_parity q u e odd prec).symm

theorem quotientDigit_grid (q u d j : ℕ) (tail : List Bool)
    (odd : q%2 = 1) (low : j < d) (small : d < ((quotientTape q u tail).length+2)^2) :
    (quotientDigit.eval (quotientTape q u tail) (d-j)).testBit 0 =
      ((2^d*u)/q).testBit j := by
  rw [quotientDigit_eval q u (d-j) tail odd (by omega) (by omega)]
  rw [quotient_parity q u (d-j) odd (by omega), quotient_grid_bit q u d j odd low]

theorem quotientDigit_workspace :
    ∃ C, ∀ size, quotientDigit.workspaceBits size ≤ C*Nat.clog 2 (size+2) :=
  ⟨_, quotientDigit.workspaceBits_le⟩

/-- Low-endian columns for the grid sum. Row zero is the bias;
the other rows carry the truncated short quotients. -/
def gridRows {s : ℕ} (q u : Fin s → ℕ) (d : ℕ) : Fin (s+1) → BitVec d :=
  Fin.cases (BitVec.ofNat d s) (fun i => BitVec.ofNat d ((2^d*u i)/q i))

/-- Once the short quotient digits have been streamed into the
virtual row tape, the fixed carry query returns the low fractional
grid bit. Neither the exact rank nor a wide product is on that tape. -/
theorem gridBit_eval {s : ℕ} (q u : Fin s → ℕ) (d : ℕ) (j : Fin d)
    (proper : ∀ i, u i < q i) (bias : s < 2^d) :
    (ShorColumnSum.sumBitQuery.eval (ShorColumnSum.sumTape (gridRows q u d) []) j.val).testBit 0 =
      (fraction q u (2^d)).testBit j.val := by
  have total : (∑ i, (gridRows q u d i).toNat) = grid q u (2^d) := by
    rw [Fin.sum_univ_succ]
    have head : (gridRows q u d 0).toNat = s := by
      simp [gridRows, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bias]
    have rest (i : Fin s) : (gridRows q u d i.succ).toNat = (2^d*u i)/q i := by
      have qpos : 0 < q i := (Nat.zero_le _).trans_lt (proper i)
      have fit : (2^d*u i)/q i < 2^d := (Nat.div_lt_iff_lt_mul qpos).mpr
        (Nat.mul_lt_mul_of_pos_left (proper i) (by positivity))
      simp [gridRows, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
    simp only [head, rest, grid, Nat.add_comm]
  have pos : j.val ≤ (ShorColumnSum.sumTape (gridRows q u d) []).length := by
    unfold ShorColumnSum.sumTape
    rw [ShorPowerTape.factorTape_length]
    have := j.isLt
    omega
  rw [ShorColumnSum.sumBitQuery_eval _ _ _ pos, total]
  cases h : (grid q u (2^d)).testBit j.val <;>
    simp [h, fraction, Nat.testBit_mod_two_pow, j.isLt]

end DepthReduction.Uniform.ShorProductReconstruct

module

public import DepthReduction.Uniform.ShorCRTBankRank

/-! # Explicit short-prime supply for CRT bit extraction

The auxiliary CRT bases need blocks of distinct odd primes beyond the
largest prime in the original base. A bound from the least common
multiple supplies a polynomial cutoff. The existing verified prime
rank query enumerates the block coordinates.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductPrimePool

open ShorCRTBankQuery ShorCRTBankRank DepthReduction.Exact.ShorModExp

def primePoolBound (lower count : ℕ) : ℕ := 4*(lower+count+2)^2

private theorem primeCount_poolBound (lower count : ℕ) :
    lower+count+2 < (Nat.primesLE (primePoolBound lower count)).card := by
  let t := lower+count+2
  let bound := primePoolBound lower count
  have relation : bound = 4*t^2 := rfl
  have tBig : 2 ≤ t := by dsimp [t]; omega
  have enough : 7 ≤ bound := by rw [relation]; nlinarith
  have wide : bound ≤ 2^(2*(t+1)) := by
    have short : 2*t ≤ 2^(t+1) := by
      have ht : t < 2^t := Nat.lt_two_pow_self
      rw [pow_succ]
      omega
    rw [relation, Nat.mul_comm 2, Nat.pow_mul]
    calc
      _ = (2*t)^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left short _
  by_contra! small
  have lcmLe : Nat.lcmUpto bound ≤ bound^(Nat.primesLE bound).card := by
    rw [Nat.lcmUpto_eq_prod_pow_log]
    calc
      _ ≤ ∏ _ ∈ Nat.primesLE bound, bound := by
        apply Finset.prod_le_prod
        intro p _
        exact Nat.pow_log_le_self _ (by omega)
      _ = _ := Finset.prod_const _
  have upper : 2^bound ≤ 2^(2*(t+1)*t) := by
    calc
      _ ≤ Nat.lcmUpto bound := Chebyshev.two_pow_le_lcmUpto enough
      _ ≤ bound^(Nat.primesLE bound).card := lcmLe
      _ ≤ (2^(2*(t+1)))^(Nat.primesLE bound).card := Nat.pow_le_pow_left wide _
      _ ≤ (2^(2*(t+1)))^t := Nat.pow_le_pow_right (by positivity) small
      _ = _ := (Nat.pow_mul 2 (2*(t+1)) t).symm
  have short : 2*(t+1)*t < bound := by rw [relation]; nlinarith
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) short)) upper

/-- The verified odd-prime enumeration at the polynomial cutoff has
room for the full lower prefix and every new block coordinate. -/
theorem oddPrimePool_room (lower count : ℕ) :
    oddBankSize lower+count ≤ oddBankSize (primePoolBound lower count) := by
  have lo := oddBankSize_bound lower
  have total := primeCount_poolBound lower count
  have b2 : 2 ≤ primePoolBound lower count := by unfold primePoolBound; nlinarith
  have htwo : 2 ∈ Nat.primesLE (primePoolBound lower count) :=
    Nat.mem_primesLE.mpr ⟨b2,Nat.prime_two⟩
  have card := Finset.card_erase_add_one htwo
  simp only [oddBankSize, Fintype.card_coe] at lo ⊢
  omega

def auxiliaryRank (lower count : ℕ) (i : Fin count) : Fin (oddBankSize (primePoolBound lower count)) :=
  ⟨oddBankSize lower+i.val, by
    have room := oddPrimePool_room lower count
    exact (Nat.add_lt_add_left i.isLt _).trans_le room⟩

def auxiliaryPrime (lower count : ℕ) (i : Fin count) : ℕ :=
  sortedPrime (primePoolBound lower count) (auxiliaryRank lower count i)

theorem auxiliaryPrime_bounds (lower count : ℕ) (i : Fin count) :
    lower < auxiliaryPrime lower count i ∧
      auxiliaryPrime lower count i ≤ primePoolBound lower count ∧
      Nat.Prime (auxiliaryPrime lower count i) ∧ auxiliaryPrime lower count i ≠ 2 := by
  let limit := primePoolBound lower count
  let rank := auxiliaryRank lower count i
  let p := (sortedBank limit) rank
  have bits := Finset.mem_erase.mp p.property
  have qp := Nat.mem_primesLE.mp bits.2
  change lower < p.val ∧ p.val ≤ limit ∧ p.val.Prime ∧ p.val ≠ 2
  refine ⟨?_, qp.1, qp.2, bits.1⟩
  by_contra! short
  let earlier : Fin (rank.val+1) → Fin (oddBankSize limit) :=
    fun j => ⟨j, j.isLt.trans_le rank.isLt⟩
  have below (j : Fin (rank.val+1)) : (sortedBank limit (earlier j)).val ≤ p.val := by
    apply (sortedBank limit).monotone
    change j.val ≤ rank.val
    omega
  let into : Fin (rank.val+1) → OddBankPrime lower := fun j =>
    let entry := sortedBank limit (earlier j)
    let facts := Finset.mem_erase.mp entry.property
    ⟨entry.val, Finset.mem_erase.mpr ⟨facts.1,
      Nat.mem_primesLE.mpr ⟨(below j).trans short, (Nat.mem_primesLE.mp facts.2).2⟩⟩⟩
  have inj : Function.Injective into := by
    intro a b eq
    have values := congrArg Subtype.val eq
    have numbered := (sortedBank limit).injective (Subtype.ext values)
    have indices := congrArg (fun (j : Fin (oddBankSize limit)) => j.val) numbered
    exact Fin.ext indices
  have room := Fintype.card_le_of_injective into inj
  rw [Fintype.card_fin] at room
  change rank.val+1 ≤ oddBankSize lower at room
  change oddBankSize lower+i.val+1 ≤ oddBankSize lower at room
  omega

theorem auxiliaryPrime_injective (lower count : ℕ) :
    Function.Injective (auxiliaryPrime lower count) := by
  intro a b eq
  have equal := (sortedBank _).injective (Subtype.ext eq)
  have index := congrArg Fin.val equal
  change oddBankSize lower+a.val = oddBankSize lower+b.val at index
  exact Fin.ext (by omega)

theorem auxiliaryPrime_eval (lower count : ℕ) (i : Fin count) :
    primeAtRank.eval (padding (primePoolBound lower count))
      (oddPrimeCount.eval (padding lower) 0+i.val) = auxiliaryPrime lower count i := by
  rw [oddPrimeCount_eval]
  exact primeAtRank_eval (primePoolBound lower count) (auxiliaryRank lower count i)

def auxiliaryBlock (lower blocks width : ℕ) (i : Fin blocks) (j : Fin width) : ℕ :=
  auxiliaryPrime lower (blocks*width) (finProdFinEquiv (i,j))

theorem auxiliaryBlock_odd (lower blocks width : ℕ) (i : Fin blocks) (j : Fin width) :
    Odd (auxiliaryBlock lower blocks width i j) := by
  obtain ⟨_,_,p,h⟩ := auxiliaryPrime_bounds lower (blocks*width) (finProdFinEquiv (i,j))
  exact p.odd_of_ne_two h

theorem auxiliaryBlock_product_large (lower blocks width : ℕ) (i : Fin blocks) :
    2^width ≤ ∏ j, auxiliaryBlock lower blocks width i j := by
  calc
    _ = ∏ _ : Fin width, (2 : ℕ) := by simp
    _ ≤ _ := by
      apply Finset.prod_le_prod
      intro j _
      exact (auxiliaryPrime_bounds lower (blocks*width) (finProdFinEquiv (i,j))).2.2.1.two_le

theorem auxiliaryBlock_products_coprime (lower blocks width : ℕ) :
    Pairwise fun i k : Fin blocks => Nat.Coprime
      (∏ j, auxiliaryBlock lower blocks width i j) (∏ l, auxiliaryBlock lower blocks width k l) := by
  intro i k distinct
  apply Nat.coprime_prod_left_iff.mpr
  intro j _
  apply Nat.coprime_prod_right_iff.mpr
  intro l _
  have neq : auxiliaryBlock lower blocks width i j ≠ auxiliaryBlock lower blocks width k l := by
    intro eq
    have pairs := finProdFinEquiv.injective (auxiliaryPrime_injective lower (blocks*width) eq)
    exact distinct (congrArg Prod.fst pairs)
  exact (Nat.coprime_primes
    (auxiliaryPrime_bounds lower (blocks*width) (finProdFinEquiv (i,j))).2.2.1
    (auxiliaryPrime_bounds lower (blocks*width) (finProdFinEquiv (k,l))).2.2.1).mpr neq

end DepthReduction.Uniform.ShorProductPrimePool

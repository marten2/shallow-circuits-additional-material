module

public import DepthReduction.Efficient.RelayFrame

/-! # Finite roles for a coherent Clifford relay

The serial Clifford word may be arbitrarily long. Both correction phases
and the binary transfer depend on multiplicities modulo a fixed integer,
so the physical relay can use a fixed quadratic number of roles.
-/

@[expose] public section
namespace DepthReduction.Efficient.Relay
open Circuit Seed Seed.Native

namespace RecordPhase

variable {A : Type} [DecidableEq A] [Fintype A]

abbrev SinglePort (A : Type) := A × Fin 3
abbrev PairPort (A : Type) := A × A

def singleSource (p : RecordPhase A) (r : SinglePort A) : Option A :=
  if r.2.val < p.singles.count r.1 % 4 then some r.1 else none

def pairLeft (p : RecordPhase A) (r : PairPort A) : Option A :=
  if p.pairs.count r % 2 = 1 then some r.1 else none

def pairRight (p : RecordPhase A) (r : PairPort A) : Option A :=
  if p.pairs.count r % 2 = 1 then some r.2 else none

/-- Read a copied port; unused ports stay at zero. -/
def readPort (x : A → Bool) (i : Option A) : Bool := (i.map x).getD false

private theorem list_count_all {U : Type*} [DecidableEq U] [Fintype U]
    (xs : List U) (f : U → ℂ) :
    (xs.map f).prod = ∏ i, f i ^ xs.count i := by
  rw [Finset.prod_list_map_count]
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ h
  simp [List.count_eq_zero_of_not_mem (fun hi => h (List.mem_toFinset.mpr hi))]

theorem single_product (p : RecordPhase A) (x : A → Bool) :
    (∏ r : SinglePort A, rotate (readPort x (singleSource p r))) =
      (p.singles.map (rotate ∘ x)).prod := by
  rw [Fintype.prod_prod_type, list_count_all]
  apply Finset.prod_congr rfl
  intro i _
  change (∏ r : Fin 3, rotate (readPort x (singleSource p (i,r)))) =
    rotate (x i) ^ p.singles.count i
  have term (r : Fin 3) : rotate (readPort x (singleSource p (i,r))) =
      if r.val < p.singles.count i % 4 then rotate (x i) else 1 := by
    by_cases h : r.val < p.singles.count i % 4 <;> simp [singleSource,readPort,h,rotate]
  have fourth : rotate (x i)^4 = 1 := by
    cases x i <;> simp [rotate,show (4:ℕ)=2*2 by decide]
  conv_rhs => rw [← Nat.mod_add_div (p.singles.count i) 4, pow_add,pow_mul,fourth,one_pow,mul_one]
  simp only [term,Fin.prod_univ_three]
  have bound := Nat.mod_lt (p.singles.count i) (by decide : 0 < 4)
  generalize he : p.singles.count i % 4 = v at *
  interval_cases v <;> simp <;> ring

theorem pair_product (p : RecordPhase A) (x : A → Bool) :
    (∏ r : PairPort A, Slots.phase (readPort x (pairLeft p r) && readPort x (pairRight p r))) =
      (p.pairs.map fun (a,b) => Slots.phase (x a && x b)).prod := by
  rw [list_count_all]
  apply Finset.prod_congr rfl
  intro r _
  let b := x r.1 && x r.2
  have term : Slots.phase (readPort x (pairLeft p r) && readPort x (pairRight p r)) =
      if p.pairs.count r % 2 = 1 then Slots.phase b else 1 := by
    by_cases h : p.pairs.count r % 2 = 1 <;> simp [pairLeft,pairRight,readPort,h,b,Slots.phase]
  have square : Slots.phase b ^ 2 = 1 := by
    cases b <;> norm_num [Slots.phase]
  change _ = Slots.phase b ^ p.pairs.count r
  conv_rhs => rw [← Nat.mod_add_div (p.pairs.count r) 2,pow_add,pow_mul,square,one_pow,mul_one]
  rw [term]
  rcases Nat.mod_two_eq_zero_or_one (p.pairs.count r) with h|h <;> simp [h]

theorem eval_ports (p : RecordPhase A) (x : A → Bool) :
    (∏ r : SinglePort A, rotate (readPort x (singleSource p r))) *
      (∏ r : PairPort A, Slots.phase (readPort x (pairLeft p r) && readPort x (pairRight p r))) =
      p.eval x := by
  rw [single_product,pair_product,eval]

omit [DecidableEq A] [Fintype A] in
private theorem parity_character (xs : List A) (x : A → Bool) :
    Slots.phase (Junction.parity (xs.map x)) = (xs.map (Slots.phase ∘ x)).prod := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have phase_xor (a b : Bool) : Slots.phase (xor a b) = Slots.phase a * Slots.phase b := by
      cases a <;> cases b <;> norm_num [Slots.phase]
    simpa only [List.map_cons,Junction.parity,List.foldr_cons,List.prod_cons,
      phase_xor,Function.comp_apply] using congrArg (Slots.phase (x i) * ·) ih

/-- A parity is unchanged after grouping identical variables by their
occurrence count modulo two. -/
theorem parity_counts (xs : List A) (x : A → Bool) :
    Junction.parity (((Finset.univ : Finset A).toList).map (fun i => (xs.count i % 2 == 1) && x i)) =
      Junction.parity (xs.map x) := by
  have inject : Function.Injective Slots.phase := by
    intro a b h
    cases a <;> cases b <;> norm_num [Slots.phase] at h <;> rfl
  apply inject
  rw [parity_character,parity_character,Finset.prod_map_toList,list_count_all]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Function.comp_apply]
  have sq : Slots.phase (x i)^2 = 1 := by cases x i <;> norm_num [Slots.phase]
  conv_rhs => rw [← Nat.mod_add_div (xs.count i) 2,pow_add,pow_mul,sq,one_pow,mul_one]
  rcases Nat.mod_two_eq_zero_or_one (xs.count i) with h|h <;> simp [h,Slots.phase]

end RecordPhase

/-- The two physical Bell registers have labels ν then μ. -/
def recordWire : Coord n ≃ Register n :=
  ⟨fun (i,a) => if a = .X then .inr i else .inl i,
    Sum.elim (·,.Z) (·,.X),
    fun ⟨_,a⟩ => by cases a <;> rfl,
    fun i => by cases i <;> rfl⟩

def recordBits (r : Register n → Bool) : PauliBits n := r ∘ recordWire

theorem recordBits_bell (μ ν : Word n) : recordBits (Sum.elim ν μ) = bellBits μ ν := by
  funext ⟨i,a⟩
  cases a <;> rfl

abbrev MaskPort (n : ℕ) := Fin n × Coord n

/-- One port per possible edge in the bit-flip mask. -/
def xSource (p : Program (Fin n)) (r : MaskPort n) : Option (Coord n) :=
  if (transportRows p (r.1,.X)).count r.2 % 2 = 1 then some r.2 else none

/-- One port per possible edge in the phase mask. -/
def zSource (p : Program (Fin n)) (r : MaskPort n) : Option (Coord n) :=
  if (transportRows p (r.1,.Z)).count r.2 % 2 = 1 then some r.2 else none

theorem copied_x (p : Program (Fin n)) (i : Fin n) (v : PauliBits n) :
    Junction.parity (((Finset.univ : Finset (Coord n)).toList).map
      (fun a => RecordPhase.readPort v (xSource p (i,a)))) =
      rowBits (transportRows p) v (i,.X) := by
  change _ = Junction.parity ((transportRows p (i,.X)).map v)
  rw [← RecordPhase.parity_counts (transportRows p (i,.X)) v]
  congr 1
  apply List.map_congr_left
  intro a _
  by_cases h : (transportRows p (i,.X)).count a % 2 = 1 <;>
    simp [xSource,RecordPhase.readPort,h]

theorem copied_z (p : Program (Fin n)) (i : Fin n) (v : PauliBits n) :
    Junction.parity (((Finset.univ : Finset (Coord n)).toList).map
      (fun a => RecordPhase.readPort v (zSource p (i,a)))) =
      rowBits (transportRows p) v (i,.Z) := by
  change _ = Junction.parity ((transportRows p (i,.Z)).map v)
  rw [← RecordPhase.parity_counts (transportRows p (i,.Z)) v]
  congr 1
  apply List.map_congr_left
  intro a _
  by_cases h : (transportRows p (i,.Z)).count a % 2 = 1 <;>
    simp [zSource,RecordPhase.readPort,h]

end DepthReduction.Efficient.Relay

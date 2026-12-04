module

public import DepthReduction.PairingSemantics
public import DepthReduction.FourierSlots
public import Mathlib.Data.BitVec

/-! # Signed binary preparation of the paper's one-hot catalyst

The free binary rows choose all positions except a distinguished subset.
One independent sign bit chooses the zero-sum or half-sum sector. The
distinguished position is the difference needed to reach that total.
-/

@[expose] public section

namespace DepthReduction.Catalyst.Encoding
open Slots

abbrev Position (k : ℕ) := ZMod (2^(k+1))
abbrev Input {I : Type} (pivot : I) (k : ℕ) := Unit ⊕ ({i : I // i ≠ pivot} × Fin (k+1))
abbrev Output (I : Type) (k : ℕ) := I × Position k

noncomputable def binary (w : ℕ) : ZMod (2^w) ≃ (Fin w → Bool) :=
  let e := ((ZMod.finEquiv _).symm.toEquiv).trans BitVec.equivFin.symm.toEquiv
  let get := fun (x : ZMod (2^w)) (j : Fin w) => (e x).getLsbD j
  Equiv.ofBijective get ((Fintype.bijective_iff_injective_and_card get).mpr
    ⟨fun _ _ h => e.injective (BitVec.eq_of_getLsbD_eq (fun i hi => congrFun h ⟨i,hi⟩)),by simp [ZMod.card]⟩)

def half (k : ℕ) : Position k := 2^k

theorem half_ne_zero (k : ℕ) : half k ≠ 0 := by
  have lt : 2^k < 2^(k+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)
  intro h
  have hh := congrArg ZMod.val h
  rw [show half k = ((2^k : ℕ) : Position k) by simp [half], ZMod.val_natCast, Nat.mod_eq_of_lt lt] at hh
  simp at hh

def sector (k : ℕ) (s : Bool) : Position k := if s then half k else 0

theorem sector_injective (k : ℕ) : Function.Injective (sector k) := by
  intro a b eq
  cases a <;> cases b <;> simp_all [sector,half_ne_zero,Ne.symm (half_ne_zero k)]

variable {I : Type} [Fintype I] [DecidableEq I] (pivot : I) (k : ℕ)

noncomputable def freeRow (x : Input pivot k → Bool) (i : {i : I // i ≠ pivot}) : Position k :=
  (binary (k+1)).symm (fun j => x (.inr (i,j)))

noncomputable def positions (x : Input pivot k → Bool) (i : I) : Position k :=
  if h : i = pivot then sector k (x (.inl ())) - ∑ j, freeRow pivot k x j
  else freeRow pivot k x ⟨i,h⟩

theorem total (x : Input pivot k → Bool) :
    ∑ i, positions pivot k x i = sector k (x (.inl ())) := by
  rw [← (Equiv.optionSubtypeNe pivot).sum_comp (positions pivot k x),Fintype.sum_option]
  have aux (i : {i : I // i ≠ pivot}) : positions pivot k x i.val = freeRow pivot k x i := by simp [positions,i.property]
  simp only [Equiv.optionSubtypeNe_some,Equiv.optionSubtypeNe_none,aux]
  simp [positions]

def oneHot (q : I → Position k) (w : Output I k) : Bool := decide (q w.1 = w.2)

omit [Fintype I] [DecidableEq I] in
theorem oneHot_injective : Function.Injective (oneHot (I := I) k) := by
  intro q r eq
  funext i
  have he := congrFun eq (i, q i)
  simpa [oneHot,eq_comm] using he

noncomputable def encode (x : Input pivot k → Bool) : Output I k → Bool :=
  oneHot k (positions pivot k x)

theorem positions_injective : Function.Injective (positions pivot k) := by
  intro x y eq
  funext w
  cases w with
  | inl u =>
    cases u
    apply sector_injective k
    rw [← total pivot k x,eq,total]
  | inr p =>
    obtain ⟨i,j⟩ := p
    have h := congrFun eq i.val
    simp only [positions,dite_eq_right i.property,freeRow] at h
    exact congrFun ((binary (k+1)).symm.injective h) j

theorem encode_injective : Function.Injective (encode pivot k) :=
  (oneHot_injective k).comp (positions_injective pivot k)

noncomputable def decode (q : I → Position k) (s : Bool) : Input pivot k → Bool
  | .inl _ => s
  | .inr (i,j) => binary (k+1) (q i) j

theorem decode_sector (q : I → Position k) (s : Bool) (h : ∑ i, q i = sector k s) :
    positions pivot k (decode pivot k q s) = q := by
  funext i
  by_cases eq : i = pivot
  · subst i
    rw [← (Equiv.optionSubtypeNe pivot).sum_comp q,Fintype.sum_option] at h
    simp [positions,decode,freeRow,← h]
  · simp [positions,eq,freeRow,decode]

/-- Exact coefficient of the normalized signed basis-image sum. -/
noncomputable def imageState (y : Output I k → Bool) : ℂ :=
  ∑ x : Input pivot k → Bool, if encode pivot k x = y then
    scale^(Fintype.card (Input pivot k)) * phase (x (.inl ())) else 0

theorem imageState_encode (x : Input pivot k → Bool) :
    imageState pivot k (encode pivot k x) =
      scale^(Fintype.card (Input pivot k)) * phase (x (.inl ())) := by
  classical
  simp [imageState,(encode_injective pivot k).eq_iff]

theorem imageState_off {y : Output I k → Bool} (off : ∀ q : I → Position k, oneHot k q ≠ y) :
    imageState pivot k y = 0 := by
  classical
  simp [imageState,encode,off]

/-- All one-hot words have their correct coefficient, including zero on
the unsupported sum sectors. Each supported word has the uniform cube scale. -/
theorem imageState_oneHot (q : I → Position k) :
    imageState pivot k (oneHot k q) =
      scale^(Fintype.card (Input pivot k)) * (Catalyst.amplitude (half k) (∑ i, q i) : ℂ) := by
  classical
  by_cases z : ∑ i, q i = 0
  · have e := decode_sector pivot k q false (by simpa [sector] using z)
    rw [← e,← encode,imageState_encode,e]
    simp [z,amplitude,phase,Ne.symm (half_ne_zero k),decode]
  by_cases h : ∑ i, q i = half k
  · have e := decode_sector pivot k q true (by simpa [sector] using h)
    rw [← e,← encode,imageState_encode,e]
    simp [h,amplitude,phase,half_ne_zero,decode]
  · have off (x : Input pivot k → Bool) : encode pivot k x ≠ oneHot k q := by
      intro e
      have eq := oneHot_injective k e
      have sum := total pivot k x
      rw [eq] at sum
      cases hx : x (.inl ()) <;> simp [hx,sector] at sum <;> contradiction
    simp [imageState,off,amplitude,z,h]

theorem imageState_normalized : ∑ y, Complex.normSq (imageState pivot k y) = 1 := by
  classical
  let words := Finset.univ.image (encode pivot k)
  have supported : ∀ y ∉ words, imageState pivot k y = 0 := by
    intro y hy
    have off (x : Input pivot k → Bool) : encode pivot k x ≠ y := fun e =>
      hy (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,e⟩)
    simp [imageState,off]
  rw [← Finset.sum_subset (Finset.subset_univ words)
    (fun y _ hy => by rw [supported y hy,map_zero])]
  dsimp only [words]
  rw [Finset.sum_image (encode_injective pivot k).injOn]
  have hs : Complex.normSq scale = 1/2 := by
    rw [show scale = ((Real.sqrt 2 / 2 : ℝ) : ℂ) by simp [scale],Complex.normSq_ofReal]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hp (b : Bool) : Complex.normSq (phase b) = 1 := by cases b <;> simp [phase]
  simp only [imageState_encode,map_mul,map_pow,hs,hp,mul_one,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
  norm_num

/-- Normalized preparation on precisely the nonempty subset registers of an
arity-(k+1) site. The balancing register is the singleton first axis. -/
theorem site_preparation (k : ℕ) :
    let p := SiteCompiler.pivotMask k
    Function.Injective (encode p k) ∧
    (∀ q : SiteCompiler.LiveMask (k+1) → Position k,
      imageState p k (oneHot k q) = scale^(Fintype.card (Input p k)) *
        (Catalyst.amplitude (2^k) (∑ m, q m) : ℂ)) ∧
    (∀ y : Output (SiteCompiler.LiveMask (k+1)) k → Bool,
      (∀ q, oneHot k q ≠ y) → imageState p k y = 0) ∧
    ∑ y, Complex.normSq (imageState p k y) = 1 :=
  ⟨encode_injective _ _,imageState_oneHot _ _,fun _ => imageState_off _ _,imageState_normalized _ _⟩

end DepthReduction.Catalyst.Encoding

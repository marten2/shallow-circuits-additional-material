module

public import DepthReduction.Efficient.Catalyst
public import DepthReduction.SignResource
public import Mathlib.Data.BitVec

/-! # The low-plane residue code is preserved by the physical operations -/

@[expose] public section
namespace DepthReduction.Efficient.Factory

open Circuit Bank Catalyst

variable {α : Type*}

theorem Plane.mono {d e : ℕ} {f : (α → Bool) → Bool}
    (h : Plane d f) (le : d ≤ e) : Plane e f := by
  obtain ⟨p,hp,evalp,hz⟩ := h
  exact ⟨p,degree_mono hp le,evalp,hz⟩

theorem Plane.zero (d : ℕ) : Plane (α := α) d (fun _ => false) :=
  ⟨[],by simp [degreeLE],fun _ => rfl,rfl⟩

theorem Plane.empty {d : ℕ} {f : (α → Bool) → Bool} (h : Plane d f) :
    f (fun _ => false) = false := by
  obtain ⟨_,_,_,hz⟩ := h
  exact hz

theorem Plane.and_not {d e : ℕ} {f g : (α → Bool) → Bool} (hf : Plane d f) (hg : Plane e g) :
    Plane (d+e) (fun s => f s && !g s) := by
  have he : (fun s => f s && !g s) = (fun s => Bool.xor (f s) (f s && g s)) := by
    funext s; cases f s <;> cases g s <;> decide
  rw [he]
  exact (hf.mono (Nat.le_add_right d e)).xor (hf.and hg)

/-- The full word is zero at the empty mask. Each low bit plane has the
degree required for the residue code. -/
def WordCode {k : ℕ} (p : ℕ) (f : (α → Bool) → BitVec k) : Prop :=
  f (fun _ => false) = 0 ∧ ∀ j < p, Plane (2^j) (fun s => (f s).getLsbD j)

theorem WordCode.zero {k : ℕ} (p : ℕ) : WordCode (α := α) (k := k) p (fun _ => 0) :=
  ⟨rfl,fun _ _ => by simpa using Plane.zero _⟩

theorem WordCode.add {k p : ℕ} {a b : (α → Bool) → BitVec k}
    (ha : WordCode p a) (hb : WordCode p b) : WordCode p (fun s => a s + b s) := by
  refine ⟨by simp [ha.1,hb.1],?_⟩
  have hc (j : ℕ) (hj : j ≤ p) : Plane (2^j) (fun s => BitVec.carry j (a s) (b s) false) := by
    induction j with
    | zero => simpa using Plane.zero (α := α) 1
    | succ j ih =>
      have lhs := ha.2 j (by omega)
      have rhs := hb.2 j (by omega)
      have prev := ih (by omega)
      have major (x y z : Bool) : Bool.atLeastTwo x y z =
          xor (x && y) (xor (x && z) (y && z)) := by
        cases x <;> cases y <;> cases z <;> decide
      simpa only [BitVec.carry_succ,major,pow_succ,Nat.mul_two] using
        (lhs.and rhs).xor ((lhs.and prev).xor (rhs.and prev))
  intro j hj
  by_cases h : j < k
  · simpa only [BitVec.getLsbD_add h] using
      (ha.2 j hj).xor ((hb.2 j hj).xor (hc j hj.le))
  · simpa [BitVec.getLsbD_of_ge _ _ (by omega : k ≤ j)] using Plane.zero (α := α) (2^j)

/-- Translate the word arithmetic in the code into the actual residue ring. -/
def bitsEquiv (k : ℕ) : ZMod (2^k) ≃+* BitVec k :=
  (ZMod.finEquiv _).symm.trans BitVec.equivFin.symm

theorem WordCode.nsmul {k p : ℕ} {a : (α → Bool) → BitVec k}
    (ha : WordCode p a) (n : ℕ) : WordCode p (fun s => n • a s) := by
  induction n with
  | zero => simpa only [zero_nsmul] using WordCode.zero (α := α) (k := k) p
  | succ n ih => simpa only [succ_nsmul] using ih.add ha

theorem WordCode.neg {k p : ℕ} {a : (α → Bool) → BitVec k} (ha : WordCode p a) :
    WordCode p (fun s => -a s) := by
  have modulus : ((2^k : ℕ) : BitVec k) = 0 := by
    rw [← map_natCast (bitsEquiv k),ZMod.natCast_self,map_zero]
  have annul (v : BitVec k) : (2^k-1 : ℕ) • v = -v := by
    apply eq_neg_of_add_eq_zero_left
    rw [← succ_nsmul,Nat.sub_add_cancel (Nat.two_pow_pos k),nsmul_eq_mul,modulus,zero_mul]
  simpa only [annul] using ha.nsmul (2^k-1)

theorem WordCode.sub {k p : ℕ} {a b : (α → Bool) → BitVec k}
    (ha : WordCode p a) (hb : WordCode p b) : WordCode p (fun s => a s - b s) := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

/-- Copy a degree-one plane into the least significant bit of a word. -/
def bitWord (k : ℕ) (b : Bool) : BitVec k := if b then 1 else 0

theorem WordCode.bit {k p : ℕ} {f : (α → Bool) → Bool} (hf : Plane 1 f) :
    WordCode p (fun s => bitWord k (f s)) := by
  refine ⟨by simp [bitWord,hf.empty],?_⟩
  intro j hj
  by_cases h : j = 0 ∧ 0 < k
  · obtain ⟨rfl,h⟩ := h
    have eq (s : α → Bool) : (bitWord k (f s)).getLsbD 0 = f s := by
      cases f s <;> simp [bitWord,h]
    simpa only [eq,pow_zero] using hf
  · have eq (s : α → Bool) : (bitWord k (f s)).getLsbD j = false := by
      cases f s <;> simp [bitWord] at *; omega
    simpa only [eq] using Plane.zero (α := α) (2^j)

/-- Multiplication by a degree-one control and a left shift together preserve
the low-plane bounds. The shift makes room for the added degree. -/
theorem WordCode.gate_double {k p : ℕ} {a : (α → Bool) → BitVec k}
    {f : (α → Bool) → Bool} (ha : WordCode p a) (hf : Plane 1 f) :
    WordCode p (fun s => (if f s then a s else 0) <<< 1) := by
  refine ⟨by simp [hf.empty],?_⟩
  intro j hj
  by_cases h : 1 ≤ j ∧ j < k
  · have power : 1 + 2^(j-1) ≤ 2^j := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h.1
      simp only [Nat.add_sub_cancel_left]
      rw [pow_add,pow_one]
      have := Nat.two_pow_pos i
      omega
    have eq (s : α → Bool) : ((if f s then a s else (0 : BitVec k)) <<< 1).getLsbD j =
        (f s && (a s).getLsbD (j-1)) := by
      have jn : ¬ j < 1 := by omega
      rw [BitVec.getLsbD_shiftLeft]
      simp only [h.2,decide_true,jn,decide_false,Bool.not_false,Bool.true_and]
      cases f s <;> simp
    simpa only [eq] using (hf.and (ha.2 (j-1) (by omega))).mono power
  · have eq (s : α → Bool) :
        ((if f s then a s else (0 : BitVec k)) <<< 1).getLsbD j = false := by
      rw [BitVec.getLsbD_shiftLeft]
      by_cases hjk : j < k
      · have j1 : j < 1 := by omega
        simp [j1]
      · simp [hjk]
    simpa only [eq] using Plane.zero (α := α) (2^j)

/-- A degree-two control on bit one fits the same low-plane bounds. -/
theorem WordCode.double_bit {k p : ℕ} {f : (α → Bool) → Bool} (hf : Plane 2 f) :
    WordCode p (fun s => bitWord k (f s) <<< 1) := by
  refine ⟨by simp [bitWord,hf.empty],?_⟩
  intro j hj
  by_cases h : j = 1 ∧ 1 < k
  · obtain ⟨rfl,h⟩ := h
    have eq (s : α → Bool) : ((bitWord k (f s)) <<< 1).getLsbD 1 = f s := by
      cases f s <;> simp [bitWord,h]
    simpa only [eq,pow_one] using hf
  · have eq (s : α → Bool) : ((bitWord k (f s)) <<< 1).getLsbD j = false := by
      by_cases h1 : j < 1
      · simp [h1]
      by_cases hk : j < k
      · have h2 : j-1 ≠ 0 := by omega
        cases f s <;> simp [bitWord,h2]
      · simp [hk]
    simpa only [eq] using Plane.zero (α := α) (2^j)

open SiteCompiler

/-- View a membership vector as the recursive mask used by the physical site. -/
def toMask : (k : ℕ) → (Fin k → Bool) → BitMask k
  | 0, _ => ()
  | k+1, s => (s 0,toMask k (s ∘ Fin.succ))

def maskBits : (k : ℕ) → BitMask k → Fin k → Bool
  | 0, _ => Fin.elim0
  | k+1, (b,m) => Fin.cases b (maskBits k m)

theorem toMask_maskBits (k : ℕ) (m : BitMask k) : toMask k (maskBits k m) = m := by
  induction k with
  | zero => cases m; rfl
  | succ k ih =>
    obtain ⟨b,m⟩ := m
    change (b,toMask k (maskBits k m)) = (b,m)
    rw [ih]

theorem maskBits_toMask (k : ℕ) (s : Fin k → Bool) : maskBits k (toMask k s) = s := by
  induction k with
  | zero => funext i; exact Fin.elim0 i
  | succ k ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change maskBits k (toMask k (s ∘ Fin.succ)) j = s j.succ
      rw [ih]; rfl

theorem toMask_empty (k : ℕ) : toMask k (fun _ => false) = emptyMask k := by
  induction k with
  | zero => rfl
  | succ k ih => change (false,toMask k (fun _ => false)) = (false,emptyMask k); rw [ih]

theorem positions_empty (k : ℕ) : maskPositions k (emptyMask k) = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [emptyMask,maskPositions,ih]

theorem positions_nil_iff (k : ℕ) (s : Fin k → Bool) :
    maskPositions k (toMask k s) = [] ↔ s = fun _ => false := by
  constructor
  · intro hz
    have em : toMask k s = toMask k (fun _ => false) :=
      mask_injective k (by simpa [toMask_empty,positions_empty] using hz)
    simpa only [maskBits_toMask] using congrArg (maskBits k) em
  · rintro rfl; rw [toMask_empty,positions_empty]

/-- Parity of the membership coordinates selected by the Bell controls. -/
def fires (k : ℕ) (x s : Fin k → Bool) : Bool :=
  Junction.parity ((maskPositions k (toMask k x)).map s)

/-- Parity of the size of a subset. An even subset reverses its label. -/
def oddMask (k : ℕ) (s : Fin k → Bool) : Bool := fires k (fun _ => true) s

theorem fires_plane (k : ℕ) (x : Fin k → Bool) : Plane 1 (fires k x) :=
  subset_control _

theorem odd_plane (k : ℕ) : Plane 1 (oddMask k) := fires_plane k _

theorem fires_step (k : ℕ) (x s : Fin (k+1) → Bool) :
    fires (k+1) x s = xor (x 0 && s 0) (fires k (x ∘ Fin.succ) (s ∘ Fin.succ)) := by
  cases h : x 0 <;> simp [fires,toMask,maskPositions,h,Junction.parity,List.map_map,Function.comp_def]

theorem odd_step (k : ℕ) (s : Fin (k+1) → Bool) :
    oddMask (k+1) s = xor (s 0) (oddMask k (s ∘ Fin.succ)) := by
  simp [oddMask,fires_step,Function.comp_def]

theorem controls_oriented (k : ℕ) (x s : Fin k → Bool) (o b : Bool) :
    SignResource.controlWord k x o b (toMask k s) =
      (xor o (oddMask k s),xor b (fires k x s)) := by
  induction k generalizing o b with
  | zero => simp [SignResource.controlWord,oddMask,fires,maskPositions,Junction.parity]
  | succ k ih =>
    simp only [toMask,SignResource.controlWord,fires_step,odd_step]
    cases s 0 <;> simp [ih]

def orient (k : ℕ) (s : Fin k → Bool) (u : ZMod (2^k)) : ZMod (2^k) :=
  if oddMask k s then u else -u

theorem orient_twice (k : ℕ) (s : Fin k → Bool) : Function.Involutive (orient k s) := by
  intro u; cases h : oddMask k s <;> simp [orient,h]

/-- Extend a tuple of physical one-hot labels to all membership vectors. -/
def wordAt (k : ℕ) (r : LiveMask k → ZMod (2^k)) (s : Fin k → Bool) : ZMod (2^k) :=
  if h : maskPositions k (toMask k s) ≠ [] then r ⟨toMask k s,h⟩ else 0

def oriented (k : ℕ) (r : LiveMask k → ZMod (2^k)) (s : Fin k → Bool) : BitVec k :=
  bitsEquiv k (orient k s (wordAt k r s))

def physicalCode (k : ℕ) (r : LiveMask k → ZMod (2^k)) : Prop :=
  WordCode (lowPlanes k) (oriented k r)


/-- The codeword label at a nonempty subset in physical (one-hot) orientation. -/
def toPhysical (k : ℕ) (a : (Fin k → Bool) → BitVec k) (i : LiveMask k) : ZMod (2^k) :=
  let s := maskBits k i.val
  orient k s ((bitsEquiv k).symm (a s))

theorem toPhysical_oriented (k : ℕ) (r : LiveMask k → ZMod (2^k)) :
    toPhysical k (oriented k r) = r := by
  funext i
  simp [toPhysical,oriented,wordAt,toMask_maskBits,i.property]
  exact orient_twice _ _ _

theorem oriented_empty (k : ℕ) (r : LiveMask k → ZMod (2^k)) :
    oriented k r (fun _ => false) = 0 := by
  simp [oriented,wordAt,toMask_empty,positions_empty,orient]

theorem oriented_toPhysical (k : ℕ) {a : (Fin k → Bool) → BitVec k}
    (hz : a (fun _ => false) = 0) : oriented k (toPhysical k a) = a := by
  funext s
  by_cases live : maskPositions k (toMask k s) ≠ []
  · simp [oriented,wordAt,live,toPhysical,maskBits_toMask]
    rw [orient_twice k s,(bitsEquiv k).apply_symm_apply]
  · have he := (positions_nil_iff k s).mp (not_ne_iff.mp live)
    subst s
    rw [oriented_empty,hz]

/-- The physical support is in bijection with the zero-extended oriented code. -/
def codeEquiv (k : ℕ) :
    {r : LiveMask k → ZMod (2^k) // physicalCode k r} ≃
      {a : (Fin k → Bool) → BitVec k // WordCode (lowPlanes k) a} where
  toFun r := ⟨oriented k r,r.property⟩
  invFun a := ⟨toPhysical k a, by
    change WordCode (lowPlanes k) (oriented k (toPhysical k a))
    rw [oriented_toPhysical k a.property.1]; exact a.property⟩
  left_inv r := Subtype.ext (toPhysical_oriented k r)
  right_inv a := Subtype.ext (oriented_toPhysical k a.property.1)

/-- First controlled reflection in each physical nonempty register. -/
def reflectTuple (k : ℕ) (x : Fin k → Bool) (q : LiveMask k → ZMod (2^k)) :
    LiveMask k → ZMod (2^k) := fun i =>
  let (positive,fire) := SignResource.controlWord k x false false i.val
  if fire then A positive (q i) else q i

theorem reflectTuple_twice (k : ℕ) (x : Fin k → Bool) : Function.Involutive (reflectTuple k x) := by
  intro q; funext i
  rcases eq : SignResource.controlWord k x false false i.val with ⟨p,b⟩
  cases b <;> simp [reflectTuple,eq]; exact Catalyst.A_involution _ _

/-- Both controlled involutions in each physical register. -/
def shiftTuple (k : ℕ) (x : Fin k → Bool) (q : LiveMask k → ZMod (2^k)) :
    LiveMask k → ZMod (2^k) := fun i =>
  let (positive,fire) := SignResource.controlWord k x false false i.val
  if fire then B (A positive (q i)) else q i

private theorem orient_shift (k : ℕ) (s : Fin k → Bool) (fire : Bool) (z : ZMod (2^k)) :
    orient k s (if fire then B (A (oddMask k s) z) else z) =
      orient k s z + (if fire then 1 else 0) := by
  cases fire <;> cases h : oddMask k s <;> simp [orient,h,shift]; ring

private theorem orient_reflect (k : ℕ) (s : Fin k → Bool) (fire : Bool) (z : ZMod (2^k)) :
    orient k s (if fire then A (oddMask k s) z else z) = orient k s z -
      (if fire then 2 * orient k s z else 0) - (if fire && !oddMask k s then 2 else 0) := by
  cases fire <;> cases h : oddMask k s <;> simp [orient,h,Catalyst.A] <;> ring

private theorem bits_double (k : ℕ) (x : BitVec k) : x <<< 1 = 2 * x := by
  have eq : BitVec.twoPow k 1 = 2 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_twoPow]
  rw [BitVec.shiftLeft_eq_mul_twoPow,eq,mul_comm]

theorem oriented_shiftTuple (k : ℕ) (x : Fin k → Bool) (q : LiveMask k → ZMod (2^k)) :
    oriented k (shiftTuple k x q) = fun s => oriented k q s + bitWord k (fires k x s) := by
  funext s
  by_cases live : maskPositions k (toMask k s) ≠ []
  · simp only [oriented,wordAt,dite_eq_left live,shiftTuple,controls_oriented,Bool.false_xor]
    rw [orient_shift,map_add]
    cases fires k x s <;> simp [bitWord]
  · have he := (positions_nil_iff k s).mp (not_ne_iff.mp live)
    subst s
    simp [oriented_empty,bitWord,(fires_plane k x).empty]

theorem oriented_reflectTuple (k : ℕ) (x : Fin k → Bool) (q : LiveMask k → ZMod (2^k)) :
    oriented k (reflectTuple k x q) = fun s => oriented k q s -
      ((if fires k x s then oriented k q s else 0) <<< 1) -
      (bitWord k (fires k x s && !oddMask k s) <<< 1) := by
  funext s
  by_cases live : maskPositions k (toMask k s) ≠ []
  · simp only [oriented,wordAt,dite_eq_left live,reflectTuple,controls_oriented,Bool.false_xor]
    rw [orient_reflect,map_sub,map_sub,bits_double,bits_double]
    cases fires k x s <;> cases oddMask k s <;> simp [bitWord,map_ofNat]
  · have he := (positions_nil_iff k s).mp (not_ne_iff.mp live)
    subst s
    simp [oriented_empty,bitWord,(fires_plane k x).empty]

theorem physicalCode_shift (k : ℕ) (x : Fin k → Bool) (q : LiveMask k → ZMod (2^k)) :
    physicalCode k (shiftTuple k x q) ↔ physicalCode k q := by
  unfold physicalCode
  rw [oriented_shiftTuple]
  have hbit : WordCode (lowPlanes k) (fun s => bitWord k (fires k x s)) :=
    WordCode.bit (fires_plane k x)
  constructor
  · intro h
    simpa only [add_sub_cancel_right] using h.sub hbit
  · exact fun h => h.add hbit

theorem physicalCode_reflect (k : ℕ) (x : Fin k → Bool) (q : LiveMask k → ZMod (2^k)) :
    physicalCode k (reflectTuple k x q) ↔ physicalCode k q := by
  have preserves (r : LiveMask k → ZMod (2^k)) (h : physicalCode k r) :
      physicalCode k (reflectTuple k x r) := by
    unfold physicalCode at h ⊢
    rw [oriented_reflectTuple]
    exact (h.sub (h.gate_double (fires_plane k x))).sub
      (WordCode.double_bit ((fires_plane k x).and_not (odd_plane k)))
  exact ⟨fun h => reflectTuple_twice k x q ▸ preserves _ h, preserves q⟩

theorem physicalCode_site_reflect (k : ℕ) (x : Fin (k+1) → Bool)
    (r : SignResource.Rows k → Catalyst.Encoding.Position k) :
    physicalCode (k+1) (fun i => SignResource.reflection k x i (r i)) ↔
      physicalCode (k+1) r := physicalCode_reflect (k+1) x r

/-- Actual signed shifts of the catalyst preserve the support indicator. -/
theorem physicalCode_registerStep (xs : List Bool) (r : LiveMask xs.length → ZMod (2^xs.length)) :
    physicalCode xs.length (fun i => registerStep xs i.val (r i)) ↔ physicalCode xs.length r := by
  have eq : shiftTuple xs.length xs.get r = fun i => registerStep xs i.val (r i) := by
    funext i
    unfold shiftTuple registerStep
    rw [SignResource.control_eq]
  rw [← eq]
  exact physicalCode_shift xs.length xs.get r

end DepthReduction.Efficient.Factory

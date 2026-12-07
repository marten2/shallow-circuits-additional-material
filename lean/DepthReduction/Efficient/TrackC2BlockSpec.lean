module

public import DepthReduction.Efficient.PolyAlgebra
public import DepthReduction.Efficient.RichCliffordChain
public import DepthReduction.Efficient.ThreeLevelReflectedFactory
public import DepthReduction.Efficient.UnswitchedCatalyst
public import DepthReduction.Efficient.CliffordLinkState

/-! # Combinatorial and polynomial specification for Track C2 unswitched blocks

Separates all wire-layout, polynomial-construction, degree, length, cardinality, and
linear-frame-unrolling bookkeeping from the quantum-circuit contraction proofs:

1. **Matrix-unrolled block Pauli-frame recurrence (`blockChainFrames`)**:
   Unrolls `a_{j+1} = N_j a_j ⊕ δa_j`, `b_{j+1} = P_j a_j ⊕ δb_j` into direct matrix-vector
   products `transMat N i k` so polynomial length grows linearly (`O(B · |Y| · L_loc)`)
   rather than exponentially across blocks, while preserving degree `≤ 4` (and `0` at `k = 0`).
2. **Pair Block specification (`PairBlock`)**:
   Wire layout `PairCore`, all 14 wire embeddings, cubic switch bank `pairSwitchPoly` (`deg ≤ 3`),
   block sign bank `pairBankPoly` (`deg ≤ 8` generally, `deg ≤ 5` at the first block `dA = dB = 0`),
   local outgoing frames `pairDeltaA`/`pairDeltaB` (`deg ≤ 4`), propagation matrices
   `pairN`/`pairP`, exact evaluation identities, and explicit polynomial `length` and
   `Fintype.card` bounds.
3. **Singleton Block specification (`SingleBlock`)**:
   Slim wire layout `SingleCore`, block sign bank `singleBankPoly` (`deg ≤ 6` generally,
   `deg ≤ 3` at `dA = dB = 0`), decomposed outgoing frames `singleDeltaA_port`/`singleDeltaA_act`
   and `singleDeltaB_port`/`singleDeltaB_act`, explicit `degreeLE`, `length`, `Fintype.card`,
   and exact wire-support / weighted-degree lemmas for `TerminalCollapse32`.
-/

@[expose] public section

namespace DepthReduction.Efficient.TrackC2

open PolyAlg
open CliffordLink (lin bitDot matMul matId lin_xor lin_zero lin_id lin_matMul)
open Pairing.RoundLayout (ChoiBits ParallelChoi)
open Catalyst
open UnswitchedCatalyst (matchingPairs transpositionPairs cKappaZX pairQuad q0 qA)

noncomputable section

/-! ## Shared helpers: catalyst parity, cardinality bounds, and matrix helpers -/

section Helpers

private theorem controlWord_fst_eq (n : ℕ) (x y : Fin n → Bool) (odd b₁ b₂ : Bool)
    (m : BitMask n) :
    (SignResource.controlWord n x odd b₁ m).1 =
      (SignResource.controlWord n y odd b₂ m).1 := by
  induction n generalizing odd b₁ b₂ with
  | zero => rfl
  | succ n ih =>
    rcases m with ⟨pick, rest⟩
    cases pick
    · exact ih (x ∘ Fin.succ) (y ∘ Fin.succ) odd b₁ b₂ rest
    · exact ih (x ∘ Fin.succ) (y ∘ Fin.succ) (!odd) (xor b₁ (x 0)) (xor b₂ (y 0)) rest

/-- Fixed reflection-involution parity (`odd : Bool`) of catalyst row `m : SignResource.Rows k`,
independent of the input word `x`. -/
def rowOdd {k : ℕ} (m : SignResource.Rows k) : Bool :=
  (SignResource.controlWord (k + 1) (fun _ => false) false false m.val).1

theorem rowOdd_eq {k : ℕ} (m : SignResource.Rows k) (x : Fin (k + 1) → Bool) :
    (SignResource.controlWord (k + 1) x false false m.val).1 = rowOdd m :=
  controlWord_fst_eq (k + 1) x (fun _ => false) false false false m.val

private theorem controlWord_snd_shift (n : ℕ) (x : Fin n → Bool) (odd b : Bool) (m : BitMask n) :
    (SignResource.controlWord n x odd b m).2 =
      xor b (SignResource.controlWord n x false false m).2 := by
  induction n generalizing odd b with
  | zero => simp [SignResource.controlWord]
  | succ n ih =>
    rcases m with ⟨pick, rest⟩
    cases pick
    · simp only [SignResource.controlWord, Bool.false_eq_true, ↓reduceIte]
      exact ih (x ∘ Fin.succ) odd b rest
    · simp only [SignResource.controlWord, ↓reduceIte, Bool.not_false, Bool.false_xor]
      rw [ih (x ∘ Fin.succ) (!odd) (xor b (x 0)) rest,
        ih (x ∘ Fin.succ) true (x 0) rest, Bool.xor_assoc]

theorem controlWord_snd_eq_maskPositions (n : ℕ) (x : Fin n → Bool) (m : BitMask n) :
    (SignResource.controlWord n x false false m).2 =
      (SiteCompiler.maskPositions n m).foldr (fun r acc => xor (x r) acc) false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases m with ⟨pick, rest⟩
    cases pick
    · simp only [SignResource.controlWord, SiteCompiler.maskPositions,
        Bool.false_eq_true, ↓reduceIte, List.foldr_map]
      exact ih (x ∘ Fin.succ) rest
    · simp only [SignResource.controlWord, SiteCompiler.maskPositions, ↓reduceIte,
        Bool.false_xor, List.foldr_cons, List.foldr_map]
      rw [controlWord_snd_shift, ih (x ∘ Fin.succ) rest]
      rfl

/-- Canonical equivalence converting `Fin (2 ^ (k + 1))` into `Encoding.Position k := ZMod (2 ^ (k + 1))`. -/
def posOfFin {k : ℕ} (u : Fin (2 ^ (k + 1))) : Encoding.Position k :=
  ZMod.finEquiv (2 ^ (k + 1)) u

theorem posOfFin_injective (k : ℕ) : Function.Injective (@posOfFin k) :=
  (ZMod.finEquiv (2 ^ (k + 1))).injective

/-- Matrix `A_C` of `cKappa` (`(A_C)_{v, w} = cKappaZX k odd w v`), whose column `w` is `a_w`. -/
def cKappaAC (k : ℕ) (odd : Bool) : Fin (2 ^ k) → Fin (2 ^ k) → Bool :=
  fun v w => cKappaZX k odd w v

theorem card_bitMask (n : ℕ) : Fintype.card (BitMask n) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (Bool × BitMask n) = 2 ^ (n + 1)
    rw [Fintype.card_prod, Fintype.card_bool, ih, pow_succ']

theorem card_rows_le (k : ℕ) : Fintype.card (SignResource.Rows k) ≤ 2 ^ (k + 1) :=
  (Fintype.card_subtype_le _).trans (card_bitMask (k + 1)).le

theorem two_pow_succ_le_256 {k : ℕ} (hk : k ≤ 7) : 2 ^ (k + 1) ≤ 256 :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (show k + 1 ≤ 8 by omega)).trans (by decide)

theorem card_rows_le_256 {k : ℕ} (hk : k ≤ 7) :
    Fintype.card (SignResource.Rows k) ≤ 256 :=
  (card_rows_le k).trans (two_pow_succ_le_256 hk)

theorem matchingPairs_length (n : ℕ) : (matchingPairs n).length = 2 ^ n / 2 := by
  simp [matchingPairs]

theorem matchingPairs_length_le_128 {k : ℕ} (hk : k ≤ 7) :
    (matchingPairs (k + 1)).length ≤ 128 := by
  rw [matchingPairs_length]
  have h := two_pow_succ_le_256 hk
  omega

theorem transpositionPairs_length_le (n : ℕ) (odd : Bool) :
    (transpositionPairs n odd).length ≤ 2 ^ n := by
  unfold transpositionPairs
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

theorem transpositionPairs_length_le_256 {k : ℕ} (hk : k ≤ 7) (odd : Bool) :
    (transpositionPairs (k + 1) odd).length ≤ 256 :=
  (transpositionPairs_length_le (k + 1) odd).trans (two_pow_succ_le_256 hk)

theorem card_choiBits_succ_le {k : ℕ} (hk : k ≤ 7) :
    Fintype.card (ChoiBits (k + 1)) ≤ 2 ^ 17 := by
  change Fintype.card ((Fin (k + 1) ⊕ Fin (k + 1)) ⊕ (SignResource.Rows k × ZMod (2 ^ (k + 1)))) ≤ 2 ^ 17
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, ZMod.card]
  have h1 : Fintype.card (SignResource.Rows k) ≤ 256 := card_rows_le_256 hk
  have h2 : 2 ^ (k + 1) ≤ 256 := two_pow_succ_le_256 hk
  have hmul : Fintype.card (SignResource.Rows k) * 2 ^ (k + 1) ≤ 256 * 256 :=
    Nat.mul_le_mul h1 h2
  omega

private theorem lin_xor_mat {Y : Type} [Fintype Y] [DecidableEq Y]
    (M₁ M₂ : Y → Y → Bool) (a : Y → Bool) (y : Y) :
    lin (fun r c => xor (M₁ r c) (M₂ r c)) a y = xor (lin M₁ a y) (lin M₂ a y) :=
  CliffordLink.bitDot_xor_left (M₁ y) (M₂ y) a

private theorem finRange_succ_last (n : ℕ) :
    List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_finRange]
    by_cases hi : i < n
    · rw [List.getElem_append_left (by simpa using hi)]
      simp
    · have heq : i = n := by simp at h1; omega
      subst heq
      rw [List.getElem_append_right (by simp)]
      simp [Fin.ext_iff]

private theorem lin_eval_polySum_map {ι : Type*} {Y W : Type} [Fintype Y] [DecidableEq Y]
    (M : Y → Y → Bool) (ls : List ι) (f : ι → Y → Bank.Poly W) (x : W → Bool) (y : Y) :
    lin M (fun z => Bank.eval (polySum (ls.map fun i => f i z)) x) y =
      ls.foldr (fun i acc => xor (lin M (fun z => Bank.eval (f i z) x) y) acc) false := by
  induction ls with
  | nil =>
    simp [polySum, Bank.sum, Bank.eval, lin_zero]
  | cons i ls ih =>
    have heq : (fun z => Bank.eval (polySum ((i :: ls).map fun j => f j z)) x) =
        fun z => xor (Bank.eval (f i z) x) (Bank.eval (polySum (ls.map fun j => f j z)) x) := by
      funext z
      simp [polySum, Bank.sum, Bank.eval_add]
    rw [heq, lin_xor]
    dsimp only
    rw [ih, List.foldr_cons]

private theorem xor4_swap (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  revert a b c d; decide

private theorem foldr_xor_comm_lists {α β : Type*} (ls : List α) (ms : List β) (f : α → β → Bool) :
    ls.foldr (fun a acc => xor (ms.foldr (fun b acc' => xor (f a b) acc') false) acc) false =
      ms.foldr (fun b acc' => xor (ls.foldr (fun a acc => xor (f a b) acc) false) acc') false := by
  induction ls with
  | nil =>
    induction ms with
    | nil => rfl
    | cons _ _ _ => simp
  | cons a ls ih =>
    simp only [List.foldr_cons, ih]
    clear ih
    induction ms with
    | nil => simp
    | cons b ms ih =>
      simp only [List.foldr_cons, ← ih]
      exact xor4_swap _ _ _ _

private theorem card_sigma_le {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    {C : ℕ} (h : ∀ i, Fintype.card (α i) ≤ C) :
    Fintype.card ((i : ι) × α i) ≤ Fintype.card ι * C := by
  rw [Fintype.card_sigma]
  calc ∑ i : ι, Fintype.card (α i)
      ≤ ∑ _i : ι, C := Finset.sum_le_sum fun i _ => h i
    _ = Fintype.card ι * C := by simp

private theorem card_sigma_fin_le {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    {C : ℕ} (h : ∀ i, Fintype.card (α i) ≤ C) :
    Fintype.card ((i : Fin n) × α i) ≤ C * n := by
  have h1 := card_sigma_le h
  rw [Fintype.card_fin, mul_comm] at h1
  exact h1

end Helpers

/-! ## 1. Matrix-unrolled block Pauli-frame recurrence (`blockChainFrames`) -/

section BlockChainFramesSection

variable {Y W : Type} [Fintype Y] [DecidableEq Y]

/-- Transition matrix product `N_{j-1} ⋯ N_{i+1}` for `i < j ≤ B`, with `matId` at `i + 1 = j`. -/
def transMat {B : ℕ} (N : Fin B → Y → Y → Bool) (i : ℕ) : ℕ → Y → Y → Bool
  | 0 => matId
  | j + 1 =>
    if i + 1 < j + 1 then
      matMul (if hj : j < B then N ⟨j, hj⟩ else matId) (transMat N i j)
    else
      matId

theorem transMat_self {B : ℕ} (N : Fin B → Y → Y → Bool) (j : ℕ) :
    transMat N j (j + 1) = matId := by
  simp [transMat]

theorem transMat_step {B : ℕ} (N : Fin B → Y → Y → Bool) {i j : ℕ}
    (hij : i < j) (hj : j < B) :
    transMat N i (j + 1) = matMul (N ⟨j, hj⟩) (transMat N i j) := by
  have hlt : i + 1 < j + 1 := Nat.succ_lt_succ hij
  simp [transMat, hlt, hj]

/-- Unrolled incoming `X`-frame polynomial at block boundary `k` (`0 ≤ k ≤ B`). -/
def aIn {B : ℕ} (N : Fin B → Y → Y → Bool) (δa : Fin B → Y → Bank.Poly W)
    (k : ℕ) (y : Y) : Bank.Poly W :=
  polySum ((List.finRange k).map fun i =>
    polyLin (transMat N i.val k) (if hi : i.val < B then δa ⟨i.val, hi⟩ else fun _ => []) y)

/-- Unrolled incoming `Z`-frame polynomial at block boundary `k` (`0 ≤ k ≤ B`). -/
def bIn {B : ℕ} (N P : Fin B → Y → Y → Bool) (δa δb : Fin B → Y → Bank.Poly W) :
    ℕ → Y → Bank.Poly W
  | 0, _ => []
  | j + 1, y =>
    polyXor (if hj : j < B then δb ⟨j, hj⟩ y else [])
      (polySum ((List.finRange j).map fun i =>
        polyLin (matMul (if hj : j < B then P ⟨j, hj⟩ else matId) (transMat N i.val j))
          (if hi : i.val < B then δa ⟨i.val, hi⟩ else fun _ => []) y))

theorem eval_aIn_zero {B : ℕ} (N : Fin B → Y → Y → Bool) (δa : Fin B → Y → Bank.Poly W)
    (y : Y) (x : W → Bool) :
    Bank.eval (aIn N δa 0 y) x = false := rfl

theorem eval_bIn_zero {B : ℕ} (N P : Fin B → Y → Y → Bool) (δa δb : Fin B → Y → Bank.Poly W)
    (y : Y) (x : W → Bool) :
    Bank.eval (bIn N P δa δb 0 y) x = false := rfl

theorem eval_aIn_succ {B : ℕ} (N : Fin B → Y → Y → Bool) (δa : Fin B → Y → Bank.Poly W)
    (j : Fin B) (y : Y) (x : W → Bool) :
    Bank.eval (aIn N δa (j.val + 1) y) x =
      xor (lin (N j) (fun z => Bank.eval (aIn N δa j.val z) x) y)
        (Bank.eval (δa j y) x) := by
  unfold aIn
  rw [finRange_succ_last, List.map_append, List.map_map, List.map_singleton,
    polySum, Bank.sum, List.flatten_append, Bank.eval_add]
  have htail :
      Bank.eval ([polyLin (transMat N (Fin.last j.val).val (j.val + 1))
        (if hi : (Fin.last j.val).val < B then δa ⟨(Fin.last j.val).val, hi⟩ else fun _ => []) y].flatten) x =
      Bank.eval (δa j y) x := by
    simp only [Fin.val_last, transMat_self, j.isLt, ↓reduceDIte,
      List.flatten_cons, List.flatten_nil, List.append_nil, eval_polyLin, lin_id, Fin.eta]
  rw [htail]
  congr 1
  rw [← Bank.sum, eval_sum_map, lin_eval_polySum_map]
  congr 1
  funext i acc
  congr 1
  have hij : i.val < j.val := i.isLt
  have hiB : i.val < B := hij.trans j.isLt
  simp only [Function.comp_apply, Fin.val_castSucc, transMat_step N hij j.isLt, hiB, ↓reduceDIte,
    eval_polyLin, lin_matMul, Fin.eta]

theorem eval_bIn_succ {B : ℕ} (N P : Fin B → Y → Y → Bool) (δa δb : Fin B → Y → Bank.Poly W)
    (j : Fin B) (y : Y) (x : W → Bool) :
    Bank.eval (bIn N P δa δb (j.val + 1) y) x =
      xor (lin (P j) (fun z => Bank.eval (aIn N δa j.val z) x) y)
        (Bank.eval (δb j y) x) := by
  simp only [bIn, j.isLt, ↓reduceDIte, Fin.eta, eval_polyXor]
  rw [Bool.xor_comm]
  congr 1
  unfold aIn
  rw [eval_sum_map, lin_eval_polySum_map]
  congr 1
  funext i acc
  congr 1
  simp only [eval_polyLin, lin_matMul]

theorem degree_aIn_zero {B : ℕ} (N : Fin B → Y → Y → Bool) (δa : Fin B → Y → Bank.Poly W)
    (y : Y) :
    Bank.degreeLE (aIn N δa 0 y) 0 := by
  simp [aIn, polySum, Bank.sum, Bank.degreeLE]

theorem degree_bIn_zero {B : ℕ} (N P : Fin B → Y → Y → Bool) (δa δb : Fin B → Y → Bank.Poly W)
    (y : Y) :
    Bank.degreeLE (bIn N P δa δb 0 y) 0 := by
  simp [bIn, Bank.degreeLE]

theorem degree_aIn_le {B d : ℕ} (N : Fin B → Y → Y → Bool) (δa : Fin B → Y → Bank.Poly W)
    (hδa : ∀ j y, Bank.degreeLE (δa j y) d) (k : ℕ) (y : Y) :
    Bank.degreeLE (aIn N δa k y) d := by
  apply degree_polySum
  intro q hq
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
  apply degree_polyLin
  intro z
  split_ifs
  · exact hδa _ z
  · simp [Bank.degreeLE]

theorem degree_bIn_le {B d : ℕ} (N P : Fin B → Y → Y → Bool) (δa δb : Fin B → Y → Bank.Poly W)
    (hδa : ∀ j y, Bank.degreeLE (δa j y) d) (hδb : ∀ j y, Bank.degreeLE (δb j y) d)
    (k : ℕ) (y : Y) :
    Bank.degreeLE (bIn N P δa δb k y) d := by
  cases k with
  | zero => exact Bank.degree_mono (degree_bIn_zero N P δa δb y) (Nat.zero_le d)
  | succ j =>
    apply degree_polyXor
    · split_ifs
      · exact hδb _ y
      · simp [Bank.degreeLE]
    · apply degree_polySum
      intro q hq
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
      apply degree_polyLin
      intro z
      split_ifs
      · exact hδa _ z
      · simp [Bank.degreeLE]

theorem degree_aIn {B : ℕ} (N : Fin B → Y → Y → Bool) (δa : Fin B → Y → Bank.Poly W)
    (hδa : ∀ j y, Bank.degreeLE (δa j y) 4) (k : ℕ) (y : Y) :
    Bank.degreeLE (aIn N δa k y) 4 :=
  degree_aIn_le N δa hδa k y

theorem degree_bIn {B : ℕ} (N P : Fin B → Y → Y → Bool) (δa δb : Fin B → Y → Bank.Poly W)
    (hδa : ∀ j y, Bank.degreeLE (δa j y) 4) (hδb : ∀ j y, Bank.degreeLE (δb j y) 4)
    (k : ℕ) (y : Y) :
    Bank.degreeLE (bIn N P δa δb k y) 4 :=
  degree_bIn_le N P δa δb hδa hδb k y

theorem length_aIn {B L_loc : ℕ} (N : Fin B → Y → Y → Bool) (δa : Fin B → Y → Bank.Poly W)
    (hL : ∀ j y, (δa j y).length ≤ L_loc) (k : ℕ) (y : Y) :
    (aIn N δa k y).length ≤ k * Fintype.card Y * L_loc := by
  have h := length_polySum_le
    (ps := (List.finRange k).map fun i =>
      polyLin (transMat N i.val k) (if hi : i.val < B then δa ⟨i.val, hi⟩ else fun _ => []) y)
    (L := Fintype.card Y * L_loc) (by
      intro q hq
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
      apply length_polyLin
      intro z
      split_ifs
      · exact hL _ z
      · simp)
  simpa [aIn, List.length_map, mul_assoc] using h

theorem length_bIn {B L_loc : ℕ} (N P : Fin B → Y → Y → Bool) (δa δb : Fin B → Y → Bank.Poly W)
    (hLa : ∀ j y, (δa j y).length ≤ L_loc) (hLb : ∀ j y, (δb j y).length ≤ L_loc)
    (k : ℕ) (y : Y) :
    (bIn N P δa δb k y).length ≤ (k * Fintype.card Y + 1) * L_loc := by
  cases k with
  | zero => simp [bIn]
  | succ j =>
    unfold bIn
    rw [length_polyXor]
    have hhead : (if hj : j < B then δb ⟨j, hj⟩ y else ([] : Bank.Poly W)).length ≤ L_loc := by
      split_ifs
      · exact hLb _ y
      · simp
    have htail := length_polySum_le
      (ps := (List.finRange j).map fun i =>
        polyLin (matMul (if hj : j < B then P ⟨j, hj⟩ else matId) (transMat N i.val j))
          (if hi : i.val < B then δa ⟨i.val, hi⟩ else fun _ => []) y)
      (L := Fintype.card Y * L_loc) (by
        intro q hq
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
        apply length_polyLin
        intro z
        split_ifs
        · exact hLa _ z
        · simp)
    simp only [List.length_map, List.length_finRange] at htail
    have hle : j * (Fintype.card Y * L_loc) ≤ (j + 1) * Fintype.card Y * L_loc := by
      have : j * Fintype.card Y ≤ (j + 1) * Fintype.card Y :=
        Nat.mul_le_mul_right _ (Nat.le_succ j)
      simpa [mul_assoc] using Nat.mul_le_mul_right L_loc this
    calc _ ≤ L_loc + j * (Fintype.card Y * L_loc) := Nat.add_le_add hhead htail
      _ ≤ L_loc + (j + 1) * Fintype.card Y * L_loc := Nat.add_le_add_left hle L_loc
      _ = ((j + 1) * Fintype.card Y + 1) * L_loc := by ring

/-- Bundled unrolled Pauli frames for a chain of `B` blocks on register `Y`. -/
structure BlockChainFrames {B : ℕ} (N P : Fin B → Y → Y → Bool)
    (δa δb : Fin B → Y → Bank.Poly W) (L_loc : ℕ) where
  frameA : ℕ → Y → Bank.Poly W
  frameB : ℕ → Y → Bank.Poly W
  eval_A_zero : ∀ y x, Bank.eval (frameA 0 y) x = false
  eval_B_zero : ∀ y x, Bank.eval (frameB 0 y) x = false
  eval_A_succ : ∀ (j : Fin B) y x,
    Bank.eval (frameA (j.val + 1) y) x =
      xor (lin (N j) (fun z => Bank.eval (frameA j.val z) x) y) (Bank.eval (δa j y) x)
  eval_B_succ : ∀ (j : Fin B) y x,
    Bank.eval (frameB (j.val + 1) y) x =
      xor (lin (P j) (fun z => Bank.eval (frameA j.val z) x) y) (Bank.eval (δb j y) x)
  degree_A_zero : ∀ y, Bank.degreeLE (frameA 0 y) 0
  degree_B_zero : ∀ y, Bank.degreeLE (frameB 0 y) 0
  degree_A : ∀ k y, Bank.degreeLE (frameA k y) 4
  degree_B : ∀ k y, Bank.degreeLE (frameB k y) 4
  length_A : ∀ k y, (frameA k y).length ≤ k * Fintype.card Y * L_loc
  length_B : ∀ k y, (frameB k y).length ≤ (k * Fintype.card Y + 1) * L_loc

/-- Construct the matrix-unrolled `BlockChainFrames` from local degree-≤-4 block deltas. -/
def blockChainFrames {B L_loc : ℕ} (N P : Fin B → Y → Y → Bool)
    (δa δb : Fin B → Y → Bank.Poly W)
    (hdA : ∀ j y, Bank.degreeLE (δa j y) 4)
    (hdB : ∀ j y, Bank.degreeLE (δb j y) 4)
    (hLA : ∀ j y, (δa j y).length ≤ L_loc)
    (hLB : ∀ j y, (δb j y).length ≤ L_loc) :
    BlockChainFrames N P δa δb L_loc where
  frameA := aIn N δa
  frameB := bIn N P δa δb
  eval_A_zero := eval_aIn_zero N δa
  eval_B_zero := eval_bIn_zero N P δa δb
  eval_A_succ := eval_aIn_succ N δa
  eval_B_succ := eval_bIn_succ N P δa δb
  degree_A_zero := degree_aIn_zero N δa
  degree_B_zero := degree_bIn_zero N P δa δb
  degree_A := degree_aIn N δa hdA
  degree_B := degree_bIn N P δa δb hdA hdB
  length_A := length_aIn N δa hLA
  length_B := length_bIn N P δa δb hLA hLB

end BlockChainFramesSection

/-! ## 2. Pair Block wire layout and polynomials (`PairBlock`) -/

/-- Specification data for a Track C2 Pair Block merging two degree-≤-8 `RichStep`s. -/
structure PairBlock (Y : Type) [Fintype Y] [DecidableEq Y] where
  st0 : RichStep Y
  st1 : RichStep Y
  h0 : Bank.degreeLE st0.bank 8
  h1 : Bank.degreeLE st1.bank 8

namespace PairBlock

variable {Y : Type} [Fintype Y] [DecidableEq Y] (B : PairBlock Y)

/-! ### 2.1 Stripped polynomials, arities, and catalyst index sets -/

def c0 : Bool := (polyStripEmpty B.st0.bank).1
def p0 : Bank.Poly Y := (polyStripEmpty B.st0.bank).2
def c1 : Bool := (polyStripEmpty B.st1.bank).1
def p1 : Bank.Poly Y := (polyStripEmpty B.st1.bank).2

abbrev I0 : Type := Fin B.p0.length
abbrev I1 : Type := Fin B.p1.length

def k0 (i : B.I0) : ℕ := (B.p0[i]).length - 1
def arity0 (i : B.I0) : ℕ := B.k0 i + 1
def k1 (j : B.I1) : ℕ := (B.p1[j]).length - 1
def arity1 (j : B.I1) : ℕ := B.k1 j + 1

theorem p0_nonempty (i : B.I0) : 1 ≤ (B.p0[i]).length :=
  polyStripEmpty_nonempty B.st0.bank _ (List.getElem_mem i.isLt)

theorem p1_nonempty (j : B.I1) : 1 ≤ (B.p1[j]).length :=
  polyStripEmpty_nonempty B.st1.bank _ (List.getElem_mem j.isLt)

theorem arity0_eq (i : B.I0) : B.arity0 i = (B.p0[i]).length :=
  Nat.sub_add_cancel (B.p0_nonempty i)

theorem arity1_eq (j : B.I1) : B.arity1 j = (B.p1[j]).length :=
  Nat.sub_add_cancel (B.p1_nonempty j)

theorem arity0_pos (i : B.I0) : 1 ≤ B.arity0 i := Nat.succ_le_succ (Nat.zero_le _)
theorem arity1_pos (j : B.I1) : 1 ≤ B.arity1 j := Nat.succ_le_succ (Nat.zero_le _)

theorem arity0_le (i : B.I0) : B.arity0 i ≤ 8 := by
  rw [B.arity0_eq i]
  exact polyStripEmpty_degree B.h0 _ (List.getElem_mem i.isLt)

theorem arity1_le (j : B.I1) : B.arity1 j ≤ 8 := by
  rw [B.arity1_eq j]
  exact polyStripEmpty_degree B.h1 _ (List.getElem_mem j.isLt)

theorem k0_le (i : B.I0) : B.k0 i ≤ 7 := by
  have h := B.arity0_le i; unfold arity0 at h; omega

theorem k1_le (j : B.I1) : B.k1 j ≤ 7 := by
  have h := B.arity1_le j; unfold arity1 at h; omega

theorem p0_length_le : B.p0.length ≤ B.st0.bank.length :=
  polyStripEmpty_length B.st0.bank

theorem p1_length_le : B.p1.length ≤ B.st1.bank.length :=
  polyStripEmpty_length B.st1.bank

/-- The `r`-th variable in the `i`-th non-empty monomial of `st0.bank`. -/
def var0 (i : B.I0) (r : Fin (B.k0 i + 1)) : Y :=
  (B.p0[i])[r.val]'(by have h := B.arity0_eq i; unfold arity0 at h; omega)

/-- The `r'`-th variable in the `j`-th non-empty monomial of `st1.bank`. -/
def var1 (j : B.I1) (r' : Fin (B.k1 j + 1)) : Y :=
  (B.p1[j])[r'.val]'(by have h := B.arity1_eq j; unfold arity1 at h; omega)

abbrev CatIdx : Type := B.I0 ⊕ B.I1

def catArity : B.CatIdx → ℕ := Sum.elim B.arity0 B.arity1

theorem catArity_le (c : B.CatIdx) : B.catArity c ≤ 8 := by
  cases c with
  | inl i => exact B.arity0_le i
  | inr j => exact B.arity1_le j

theorem catArity_pos (c : B.CatIdx) : 1 ≤ B.catArity c := by
  cases c with
  | inl i => exact B.arity0_pos i
  | inr j => exact B.arity1_pos j

/-- Destination-copy wire index (`Copy_L`), 1 copy per left catalyst qubit. -/
abbrev LeftCatWire : Type :=
  (i : B.I0) × SignResource.Rows (B.k0 i) × Fin (2 ^ (B.k0 i + 1))

/-- One matching pair `(p, q)` in `q_0` of left catalyst `(i, m)`. -/
abbrev LeftQuadTerm : Type :=
  (i : B.I0) × SignResource.Rows (B.k0 i) × Fin (matchingPairs (B.k0 i + 1)).length

/-- One transposition pair `(aR, bR)` in `q_A` of right catalyst `(j, m')`. -/
abbrev RightSwapTerm : Type :=
  (j : B.I1) × (m' : SignResource.Rows (B.k1 j)) ×
    Fin (transpositionPairs (B.k1 j + 1) (rowOdd m')).length

def leftQuadPair (q : B.LeftQuadTerm) :
    Fin (2 ^ (B.k0 q.1 + 1)) × Fin (2 ^ (B.k0 q.1 + 1)) :=
  (matchingPairs (B.k0 q.1 + 1))[q.2.2]

def leftQuadWire0 (q : B.LeftQuadTerm) : B.LeftCatWire :=
  ⟨q.1, q.2.1, (B.leftQuadPair q).1⟩

def leftQuadWire1 (q : B.LeftQuadTerm) : B.LeftCatWire :=
  ⟨q.1, q.2.1, (B.leftQuadPair q).2⟩

def rightSwapPair (r : B.RightSwapTerm) :
    Fin (2 ^ (B.k1 r.1 + 1)) × Fin (2 ^ (B.k1 r.1 + 1)) :=
  (transpositionPairs (B.k1 r.1 + 1) (rowOdd r.2.1))[r.2.2]

/-- Mod-2 parity over `r' ∈ m'` of `st0.table.A (p1[j][r']) w`. -/
def inPreActive (j : B.I1) (m' : SignResource.Rows (B.k1 j)) (w : Y) : Bool :=
  (SiteCompiler.maskPositions (B.k1 j + 1) m'.val).foldr
    (fun r' acc => xor (B.st0.table.A (B.var1 j r') w) acc) false

/-- Mod-2 parity over `r' ∈ r.m'` and `r0 ∈ q.m` of `st0.table.A (p1[r.j][r']) (p0[q.i][r0])`. -/
def probeActive (r : B.RightSwapTerm) (q : B.LeftQuadTerm) : Bool :=
  (SiteCompiler.maskPositions (B.k1 r.1 + 1) r.2.1.val).foldr
    (fun r' acc =>
      xor ((SiteCompiler.maskPositions (B.k0 q.1 + 1) q.2.1.val).foldr
        (fun r0 acc0 => xor (B.st0.table.A (B.var1 r.1 r') (B.var0 q.1 r0)) acc0) false)
        acc)
    false

theorem probeActive_eq_inPreActive_foldr (r : B.RightSwapTerm) (q : B.LeftQuadTerm) :
    B.probeActive r q =
      (SiteCompiler.maskPositions (B.k0 q.1 + 1) q.2.1.val).foldr
        (fun r0 acc0 => xor (B.inPreActive r.1 r.2.1 (B.var0 q.1 r0)) acc0) false :=
  foldr_xor_comm_lists _ _ (fun r' r0 => B.st0.table.A (B.var1 r.1 r') (B.var0 q.1 r0))

/-- Active 4-qubit probes mediating cross-layer couplings between `LeftQuadTerm` and `RightSwapTerm`. -/
abbrev ProbeIdx : Type :=
  { pq : B.RightSwapTerm × B.LeftQuadTerm // B.probeActive pq.1 pq.2 = true }

/-! ### 2.2 Pair Block core register and wire embeddings -/

/-- Core register of a Pair Block (everything except `ParallelWork23` and `CubicStage.Work`). -/
abbrev PairCore : Type :=
  ParallelChoi B.catArity ⊕
  (B.LeftCatWire ⊕
   ((Y ⊕ (Y ⊕ Y)) ⊕ Y) ⊕
   (B.ProbeIdx × Fin 4) ⊕
   (Y ⊕ Y))

instance pairCoreDecEq : DecidableEq B.PairCore := Classical.decEq _

def embPortInL (i : B.I0) (r : Fin (B.k0 i + 1)) : B.PairCore :=
  .inl ⟨.inl i, .inl (.inl r)⟩

def embPortOutL (i : B.I0) (r : Fin (B.k0 i + 1)) : B.PairCore :=
  .inl ⟨.inl i, .inl (.inr r)⟩

def embCatL (i : B.I0) (m : SignResource.Rows (B.k0 i)) (u : Fin (2 ^ (B.k0 i + 1))) : B.PairCore :=
  .inl ⟨.inl i, .inr (m, posOfFin u)⟩

def embPortInR (j : B.I1) (r' : Fin (B.k1 j + 1)) : B.PairCore :=
  .inl ⟨.inr j, .inl (.inl r')⟩

def embPortOutR (j : B.I1) (r' : Fin (B.k1 j + 1)) : B.PairCore :=
  .inl ⟨.inr j, .inl (.inr r')⟩

def embCatR (j : B.I1) (m' : SignResource.Rows (B.k1 j)) (u : Fin (2 ^ (B.k1 j + 1))) : B.PairCore :=
  .inl ⟨.inr j, .inr (m', posOfFin u)⟩

def embCopyL (w : B.LeftCatWire) : B.PairCore := .inr (.inl w)
def embInPort (y : Y) : B.PairCore := .inr (.inr (.inl (.inl (.inl y))))
def embInPre (y : Y) : B.PairCore := .inr (.inr (.inl (.inl (.inr (.inl y)))))
def embInPost (y : Y) : B.PairCore := .inr (.inr (.inl (.inl (.inr (.inr y)))))
def embInPreCopy (y : Y) : B.PairCore := .inr (.inr (.inl (.inr y)))
def embProbe (p : B.ProbeIdx) (q : Fin 4) : B.PairCore := .inr (.inr (.inr (.inl (p, q))))
def embOutPort (y : Y) : B.PairCore := .inr (.inr (.inr (.inr (.inl y))))
def embOutPost (y : Y) : B.PairCore := .inr (.inr (.inr (.inr (.inr y))))

/-! ### 2.3 Cardinality bounds on `PairCore` and index types -/

theorem card_leftCatWire_le : Fintype.card B.LeftCatWire ≤ 2 ^ 16 * B.p0.length := by
  have h1 : Fintype.card B.LeftCatWire ≤ Fintype.card B.I0 * (2 ^ 16) := by
    apply card_sigma_le
    intro i
    rw [Fintype.card_prod, Fintype.card_fin]
    have hr := card_rows_le_256 (B.k0_le i)
    have hp := two_pow_succ_le_256 (B.k0_le i)
    exact (Nat.mul_le_mul hr hp).trans (by decide)
  simpa [I0, Fintype.card_fin, mul_comm] using h1

theorem card_leftQuadTerm_le : Fintype.card B.LeftQuadTerm ≤ 2 ^ 15 * B.p0.length := by
  have h1 : Fintype.card B.LeftQuadTerm ≤ Fintype.card B.I0 * (2 ^ 15) := by
    apply card_sigma_le
    intro i
    rw [Fintype.card_prod, Fintype.card_fin]
    exact (Nat.mul_le_mul (card_rows_le_256 (B.k0_le i))
      (matchingPairs_length_le_128 (B.k0_le i))).trans (by decide : 256 * 128 ≤ 2 ^ 15)
  simpa [I0, Fintype.card_fin, mul_comm] using h1

theorem card_rightSwapTerm_le : Fintype.card B.RightSwapTerm ≤ 2 ^ 16 * B.p1.length := by
  have h1 : Fintype.card B.RightSwapTerm ≤ Fintype.card B.I1 * (2 ^ 16) := by
    apply card_sigma_le
    intro j
    apply (card_sigma_le (C := 256) fun m' => by
      rw [Fintype.card_fin]
      exact transpositionPairs_length_le_256 (B.k1_le j) (rowOdd m')).trans
    exact (Nat.mul_le_mul_right 256 (card_rows_le_256 (B.k1_le j))).trans (by decide)
  simpa [I1, Fintype.card_fin, mul_comm] using h1

theorem card_probeIdx_le :
    Fintype.card B.ProbeIdx ≤ 2 ^ 31 * (B.p0.length * B.p1.length) := by
  calc Fintype.card B.ProbeIdx
      ≤ Fintype.card (B.RightSwapTerm × B.LeftQuadTerm) := Fintype.card_subtype_le _
    _ = Fintype.card B.RightSwapTerm * Fintype.card B.LeftQuadTerm := Fintype.card_prod _ _
    _ ≤ (2 ^ 16 * B.p1.length) * (2 ^ 15 * B.p0.length) :=
        Nat.mul_le_mul B.card_rightSwapTerm_le B.card_leftQuadTerm_le
    _ = 2 ^ 31 * (B.p0.length * B.p1.length) := by ring

theorem card_parallelChoi_le :
    Fintype.card (ParallelChoi B.catArity) ≤ 2 ^ 17 * (B.p0.length + B.p1.length) := by
  have h1 : Fintype.card (ParallelChoi B.catArity) ≤ Fintype.card B.CatIdx * 2 ^ 17 := by
    apply card_sigma_le
    intro c
    cases c with
    | inl i => exact card_choiBits_succ_le (B.k0_le i)
    | inr j => exact card_choiBits_succ_le (B.k1_le j)
  simpa [CatIdx, I0, I1, Fintype.card_sum, Fintype.card_fin, mul_comm] using h1

theorem card_pairCore_le :
    Fintype.card B.PairCore ≤
      2 ^ 17 * (B.p0.length + B.p1.length) + 2 ^ 16 * B.p0.length +
        2 ^ 33 * (B.p0.length * B.p1.length) + 6 * Fintype.card Y := by
  simp only [PairCore, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hC := B.card_parallelChoi_le
  have hL := B.card_leftCatWire_le
  have hP := B.card_probeIdx_le
  have hP4 : Fintype.card B.ProbeIdx * 4 ≤ 2 ^ 33 * (B.p0.length * B.p1.length) := by
    calc Fintype.card B.ProbeIdx * 4
        ≤ 2 ^ 31 * (B.p0.length * B.p1.length) * 4 := Nat.mul_le_mul_right 4 hP
      _ = 2 ^ 33 * (B.p0.length * B.p1.length) := by ring
  omega

/-! ### 2.4 Cubic switch bank (`pairSwitchPoly`) -/

def pairSwitchProbePoly : Bank.Poly B.PairCore :=
  Finset.univ.toList.flatMap fun p : B.ProbeIdx =>
    [[B.embCopyL (B.leftQuadWire0 p.val.2), B.embProbe p 0, B.embProbe p 1],
     [B.embCopyL (B.leftQuadWire1 p.val.2), B.embProbe p 2, B.embProbe p 3]]

def pairSwitchInPrePoly : Bank.Poly B.PairCore :=
  (Finset.univ : Finset (B.RightSwapTerm × Y)).toList.flatMap fun rw =>
    if B.inPreActive rw.1.1 rw.1.2.1 rw.2 then
      [[B.embInPreCopy rw.2,
        B.embCatR rw.1.1 rw.1.2.1 (B.rightSwapPair rw.1).1,
        B.embCatR rw.1.1 rw.1.2.1 (B.rightSwapPair rw.1).2]]
    else []

/-- Degree-3 cubic switch bank `sw` for the Pair Block (`U_F`). -/
def pairSwitchPoly : Bank.Poly B.PairCore :=
  B.pairSwitchProbePoly ++ B.pairSwitchInPrePoly

theorem pairSwitchPoly_degree : Bank.degreeLE B.pairSwitchPoly 3 := by
  apply Bank.degree_add
  · intro m hm
    obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp
  · intro m hm
    obtain ⟨rw, _, hrw⟩ := List.mem_flatMap.mp hm
    split_ifs at hrw
    · obtain rfl := List.mem_singleton.mp hrw
      simp
    · cases hrw

theorem pairSwitchProbePoly_length :
    B.pairSwitchProbePoly.length = 2 * Fintype.card B.ProbeIdx := by
  unfold pairSwitchProbePoly
  have go (ls : List B.ProbeIdx) :
      (ls.flatMap fun p =>
        [[B.embCopyL (B.leftQuadWire0 p.val.2), B.embProbe p 0, B.embProbe p 1],
         [B.embCopyL (B.leftQuadWire1 p.val.2), B.embProbe p 2, B.embProbe p 3]]).length =
      2 * ls.length := by
    induction ls with
    | nil => rfl
    | cons p ls ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega
  rw [go, Finset.length_toList, Finset.card_univ]

theorem pairSwitchInPrePoly_length :
    B.pairSwitchInPrePoly.length ≤ Fintype.card B.RightSwapTerm * Fintype.card Y := by
  unfold pairSwitchInPrePoly
  have go (ls : List (B.RightSwapTerm × Y)) :
      (ls.flatMap fun rw =>
        if B.inPreActive rw.1.1 rw.1.2.1 rw.2 then
          [[B.embInPreCopy rw.2,
            B.embCatR rw.1.1 rw.1.2.1 (B.rightSwapPair rw.1).1,
            B.embCatR rw.1.1 rw.1.2.1 (B.rightSwapPair rw.1).2]]
        else []).length ≤ ls.length := by
    induction ls with
    | nil => simp
    | cons rw ls ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
  calc B.pairSwitchInPrePoly.length
      ≤ (Finset.univ : Finset (B.RightSwapTerm × Y)).toList.length := go _
    _ = Fintype.card B.RightSwapTerm * Fintype.card Y := by
        rw [Finset.length_toList, Finset.card_univ, Fintype.card_prod]

theorem pairSwitchPoly_length :
    B.pairSwitchPoly.length ≤
      2 ^ 32 * (B.p0.length * B.p1.length) + 2 ^ 16 * B.p1.length * Fintype.card Y := by
  unfold pairSwitchPoly
  rw [List.length_append, B.pairSwitchProbePoly_length]
  have h1 : 2 * Fintype.card B.ProbeIdx ≤ 2 ^ 32 * (B.p0.length * B.p1.length) := by
    calc 2 * Fintype.card B.ProbeIdx
        ≤ 2 * (2 ^ 31 * (B.p0.length * B.p1.length)) := Nat.mul_le_mul_left 2 B.card_probeIdx_le
      _ = 2 ^ 32 * (B.p0.length * B.p1.length) := by ring
  have h2 : B.pairSwitchInPrePoly.length ≤ 2 ^ 16 * B.p1.length * Fintype.card Y :=
    B.pairSwitchInPrePoly_length.trans (Nat.mul_le_mul_right _ B.card_rightSwapTerm_le)
  exact Nat.add_le_add h1 h2

/-! ### 2.5 Block sign bank (`pairBankPoly`) -/

section PairBank

variable {W_amb : Type} (inEmb : B.PairCore → W_amb) (yInEmb : Y → W_amb)

/-- Control parity `h1(i, m)` for left catalyst `(i, m)`. -/
def pairH1 (aIn : Y → Bank.Poly W_amb) (i : B.I0) (m : SignResource.Rows (B.k0 i)) :
    Bank.Poly W_amb :=
  polyMaskParity (B.k0 i + 1) m.val
    (fun r => polyXor (Bank.lit (inEmb (B.embPortInL i r))) (aIn (B.var0 i r)))

/-- Probe-conjugated quadratic shift `G(i, m, w)` on left catalyst copy wire `(i, m, w)`. -/
def pairProbeG (i : B.I0) (m : SignResource.Rows (B.k0 i)) (w : Fin (2 ^ (B.k0 i + 1))) :
    Bank.Poly W_amb :=
  polySum (Finset.univ.toList.map fun p : B.ProbeIdx =>
    (if B.leftQuadWire0 p.val.2 = ⟨i, m, w⟩ then
      [[inEmb (B.embProbe p 0), inEmb (B.embProbe p 1)]] else []) ++
    (if B.leftQuadWire1 p.val.2 = ⟨i, m, w⟩ then
      [[inEmb (B.embProbe p 2), inEmb (B.embProbe p 3)]] else []))

/-- Effective `tildeBit` polynomial on left catalyst wire `(i, m, u)` after `U_F` and `copyEncoder`. -/
def pairTildeBit (i : B.I0) (m : SignResource.Rows (B.k0 i)) (u : Fin (2 ^ (B.k0 i + 1))) :
    Bank.Poly W_amb :=
  polyTildeBit (B.k0 i + 1) (rowOdd m)
    (fun v => inEmb (B.embCatL i m v))
    (fun w => inEmb (B.embCopyL ⟨i, m, w⟩))
    (B.pairProbeG inEmb i m) u

/-- Term 1 of `pairBankPoly`: conjugated left catalyst `diagQA` across all `(i, m)`. -/
def pairBankTerm1 (aIn : Y → Bank.Poly W_amb) : Bank.Poly W_amb :=
  polySum ((Finset.univ : Finset ((i : B.I0) × SignResource.Rows (B.k0 i))).toList.map
    fun im =>
      polyMul (B.pairH1 inEmb aIn im.1 im.2)
        (polyQA (B.k0 im.1 + 1) (rowOdd im.2) (B.pairTildeBit inEmb im.1 im.2)))

/-- `Z`-cancellation coefficient `bCancel w` on inner pre-wire `w`. -/
def pairBCancel (bIn : Y → Bank.Poly W_amb) (w : Y) : Bank.Poly W_amb :=
  bIn w ++ Bank.lit (yInEmb w) ++
    polySum ((Finset.univ : Finset ((i : B.I0) × Fin (B.k0 i + 1))).toList.map fun ir =>
      if B.var0 ir.1 ir.2 = w then Bank.lit (inEmb (B.embPortOutL ir.1 ir.2)) else [])

/-- Conjugated `InPre` phase factor `InPre w ⊕ InPreCopy w ⊕ ∑_{r active on w} aR · bR`. -/
def pairInPreConj (w : Y) : Bank.Poly W_amb :=
  Bank.lit (inEmb (B.embInPre w)) ++ Bank.lit (inEmb (B.embInPreCopy w)) ++
    polySum (Finset.univ.toList.map fun r : B.RightSwapTerm =>
      if B.inPreActive r.1 r.2.1 w then
        [[inEmb (B.embCatR r.1 r.2.1 (B.rightSwapPair r).1),
          inEmb (B.embCatR r.1 r.2.1 (B.rightSwapPair r).2)]]
      else [])

/-- Term 2 of `pairBankPoly`: conjugated inner-link `Z`-cancellation across all `w : Y`. -/
def pairBankTerm2 (bIn : Y → Bank.Poly W_amb) : Bank.Poly W_amb :=
  polySum (Finset.univ.toList.map fun w : Y =>
    polyMul (B.pairBCancel inEmb yInEmb bIn w) (B.pairInPreConj inEmb w))

/-- Known control parity `h2Known(j, m')` for right catalyst `(j, m')`. -/
def pairH2Known (aIn : Y → Bank.Poly W_amb) (j : B.I1) (m' : SignResource.Rows (B.k1 j)) :
    Bank.Poly W_amb :=
  polyMaskParity (B.k1 j + 1) m'.val (fun r' =>
    Bank.lit (inEmb (B.embPortInR j r')) ++
      polyLin B.st0.table.U (fun z => aIn z ++ Bank.lit (inEmb (B.embInPort z))) (B.var1 j r'))

/-- Term 3 of `pairBankPoly`: right catalyst `diagQA` for `h2Known` across all `(j, m')`. -/
def pairBankTerm3 (aIn : Y → Bank.Poly W_amb) : Bank.Poly W_amb :=
  polySum ((Finset.univ : Finset ((j : B.I1) × SignResource.Rows (B.k1 j))).toList.map
    fun jm =>
      polyMul (B.pairH2Known inEmb aIn jm.1 jm.2)
        (polyQA (B.k1 jm.1 + 1) (rowOdd jm.2) (fun u => Bank.lit (inEmb (B.embCatR jm.1 jm.2 u)))))

/-- Complete Pair Block sign bank `pairBankPoly`. -/
def pairBankPoly (aIn bIn : Y → Bank.Poly W_amb) : Bank.Poly W_amb :=
  B.pairBankTerm1 inEmb aIn ++ B.pairBankTerm2 inEmb yInEmb bIn ++ B.pairBankTerm3 inEmb aIn

theorem pairH1_degree {aIn : Y → Bank.Poly W_amb} {dA : ℕ}
    (hA : ∀ y, Bank.degreeLE (aIn y) dA) (i : B.I0) (m : SignResource.Rows (B.k0 i)) :
    Bank.degreeLE (B.pairH1 inEmb aIn i m) (max 1 dA) :=
  degree_polyMaskParity m.val fun _ =>
    degree_polyXor (Bank.degree_mono (Bank.degree_lit _) (le_max_left 1 dA))
      (Bank.degree_mono (hA _) (le_max_right 1 dA))

theorem pairProbeG_degree (i : B.I0) (m : SignResource.Rows (B.k0 i)) (w : Fin (2 ^ (B.k0 i + 1))) :
    Bank.degreeLE (B.pairProbeG inEmb i m w) 2 := by
  apply degree_polySum
  intro q hq
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
  apply Bank.degree_add
  · split_ifs <;> simp [Bank.degreeLE]
  · split_ifs <;> simp [Bank.degreeLE]

theorem pairTildeBit_degree (i : B.I0) (m : SignResource.Rows (B.k0 i)) (u : Fin (2 ^ (B.k0 i + 1))) :
    Bank.degreeLE (B.pairTildeBit inEmb i m u) 2 := by
  simpa [pairTildeBit] using degree_polyTildeBit (dG := 2) (fun w => B.pairProbeG_degree inEmb i m w) u

theorem pairBankTerm1_degree {aIn : Y → Bank.Poly W_amb} {dA : ℕ}
    (hA : ∀ y, Bank.degreeLE (aIn y) dA) :
    Bank.degreeLE (B.pairBankTerm1 inEmb aIn) (max 1 dA + 4) := by
  apply degree_polySum
  intro q hq
  obtain ⟨im, _, rfl⟩ := List.mem_map.mp hq
  exact degree_polyMul (B.pairH1_degree inEmb hA im.1 im.2)
    (degree_polyQA (d := 2) (fun u => B.pairTildeBit_degree inEmb im.1 im.2 u))

theorem pairBCancel_degree {bIn : Y → Bank.Poly W_amb} {dB : ℕ}
    (hB : ∀ y, Bank.degreeLE (bIn y) dB) (w : Y) :
    Bank.degreeLE (B.pairBCancel inEmb yInEmb bIn w) (max 1 dB) := by
  apply Bank.degree_add
  · exact Bank.degree_add (Bank.degree_mono (hB w) (le_max_right 1 dB))
      (Bank.degree_mono (Bank.degree_lit _) (le_max_left 1 dB))
  · apply degree_polySum
    intro q hq
    obtain ⟨ir, _, rfl⟩ := List.mem_map.mp hq
    split_ifs
    · exact Bank.degree_mono (Bank.degree_lit _) (le_max_left 1 dB)
    · simp [Bank.degreeLE]

theorem pairInPreConj_degree (w : Y) :
    Bank.degreeLE (B.pairInPreConj inEmb w) 2 := by
  apply Bank.degree_add
  · exact Bank.degree_add (Bank.degree_mono (Bank.degree_lit _) (by decide))
      (Bank.degree_mono (Bank.degree_lit _) (by decide))
  · apply degree_polySum
    intro q hq
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
    split_ifs <;> simp [Bank.degreeLE]

theorem pairBankTerm2_degree {bIn : Y → Bank.Poly W_amb} {dB : ℕ}
    (hB : ∀ y, Bank.degreeLE (bIn y) dB) :
    Bank.degreeLE (B.pairBankTerm2 inEmb yInEmb bIn) (max 1 dB + 2) := by
  apply degree_polySum
  intro q hq
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hq
  exact degree_polyMul (B.pairBCancel_degree inEmb yInEmb hB w) (B.pairInPreConj_degree inEmb w)

theorem pairH2Known_degree {aIn : Y → Bank.Poly W_amb} {dA : ℕ}
    (hA : ∀ y, Bank.degreeLE (aIn y) dA) (j : B.I1) (m' : SignResource.Rows (B.k1 j)) :
    Bank.degreeLE (B.pairH2Known inEmb aIn j m') (max 1 dA) :=
  degree_polyMaskParity m'.val fun _ =>
    Bank.degree_add (Bank.degree_mono (Bank.degree_lit _) (le_max_left 1 dA))
      (degree_polyLin (fun z =>
        Bank.degree_add (Bank.degree_mono (hA z) (le_max_right 1 dA))
          (Bank.degree_mono (Bank.degree_lit _) (le_max_left 1 dA))) _)

theorem pairBankTerm3_degree {aIn : Y → Bank.Poly W_amb} {dA : ℕ}
    (hA : ∀ y, Bank.degreeLE (aIn y) dA) :
    Bank.degreeLE (B.pairBankTerm3 inEmb aIn) (max 1 dA + 2) := by
  apply degree_polySum
  intro q hq
  obtain ⟨jm, _, rfl⟩ := List.mem_map.mp hq
  exact degree_polyMul (B.pairH2Known_degree inEmb hA jm.1 jm.2)
    (degree_polyQA (d := 1) (fun _ => Bank.degree_lit _))

theorem pairBankPoly_degree {aIn bIn : Y → Bank.Poly W_amb} {dA dB : ℕ}
    (hA : ∀ y, Bank.degreeLE (aIn y) dA) (hB : ∀ y, Bank.degreeLE (bIn y) dB) :
    Bank.degreeLE (B.pairBankPoly inEmb yInEmb aIn bIn)
      (max (max (max 1 dA + 4) (max 1 dB + 2)) (max 1 dA + 2)) :=
  Bank.degree_add
    (Bank.degree_add
      (Bank.degree_mono (B.pairBankTerm1_degree inEmb hA)
        ((le_max_left _ _).trans (le_max_left _ _)))
      (Bank.degree_mono (B.pairBankTerm2_degree inEmb yInEmb hB)
        ((le_max_right _ _).trans (le_max_left _ _))))
    (Bank.degree_mono (B.pairBankTerm3_degree inEmb hA) (le_max_right _ _))

theorem pairBankPoly_degree_le_eight {aIn bIn : Y → Bank.Poly W_amb}
    (hA : ∀ y, Bank.degreeLE (aIn y) 4) (hB : ∀ y, Bank.degreeLE (bIn y) 4) :
    Bank.degreeLE (B.pairBankPoly inEmb yInEmb aIn bIn) 8 :=
  Bank.degree_mono (B.pairBankPoly_degree inEmb yInEmb hA hB) (by decide)

theorem pairBankPoly_degree_le_five {aIn bIn : Y → Bank.Poly W_amb}
    (hA : ∀ y, Bank.degreeLE (aIn y) 0) (hB : ∀ y, Bank.degreeLE (bIn y) 0) :
    Bank.degreeLE (B.pairBankPoly inEmb yInEmb aIn bIn) 5 :=
  Bank.degree_mono (B.pairBankPoly_degree inEmb yInEmb hA hB) (by decide)

theorem pairH1_length {aIn : Y → Bank.Poly W_amb} {L_in : ℕ}
    (hA : ∀ y, (aIn y).length ≤ L_in) (i : B.I0) (m : SignResource.Rows (B.k0 i)) :
    (B.pairH1 inEmb aIn i m).length ≤ 8 * (1 + L_in) := by
  unfold pairH1
  refine (length_polyMaskParity m.val (L := 1 + L_in) fun r => ?_).trans
    (Nat.mul_le_mul_right _ (B.arity0_le i))
  rw [length_polyXor, length_lit]
  exact Nat.add_le_add_left (hA _) 1

theorem pairProbeG_length (i : B.I0) (m : SignResource.Rows (B.k0 i)) (w : Fin (2 ^ (B.k0 i + 1))) :
    (B.pairProbeG inEmb i m w).length ≤ 2 * Fintype.card B.ProbeIdx := by
  have h := length_polySum_le (L := 2) (ps := Finset.univ.toList.map fun p : B.ProbeIdx =>
    (if B.leftQuadWire0 p.val.2 = ⟨i, m, w⟩ then
      [[inEmb (B.embProbe p 0), inEmb (B.embProbe p 1)]] else []) ++
    (if B.leftQuadWire1 p.val.2 = ⟨i, m, w⟩ then
      [[inEmb (B.embProbe p 2), inEmb (B.embProbe p 3)]] else [])) (by
    intro q hq
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
    rw [List.length_append]
    split_ifs <;> simp)
  simpa [pairProbeG, List.length_map, Finset.length_toList, Finset.card_univ, mul_comm] using h

theorem pairTildeBit_length (i : B.I0) (m : SignResource.Rows (B.k0 i)) (u : Fin (2 ^ (B.k0 i + 1))) :
    (B.pairTildeBit inEmb i m u).length ≤
      1 + 256 * (1 + 2 ^ 32 * (B.p0.length * B.p1.length)) := by
  unfold pairTildeBit
  have hP : 2 * Fintype.card B.ProbeIdx ≤ 2 ^ 32 * (B.p0.length * B.p1.length) := by
    calc 2 * Fintype.card B.ProbeIdx
        ≤ 2 * (2 ^ 31 * (B.p0.length * B.p1.length)) := Nat.mul_le_mul_left 2 B.card_probeIdx_le
      _ = 2 ^ 32 * (B.p0.length * B.p1.length) := by ring
  exact (length_polyTildeBit (LG := 2 * Fintype.card B.ProbeIdx)
    (fun w => B.pairProbeG_length inEmb i m w) u).trans (Nat.add_le_add_left
    (Nat.mul_le_mul (two_pow_succ_le_256 (B.k0_le i)) (Nat.add_le_add_left hP 1)) 1)

theorem pairBankTerm1_length {aIn : Y → Bank.Poly W_amb} {L_in : ℕ}
    (hA : ∀ y, (aIn y).length ≤ L_in) :
    (B.pairBankTerm1 inEmb aIn).length ≤
      2 ^ 19 * B.p0.length * (1 + L_in) *
        (1 + 256 * (1 + 2 ^ 32 * (B.p0.length * B.p1.length))) ^ 2 := by
  let M := 1 + 256 * (1 + 2 ^ 32 * (B.p0.length * B.p1.length))
  have hcard : Fintype.card ((i : B.I0) × SignResource.Rows (B.k0 i)) ≤ 256 * B.p0.length := by
    have h := card_sigma_le (C := 256) fun i : B.I0 => card_rows_le_256 (B.k0_le i)
    simpa [I0, Fintype.card_fin, mul_comm] using h
  have hsum := length_polySum_le (L := (8 * (1 + L_in)) * (256 * M ^ 2))
    (ps := (Finset.univ : Finset ((i : B.I0) × SignResource.Rows (B.k0 i))).toList.map
      fun im =>
        polyMul (B.pairH1 inEmb aIn im.1 im.2)
          (polyQA (B.k0 im.1 + 1) (rowOdd im.2) (B.pairTildeBit inEmb im.1 im.2))) (by
    intro q hq
    obtain ⟨im, _, rfl⟩ := List.mem_map.mp hq
    rw [length_polyMul]
    have hqa : (polyQA (B.k0 im.1 + 1) (rowOdd im.2) (B.pairTildeBit inEmb im.1 im.2)).length ≤
        256 * M ^ 2 :=
      (length_polyQA (L := M) (fun u => B.pairTildeBit_length inEmb im.1 im.2 u)).trans
        (Nat.mul_le_mul_right _ (two_pow_succ_le_256 (B.k0_le im.1)))
    exact Nat.mul_le_mul (B.pairH1_length inEmb hA im.1 im.2) hqa)
  simp only [List.length_map, Finset.length_toList, Finset.card_univ] at hsum
  calc (B.pairBankTerm1 inEmb aIn).length
      ≤ (256 * B.p0.length) * ((8 * (1 + L_in)) * (256 * M ^ 2)) :=
        hsum.trans (Nat.mul_le_mul_right _ hcard)
    _ = 2 ^ 19 * B.p0.length * (1 + L_in) * M ^ 2 := by ring

theorem pairBCancel_length {bIn : Y → Bank.Poly W_amb} {L_in : ℕ}
    (hB : ∀ y, (bIn y).length ≤ L_in) (w : Y) :
    (B.pairBCancel inEmb yInEmb bIn w).length ≤ L_in + 1 + 8 * B.p0.length := by
  unfold pairBCancel
  rw [List.length_append, List.length_append, length_lit]
  have hcard : Fintype.card ((i : B.I0) × Fin (B.k0 i + 1)) ≤ 8 * B.p0.length :=
    card_sigma_fin_le (C := 8) fun i : B.I0 => by rw [Fintype.card_fin]; exact B.arity0_le i
  have hsum := length_polySum_le (L := 1)
    (ps := (Finset.univ : Finset ((i : B.I0) × Fin (B.k0 i + 1))).toList.map fun ir =>
      if B.var0 ir.1 ir.2 = w then Bank.lit (inEmb (B.embPortOutL ir.1 ir.2)) else []) (by
    intro q hq
    obtain ⟨ir, _, rfl⟩ := List.mem_map.mp hq
    split_ifs <;> simp [length_lit])
  simp only [List.length_map, Finset.length_toList, Finset.card_univ, mul_one] at hsum
  exact Nat.add_le_add (Nat.add_le_add_right (hB w) 1) (hsum.trans hcard)

theorem pairInPreConj_length (w : Y) :
    (B.pairInPreConj inEmb w).length ≤ 2 + 2 ^ 16 * B.p1.length := by
  unfold pairInPreConj
  rw [List.length_append, List.length_append, length_lit, length_lit]
  have hsum := length_polySum_le (L := 1)
    (ps := Finset.univ.toList.map fun r : B.RightSwapTerm =>
      if B.inPreActive r.1 r.2.1 w then
        [[inEmb (B.embCatR r.1 r.2.1 (B.rightSwapPair r).1),
          inEmb (B.embCatR r.1 r.2.1 (B.rightSwapPair r).2)]]
      else []) (by
    intro q hq
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
    split_ifs <;> simp)
  simp only [List.length_map, Finset.length_toList, Finset.card_univ, mul_one] at hsum
  exact Nat.add_le_add_left (hsum.trans B.card_rightSwapTerm_le) 2

theorem pairBankTerm2_length {bIn : Y → Bank.Poly W_amb} {L_in : ℕ}
    (hB : ∀ y, (bIn y).length ≤ L_in) :
    (B.pairBankTerm2 inEmb yInEmb bIn).length ≤
      Fintype.card Y * ((L_in + 1 + 8 * B.p0.length) * (2 + 2 ^ 16 * B.p1.length)) := by
  have hsum := length_polySum_le
    (L := (L_in + 1 + 8 * B.p0.length) * (2 + 2 ^ 16 * B.p1.length))
    (ps := Finset.univ.toList.map fun w : Y =>
      polyMul (B.pairBCancel inEmb yInEmb bIn w) (B.pairInPreConj inEmb w)) (by
    intro q hq
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hq
    rw [length_polyMul]
    exact Nat.mul_le_mul (B.pairBCancel_length inEmb yInEmb hB w) (B.pairInPreConj_length inEmb w))
  simpa [pairBankTerm2, List.length_map, Finset.length_toList, Finset.card_univ] using hsum

theorem pairH2Known_length {aIn : Y → Bank.Poly W_amb} {L_in : ℕ}
    (hA : ∀ y, (aIn y).length ≤ L_in) (j : B.I1) (m' : SignResource.Rows (B.k1 j)) :
    (B.pairH2Known inEmb aIn j m').length ≤ 8 * (1 + Fintype.card Y * (L_in + 1)) := by
  unfold pairH2Known
  refine (length_polyMaskParity m'.val (L := 1 + Fintype.card Y * (L_in + 1)) fun r' => ?_).trans
    (Nat.mul_le_mul_right _ (B.arity1_le j))
  rw [List.length_append, length_lit]
  apply Nat.add_le_add_left
  refine length_polyLin (L := L_in + 1) (fun z => ?_) _
  rw [List.length_append, length_lit]
  exact Nat.add_le_add_right (hA z) 1

theorem pairBankTerm3_length {aIn : Y → Bank.Poly W_amb} {L_in : ℕ}
    (hA : ∀ y, (aIn y).length ≤ L_in) :
    (B.pairBankTerm3 inEmb aIn).length ≤
      2 ^ 19 * B.p1.length * (1 + Fintype.card Y * (L_in + 1)) := by
  have hcard : Fintype.card ((j : B.I1) × SignResource.Rows (B.k1 j)) ≤ 256 * B.p1.length := by
    have h := card_sigma_le (C := 256) fun j : B.I1 => card_rows_le_256 (B.k1_le j)
    simpa [I1, Fintype.card_fin, mul_comm] using h
  have hsum := length_polySum_le (L := (8 * (1 + Fintype.card Y * (L_in + 1))) * 256)
    (ps := (Finset.univ : Finset ((j : B.I1) × SignResource.Rows (B.k1 j))).toList.map
      fun jm =>
        polyMul (B.pairH2Known inEmb aIn jm.1 jm.2)
          (polyQA (B.k1 jm.1 + 1) (rowOdd jm.2) (fun u => Bank.lit (inEmb (B.embCatR jm.1 jm.2 u))))) (by
    intro q hq
    obtain ⟨jm, _, rfl⟩ := List.mem_map.mp hq
    rw [length_polyMul]
    have hqa : (polyQA (B.k1 jm.1 + 1) (rowOdd jm.2)
        (fun u => Bank.lit (inEmb (B.embCatR jm.1 jm.2 u)))).length ≤ 256 := by
      have h := length_polyQA (L := 1) (odd := rowOdd jm.2)
        (f := fun u => Bank.lit (inEmb (B.embCatR jm.1 jm.2 u))) (fun _ => by simp [length_lit])
      simpa using h.trans (by simpa using two_pow_succ_le_256 (B.k1_le jm.1))
    exact Nat.mul_le_mul (B.pairH2Known_length inEmb hA jm.1 jm.2) hqa)
  simp only [List.length_map, Finset.length_toList, Finset.card_univ] at hsum
  calc (B.pairBankTerm3 inEmb aIn).length
      ≤ (256 * B.p1.length) * ((8 * (1 + Fintype.card Y * (L_in + 1))) * 256) :=
        hsum.trans (Nat.mul_le_mul_right _ hcard)
    _ = 2 ^ 19 * B.p1.length * (1 + Fintype.card Y * (L_in + 1)) := by ring

/-- Explicit polynomial length bound on `pairBankPoly` in `Fintype.card Y`, `p0.length`, `p1.length`, `L_in`. -/
theorem pairBankPoly_length {aIn bIn : Y → Bank.Poly W_amb} {L_in : ℕ}
    (hA : ∀ y, (aIn y).length ≤ L_in) (hB : ∀ y, (bIn y).length ≤ L_in) :
    (B.pairBankPoly inEmb yInEmb aIn bIn).length ≤
      2 ^ 19 * B.p0.length * (1 + L_in) *
        (1 + 256 * (1 + 2 ^ 32 * (B.p0.length * B.p1.length))) ^ 2 +
      Fintype.card Y * ((L_in + 1 + 8 * B.p0.length) * (2 + 2 ^ 16 * B.p1.length)) +
      2 ^ 19 * B.p1.length * (1 + Fintype.card Y * (L_in + 1)) := by
  unfold pairBankPoly
  rw [List.length_append, List.length_append]
  exact Nat.add_le_add
    (Nat.add_le_add (B.pairBankTerm1_length inEmb hA) (B.pairBankTerm2_length inEmb yInEmb hB))
    (B.pairBankTerm3_length inEmb hA)

end PairBank

/-! ### 2.6 Local outgoing frames (`pairDeltaA`, `pairDeltaB`) and propagation matrices (`pairN`, `pairP`) -/

/-- Left catalyst `Z`-kickback `zCatL y` (degree ≤ 2). -/
def zCatL (y : Y) : Bank.Poly B.PairCore :=
  polySum ((Finset.univ : Finset ((i : B.I0) × SignResource.Rows (B.k0 i) × Fin (B.k0 i + 1))).toList.map
    fun imr =>
      if B.var0 imr.1 imr.2.2 = y ∧
          imr.2.2 ∈ SiteCompiler.maskPositions (B.k0 imr.1 + 1) imr.2.1.val then
        polyQ0 (B.k0 imr.1 + 1) (fun u => Bank.lit (B.embCatL imr.1 imr.2.1 u))
      else [])

/-- Probe-induced linear `Z`-kickback on right catalyst wire `(j, m', v)` (`e_rail ⊕ c_rail · f_{!rail}`, degree ≤ 2). -/
def probeErr (j : B.I1) (m' : SignResource.Rows (B.k1 j)) (v : Fin (2 ^ (B.k1 j + 1))) :
    Bank.Poly B.PairCore :=
  polySum (Finset.univ.toList.map fun p : B.ProbeIdx =>
    (if B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).1 = B.embCatR j m' v then
      Bank.lit (B.embProbe p 0) ++ [[B.embCopyL (B.leftQuadWire0 p.val.2), B.embProbe p 2]]
    else []) ++
    (if B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).2 = B.embCatR j m' v then
      Bank.lit (B.embProbe p 3) ++ [[B.embCopyL (B.leftQuadWire1 p.val.2), B.embProbe p 1]]
    else []))

/-- Effective right catalyst readout word `embCatR j m' v ⊕ lin A_C (probeErr j m') v` (degree ≤ 2). -/
def pairCatREff (j : B.I1) (m' : SignResource.Rows (B.k1 j)) (v : Fin (2 ^ (B.k1 j + 1))) :
    Bank.Poly B.PairCore :=
  Bank.lit (B.embCatR j m' v) ++
    polyLin (cKappaAC (B.k1 j + 1) (rowOdd m')) (B.probeErr j m') v

/-- Right catalyst `Z`-kickback `zCatR y` (degree ≤ 4). -/
def zCatR (y : Y) : Bank.Poly B.PairCore :=
  polySum ((Finset.univ : Finset ((j : B.I1) × SignResource.Rows (B.k1 j) × Fin (B.k1 j + 1))).toList.map
    fun jmr =>
      if B.var1 jmr.1 jmr.2.2 = y ∧
          jmr.2.2 ∈ SiteCompiler.maskPositions (B.k1 jmr.1 + 1) jmr.2.1.val then
        polyQ0 (B.k1 jmr.1 + 1) (B.pairCatREff jmr.1 jmr.2.1)
      else [])

/-- Right port-out `Z`-kickback sum on wire `y` (degree ≤ 1). -/
def portOutRSum (y : Y) : Bank.Poly B.PairCore :=
  polySum ((Finset.univ : Finset ((j : B.I1) × Fin (B.k1 j + 1))).toList.map fun jr =>
    if B.var1 jr.1 jr.2 = y then Bank.lit (B.embPortOutR jr.1 jr.2) else [])

/-- Mid-block local `X`-frame delta after `K_0` (degree ≤ 2). -/
def deltaAMid (y : Y) : Bank.Poly B.PairCore :=
  polyLin B.st0.table.U (fun z => Bank.lit (B.embInPort z)) y ++
    polyLin B.st0.table.A (fun z => B.zCatL z ++ Bank.lit (B.embInPre z)) y

/-- Right-side local `Z`-frame delta entering `K_1` (degree ≤ 4). -/
def deltaBR (y : Y) : Bank.Poly B.PairCore :=
  polyLin B.st0.table.V (fun z => Bank.lit (B.embInPort z)) y ++
    polyLin B.st0.table.B (fun z => B.zCatL z ++ Bank.lit (B.embInPre z)) y ++
    B.zCatR y ++ B.portOutRSum y ++ Bank.lit (B.embInPost y)

/-- Outgoing local `X`-frame delta of the Pair Block (degree ≤ 4). -/
def pairDeltaA (y : Y) : Bank.Poly B.PairCore :=
  polyLin B.st1.table.U (fun z => B.deltaAMid z ++ Bank.lit (B.embOutPort z)) y ++
    polyLin B.st1.table.A B.deltaBR y

/-- Outgoing local `Z`-frame delta of the Pair Block (degree ≤ 4). -/
def pairDeltaB (y : Y) : Bank.Poly B.PairCore :=
  polyLin B.st1.table.V (fun z => B.deltaAMid z ++ Bank.lit (B.embOutPort z)) y ++
    polyLin B.st1.table.B B.deltaBR y

/-- Pair Block `X`-frame propagation matrix `N = U₁ U₀ ⊕ A₁ V₀`. -/
def pairN : Y → Y → Bool :=
  fun r c => xor (matMul B.st1.table.U B.st0.table.U r c) (matMul B.st1.table.A B.st0.table.V r c)

/-- Pair Block `Z`-frame propagation matrix `P = V₁ U₀ ⊕ B₁ V₀`. -/
def pairP : Y → Y → Bool :=
  fun r c => xor (matMul B.st1.table.V B.st0.table.U r c) (matMul B.st1.table.B B.st0.table.V r c)

theorem lin_pairN (a : Y → Bool) (y : Y) :
    lin B.pairN a y =
      xor (lin B.st1.table.U (lin B.st0.table.U a) y)
        (lin B.st1.table.A (lin B.st0.table.V a) y) := by
  unfold pairN
  rw [lin_xor_mat, lin_matMul, lin_matMul]

theorem lin_pairP (a : Y → Bool) (y : Y) :
    lin B.pairP a y =
      xor (lin B.st1.table.V (lin B.st0.table.U a) y)
        (lin B.st1.table.B (lin B.st0.table.V a) y) := by
  unfold pairP
  rw [lin_xor_mat, lin_matMul, lin_matMul]

theorem eval_pair_frame_A (aIn : Y → Bool) (x : B.PairCore → Bool) (y : Y) :
    xor (lin B.pairN aIn y) (Bank.eval (B.pairDeltaA y) x) =
      xor
        (lin B.st1.table.U
          (fun z =>
            xor
              (xor (lin B.st0.table.U (fun w => xor (aIn w) (x (B.embInPort w))) z)
                (lin B.st0.table.A (fun w => xor (Bank.eval (B.zCatL w) x) (x (B.embInPre w))) z))
              (x (B.embOutPort z))) y)
        (lin B.st1.table.A
          (fun z =>
            xor
              (xor (lin B.st0.table.V (fun w => xor (aIn w) (x (B.embInPort w))) z)
                (lin B.st0.table.B (fun w => xor (Bank.eval (B.zCatL w) x) (x (B.embInPre w))) z))
              (xor (Bank.eval (B.zCatR z) x)
                (xor (Bank.eval (B.portOutRSum z) x) (x (B.embInPost z))))) y) := by
  rw [B.lin_pairN]
  simp only [pairDeltaA, deltaAMid, deltaBR, Bank.eval_add, eval_polyLin, Bank.eval_lit, lin_xor]
  rw [xor4_swap]
  simp only [Bool.xor_assoc]

theorem eval_pair_frame_B (aIn : Y → Bool) (x : B.PairCore → Bool) (y : Y) :
    xor (lin B.pairP aIn y) (Bank.eval (B.pairDeltaB y) x) =
      xor
        (lin B.st1.table.V
          (fun z =>
            xor
              (xor (lin B.st0.table.U (fun w => xor (aIn w) (x (B.embInPort w))) z)
                (lin B.st0.table.A (fun w => xor (Bank.eval (B.zCatL w) x) (x (B.embInPre w))) z))
              (x (B.embOutPort z))) y)
        (lin B.st1.table.B
          (fun z =>
            xor
              (xor (lin B.st0.table.V (fun w => xor (aIn w) (x (B.embInPort w))) z)
                (lin B.st0.table.B (fun w => xor (Bank.eval (B.zCatL w) x) (x (B.embInPre w))) z))
              (xor (Bank.eval (B.zCatR z) x)
                (xor (Bank.eval (B.portOutRSum z) x) (x (B.embInPost z))))) y) := by
  rw [B.lin_pairP]
  simp only [pairDeltaB, deltaAMid, deltaBR, Bank.eval_add, eval_polyLin, Bank.eval_lit, lin_xor]
  rw [xor4_swap]
  simp only [Bool.xor_assoc]

theorem zCatL_degree (y : Y) : Bank.degreeLE (B.zCatL y) 2 := by
  apply degree_polySum
  intro q hq
  obtain ⟨imr, _, rfl⟩ := List.mem_map.mp hq
  split_ifs
  · exact degree_polyQ0 (d := 1) (fun _ => Bank.degree_lit _)
  · simp [Bank.degreeLE]

theorem probeErr_degree (j : B.I1) (m' : SignResource.Rows (B.k1 j))
    (v : Fin (2 ^ (B.k1 j + 1))) :
    Bank.degreeLE (B.probeErr j m' v) 2 := by
  apply degree_polySum
  intro q hq
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
  apply Bank.degree_add
  · split_ifs
    · exact Bank.degree_add (Bank.degree_mono (Bank.degree_lit _) (by decide)) (by simp [Bank.degreeLE])
    · simp [Bank.degreeLE]
  · split_ifs
    · exact Bank.degree_add (Bank.degree_mono (Bank.degree_lit _) (by decide)) (by simp [Bank.degreeLE])
    · simp [Bank.degreeLE]

theorem pairCatREff_degree (j : B.I1) (m' : SignResource.Rows (B.k1 j))
    (v : Fin (2 ^ (B.k1 j + 1))) :
    Bank.degreeLE (B.pairCatREff j m' v) 2 :=
  Bank.degree_add (Bank.degree_mono (Bank.degree_lit _) (by decide))
    (degree_polyLin (fun w => B.probeErr_degree j m' w) v)

theorem zCatR_degree (y : Y) : Bank.degreeLE (B.zCatR y) 4 := by
  apply degree_polySum
  intro q hq
  obtain ⟨jmr, _, rfl⟩ := List.mem_map.mp hq
  split_ifs
  · exact degree_polyQ0 (d := 2) (fun v => B.pairCatREff_degree jmr.1 jmr.2.1 v)
  · simp [Bank.degreeLE]

theorem portOutRSum_degree (y : Y) : Bank.degreeLE (B.portOutRSum y) 1 := by
  apply degree_polySum
  intro q hq
  obtain ⟨jr, _, rfl⟩ := List.mem_map.mp hq
  split_ifs
  · exact Bank.degree_lit _
  · simp [Bank.degreeLE]

theorem deltaAMid_degree (y : Y) : Bank.degreeLE (B.deltaAMid y) 2 :=
  Bank.degree_add
    (degree_polyLin (fun _ => Bank.degree_mono (Bank.degree_lit _) (by decide)) y)
    (degree_polyLin (fun z =>
      Bank.degree_add (B.zCatL_degree z) (Bank.degree_mono (Bank.degree_lit _) (by decide))) y)

theorem deltaBR_degree (y : Y) : Bank.degreeLE (B.deltaBR y) 4 :=
  Bank.degree_add
    (Bank.degree_add
      (Bank.degree_add
        (Bank.degree_add
          (degree_polyLin (fun _ => Bank.degree_mono (Bank.degree_lit _) (by decide)) y)
          (degree_polyLin (fun z =>
            Bank.degree_add (Bank.degree_mono (B.zCatL_degree z) (by decide))
              (Bank.degree_mono (Bank.degree_lit _) (by decide))) y))
        (B.zCatR_degree y))
      (Bank.degree_mono (B.portOutRSum_degree y) (by decide)))
    (Bank.degree_mono (Bank.degree_lit _) (by decide))

theorem pairDeltaA_degree (y : Y) : Bank.degreeLE (B.pairDeltaA y) 4 :=
  Bank.degree_add
    (degree_polyLin (fun z =>
      Bank.degree_add (Bank.degree_mono (B.deltaAMid_degree z) (by decide))
        (Bank.degree_mono (Bank.degree_lit _) (by decide))) y)
    (degree_polyLin (fun z => B.deltaBR_degree z) y)

theorem pairDeltaB_degree (y : Y) : Bank.degreeLE (B.pairDeltaB y) 4 :=
  Bank.degree_add
    (degree_polyLin (fun z =>
      Bank.degree_add (Bank.degree_mono (B.deltaAMid_degree z) (by decide))
        (Bank.degree_mono (Bank.degree_lit _) (by decide))) y)
    (degree_polyLin (fun z => B.deltaBR_degree z) y)

theorem zCatL_length (y : Y) : (B.zCatL y).length ≤ 2 ^ 18 * B.p0.length := by
  have hcard :
      Fintype.card ((i : B.I0) × SignResource.Rows (B.k0 i) × Fin (B.k0 i + 1)) ≤
        2048 * B.p0.length :=
    card_sigma_fin_le (C := 2048) fun i : B.I0 => by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact (Nat.mul_le_mul (card_rows_le_256 (B.k0_le i)) (B.arity0_le i)).trans
        (by decide : 256 * 8 ≤ 2048)
  have hsum := length_polySum_le (L := 128)
    (ps := (Finset.univ : Finset ((i : B.I0) × SignResource.Rows (B.k0 i) × Fin (B.k0 i + 1))).toList.map
      fun imr =>
        if B.var0 imr.1 imr.2.2 = y ∧
            imr.2.2 ∈ SiteCompiler.maskPositions (B.k0 imr.1 + 1) imr.2.1.val then
          polyQ0 (B.k0 imr.1 + 1) (fun u => Bank.lit (B.embCatL imr.1 imr.2.1 u))
        else []) (by
    intro q hq
    obtain ⟨imr, _, rfl⟩ := List.mem_map.mp hq
    split_ifs
    · have h := length_polyQ0 (L := 1)
        (f := fun u => Bank.lit (B.embCatL imr.1 imr.2.1 u)) (fun _ => by simp [length_lit])
      have h2 := two_pow_succ_le_256 (B.k0_le imr.1)
      simp only [one_pow, mul_one] at h
      omega
    · simp)
  simp only [List.length_map, Finset.length_toList, Finset.card_univ] at hsum
  calc (B.zCatL y).length
      ≤ (2048 * B.p0.length) * 128 := hsum.trans (Nat.mul_le_mul_right 128 hcard)
    _ = 2 ^ 18 * B.p0.length := by ring

theorem probeErr_length (j : B.I1) (m' : SignResource.Rows (B.k1 j))
    (v : Fin (2 ^ (B.k1 j + 1))) :
    (B.probeErr j m' v).length ≤ 2 ^ 33 * (B.p0.length * B.p1.length) := by
  have hsum := length_polySum_le (L := 4)
    (ps := Finset.univ.toList.map fun p : B.ProbeIdx =>
      (if B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).1 = B.embCatR j m' v then
        Bank.lit (B.embProbe p 0) ++ [[B.embCopyL (B.leftQuadWire0 p.val.2), B.embProbe p 2]]
      else []) ++
      (if B.embCatR p.val.1.1 p.val.1.2.1 (B.rightSwapPair p.val.1).2 = B.embCatR j m' v then
        Bank.lit (B.embProbe p 3) ++ [[B.embCopyL (B.leftQuadWire1 p.val.2), B.embProbe p 1]]
      else [])) (by
    intro q hq
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
    rw [List.length_append]
    split_ifs <;> simp [Bank.lit])
  simp only [List.length_map, Finset.length_toList, Finset.card_univ] at hsum
  calc (B.probeErr j m' v).length
      ≤ 2 ^ 31 * (B.p0.length * B.p1.length) * 4 := hsum.trans (Nat.mul_le_mul_right 4 B.card_probeIdx_le)
    _ = 2 ^ 33 * (B.p0.length * B.p1.length) := by ring

theorem pairCatREff_length (j : B.I1) (m' : SignResource.Rows (B.k1 j))
    (v : Fin (2 ^ (B.k1 j + 1))) :
    (B.pairCatREff j m' v).length ≤ 1 + 2 ^ 41 * (B.p0.length * B.p1.length) := by
  unfold pairCatREff
  rw [List.length_append, length_lit]
  apply Nat.add_le_add_left
  have h := length_polyLin (M := cKappaAC (B.k1 j + 1) (rowOdd m'))
    (L := 2 ^ 33 * (B.p0.length * B.p1.length))
    (fun w => B.probeErr_length j m' w) v
  rw [Fintype.card_fin] at h
  calc _ ≤ 256 * (2 ^ 33 * (B.p0.length * B.p1.length)) :=
        h.trans (Nat.mul_le_mul_right _ (two_pow_succ_le_256 (B.k1_le j)))
    _ = 2 ^ 41 * (B.p0.length * B.p1.length) := by ring

theorem zCatR_length (y : Y) :
    (B.zCatR y).length ≤
      2 ^ 18 * B.p1.length * (1 + 2 ^ 41 * (B.p0.length * B.p1.length)) ^ 2 := by
  let M := 1 + 2 ^ 41 * (B.p0.length * B.p1.length)
  have hcard :
      Fintype.card ((j : B.I1) × SignResource.Rows (B.k1 j) × Fin (B.k1 j + 1)) ≤
        2048 * B.p1.length :=
    card_sigma_fin_le (C := 2048) fun j : B.I1 => by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact (Nat.mul_le_mul (card_rows_le_256 (B.k1_le j)) (B.arity1_le j)).trans
        (by decide : 256 * 8 ≤ 2048)
  have hsum := length_polySum_le (L := 128 * M ^ 2)
    (ps := (Finset.univ : Finset ((j : B.I1) × SignResource.Rows (B.k1 j) × Fin (B.k1 j + 1))).toList.map
      fun jmr =>
        if B.var1 jmr.1 jmr.2.2 = y ∧
            jmr.2.2 ∈ SiteCompiler.maskPositions (B.k1 jmr.1 + 1) jmr.2.1.val then
          polyQ0 (B.k1 jmr.1 + 1) (B.pairCatREff jmr.1 jmr.2.1)
        else []) (by
    intro q hq
    obtain ⟨jmr, _, rfl⟩ := List.mem_map.mp hq
    split_ifs
    · have h := length_polyQ0 (L := M) (fun v => B.pairCatREff_length jmr.1 jmr.2.1 v)
      have h2 := two_pow_succ_le_256 (B.k1_le jmr.1)
      exact h.trans (Nat.mul_le_mul_right _ (by omega))
    · simp)
  simp only [List.length_map, Finset.length_toList, Finset.card_univ] at hsum
  calc (B.zCatR y).length
      ≤ (2048 * B.p1.length) * (128 * M ^ 2) := hsum.trans (Nat.mul_le_mul_right _ hcard)
    _ = 2 ^ 18 * B.p1.length * M ^ 2 := by ring

theorem portOutRSum_length (y : Y) : (B.portOutRSum y).length ≤ 8 * B.p1.length := by
  have hcard : Fintype.card ((j : B.I1) × Fin (B.k1 j + 1)) ≤ 8 * B.p1.length :=
    card_sigma_fin_le (C := 8) fun j : B.I1 => by rw [Fintype.card_fin]; exact B.arity1_le j
  have hsum := length_polySum_le (L := 1)
    (ps := (Finset.univ : Finset ((j : B.I1) × Fin (B.k1 j + 1))).toList.map fun jr =>
      if B.var1 jr.1 jr.2 = y then Bank.lit (B.embPortOutR jr.1 jr.2) else []) (by
    intro q hq
    obtain ⟨jr, _, rfl⟩ := List.mem_map.mp hq
    split_ifs <;> simp [length_lit])
  simp only [List.length_map, Finset.length_toList, Finset.card_univ, mul_one] at hsum
  exact hsum.trans hcard

/-- Explicit polynomial length bound constant for `deltaAMid`. -/
def deltaAMidBound : ℕ :=
  Fintype.card Y * (2 + 2 ^ 18 * B.p0.length)

theorem deltaAMid_length (y : Y) : (B.deltaAMid y).length ≤ B.deltaAMidBound := by
  unfold deltaAMid deltaAMidBound
  rw [List.length_append]
  have h1 := length_polyLin (L := 1) (M := B.st0.table.U)
    (p := fun z => Bank.lit (B.embInPort z)) (fun _ => by simp [length_lit]) y
  have h2 := length_polyLin (L := 2 ^ 18 * B.p0.length + 1) (M := B.st0.table.A)
    (p := fun z => B.zCatL z ++ Bank.lit (B.embInPre z)) (fun z => by
      rw [List.length_append, length_lit]; exact Nat.add_le_add_right (B.zCatL_length z) 1) y
  calc _ ≤ Fintype.card Y * 1 + Fintype.card Y * (2 ^ 18 * B.p0.length + 1) := Nat.add_le_add h1 h2
    _ = Fintype.card Y * (2 + 2 ^ 18 * B.p0.length) := by ring

/-- Explicit polynomial length bound constant for `deltaBR`. -/
def deltaBRBound : ℕ :=
  Fintype.card Y * (2 + 2 ^ 18 * B.p0.length) +
    2 ^ 18 * B.p1.length * (1 + 2 ^ 41 * (B.p0.length * B.p1.length)) ^ 2 +
    8 * B.p1.length + 1

theorem deltaBR_length (y : Y) : (B.deltaBR y).length ≤ B.deltaBRBound := by
  unfold deltaBR deltaBRBound
  simp only [List.length_append, length_lit]
  have h1 := length_polyLin (L := 1) (M := B.st0.table.V)
    (p := fun z => Bank.lit (B.embInPort z)) (fun _ => by simp [length_lit]) y
  have h2 := length_polyLin (L := 2 ^ 18 * B.p0.length + 1) (M := B.st0.table.B)
    (p := fun z => B.zCatL z ++ Bank.lit (B.embInPre z)) (fun z => by
      rw [List.length_append, length_lit]; exact Nat.add_le_add_right (B.zCatL_length z) 1) y
  have h12 :
      (polyLin B.st0.table.V (fun z => Bank.lit (B.embInPort z)) y).length +
        (polyLin B.st0.table.B (fun z => B.zCatL z ++ Bank.lit (B.embInPre z)) y).length ≤
      Fintype.card Y * (2 + 2 ^ 18 * B.p0.length) := by
    calc _ ≤ Fintype.card Y * 1 + Fintype.card Y * (2 ^ 18 * B.p0.length + 1) := Nat.add_le_add h1 h2
      _ = Fintype.card Y * (2 + 2 ^ 18 * B.p0.length) := by ring
  have h3 := B.zCatR_length y
  have h4 := B.portOutRSum_length y
  omega

/-- Explicit polynomial length bound for `pairDeltaA` and `pairDeltaB`. -/
def pairDeltaBound : ℕ :=
  Fintype.card Y * (B.deltaAMidBound + 1 + B.deltaBRBound)

theorem pairDeltaA_length (y : Y) : (B.pairDeltaA y).length ≤ B.pairDeltaBound := by
  unfold pairDeltaA pairDeltaBound
  rw [List.length_append]
  have h1 := length_polyLin (L := B.deltaAMidBound + 1) (M := B.st1.table.U)
    (p := fun z => B.deltaAMid z ++ Bank.lit (B.embOutPort z)) (fun z => by
      rw [List.length_append, length_lit]; exact Nat.add_le_add_right (B.deltaAMid_length z) 1) y
  have h2 := length_polyLin (L := B.deltaBRBound) (M := B.st1.table.A)
    (p := B.deltaBR) (fun z => B.deltaBR_length z) y
  calc _ ≤ Fintype.card Y * (B.deltaAMidBound + 1) + Fintype.card Y * B.deltaBRBound :=
        Nat.add_le_add h1 h2
    _ = Fintype.card Y * (B.deltaAMidBound + 1 + B.deltaBRBound) := by ring

theorem pairDeltaB_length (y : Y) : (B.pairDeltaB y).length ≤ B.pairDeltaBound := by
  unfold pairDeltaB pairDeltaBound
  rw [List.length_append]
  have h1 := length_polyLin (L := B.deltaAMidBound + 1) (M := B.st1.table.V)
    (p := fun z => B.deltaAMid z ++ Bank.lit (B.embOutPort z)) (fun z => by
      rw [List.length_append, length_lit]; exact Nat.add_le_add_right (B.deltaAMid_length z) 1) y
  have h2 := length_polyLin (L := B.deltaBRBound) (M := B.st1.table.B)
    (p := B.deltaBR) (fun z => B.deltaBR_length z) y
  calc _ ≤ Fintype.card Y * (B.deltaAMidBound + 1) + Fintype.card Y * B.deltaBRBound :=
        Nat.add_le_add h1 h2
    _ = Fintype.card Y * (B.deltaAMidBound + 1 + B.deltaBRBound) := by ring

end PairBlock

/-! ## 3. Singleton Block wire layout and polynomials (`SingleBlock`) -/

/-- Specification data for a Track C2 Singleton Block realizing a single degree-≤-8 `RichStep`. -/
structure SingleBlock (Y : Type) [Fintype Y] [DecidableEq Y] where
  st0 : RichStep Y
  h0 : Bank.degreeLE st0.bank 8

namespace SingleBlock

variable {Y : Type} [Fintype Y] [DecidableEq Y] (S : SingleBlock Y)

/-! ### 3.1 Stripped polynomial, arities, core register, and embeddings -/

def c0 : Bool := (polyStripEmpty S.st0.bank).1
def p0 : Bank.Poly Y := (polyStripEmpty S.st0.bank).2

abbrev I0 : Type := Fin S.p0.length

def k0 (i : S.I0) : ℕ := (S.p0[i]).length - 1
def arity0 (i : S.I0) : ℕ := S.k0 i + 1

theorem p0_nonempty (i : S.I0) : 1 ≤ (S.p0[i]).length :=
  polyStripEmpty_nonempty S.st0.bank _ (List.getElem_mem i.isLt)

theorem arity0_eq (i : S.I0) : S.arity0 i = (S.p0[i]).length :=
  Nat.sub_add_cancel (S.p0_nonempty i)

theorem arity0_pos (i : S.I0) : 1 ≤ S.arity0 i := Nat.succ_le_succ (Nat.zero_le _)

theorem arity0_le (i : S.I0) : S.arity0 i ≤ 8 := by
  rw [S.arity0_eq i]
  exact polyStripEmpty_degree S.h0 _ (List.getElem_mem i.isLt)

theorem k0_le (i : S.I0) : S.k0 i ≤ 7 := by
  have h := S.arity0_le i; unfold arity0 at h; omega

theorem p0_length_le : S.p0.length ≤ S.st0.bank.length :=
  polyStripEmpty_length S.st0.bank

def var0 (i : S.I0) (r : Fin (S.k0 i + 1)) : Y :=
  (S.p0[i])[r.val]'(by have h := S.arity0_eq i; unfold arity0 at h; omega)

/-- Slim core register of a Singleton Block (no `Copy_L`, `InPreCopy`, `Cat_R`, probes, or `U_F`). -/
abbrev SingleCore : Type :=
  ParallelChoi S.arity0 ⊕ (Y ⊕ (Y ⊕ Y))

def embSPortIn (i : S.I0) (r : Fin (S.k0 i + 1)) : S.SingleCore :=
  .inl ⟨i, .inl (.inl r)⟩

def embSPortOut (i : S.I0) (r : Fin (S.k0 i + 1)) : S.SingleCore :=
  .inl ⟨i, .inl (.inr r)⟩

def embSCat (i : S.I0) (m : SignResource.Rows (S.k0 i)) (u : Fin (2 ^ (S.k0 i + 1))) :
    S.SingleCore :=
  .inl ⟨i, .inr (m, posOfFin u)⟩

def embSInPort (y : Y) : S.SingleCore := .inr (.inl y)
def embSInPre (y : Y) : S.SingleCore := .inr (.inr (.inl y))
def embSInPost (y : Y) : S.SingleCore := .inr (.inr (.inr y))

theorem card_singleCore_le :
    Fintype.card S.SingleCore ≤ 2 ^ 17 * S.p0.length + 3 * Fintype.card Y := by
  simp only [SingleCore, Fintype.card_sum]
  have hC : Fintype.card (ParallelChoi S.arity0) ≤ 2 ^ 17 * S.p0.length :=
    card_sigma_fin_le (C := 2 ^ 17) fun i : S.I0 => card_choiBits_succ_le (S.k0_le i)
  omega

/-! ### 3.2 Singleton Block sign bank (`singleBankPoly`) -/

section SingleBank

variable {W_amb : Type} (inEmb : S.SingleCore → W_amb) (yInEmb : Y → W_amb)

def singleH1 (aIn : Y → Bank.Poly W_amb) (i : S.I0) (m : SignResource.Rows (S.k0 i)) :
    Bank.Poly W_amb :=
  polyMaskParity (S.k0 i + 1) m.val
    (fun r => polyXor (Bank.lit (inEmb (S.embSPortIn i r))) (aIn (S.var0 i r)))

def singleBankTerm1 (aIn : Y → Bank.Poly W_amb) : Bank.Poly W_amb :=
  polySum ((Finset.univ : Finset ((i : S.I0) × SignResource.Rows (S.k0 i))).toList.map
    fun im =>
      polyMul (S.singleH1 inEmb aIn im.1 im.2)
        (polyQA (S.k0 im.1 + 1) (rowOdd im.2) (fun u => Bank.lit (inEmb (S.embSCat im.1 im.2 u)))))

def singleBCancel (bIn : Y → Bank.Poly W_amb) (w : Y) : Bank.Poly W_amb :=
  bIn w ++ Bank.lit (yInEmb w) ++
    polySum ((Finset.univ : Finset ((i : S.I0) × Fin (S.k0 i + 1))).toList.map fun ir =>
      if S.var0 ir.1 ir.2 = w then Bank.lit (inEmb (S.embSPortOut ir.1 ir.2)) else [])

def singleBankTerm2 (bIn : Y → Bank.Poly W_amb) : Bank.Poly W_amb :=
  polySum (Finset.univ.toList.map fun w : Y =>
    polyMul (S.singleBCancel inEmb yInEmb bIn w) (Bank.lit (inEmb (S.embSInPre w))))

/-- Complete Singleton Block sign bank `singleBankPoly`. -/
def singleBankPoly (aIn bIn : Y → Bank.Poly W_amb) : Bank.Poly W_amb :=
  S.singleBankTerm1 inEmb aIn ++ S.singleBankTerm2 inEmb yInEmb bIn

theorem singleH1_degree {aIn : Y → Bank.Poly W_amb} {dA : ℕ}
    (hA : ∀ y, Bank.degreeLE (aIn y) dA) (i : S.I0) (m : SignResource.Rows (S.k0 i)) :
    Bank.degreeLE (S.singleH1 inEmb aIn i m) (max 1 dA) :=
  degree_polyMaskParity m.val fun _ =>
    degree_polyXor (Bank.degree_mono (Bank.degree_lit _) (le_max_left 1 dA))
      (Bank.degree_mono (hA _) (le_max_right 1 dA))

theorem singleBankTerm1_degree {aIn : Y → Bank.Poly W_amb} {dA : ℕ}
    (hA : ∀ y, Bank.degreeLE (aIn y) dA) :
    Bank.degreeLE (S.singleBankTerm1 inEmb aIn) (max 1 dA + 2) := by
  apply degree_polySum
  intro q hq
  obtain ⟨im, _, rfl⟩ := List.mem_map.mp hq
  exact degree_polyMul (S.singleH1_degree inEmb hA im.1 im.2)
    (degree_polyQA (d := 1) (fun _ => Bank.degree_lit _))

theorem singleBCancel_degree {bIn : Y → Bank.Poly W_amb} {dB : ℕ}
    (hB : ∀ y, Bank.degreeLE (bIn y) dB) (w : Y) :
    Bank.degreeLE (S.singleBCancel inEmb yInEmb bIn w) (max 1 dB) := by
  apply Bank.degree_add
  · exact Bank.degree_add (Bank.degree_mono (hB w) (le_max_right 1 dB))
      (Bank.degree_mono (Bank.degree_lit _) (le_max_left 1 dB))
  · apply degree_polySum
    intro q hq
    obtain ⟨ir, _, rfl⟩ := List.mem_map.mp hq
    split_ifs
    · exact Bank.degree_mono (Bank.degree_lit _) (le_max_left 1 dB)
    · simp [Bank.degreeLE]

theorem singleBankTerm2_degree {bIn : Y → Bank.Poly W_amb} {dB : ℕ}
    (hB : ∀ y, Bank.degreeLE (bIn y) dB) :
    Bank.degreeLE (S.singleBankTerm2 inEmb yInEmb bIn) (max 1 dB + 1) := by
  apply degree_polySum
  intro q hq
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hq
  exact degree_polyMul (S.singleBCancel_degree inEmb yInEmb hB w) (Bank.degree_lit _)

theorem singleBankPoly_degree {aIn bIn : Y → Bank.Poly W_amb} {dA dB : ℕ}
    (hA : ∀ y, Bank.degreeLE (aIn y) dA) (hB : ∀ y, Bank.degreeLE (bIn y) dB) :
    Bank.degreeLE (S.singleBankPoly inEmb yInEmb aIn bIn)
      (max (max 1 dA + 2) (max 1 dB + 1)) :=
  Bank.degree_add
    (Bank.degree_mono (S.singleBankTerm1_degree inEmb hA) (le_max_left _ _))
    (Bank.degree_mono (S.singleBankTerm2_degree inEmb yInEmb hB) (le_max_right _ _))

theorem singleBankPoly_degree_le_six {aIn bIn : Y → Bank.Poly W_amb}
    (hA : ∀ y, Bank.degreeLE (aIn y) 4) (hB : ∀ y, Bank.degreeLE (bIn y) 4) :
    Bank.degreeLE (S.singleBankPoly inEmb yInEmb aIn bIn) 6 :=
  Bank.degree_mono (S.singleBankPoly_degree inEmb yInEmb hA hB) (by decide)

theorem singleBankPoly_degree_le_three {aIn bIn : Y → Bank.Poly W_amb}
    (hA : ∀ y, Bank.degreeLE (aIn y) 0) (hB : ∀ y, Bank.degreeLE (bIn y) 0) :
    Bank.degreeLE (S.singleBankPoly inEmb yInEmb aIn bIn) 3 :=
  Bank.degree_mono (S.singleBankPoly_degree inEmb yInEmb hA hB) (by decide)

theorem singleBankPoly_length {aIn bIn : Y → Bank.Poly W_amb} {L_in : ℕ}
    (hA : ∀ y, (aIn y).length ≤ L_in) (hB : ∀ y, (bIn y).length ≤ L_in) :
    (S.singleBankPoly inEmb yInEmb aIn bIn).length ≤
      2 ^ 19 * S.p0.length * (1 + L_in) +
        Fintype.card Y * (L_in + 1 + 8 * S.p0.length) := by
  unfold singleBankPoly
  rw [List.length_append]
  have h1 : (S.singleBankTerm1 inEmb aIn).length ≤ 2 ^ 19 * S.p0.length * (1 + L_in) := by
    have hcard : Fintype.card ((i : S.I0) × SignResource.Rows (S.k0 i)) ≤ 256 * S.p0.length := by
      have h := card_sigma_le (C := 256) fun i : S.I0 => card_rows_le_256 (S.k0_le i)
      simpa [I0, Fintype.card_fin, mul_comm] using h
    have hsum := length_polySum_le (L := (8 * (1 + L_in)) * 256)
      (ps := (Finset.univ : Finset ((i : S.I0) × SignResource.Rows (S.k0 i))).toList.map
        fun im =>
          polyMul (S.singleH1 inEmb aIn im.1 im.2)
            (polyQA (S.k0 im.1 + 1) (rowOdd im.2)
              (fun u => Bank.lit (inEmb (S.embSCat im.1 im.2 u))))) (by
      intro q hq
      obtain ⟨im, _, rfl⟩ := List.mem_map.mp hq
      rw [length_polyMul]
      have hh : (S.singleH1 inEmb aIn im.1 im.2).length ≤ 8 * (1 + L_in) := by
        unfold singleH1
        refine (length_polyMaskParity im.2.val (L := 1 + L_in) fun r => ?_).trans
          (Nat.mul_le_mul_right _ (S.arity0_le im.1))
        rw [length_polyXor, length_lit]
        exact Nat.add_le_add_left (hA _) 1
      have hqa : (polyQA (S.k0 im.1 + 1) (rowOdd im.2)
          (fun u => Bank.lit (inEmb (S.embSCat im.1 im.2 u)))).length ≤ 256 := by
        have h := length_polyQA (L := 1) (odd := rowOdd im.2)
          (f := fun u => Bank.lit (inEmb (S.embSCat im.1 im.2 u)))
          (fun _ => by simp [length_lit])
        simpa using h.trans (by simpa using two_pow_succ_le_256 (S.k0_le im.1))
      exact Nat.mul_le_mul hh hqa)
    simp only [List.length_map, Finset.length_toList, Finset.card_univ] at hsum
    calc (S.singleBankTerm1 inEmb aIn).length
        ≤ (256 * S.p0.length) * ((8 * (1 + L_in)) * 256) :=
          hsum.trans (Nat.mul_le_mul_right _ hcard)
      _ = 2 ^ 19 * S.p0.length * (1 + L_in) := by ring
  have h2 : (S.singleBankTerm2 inEmb yInEmb bIn).length ≤
      Fintype.card Y * (L_in + 1 + 8 * S.p0.length) := by
    have hcard : Fintype.card ((i : S.I0) × Fin (S.k0 i + 1)) ≤ 8 * S.p0.length :=
      card_sigma_fin_le (C := 8) fun i : S.I0 => by rw [Fintype.card_fin]; exact S.arity0_le i
    have hsum := length_polySum_le (L := L_in + 1 + 8 * S.p0.length)
      (ps := Finset.univ.toList.map fun w : Y =>
        polyMul (S.singleBCancel inEmb yInEmb bIn w) (Bank.lit (inEmb (S.embSInPre w)))) (by
      intro q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hq
      rw [length_polyMul, length_lit, mul_one]
      unfold singleBCancel
      rw [List.length_append, List.length_append, length_lit]
      have hpo := length_polySum_le (L := 1)
        (ps := (Finset.univ : Finset ((i : S.I0) × Fin (S.k0 i + 1))).toList.map fun ir =>
          if S.var0 ir.1 ir.2 = w then Bank.lit (inEmb (S.embSPortOut ir.1 ir.2)) else []) (by
        intro r hr
        obtain ⟨ir, _, rfl⟩ := List.mem_map.mp hr
        split_ifs <;> simp [length_lit])
      simp only [List.length_map, Finset.length_toList, Finset.card_univ, mul_one] at hpo
      exact Nat.add_le_add (Nat.add_le_add_right (hB w) 1) (hpo.trans hcard))
    simpa [singleBankTerm2, List.length_map, Finset.length_toList, Finset.card_univ] using hsum
  exact Nat.add_le_add h1 h2

end SingleBank

/-! ### 3.3 Decomposed outgoing frames, propagation matrices, and wire-support lemmas -/

def singleN : Y → Y → Bool := S.st0.table.U
def singleP : Y → Y → Bool := S.st0.table.V

/-- Catalyst `Z`-kickback `zCatS y` on `SingleCore` (degree ≤ 2, touches only `Cat_L`). -/
def zCatS (y : Y) : Bank.Poly S.SingleCore :=
  polySum ((Finset.univ : Finset ((i : S.I0) × SignResource.Rows (S.k0 i) × Fin (S.k0 i + 1))).toList.map
    fun imr =>
      if S.var0 imr.1 imr.2.2 = y ∧
          imr.2.2 ∈ SiteCompiler.maskPositions (S.k0 imr.1 + 1) imr.2.1.val then
        polyQ0 (S.k0 imr.1 + 1) (fun u => Bank.lit (S.embSCat imr.1 imr.2.1 u))
      else [])

/-- Port-only part of `singleDeltaA` (degree ≤ 1, touches ONLY `InPort`). -/
def singleDeltaA_port (y : Y) : Bank.Poly S.SingleCore :=
  polyLin S.st0.table.U (fun z => Bank.lit (S.embSInPort z)) y

/-- Catalyst/pre-wire part of `singleDeltaA` (degree ≤ 2, touches ONLY `Cat_L` and `InPre`). -/
def singleDeltaA_act (y : Y) : Bank.Poly S.SingleCore :=
  polyLin S.st0.table.A (fun z => S.zCatS z ++ Bank.lit (S.embSInPre z)) y

/-- Outgoing local `X`-frame delta of the Singleton Block (degree ≤ 2). -/
def singleDeltaA (y : Y) : Bank.Poly S.SingleCore :=
  S.singleDeltaA_port y ++ S.singleDeltaA_act y

/-- Port-only part of `singleDeltaB` (degree ≤ 1, touches ONLY `InPort`). -/
def singleDeltaB_port (y : Y) : Bank.Poly S.SingleCore :=
  polyLin S.st0.table.V (fun z => Bank.lit (S.embSInPort z)) y

/-- Catalyst/pre-wire part of `singleDeltaB` (degree ≤ 2, touches ONLY `Cat_L` and `InPre`). -/
def singleDeltaB_act (y : Y) : Bank.Poly S.SingleCore :=
  polyLin S.st0.table.B (fun z => S.zCatS z ++ Bank.lit (S.embSInPre z)) y

/-- Outgoing local `Z`-frame delta of the Singleton Block (degree ≤ 2). -/
def singleDeltaB (y : Y) : Bank.Poly S.SingleCore :=
  S.singleDeltaB_port y ++ S.singleDeltaB_act y

theorem eval_single_frame_A (aIn : Y → Bool) (x : S.SingleCore → Bool) (y : Y) :
    xor (lin S.singleN aIn y) (Bank.eval (S.singleDeltaA y) x) =
      xor (lin S.st0.table.U (fun w => xor (aIn w) (x (S.embSInPort w))) y)
        (lin S.st0.table.A (fun w => xor (Bank.eval (S.zCatS w) x) (x (S.embSInPre w))) y) := by
  simp only [singleN, singleDeltaA, singleDeltaA_port, singleDeltaA_act,
    Bank.eval_add, eval_polyLin, Bank.eval_lit, lin_xor, Bool.xor_assoc]

theorem eval_single_frame_B (aIn : Y → Bool) (x : S.SingleCore → Bool) (y : Y) :
    xor (lin S.singleP aIn y) (Bank.eval (S.singleDeltaB y) x) =
      xor (lin S.st0.table.V (fun w => xor (aIn w) (x (S.embSInPort w))) y)
        (lin S.st0.table.B (fun w => xor (Bank.eval (S.zCatS w) x) (x (S.embSInPre w))) y) := by
  simp only [singleP, singleDeltaB, singleDeltaB_port, singleDeltaB_act,
    Bank.eval_add, eval_polyLin, Bank.eval_lit, lin_xor, Bool.xor_assoc]

theorem zCatS_degree (y : Y) : Bank.degreeLE (S.zCatS y) 2 := by
  apply degree_polySum
  intro q hq
  obtain ⟨imr, _, rfl⟩ := List.mem_map.mp hq
  split_ifs
  · exact degree_polyQ0 (d := 1) (fun _ => Bank.degree_lit _)
  · simp [Bank.degreeLE]

theorem singleDeltaA_port_degree (y : Y) : Bank.degreeLE (S.singleDeltaA_port y) 1 :=
  degree_polyLin (fun _ => Bank.degree_lit _) y

theorem singleDeltaB_port_degree (y : Y) : Bank.degreeLE (S.singleDeltaB_port y) 1 :=
  degree_polyLin (fun _ => Bank.degree_lit _) y

theorem singleDeltaA_act_degree (y : Y) : Bank.degreeLE (S.singleDeltaA_act y) 2 :=
  degree_polyLin (fun z =>
    Bank.degree_add (S.zCatS_degree z) (Bank.degree_mono (Bank.degree_lit _) (by decide))) y

theorem singleDeltaB_act_degree (y : Y) : Bank.degreeLE (S.singleDeltaB_act y) 2 :=
  degree_polyLin (fun z =>
    Bank.degree_add (S.zCatS_degree z) (Bank.degree_mono (Bank.degree_lit _) (by decide))) y

theorem singleDeltaA_degree (y : Y) : Bank.degreeLE (S.singleDeltaA y) 2 :=
  Bank.degree_add (Bank.degree_mono (S.singleDeltaA_port_degree y) (by decide))
    (S.singleDeltaA_act_degree y)

theorem singleDeltaB_degree (y : Y) : Bank.degreeLE (S.singleDeltaB y) 2 :=
  Bank.degree_add (Bank.degree_mono (S.singleDeltaB_port_degree y) (by decide))
    (S.singleDeltaB_act_degree y)

theorem zCatS_length (y : Y) : (S.zCatS y).length ≤ 2 ^ 18 * S.p0.length := by
  have hcard :
      Fintype.card ((i : S.I0) × SignResource.Rows (S.k0 i) × Fin (S.k0 i + 1)) ≤
        2048 * S.p0.length :=
    card_sigma_fin_le (C := 2048) fun i : S.I0 => by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact (Nat.mul_le_mul (card_rows_le_256 (S.k0_le i)) (S.arity0_le i)).trans
        (by decide : 256 * 8 ≤ 2048)
  have hsum := length_polySum_le (L := 128)
    (ps := (Finset.univ : Finset ((i : S.I0) × SignResource.Rows (S.k0 i) × Fin (S.k0 i + 1))).toList.map
      fun imr =>
        if S.var0 imr.1 imr.2.2 = y ∧
            imr.2.2 ∈ SiteCompiler.maskPositions (S.k0 imr.1 + 1) imr.2.1.val then
          polyQ0 (S.k0 imr.1 + 1) (fun u => Bank.lit (S.embSCat imr.1 imr.2.1 u))
        else []) (by
    intro q hq
    obtain ⟨imr, _, rfl⟩ := List.mem_map.mp hq
    split_ifs
    · have h := length_polyQ0 (L := 1)
        (f := fun u => Bank.lit (S.embSCat imr.1 imr.2.1 u)) (fun _ => by simp [length_lit])
      have h2 := two_pow_succ_le_256 (S.k0_le imr.1)
      simp only [one_pow, mul_one] at h
      omega
    · simp)
  simp only [List.length_map, Finset.length_toList, Finset.card_univ] at hsum
  calc (S.zCatS y).length
      ≤ (2048 * S.p0.length) * 128 := hsum.trans (Nat.mul_le_mul_right 128 hcard)
    _ = 2 ^ 18 * S.p0.length := by ring

theorem singleDeltaA_port_length (y : Y) :
    (S.singleDeltaA_port y).length ≤ Fintype.card Y := by
  simpa [singleDeltaA_port] using length_polyLin (L := 1) (M := S.st0.table.U)
    (p := fun z => Bank.lit (S.embSInPort z)) (fun _ => by simp [length_lit]) y

theorem singleDeltaB_port_length (y : Y) :
    (S.singleDeltaB_port y).length ≤ Fintype.card Y := by
  simpa [singleDeltaB_port] using length_polyLin (L := 1) (M := S.st0.table.V)
    (p := fun z => Bank.lit (S.embSInPort z)) (fun _ => by simp [length_lit]) y

theorem singleDeltaA_act_length (y : Y) :
    (S.singleDeltaA_act y).length ≤ Fintype.card Y * (2 ^ 18 * S.p0.length + 1) :=
  length_polyLin (L := 2 ^ 18 * S.p0.length + 1) (M := S.st0.table.A)
    (p := fun z => S.zCatS z ++ Bank.lit (S.embSInPre z)) (fun z => by
      rw [List.length_append, length_lit]; exact Nat.add_le_add_right (S.zCatS_length z) 1) y

theorem singleDeltaB_act_length (y : Y) :
    (S.singleDeltaB_act y).length ≤ Fintype.card Y * (2 ^ 18 * S.p0.length + 1) :=
  length_polyLin (L := 2 ^ 18 * S.p0.length + 1) (M := S.st0.table.B)
    (p := fun z => S.zCatS z ++ Bank.lit (S.embSInPre z)) (fun z => by
      rw [List.length_append, length_lit]; exact Nat.add_le_add_right (S.zCatS_length z) 1) y

theorem singleDeltaA_length (y : Y) :
    (S.singleDeltaA y).length ≤ Fintype.card Y * (2 + 2 ^ 18 * S.p0.length) := by
  unfold singleDeltaA
  rw [List.length_append]
  calc _ ≤ Fintype.card Y + Fintype.card Y * (2 ^ 18 * S.p0.length + 1) :=
        Nat.add_le_add (S.singleDeltaA_port_length y) (S.singleDeltaA_act_length y)
    _ = Fintype.card Y * (2 + 2 ^ 18 * S.p0.length) := by ring

theorem singleDeltaB_length (y : Y) :
    (S.singleDeltaB y).length ≤ Fintype.card Y * (2 + 2 ^ 18 * S.p0.length) := by
  unfold singleDeltaB
  rw [List.length_append]
  calc _ ≤ Fintype.card Y + Fintype.card Y * (2 ^ 18 * S.p0.length + 1) :=
        Nat.add_le_add (S.singleDeltaB_port_length y) (S.singleDeltaB_act_length y)
    _ = Fintype.card Y * (2 + 2 ^ 18 * S.p0.length) := by ring

/-! ### 3.4 Exact wire-support and weighted-degree lemmas for `TerminalCollapse32` -/

private theorem mem_polyLin_support {W : Type*} {M : Y → Y → Bool} {p : Y → Bank.Poly W}
    {P : W → Prop} (hp : ∀ z, ∀ m ∈ p z, ∀ w ∈ m, P w) {y : Y} {m : List W}
    (hm : m ∈ polyLin M p y) : ∀ w ∈ m, P w := by
  obtain ⟨q, hq, hm'⟩ := List.mem_flatten.mp hm
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hq
  split_ifs at hm'
  · exact hp z m hm'
  · cases hm'

private theorem sum_map_le_mul {α : Type*} (m : List α) (wt : α → ℕ) {c : ℕ}
    (h : ∀ w ∈ m, wt w ≤ c) : (m.map wt).sum ≤ m.length * c := by
  induction m with
  | nil => simp
  | cons a ms ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha : wt a ≤ c := h a List.mem_cons_self
    have hms := ih fun w hw => h w (List.mem_cons_of_mem _ hw)
    omega

/-- Every wire occurring in `zCatS y` is a catalyst wire `embSCat i m u`. -/
theorem zCatS_support (y : Y) {m : List S.SingleCore} (hm : m ∈ S.zCatS y)
    {w : S.SingleCore} (hw : w ∈ m) :
    ∃ (i : S.I0) (row : SignResource.Rows (S.k0 i)) (u : Fin (2 ^ (S.k0 i + 1))),
      w = S.embSCat i row u := by
  obtain ⟨q, hq, hm'⟩ := List.mem_flatten.mp hm
  obtain ⟨imr, _, rfl⟩ := List.mem_map.mp hq
  split_ifs at hm'
  · obtain ⟨r, hr, hm''⟩ := List.mem_flatten.mp hm'
    obtain ⟨pr, _, rfl⟩ := List.mem_map.mp hr
    obtain ⟨u1, hu1, hm3⟩ := List.mem_flatMap.mp hm''
    obtain ⟨u2, hu2, rfl⟩ := List.mem_map.mp hm3
    simp only [Bank.lit, List.mem_singleton] at hu1 hu2
    subst hu1; subst hu2
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact ⟨imr.1, imr.2.1, pr.1, rfl⟩
    · exact ⟨imr.1, imr.2.1, pr.2, rfl⟩
  · cases hm'

/-- Every wire occurring in `singleDeltaA_port y` is an `InPort` wire `embSInPort z`. -/
theorem singleDeltaA_port_support (y : Y) {m : List S.SingleCore}
    (hm : m ∈ S.singleDeltaA_port y) {w : S.SingleCore} (hw : w ∈ m) :
    ∃ z : Y, w = S.embSInPort z :=
  mem_polyLin_support (P := fun w => ∃ z : Y, w = S.embSInPort z) (fun z m hm w hw => by
    obtain rfl := List.mem_singleton.mp hm
    obtain rfl := List.mem_singleton.mp hw
    exact ⟨z, rfl⟩) hm w hw

/-- Every wire occurring in `singleDeltaB_port y` is an `InPort` wire `embSInPort z`. -/
theorem singleDeltaB_port_support (y : Y) {m : List S.SingleCore}
    (hm : m ∈ S.singleDeltaB_port y) {w : S.SingleCore} (hw : w ∈ m) :
    ∃ z : Y, w = S.embSInPort z :=
  mem_polyLin_support (P := fun w => ∃ z : Y, w = S.embSInPort z) (fun z m hm w hw => by
    obtain rfl := List.mem_singleton.mp hm
    obtain rfl := List.mem_singleton.mp hw
    exact ⟨z, rfl⟩) hm w hw

/-- Every wire occurring in `singleDeltaA_act y` is either a catalyst wire `embSCat` or `embSInPre`. -/
theorem singleDeltaA_act_support (y : Y) {m : List S.SingleCore}
    (hm : m ∈ S.singleDeltaA_act y) {w : S.SingleCore} (hw : w ∈ m) :
    (∃ (i : S.I0) (row : SignResource.Rows (S.k0 i)) (u : Fin (2 ^ (S.k0 i + 1))),
      w = S.embSCat i row u) ∨ (∃ z : Y, w = S.embSInPre z) :=
  mem_polyLin_support
    (P := fun w =>
      (∃ (i : S.I0) (row : SignResource.Rows (S.k0 i)) (u : Fin (2 ^ (S.k0 i + 1))),
        w = S.embSCat i row u) ∨ (∃ z : Y, w = S.embSInPre z))
    (fun z m hm w hw => by
      rcases List.mem_append.mp hm with h1 | h2
      · exact Or.inl (S.zCatS_support z h1 hw)
      · obtain rfl := List.mem_singleton.mp h2
        obtain rfl := List.mem_singleton.mp hw
        exact Or.inr ⟨z, rfl⟩) hm w hw

/-- Every wire occurring in `singleDeltaB_act y` is either a catalyst wire `embSCat` or `embSInPre`. -/
theorem singleDeltaB_act_support (y : Y) {m : List S.SingleCore}
    (hm : m ∈ S.singleDeltaB_act y) {w : S.SingleCore} (hw : w ∈ m) :
    (∃ (i : S.I0) (row : SignResource.Rows (S.k0 i)) (u : Fin (2 ^ (S.k0 i + 1))),
      w = S.embSCat i row u) ∨ (∃ z : Y, w = S.embSInPre z) :=
  mem_polyLin_support
    (P := fun w =>
      (∃ (i : S.I0) (row : SignResource.Rows (S.k0 i)) (u : Fin (2 ^ (S.k0 i + 1))),
        w = S.embSCat i row u) ∨ (∃ z : Y, w = S.embSInPre z))
    (fun z m hm w hw => by
      rcases List.mem_append.mp hm with h1 | h2
      · exact Or.inl (S.zCatS_support z h1 hw)
      · obtain rfl := List.mem_singleton.mp h2
        obtain rfl := List.mem_singleton.mp hw
        exact Or.inr ⟨z, rfl⟩) hm w hw

/-- Weighted-degree bound for `singleDeltaA_port` under any wire-weight assignment `wt`. -/
theorem singleDeltaA_port_weighted (wt : S.SingleCore → ℕ) {wPort : ℕ}
    (hport : ∀ z : Y, wt (S.embSInPort z) ≤ wPort) (y : Y)
    {m : List S.SingleCore} (hm : m ∈ S.singleDeltaA_port y) :
    (m.map wt).sum ≤ wPort := by
  have hlen : m.length ≤ 1 := S.singleDeltaA_port_degree y m hm
  have hsum := sum_map_le_mul m wt fun w hw => by
    obtain ⟨z, rfl⟩ := S.singleDeltaA_port_support y hm hw
    exact hport z
  exact hsum.trans (by simpa using Nat.mul_le_mul_right wPort hlen)

/-- Weighted-degree bound for `singleDeltaB_port` under any wire-weight assignment `wt`. -/
theorem singleDeltaB_port_weighted (wt : S.SingleCore → ℕ) {wPort : ℕ}
    (hport : ∀ z : Y, wt (S.embSInPort z) ≤ wPort) (y : Y)
    {m : List S.SingleCore} (hm : m ∈ S.singleDeltaB_port y) :
    (m.map wt).sum ≤ wPort := by
  have hlen : m.length ≤ 1 := S.singleDeltaB_port_degree y m hm
  have hsum := sum_map_le_mul m wt fun w hw => by
    obtain ⟨z, rfl⟩ := S.singleDeltaB_port_support y hm hw
    exact hport z
  exact hsum.trans (by simpa using Nat.mul_le_mul_right wPort hlen)

/-- Weighted-degree bound for `singleDeltaA_act` under any wire-weight assignment `wt`. -/
theorem singleDeltaA_act_weighted (wt : S.SingleCore → ℕ) {wAct : ℕ}
    (hcat : ∀ i row u, wt (S.embSCat i row u) ≤ wAct)
    (hpre : ∀ z : Y, wt (S.embSInPre z) ≤ wAct) (y : Y)
    {m : List S.SingleCore} (hm : m ∈ S.singleDeltaA_act y) :
    (m.map wt).sum ≤ 2 * wAct := by
  have hlen : m.length ≤ 2 := S.singleDeltaA_act_degree y m hm
  have hsum := sum_map_le_mul m wt fun w hw => by
    rcases S.singleDeltaA_act_support y hm hw with ⟨i, row, u, rfl⟩ | ⟨z, rfl⟩
    · exact hcat i row u
    · exact hpre z
  exact hsum.trans (Nat.mul_le_mul_right wAct hlen)

/-- Weighted-degree bound for `singleDeltaB_act` under any wire-weight assignment `wt`. -/
theorem singleDeltaB_act_weighted (wt : S.SingleCore → ℕ) {wAct : ℕ}
    (hcat : ∀ i row u, wt (S.embSCat i row u) ≤ wAct)
    (hpre : ∀ z : Y, wt (S.embSInPre z) ≤ wAct) (y : Y)
    {m : List S.SingleCore} (hm : m ∈ S.singleDeltaB_act y) :
    (m.map wt).sum ≤ 2 * wAct := by
  have hlen : m.length ≤ 2 := S.singleDeltaB_act_degree y m hm
  have hsum := sum_map_le_mul m wt fun w hw => by
    rcases S.singleDeltaB_act_support y hm hw with ⟨i, row, u, rfl⟩ | ⟨z, rfl⟩
    · exact hcat i row u
    · exact hpre z
  exact hsum.trans (Nat.mul_le_mul_right wAct hlen)

/-- Combined weighted-degree bound for `singleDeltaA`. -/
theorem singleDeltaA_weighted (wt : S.SingleCore → ℕ) {wPort wAct : ℕ}
    (hport : ∀ z : Y, wt (S.embSInPort z) ≤ wPort)
    (hcat : ∀ i row u, wt (S.embSCat i row u) ≤ wAct)
    (hpre : ∀ z : Y, wt (S.embSInPre z) ≤ wAct) (y : Y)
    {m : List S.SingleCore} (hm : m ∈ S.singleDeltaA y) :
    (m.map wt).sum ≤ max wPort (2 * wAct) := by
  rcases List.mem_append.mp hm with h1 | h2
  · exact (S.singleDeltaA_port_weighted wt hport y h1).trans (le_max_left _ _)
  · exact (S.singleDeltaA_act_weighted wt hcat hpre y h2).trans (le_max_right _ _)

/-- Combined weighted-degree bound for `singleDeltaB`. -/
theorem singleDeltaB_weighted (wt : S.SingleCore → ℕ) {wPort wAct : ℕ}
    (hport : ∀ z : Y, wt (S.embSInPort z) ≤ wPort)
    (hcat : ∀ i row u, wt (S.embSCat i row u) ≤ wAct)
    (hpre : ∀ z : Y, wt (S.embSInPre z) ≤ wAct) (y : Y)
    {m : List S.SingleCore} (hm : m ∈ S.singleDeltaB y) :
    (m.map wt).sum ≤ max wPort (2 * wAct) := by
  rcases List.mem_append.mp hm with h1 | h2
  · exact (S.singleDeltaB_port_weighted wt hport y h1).trans (le_max_left _ _)
  · exact (S.singleDeltaB_act_weighted wt hcat hpre y h2).trans (le_max_right _ _)

end SingleBlock

end
end DepthReduction.Efficient.TrackC2

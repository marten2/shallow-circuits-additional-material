module

public import DepthReduction.Banks
public import DepthReduction.SignResource
public import DepthReduction.Efficient.CliffordLinkState
public import DepthReduction.Efficient.UnswitchedCatalyst

/-! # Boolean polynomial algebra and weighted substitution over `Bank.Poly`

Self-contained algebraic combinators for Boolean polynomials (`Bank.Poly α := List (List α)`)
with exact evaluation (`Bank.eval`), degree (`Bank.degreeLE`), and explicit monomial-count
(`List.length`) bounds tailored for unswitched Track C2 reductions:
1. Core constructors and combinators (`polyConst`, `polyMap`, `polyXor`, `polyMul`, `polySum`,
   `polyProd`).
2. Weighted polynomial substitution (`polySubst`) preserving exact weighted degree bounds and
   polynomial monomial-count bounds.
3. Linear maps (`polyLin`), inner products (`polyBitDot`), and pair quadratic forms (`polyQuad`).
4. Constant/empty-monomial stripping (`polyStripEmpty`) separating the global parity bit from
   strictly positive-degree monomials.
5. Track C2 domain constructors (`polyQ0`, `polyQA`, `polyTildeBit`, `polyMaskParity`,
   `polyTermWrite`).
-/

@[expose] public section

namespace DepthReduction.Efficient.PolyAlg

open DepthReduction

/-! ## 1. Core constructors and combinators -/

section Core

variable {α β : Type*}

/-- Constant Boolean polynomial: `true ↦ [[]]`, `false ↦ []`. -/
def polyConst (b : Bool) : Bank.Poly α :=
  if b then [[]] else []

theorem eval_polyConst (b : Bool) (x : α → Bool) :
    Bank.eval (polyConst b) x = b := by
  cases b <;> rfl

theorem degree_polyConst (b : Bool) (d : ℕ) :
    Bank.degreeLE (polyConst (α := α) b) d := by
  cases b <;> simp [polyConst, Bank.degreeLE]

theorem length_polyConst (b : Bool) :
    (polyConst (α := α) b).length = if b then 1 else 0 := by
  cases b <;> rfl

theorem length_polyConst_le (b : Bool) :
    (polyConst (α := α) b).length ≤ 1 := by
  cases b <;> simp [polyConst]

theorem length_lit (a : α) : (Bank.lit a).length = 1 := rfl

/-- Relabel all variable occurrences in a polynomial along `f : α → β`. -/
def polyMap (f : α → β) (p : Bank.Poly α) : Bank.Poly β :=
  p.map (List.map f)

theorem eval_polyMap (f : α → β) (p : Bank.Poly α) (x : β → Bool) :
    Bank.eval (polyMap f p) x = Bank.eval p (x ∘ f) := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [polyMap, List.map_cons, Bank.eval, List.foldr_cons, List.all_map] at ih ⊢
    rw [ih]

theorem degree_polyMap (f : α → β) {p : Bank.Poly α} {d : ℕ} (hp : Bank.degreeLE p d) :
    Bank.degreeLE (polyMap f p) d := by
  intro t ht
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ht
  simpa using hp m hm

theorem length_polyMap (f : α → β) (p : Bank.Poly α) :
    (polyMap f p).length = p.length := by
  simp [polyMap]

/-- Boolean XOR of two polynomials (monomial list concatenation). -/
def polyXor (p q : Bank.Poly α) : Bank.Poly α :=
  p ++ q

theorem eval_polyXor (p q : Bank.Poly α) (x : α → Bool) :
    Bank.eval (polyXor p q) x = xor (Bank.eval p x) (Bank.eval q x) :=
  Bank.eval_add p q x

theorem degree_polyXor {p q : Bank.Poly α} {d : ℕ}
    (hp : Bank.degreeLE p d) (hq : Bank.degreeLE q d) :
    Bank.degreeLE (polyXor p q) d :=
  Bank.degree_add hp hq

theorem length_polyXor (p q : Bank.Poly α) :
    (polyXor p q).length = p.length + q.length :=
  List.length_append

/-- Boolean product of two polynomials, transparent with `Bank.mul`. -/
abbrev polyMul (p q : Bank.Poly α) : Bank.Poly α :=
  Bank.mul p q

theorem eval_polyMul (p q : Bank.Poly α) (x : α → Bool) :
    Bank.eval (polyMul p q) x = (Bank.eval p x && Bank.eval q x) :=
  Bank.eval_mul p q x

theorem degree_polyMul {p q : Bank.Poly α} {a b : ℕ}
    (hp : Bank.degreeLE p a) (hq : Bank.degreeLE q b) :
    Bank.degreeLE (polyMul p q) (a + b) :=
  Bank.degree_mul hp hq

theorem length_mul (p q : Bank.Poly α) :
    (Bank.mul p q).length = p.length * q.length := by
  induction p with
  | nil => simp [Bank.mul]
  | cons t p ih =>
    simp only [Bank.mul, List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
    rw [← Bank.mul, ih, Nat.succ_mul, Nat.add_comm]

theorem length_polyMul (p q : Bank.Poly α) :
    (polyMul p q).length = p.length * q.length :=
  length_mul p q

theorem length_select (h p q : Bank.Poly α) :
    (Bank.select h p q).length = p.length + h.length * (p.length + q.length) := by
  simp [Bank.select, length_mul]

/-- Boolean XOR sum of a list of polynomials, transparent with `Bank.sum`. -/
abbrev polySum (ps : List (Bank.Poly α)) : Bank.Poly α :=
  Bank.sum ps

theorem eval_sum (ps : List (Bank.Poly α)) (x : α → Bool) :
    Bank.eval (Bank.sum ps) x = ps.foldr (fun p acc => xor (Bank.eval p x) acc) false := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [Bank.sum, List.flatten_cons, Bank.eval_add, List.foldr_cons]
    rw [← Bank.sum, ih]

theorem eval_polySum (ps : List (Bank.Poly α)) (x : α → Bool) :
    Bank.eval (polySum ps) x = ps.foldr (fun p acc => xor (Bank.eval p x) acc) false :=
  eval_sum ps x

theorem eval_sum_map {ι : Type*} (ls : List ι) (f : ι → Bank.Poly α) (x : α → Bool) :
    Bank.eval (Bank.sum (ls.map f)) x =
      ls.foldr (fun i acc => xor (Bank.eval (f i) x) acc) false := by
  rw [eval_sum, List.foldr_map]

theorem degree_polySum {ps : List (Bank.Poly α)} {d : ℕ}
    (h : ∀ p ∈ ps, Bank.degreeLE p d) :
    Bank.degreeLE (polySum ps) d :=
  Bank.degree_sum ps d h

theorem length_sum_eq (ps : List (Bank.Poly α)) :
    (Bank.sum ps).length = (ps.map List.length).sum :=
  List.length_flatten

theorem length_sum_le {ps : List (Bank.Poly α)} {L : ℕ}
    (h : ∀ p ∈ ps, p.length ≤ L) :
    (Bank.sum ps).length ≤ ps.length * L := by
  induction ps with
  | nil => simp [Bank.sum]
  | cons p ps ih =>
    simp only [Bank.sum, List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have hp : p.length ≤ L := h p List.mem_cons_self
    have hps : ps.flatten.length ≤ ps.length * L :=
      ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    omega

theorem length_polySum_le {ps : List (Bank.Poly α)} {L : ℕ}
    (h : ∀ p ∈ ps, p.length ≤ L) :
    (polySum ps).length ≤ ps.length * L :=
  length_sum_le h

/-- Iterated Boolean product of a list of polynomials, with empty product `[[]]`. -/
def polyProd (ps : List (Bank.Poly α)) : Bank.Poly α :=
  ps.foldr Bank.mul [[]]

theorem eval_polyProd (ps : List (Bank.Poly α)) (x : α → Bool) :
    Bank.eval (polyProd ps) x = (ps.map (Bank.eval · x)).all id := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [polyProd, List.foldr_cons, Bank.eval_mul, List.map_cons, List.all_cons, id_eq]
    rw [← polyProd, ih]

theorem degree_polyProd_weighted (deg : Bank.Poly α → ℕ) (ps : List (Bank.Poly α))
    (h : ∀ p ∈ ps, Bank.degreeLE p (deg p)) :
    Bank.degreeLE (polyProd ps) (ps.map deg).sum := by
  induction ps with
  | nil => simp [polyProd, Bank.degreeLE]
  | cons p ps ih =>
    simp only [polyProd, List.foldr_cons, List.map_cons, List.sum_cons]
    exact Bank.degree_mul (h p List.mem_cons_self)
      (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem degree_polyProd_map_weighted {ι : Type*} (deg : ι → ℕ) (f : ι → Bank.Poly α)
    (ls : List ι) (h : ∀ i ∈ ls, Bank.degreeLE (f i) (deg i)) :
    Bank.degreeLE (polyProd (ls.map f)) (ls.map deg).sum := by
  induction ls with
  | nil => simp [polyProd, Bank.degreeLE]
  | cons i ls ih =>
    simp only [List.map_cons, polyProd, List.foldr_cons, List.sum_cons]
    exact Bank.degree_mul (h i List.mem_cons_self)
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem degree_polyProd {ps : List (Bank.Poly α)} {d : ℕ}
    (h : ∀ p ∈ ps, Bank.degreeLE p d) :
    Bank.degreeLE (polyProd ps) (ps.length * d) := by
  have hd := degree_polyProd_weighted (fun _ => d) ps h
  simpa using hd

theorem length_polyProd (ps : List (Bank.Poly α)) :
    (polyProd ps).length = (ps.map List.length).prod := by
  induction ps with
  | nil => simp [polyProd]
  | cons p ps ih =>
    simp only [polyProd, List.foldr_cons, length_mul, List.map_cons, List.prod_cons]
    rw [← polyProd, ih]

theorem length_polyProd_le {ps : List (Bank.Poly α)} {L : ℕ}
    (h : ∀ p ∈ ps, p.length ≤ L) :
    (polyProd ps).length ≤ L ^ ps.length := by
  induction ps with
  | nil => simp [polyProd]
  | cons p ps ih =>
    simp only [polyProd, List.foldr_cons, length_mul, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (h p List.mem_cons_self)
      (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

end Core

/-! ## 2. Weighted polynomial substitution -/

section Subst

variable {α β : Type*}

/-- Substitute each variable `a : α` in `p` with the Boolean polynomial `sub a : Bank.Poly β`. -/
def polySubst (sub : α → Bank.Poly β) (p : Bank.Poly α) : Bank.Poly β :=
  Bank.sum (p.map fun m => polyProd (m.map sub))

theorem eval_polySubst (sub : α → Bank.Poly β) (p : Bank.Poly α) (x : β → Bool) :
    Bank.eval (polySubst sub p) x = Bank.eval p (fun a => Bank.eval (sub a) x) := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    change Bank.eval (polyProd (m.map sub) ++ polySubst sub p) x =
      xor (m.all fun a => Bank.eval (sub a) x) (Bank.eval p fun a => Bank.eval (sub a) x)
    rw [Bank.eval_add, ih, eval_polyProd, List.map_map, List.all_map]
    rfl

theorem degree_polySubst_weighted {sub : α → Bank.Poly β} {p : Bank.Poly α}
    {deg : α → ℕ} {D : ℕ}
    (hsub : ∀ a, Bank.degreeLE (sub a) (deg a))
    (hp : ∀ m ∈ p, (m.map deg).sum ≤ D) :
    Bank.degreeLE (polySubst sub p) D := by
  apply Bank.degree_sum
  intro q hq
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hq
  exact Bank.degree_mono (degree_polyProd_map_weighted deg sub m fun a _ => hsub a) (hp m hm)

theorem degree_polySubst {sub : α → Bank.Poly β} {p : Bank.Poly α} {d₁ d₂ : ℕ}
    (hsub : ∀ a, Bank.degreeLE (sub a) d₂) (hp : Bank.degreeLE p d₁) :
    Bank.degreeLE (polySubst sub p) (d₁ * d₂) := by
  apply degree_polySubst_weighted (deg := fun _ => d₂) hsub
  intro m hm
  have hsum : (m.map fun _ => d₂).sum = m.length * d₂ := by simp
  rw [hsum]
  exact Nat.mul_le_mul_right d₂ (hp m hm)

theorem length_polySubst {sub : α → Bank.Poly β} {p : Bank.Poly α} {D L : ℕ}
    (hsub : ∀ a, (sub a).length ≤ L) (hp : Bank.degreeLE p D) :
    (polySubst sub p).length ≤ p.length * (L + 1) ^ D := by
  have hbound : ∀ q ∈ p.map (fun m => polyProd (m.map sub)), q.length ≤ (L + 1) ^ D := by
    intro q hq
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hq
    have h1 : (polyProd (m.map sub)).length ≤ L ^ (m.map sub).length :=
      length_polyProd_le fun r hr => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
        exact hsub a
    rw [List.length_map] at h1
    exact h1.trans <|
      (Nat.pow_le_pow_left (Nat.le_succ L) m.length).trans
        (Nat.pow_le_pow_right (Nat.succ_pos L) (hp m hm))
  simpa [polySubst, List.length_map] using length_sum_le hbound

theorem length_polySubst_pos {sub : α → Bank.Poly β} {p : Bank.Poly α} {D L : ℕ}
    (hL : 1 ≤ L) (hsub : ∀ a, (sub a).length ≤ L) (hp : Bank.degreeLE p D) :
    (polySubst sub p).length ≤ p.length * L ^ D := by
  have hbound : ∀ q ∈ p.map (fun m => polyProd (m.map sub)), q.length ≤ L ^ D := by
    intro q hq
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hq
    have h1 : (polyProd (m.map sub)).length ≤ L ^ (m.map sub).length :=
      length_polyProd_le fun r hr => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
        exact hsub a
    rw [List.length_map] at h1
    exact h1.trans (Nat.pow_le_pow_right hL (hp m hm))
  simpa [polySubst, List.length_map] using length_sum_le hbound

end Subst

/-! ## 3. Linear maps, inner products, and pair quadratic forms -/

section LinearQuadratic

/-- Polynomial realization of binary matrix-vector multiplication `(M * p) y`. -/
noncomputable def polyLin {Y : Type} {W : Type*} [Fintype Y] [DecidableEq Y]
    (M : Y → Y → Bool) (p : Y → Bank.Poly W) (y : Y) : Bank.Poly W :=
  Bank.sum (Finset.univ.toList.map fun z => if M y z then p z else [])

theorem eval_polyLin {Y : Type} {W : Type*} [Fintype Y] [DecidableEq Y]
    (M : Y → Y → Bool) (p : Y → Bank.Poly W) (y : Y) (x : W → Bool) :
    Bank.eval (polyLin M p y) x =
      CliffordLink.lin M (fun z => Bank.eval (p z) x) y := by
  unfold polyLin CliffordLink.lin CliffordLink.bitDot
  rw [eval_sum_map]
  generalize (Finset.univ : Finset Y).toList = ls
  induction ls with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.foldr_cons, ih]
    cases M y z <;> simp [Bank.eval]

theorem degree_polyLin {Y : Type} {W : Type*} [Fintype Y] [DecidableEq Y]
    {M : Y → Y → Bool} {p : Y → Bank.Poly W} {d : ℕ}
    (hp : ∀ z, Bank.degreeLE (p z) d) (y : Y) :
    Bank.degreeLE (polyLin M p y) d := by
  apply Bank.degree_sum
  intro q hq
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hq
  split_ifs
  · exact hp z
  · simp [Bank.degreeLE]

theorem length_polyLin {Y : Type} {W : Type*} [Fintype Y] [DecidableEq Y]
    {M : Y → Y → Bool} {p : Y → Bank.Poly W} {L : ℕ}
    (hp : ∀ z, (p z).length ≤ L) (y : Y) :
    (polyLin M p y).length ≤ Fintype.card Y * L := by
  have h := length_sum_le
    (ps := Finset.univ.toList.map fun z => if M y z then p z else []) (L := L) (by
      intro q hq
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hq
      split_ifs
      · exact hp z
      · simp)
  simpa [polyLin, List.length_map, Finset.length_toList, Finset.card_univ] using h

/-- Polynomial realization of the binary inner product `p · q` over a finite register `Y`. -/
noncomputable def polyBitDot {Y : Type} {W : Type*} [Fintype Y]
    (p q : Y → Bank.Poly W) : Bank.Poly W :=
  Bank.sum (Finset.univ.toList.map fun y => Bank.mul (p y) (q y))

theorem eval_polyBitDot {Y : Type} {W : Type*} [Fintype Y]
    (p q : Y → Bank.Poly W) (x : W → Bool) :
    Bank.eval (polyBitDot p q) x =
      CliffordLink.bitDot (fun y => Bank.eval (p y) x) (fun y => Bank.eval (q y) x) := by
  simp only [polyBitDot, CliffordLink.bitDot, eval_sum_map, Bank.eval_mul]

theorem degree_polyBitDot {Y : Type} {W : Type*} [Fintype Y]
    {p q : Y → Bank.Poly W} {dp dq : ℕ}
    (hp : ∀ y, Bank.degreeLE (p y) dp) (hq : ∀ y, Bank.degreeLE (q y) dq) :
    Bank.degreeLE (polyBitDot p q) (dp + dq) := by
  apply Bank.degree_sum
  intro r hr
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hr
  exact Bank.degree_mul (hp y) (hq y)

theorem length_polyBitDot {Y : Type} {W : Type*} [Fintype Y]
    {p q : Y → Bank.Poly W} {Lp Lq : ℕ}
    (hp : ∀ y, (p y).length ≤ Lp) (hq : ∀ y, (q y).length ≤ Lq) :
    (polyBitDot p q).length ≤ Fintype.card Y * (Lp * Lq) := by
  have h := length_sum_le
    (ps := Finset.univ.toList.map fun y => Bank.mul (p y) (q y)) (L := Lp * Lq) (by
      intro r hr
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hr
      rw [length_mul]
      exact Nat.mul_le_mul (hp y) (hq y))
  simpa [polyBitDot, List.length_map, Finset.length_toList, Finset.card_univ] using h

/-- Polynomial realization of a pair quadratic form `⊕_{(a, b) ∈ ps} f a · f b`. -/
def polyQuad {A : Type} {W : Type*} (ps : List (A × A)) (f : A → Bank.Poly W) : Bank.Poly W :=
  Bank.sum (ps.map fun p => Bank.mul (f p.1) (f p.2))

theorem eval_polyQuad {A : Type} {W : Type*}
    (ps : List (A × A)) (f : A → Bank.Poly W) (x : W → Bool) :
    Bank.eval (polyQuad ps f) x =
      UnswitchedCatalyst.pairQuad ps (fun a => Bank.eval (f a) x) := by
  simp only [polyQuad, UnswitchedCatalyst.pairQuad, eval_sum_map, Bank.eval_mul]

theorem degree_polyQuad {A : Type} {W : Type*}
    {ps : List (A × A)} {f : A → Bank.Poly W} {d : ℕ}
    (hf : ∀ a, Bank.degreeLE (f a) d) :
    Bank.degreeLE (polyQuad ps f) (2 * d) := by
  apply Bank.degree_sum
  intro q hq
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
  simpa [two_mul] using Bank.degree_mul (hf p.1) (hf p.2)

theorem length_polyQuad {A : Type} {W : Type*}
    {ps : List (A × A)} {f : A → Bank.Poly W} {L : ℕ}
    (hf : ∀ a, (f a).length ≤ L) :
    (polyQuad ps f).length ≤ ps.length * L ^ 2 := by
  have h := length_sum_le
    (ps := ps.map fun p => Bank.mul (f p.1) (f p.2)) (L := L ^ 2) (by
      intro q hq
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
      rw [length_mul, pow_two]
      exact Nat.mul_le_mul (hf p.1) (hf p.2))
  simpa [polyQuad, List.length_map] using h

end LinearQuadratic

/-! ## 4. Empty-monomial stripping -/

section StripEmpty

variable {α : Type*}

/-- Separate the XOR parity of empty (constant) monomials `[]` from the non-empty monomials. -/
def polyStripEmpty (p : Bank.Poly α) : Bool × Bank.Poly α :=
  (p.foldr (fun m acc => if m.isEmpty then !acc else acc) false,
   p.filter (fun m => !m.isEmpty))

theorem polyStripEmpty_fst_eq_parity (p : Bank.Poly α) :
    (polyStripEmpty p).1 = decide ((p.filter List.isEmpty).length % 2 = 1) := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    unfold polyStripEmpty at ih ⊢
    cases m with
    | nil =>
      simp only [List.foldr_cons, List.isEmpty_nil, ↓reduceIte, List.filter_cons,
        List.length_cons] at ih ⊢
      rw [ih]
      cases Nat.mod_two_eq_zero_or_one (p.filter List.isEmpty).length with
      | inl h => simp [h, Nat.add_mod]
      | inr h => simp [h, Nat.add_mod]
    | cons a ms =>
      simp only [List.foldr_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.filter_cons] at ih ⊢
      exact ih

theorem eval_polyStripEmpty (p : Bank.Poly α) (x : α → Bool) :
    Bank.eval p x = xor (polyStripEmpty p).1 (Bank.eval (polyStripEmpty p).2 x) := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    unfold polyStripEmpty at ih ⊢
    cases m with
    | nil =>
      simp only [List.foldr_cons, List.isEmpty_nil, ↓reduceIte, List.filter_cons,
        Bool.not_true, Bool.false_eq_true, Bank.eval, List.all_nil] at ih ⊢
      rw [ih]
      cases p.foldr (fun m acc => if m.isEmpty then !acc else acc) false <;> simp
    | cons a ms =>
      simp only [List.foldr_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.filter_cons, Bool.not_false, Bank.eval] at ih ⊢
      rw [ih]
      exact (Bool.xor_left_comm _ _ _).symm

theorem polyStripEmpty_nonempty (p : Bank.Poly α) :
    ∀ m ∈ (polyStripEmpty p).2, 1 ≤ m.length := by
  intro m hm
  have hne : !m.isEmpty = true := (List.mem_filter.mp hm).2
  cases m with
  | nil => simp at hne
  | cons _ _ => simp

theorem polyStripEmpty_degree {p : Bank.Poly α} {d : ℕ} (hp : Bank.degreeLE p d) :
    Bank.degreeLE (polyStripEmpty p).2 d :=
  fun m hm => hp m (List.mem_filter.mp hm).1

theorem polyStripEmpty_length (p : Bank.Poly α) :
    (polyStripEmpty p).2.length ≤ p.length :=
  List.length_filter_le _ _

end StripEmpty

/-! ## 5. Track C2 domain-specific polynomial constructors -/

section DomainC2

private theorem phase_inj {u v : Bool} (h : Slots.phase u = Slots.phase v) : u = v := by
  cases u <;> cases v <;> first | rfl | (simp [Slots.phase] at h; norm_num at h)

private theorem phase_xor (u v : Bool) :
    Slots.phase (xor u v) = Slots.phase u * Slots.phase v := by
  cases u <;> cases v <;> norm_num [Slots.phase]

private theorem phase_foldr_xor {ι : Type*} (ls : List ι) (f : ι → Bool) :
    Slots.phase (ls.foldr (fun i acc => xor (f i) acc) false) =
      (ls.map fun i => Slots.phase (f i)).prod := by
  induction ls with
  | nil => simp [Slots.phase]
  | cons i ls ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons, phase_xor, ih]

private theorem nodup_map_prod_eq_finset_prod {ι : Type*} [DecidableEq ι]
    (ls : List ι) (hnd : ls.Nodup) (g : ι → ℂ) :
    (ls.map g).prod = ∏ i ∈ ls.toFinset, g i := by
  induction ls with
  | nil => simp
  | cons a ls ih =>
    obtain ⟨hnotin, hnd'⟩ := List.nodup_cons.mp hnd
    have hmem : a ∉ ls.toFinset := by simpa using hnotin
    rw [List.map_cons, List.prod_cons, List.toFinset_cons, Finset.prod_insert hmem, ih hnd']

private theorem finRange_foldr_xor_eq_bitDot (n : ℕ) (a b : Fin n → Bool) :
    (List.finRange n).foldr (fun w acc => xor (a w && b w) acc) false =
      CliffordLink.bitDot a b := by
  apply phase_inj
  rw [phase_foldr_xor, nodup_map_prod_eq_finset_prod _ (List.nodup_finRange n),
    CliffordLink.phase_bitDot, CliffordLink.charY]
  congr 1
  ext i
  simp

/-- Polynomial realization of the Bell singlet quadratic form `q_0(f)`. -/
def polyQ0 {W : Type*} (k : ℕ) (f : Fin (2 ^ k) → Bank.Poly W) : Bank.Poly W :=
  polyQuad (UnswitchedCatalyst.matchingPairs k) f

theorem eval_polyQ0 {W : Type*} (k : ℕ) (f : Fin (2 ^ k) → Bank.Poly W) (x : W → Bool) :
    Bank.eval (polyQ0 k f) x =
      UnswitchedCatalyst.q0 k (fun j => Bank.eval (f j) x) :=
  eval_polyQuad (UnswitchedCatalyst.matchingPairs k) f x

theorem degree_polyQ0 {W : Type*} {k d : ℕ} {f : Fin (2 ^ k) → Bank.Poly W}
    (hf : ∀ j, Bank.degreeLE (f j) d) :
    Bank.degreeLE (polyQ0 k f) (2 * d) :=
  degree_polyQuad hf

theorem length_polyQ0 {W : Type*} {k L : ℕ} {f : Fin (2 ^ k) → Bank.Poly W}
    (hf : ∀ j, (f j).length ≤ L) :
    (polyQ0 k f).length ≤ (2 ^ k / 2) * L ^ 2 := by
  have h := length_polyQuad (ps := UnswitchedCatalyst.matchingPairs k) hf
  simpa [polyQ0, UnswitchedCatalyst.matchingPairs] using h

/-- Polynomial realization of the transposition quadratic form `q_A(f)`. -/
def polyQA {W : Type*} (k : ℕ) (odd : Bool) (f : Fin (2 ^ k) → Bank.Poly W) : Bank.Poly W :=
  polyQuad (UnswitchedCatalyst.transpositionPairs k odd) f

theorem eval_polyQA {W : Type*} (k : ℕ) (odd : Bool)
    (f : Fin (2 ^ k) → Bank.Poly W) (x : W → Bool) :
    Bank.eval (polyQA k odd f) x =
      UnswitchedCatalyst.qA k odd (fun j => Bank.eval (f j) x) :=
  eval_polyQuad (UnswitchedCatalyst.transpositionPairs k odd) f x

theorem degree_polyQA {W : Type*} {k d : ℕ} {odd : Bool} {f : Fin (2 ^ k) → Bank.Poly W}
    (hf : ∀ j, Bank.degreeLE (f j) d) :
    Bank.degreeLE (polyQA k odd f) (2 * d) :=
  degree_polyQuad hf

theorem length_polyQA {W : Type*} {k L : ℕ} {odd : Bool} {f : Fin (2 ^ k) → Bank.Poly W}
    (hf : ∀ j, (f j).length ≤ L) :
    (polyQA k odd f).length ≤ 2 ^ k * L ^ 2 := by
  have h := length_polyQuad (ps := UnswitchedCatalyst.transpositionPairs k odd) hf
  have hlen : (UnswitchedCatalyst.transpositionPairs k odd).length ≤ 2 ^ k := by
    unfold UnswitchedCatalyst.transpositionPairs
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  exact h.trans (Nat.mul_le_mul_right _ hlen)

/-- Polynomial realization of `tildeBit`:
`home u ⊕ ⨁_{w : cKappaZX k odd u w} (copy w ⊕ G w)`. -/
def polyTildeBit {W : Type*} (k : ℕ) (odd : Bool) (home copy : Fin (2 ^ k) → W)
    (G : Fin (2 ^ k) → Bank.Poly W) (u : Fin (2 ^ k)) : Bank.Poly W :=
  Bank.lit (home u) ++
    Bank.sum ((List.finRange (2 ^ k)).map fun w =>
      if UnswitchedCatalyst.cKappaZX k odd u w then
        Bank.lit (copy w) ++ G w
      else [])

theorem eval_polyTildeBit_foldr {W : Type*} (k : ℕ) (odd : Bool)
    (home copy : Fin (2 ^ k) → W) (G : Fin (2 ^ k) → Bank.Poly W)
    (u : Fin (2 ^ k)) (x : W → Bool) :
    Bank.eval (polyTildeBit k odd home copy G u) x =
      xor (x (home u))
        ((List.finRange (2 ^ k)).foldr
          (fun w acc =>
            xor (UnswitchedCatalyst.cKappaZX k odd u w &&
              xor (x (copy w)) (Bank.eval (G w) x)) acc)
          false) := by
  unfold polyTildeBit
  rw [Bank.eval_add, Bank.eval_lit, eval_sum_map]
  congr 1
  generalize List.finRange (2 ^ k) = ls
  induction ls with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.foldr_cons, ih]
    cases UnswitchedCatalyst.cKappaZX k odd u w
    · simp [Bank.eval]
    · simp [Bank.eval_add, Bank.eval_lit]

theorem eval_polyTildeBit {W : Type*} (k : ℕ) (odd : Bool)
    (home copy : Fin (2 ^ k) → W) (G : Fin (2 ^ k) → Bank.Poly W)
    (u : Fin (2 ^ k)) (x : W → Bool) :
    Bank.eval (polyTildeBit k odd home copy G u) x =
      xor (x (home u))
        (CliffordLink.bitDot (UnswitchedCatalyst.cKappaZX k odd u)
          (fun w => xor (x (copy w)) (Bank.eval (G w) x))) := by
  rw [eval_polyTildeBit_foldr, finRange_foldr_xor_eq_bitDot]

theorem phase_eval_polyTildeBit {W : Type*} (k : ℕ) (odd : Bool)
    (home copy : Fin (2 ^ k) → W) (G : Fin (2 ^ k) → Bank.Poly W)
    (u : Fin (2 ^ k)) (x : W → Bool) :
    Slots.phase (Bank.eval (polyTildeBit k odd home copy G u) x) =
      Slots.phase (x (home u)) *
        ∏ w : Fin (2 ^ k),
          Slots.phase (UnswitchedCatalyst.cKappaZX k odd u w &&
            xor (x (copy w)) (Bank.eval (G w) x)) := by
  rw [eval_polyTildeBit, phase_xor, CliffordLink.phase_bitDot, CliffordLink.charY]

theorem degree_polyTildeBit {W : Type*} {k dG : ℕ} {odd : Bool}
    {home copy : Fin (2 ^ k) → W} {G : Fin (2 ^ k) → Bank.Poly W}
    (hG : ∀ w, Bank.degreeLE (G w) dG) (u : Fin (2 ^ k)) :
    Bank.degreeLE (polyTildeBit k odd home copy G u) (max 1 dG) := by
  apply Bank.degree_add (Bank.degree_mono (Bank.degree_lit _) (le_max_left 1 dG))
  apply Bank.degree_sum
  intro q hq
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hq
  split_ifs
  · exact Bank.degree_add
      (Bank.degree_mono (Bank.degree_lit _) (le_max_left 1 dG))
      (Bank.degree_mono (hG w) (le_max_right 1 dG))
  · simp [Bank.degreeLE]

theorem length_polyTildeBit {W : Type*} {k LG : ℕ} {odd : Bool}
    {home copy : Fin (2 ^ k) → W} {G : Fin (2 ^ k) → Bank.Poly W}
    (hG : ∀ w, (G w).length ≤ LG) (u : Fin (2 ^ k)) :
    (polyTildeBit k odd home copy G u).length ≤ 1 + 2 ^ k * (1 + LG) := by
  unfold polyTildeBit
  rw [List.length_append, length_lit]
  apply Nat.add_le_add_left
  have h := length_sum_le
    (ps := (List.finRange (2 ^ k)).map fun w =>
      if UnswitchedCatalyst.cKappaZX k odd u w then Bank.lit (copy w) ++ G w else [])
    (L := 1 + LG) (by
      intro q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hq
      split_ifs
      · simp only [List.length_append, length_lit]
        exact Nat.add_le_add_left (hG w) 1
      · simp)
  simpa [List.length_map] using h

private theorem controlWord_snd_eq (k : ℕ) (x : Fin k → Bool) (odd b : Bool)
    (m : Catalyst.BitMask k) :
    (Catalyst.SignResource.controlWord k x odd b m).2 =
      xor b (Catalyst.SignResource.controlWord k x false false m).2 := by
  induction k generalizing odd b with
  | zero => simp [Catalyst.SignResource.controlWord]
  | succ k ih =>
    rcases m with ⟨pick, rest⟩
    cases pick
    · simp only [Catalyst.SignResource.controlWord, Bool.false_eq_true, ↓reduceIte]
      exact ih (x ∘ Fin.succ) odd b rest
    · simp only [Catalyst.SignResource.controlWord, ↓reduceIte, Bool.not_false, Bool.false_xor]
      rw [ih (x ∘ Fin.succ) (!odd) (xor b (x 0)) rest,
        ih (x ∘ Fin.succ) true (x 0) rest, Bool.xor_assoc]

/-- Polynomial realization of the subset-mask parity `(SignResource.controlWord k ... false false m).2`. -/
def polyMaskParity {W : Type*} :
    (k : ℕ) → Catalyst.BitMask k → (Fin k → Bank.Poly W) → Bank.Poly W
  | 0, _, _ => []
  | k + 1, (pick, rest), p =>
    if pick then p 0 ++ polyMaskParity k rest (p ∘ Fin.succ)
    else polyMaskParity k rest (p ∘ Fin.succ)

theorem eval_polyMaskParity {W : Type*} (k : ℕ) (m : Catalyst.BitMask k)
    (p : Fin k → Bank.Poly W) (x : W → Bool) :
    Bank.eval (polyMaskParity k m p) x =
      (Catalyst.SignResource.controlWord k (fun i => Bank.eval (p i) x) false false m).2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases m with ⟨pick, rest⟩
    cases pick
    · simp only [polyMaskParity, Catalyst.SignResource.controlWord, Bool.false_eq_true, ↓reduceIte]
      exact ih rest (p ∘ Fin.succ)
    · simp only [polyMaskParity, Catalyst.SignResource.controlWord, ↓reduceIte, Bank.eval_add,
        Bool.false_xor]
      rw [controlWord_snd_eq, ih rest (p ∘ Fin.succ)]
      rfl

theorem degree_polyMaskParity {W : Type*} {k d : ℕ} (m : Catalyst.BitMask k)
    {p : Fin k → Bank.Poly W} (hp : ∀ i, Bank.degreeLE (p i) d) :
    Bank.degreeLE (polyMaskParity k m p) d := by
  induction k with
  | zero => simp [polyMaskParity, Bank.degreeLE]
  | succ k ih =>
    rcases m with ⟨pick, rest⟩
    cases pick
    · exact ih rest fun i => hp i.succ
    · exact Bank.degree_add (hp 0) (ih rest fun i => hp i.succ)

theorem length_polyMaskParity {W : Type*} {k L : ℕ} (m : Catalyst.BitMask k)
    {p : Fin k → Bank.Poly W} (hp : ∀ i, (p i).length ≤ L) :
    (polyMaskParity k m p).length ≤ k * L := by
  induction k with
  | zero => simp [polyMaskParity]
  | succ k ih =>
    rcases m with ⟨pick, rest⟩
    have hrest := ih rest (p := p ∘ Fin.succ) fun i => hp i.succ
    cases pick
    · simp only [polyMaskParity, Bool.false_eq_true, ↓reduceIte, Nat.succ_mul]
      omega
    · simp only [polyMaskParity, ↓reduceIte, List.length_append, Nat.succ_mul]
      have h0 := hp 0
      omega

/-- Terminal linear-write polynomial realizing `(a(t) · ta) ⊕ (b(t) · tb)` on `T ⊕ (Y ⊕ Y)`. -/
noncomputable def polyTermWrite {Y T : Type} [Fintype Y]
    (a b : Y → Bank.Poly T) : Bank.Poly (T ⊕ (Y ⊕ Y)) :=
  polyXor
    (polyBitDot (fun y => polyMap Sum.inl (a y)) (fun y => Bank.lit (.inr (.inl y))))
    (polyBitDot (fun y => polyMap Sum.inl (b y)) (fun y => Bank.lit (.inr (.inr y))))

theorem eval_polyTermWrite {Y T : Type} [Fintype Y]
    (a b : Y → Bank.Poly T) (t : T → Bool) (ta tb : Y → Bool) :
    Bank.eval (polyTermWrite a b) (Sum.elim t (Sum.elim ta tb)) =
      xor
        (CliffordLink.bitDot (fun y => Bank.eval (a y) t) ta)
        (CliffordLink.bitDot (fun y => Bank.eval (b y) t) tb) := by
  simp only [polyTermWrite, eval_polyXor, eval_polyBitDot, eval_polyMap, Bank.eval_lit]
  rfl

theorem eval_polyTermWrite_apply {Y T : Type} [Fintype Y]
    (a b : Y → Bank.Poly T) (x : T ⊕ (Y ⊕ Y) → Bool) :
    Bank.eval (polyTermWrite a b) x =
      xor
        (CliffordLink.bitDot (fun y => Bank.eval (a y) (x ∘ Sum.inl))
          (fun y => x (.inr (.inl y))))
        (CliffordLink.bitDot (fun y => Bank.eval (b y) (x ∘ Sum.inl))
          (fun y => x (.inr (.inr y)))) := by
  simp only [polyTermWrite, eval_polyXor, eval_polyBitDot, eval_polyMap, Bank.eval_lit]

theorem degree_polyTermWrite {Y T : Type} [Fintype Y]
    {a b : Y → Bank.Poly T} {d : ℕ}
    (ha : ∀ y, Bank.degreeLE (a y) d) (hb : ∀ y, Bank.degreeLE (b y) d) :
    Bank.degreeLE (polyTermWrite a b) (d + 1) :=
  degree_polyXor
    (degree_polyBitDot (fun y => degree_polyMap Sum.inl (ha y)) (fun _ => Bank.degree_lit _))
    (degree_polyBitDot (fun y => degree_polyMap Sum.inl (hb y)) (fun _ => Bank.degree_lit _))

theorem length_polyTermWrite {Y T : Type} [Fintype Y]
    {a b : Y → Bank.Poly T} {La Lb : ℕ}
    (ha : ∀ y, (a y).length ≤ La) (hb : ∀ y, (b y).length ≤ Lb) :
    (polyTermWrite a b).length ≤ Fintype.card Y * (La + Lb) := by
  have h1 := length_polyBitDot (W := T ⊕ (Y ⊕ Y))
    (p := fun y => polyMap Sum.inl (a y))
    (q := fun y => Bank.lit (Sum.inr (Sum.inl y))) (Lp := La) (Lq := 1)
    (fun y => by simpa [length_polyMap] using ha y) (fun _ => by simp [Bank.lit])
  have h2 := length_polyBitDot (W := T ⊕ (Y ⊕ Y))
    (p := fun y => polyMap Sum.inl (b y))
    (q := fun y => Bank.lit (Sum.inr (Sum.inr y))) (Lp := Lb) (Lq := 1)
    (fun y => by simpa [length_polyMap] using hb y) (fun _ => by simp [Bank.lit])
  calc (polyTermWrite a b).length
      = _ + _ := length_polyXor _ _
    _ ≤ Fintype.card Y * (La * 1) + Fintype.card Y * (Lb * 1) := Nat.add_le_add h1 h2
    _ = Fintype.card Y * (La + Lb) := by ring

end DomainC2

end DepthReduction.Efficient.PolyAlg

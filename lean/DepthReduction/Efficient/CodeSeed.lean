module

public import DepthReduction.Efficient.CodedSupport
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! # Coefficient seeds for the coded catalyst

A low plane is specified by its coefficients on the nonempty subsets of
bounded size. The Boolean zeta transform evaluates those coefficients on
the cube and also recovers the coefficients from the evaluations.
-/

@[expose] public section

namespace DepthReduction.Efficient.Factory.CodeSeed
open Bank

variable {α : Type*} [DecidableEq α]

def bit (b : Bool) : ZMod 2 := if b then 1 else 0

def readBit (b : ZMod 2) : Bool := decide (b = 1)

@[simp] theorem readBit_bit (b : Bool) : readBit (bit b) = b := by decide +revert

@[simp] theorem bit_readBit (b : ZMod 2) : bit (readBit b) = b := by decide +revert

theorem bit_injective : Function.Injective bit :=
  Function.LeftInverse.injective readBit_bit

theorem bit_xor (a b : Bool) : bit (xor a b) = bit a + bit b := by decide +revert

@[simp] theorem add_self₂ (a : ZMod 2) : a + a = 0 := by decide +revert

/-- An element of the Boolean cube as the characteristic function of a subset. -/
def point (s : Finset α) : α → Bool := fun a => decide (a ∈ s)

@[simp] theorem point_empty : point (∅ : Finset α) = fun _ => false := by
  funext a; simp [point]

variable {β : Type*}

theorem bit_eval_copies (l : List β) (x : β → Bool) :
    bit (eval (l.map fun a => [a]) x) = (l.map (fun a => bit (x a))).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change bit (xor ([a].all x) (eval (l.map fun b => [b]) x)) = _
    rw [bit_xor,ih]
    simp

/-- The zeta transform over the Boolean lattice in characteristic two. -/
def zeta (a : Finset α → ZMod 2) (s : Finset α) : ZMod 2 :=
  ∑ t ∈ s.powerset, a t

omit [DecidableEq α] in
theorem zeta_add (a b : Finset α → ZMod 2) (s : Finset α) :
    zeta (fun t => a t + b t) s = zeta a s + zeta b s :=
  Finset.sum_add_distrib ..

/-- Over the binary field, subset summation inverts itself. -/
theorem zeta_involutive : Function.Involutive (zeta (α := α)) := by
  intro a
  funext s
  induction s using Finset.induction_on generalizing a with
  | empty => simp [zeta]
  | insert i s hi ih =>
    change (∑ t ∈ (insert i s).powerset, zeta a t) = _
    rw [Finset.sum_powerset_insert hi,← Finset.sum_add_distrib]
    trans zeta (zeta (fun t => a (insert i t))) s
    · apply Finset.sum_congr rfl
      intro t ht
      have fresh : i ∉ t := fun h => hi (Finset.mem_powerset.mp ht h)
      change zeta a t + (∑ u ∈ (insert i t).powerset, a u) = _
      rw [Finset.sum_powerset_insert fresh]
      change zeta a t + (zeta a t + zeta (fun u => a (insert i u)) t) = _
      rw [← add_assoc,add_self₂,zero_add]
    · exact ih _

/-- The finite set of free coefficients for a low plane. -/
abbrev Coeff (α : Type*) (d : ℕ) := {s : Finset α // s.Nonempty ∧ s.card ≤ d}

abbrev Mask (α : Type*) := {s : Finset α // s.Nonempty}

noncomputable instance coeffFinite [Fintype α] (d : ℕ) : Fintype (Coeff α d) :=
  Fintype.ofFinite _

noncomputable instance maskFinite [Fintype α] : Fintype (Mask α) :=
  Fintype.ofFinite _

/-- Extend by zero on excluded coefficients, including the constant term. -/
def extend {d : ℕ} (a : Coeff α d → Bool) (t : Finset α) : ZMod 2 :=
  if h : t.Nonempty ∧ t.card ≤ d then bit (a ⟨t,h⟩) else 0

def evaluate {d : ℕ} (a : Coeff α d → Bool) (s : Finset α) : Bool :=
  readBit (zeta (extend a) s)

omit [DecidableEq α] in
@[simp] theorem evaluate_empty {d : ℕ} (a : Coeff α d → Bool) :
    evaluate a ∅ = false := by
  simp [evaluate,zeta,extend,readBit]

/-- The supported evaluation register stores only the nonempty masks. -/
def encode {d : ℕ} (a : Coeff α d → Bool) (s : Mask α) : Bool :=
  evaluate a s.val

def valueExtension (v : Mask α → Bool) (s : Finset α) : ZMod 2 :=
  if h : s.Nonempty then bit (v ⟨s,h⟩) else 0

def decode {d : ℕ} (v : Mask α → Bool) (t : Coeff α d) : Bool :=
  readBit (zeta (valueExtension v) t.val)

omit [DecidableEq α] in
@[simp] theorem valueExtension_encode {d : ℕ} (a : Coeff α d → Bool) :
    valueExtension (encode a) = zeta (extend a) := by
  funext s
  by_cases h : s.Nonempty
  · simp [valueExtension,h,encode,evaluate]
  · have e : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [valueExtension,e,zeta,extend]

/-- The seed is recovered by the same subset-parity transform. -/
theorem decode_encode {d : ℕ} (a : Coeff α d → Bool) : decode (encode a) = a := by
  funext t
  simp only [decode,valueExtension_encode]
  rw [congrFun (zeta_involutive (extend a)) t.val]
  simp [extend,t.property]

theorem encode_injective {d : ℕ} : Function.Injective (encode (α := α) (d := d)) :=
  Function.LeftInverse.injective decode_encode

/-- Convert a list ANF to its coefficients on the Boolean lattice, reducing
repeated literals in one monomial and repeated monomials in the whole list. -/
def coefficients : Poly α → Finset α → ZMod 2
  | [], _ => 0
  | m::p, t => (if m.toFinset = t then 1 else 0) + coefficients p t

theorem coefficients_degree {p : Poly α} {d : ℕ} (hd : degreeLE p d)
    (t : Finset α) (ht : d < t.card) : coefficients p t = 0 := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    have ne : m.toFinset ≠ t := by
      intro e
      have bound := (List.toFinset_card_le m).trans (hd m (by simp))
      rw [e] at bound
      omega
    simp [coefficients,ne,ih (fun u hu => hd u (List.mem_cons_of_mem _ hu))]

theorem zeta_coefficients (p : Poly α) (s : Finset α) :
    zeta (coefficients p) s = bit (eval p (point s)) := by
  induction p with
  | nil => simp [zeta,coefficients,eval,bit]
  | cons m p ih =>
    have term : zeta (fun t => if m.toFinset = t then 1 else 0) s =
        bit (m.all (point s)) := by
      have ok : m.all (point s) = decide (m.toFinset ⊆ s) := by
        have e : (m.all (point s) = true) ↔ m.toFinset ⊆ s := by
          simp [List.all_eq_true,point,Finset.subset_iff]
        cases h : m.all (point s) <;> simp_all
      rw [ok]
      simp [zeta,bit,Finset.mem_powerset,eq_comm (a := m.toFinset)]
    change zeta (fun t => (if m.toFinset = t then 1 else 0) + coefficients p t) s =
      bit (xor (m.all (point s)) (eval p (point s)))
    rw [zeta_add,term,ih,bit_xor]

/-- Every bounded ANF vanishing on the empty mask has a unique coefficient
seed with the required size cutoff. -/
theorem plane_has_seed {d : ℕ} {f : (α → Bool) → Bool} (hf : Plane d f) :
    ∃! a : Coeff α d → Bool, ∀ s : Finset α, evaluate a s = f (point s) := by
  obtain ⟨p,hp,evalp,zero⟩ := hf
  let a : Coeff α d → Bool := fun t => readBit (coefficients p t.val)
  have const : coefficients p ∅ = 0 := by
    simpa [zeta,evalp,zero,bit] using zeta_coefficients p ∅
  have covers : extend a = coefficients p := by
    funext t
    by_cases ht : t.Nonempty ∧ t.card ≤ d
    · simp [extend,ht,a]
    · rw [extend,dite_eq_right ht]
      by_cases hn : t.Nonempty
      · exact (coefficients_degree hp t (Nat.lt_of_not_ge (fun h => ht ⟨hn,h⟩))).symm
      · rw [Finset.not_nonempty_iff_eq_empty.mp hn,const]
  refine ⟨a,?_,?_⟩
  · intro s
    rw [evaluate,covers,zeta_coefficients,readBit_bit,evalp]
  · intro b hb
    apply encode_injective
    funext s
    change evaluate b s.val = evaluate a s.val
    rw [hb,evaluate,covers,zeta_coefficients,readBit_bit,evalp]

/-- Subset parity on a finite collection of admitted mask types. -/
noncomputable def subsetRows {P : Finset α → Prop} [Fintype {t // P t}] (s : Finset α) :
    Poly {t // P t} :=
  ((Finset.univ.filter (fun t : {t // P t} => t.val ⊆ s)).toList.map fun t => [t])

theorem subsetRows_degree {P : Finset α → Prop} [Fintype {t // P t}] (s : Finset α) :
    degreeLE (subsetRows (P := P) s) 1 := by
  intro t ht
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
  rfl

theorem subsetRows_exact {P : Finset α → Prop} [DecidablePred P]
    [Fintype {t // P t}] (v : {t // P t} → Bool) (s : Finset α) :
    eval (subsetRows s) v = readBit (zeta (fun t => if h : P t then bit (v ⟨t,h⟩) else 0) s) := by
  apply bit_injective
  rw [subsetRows,bit_eval_copies,Finset.sum_map_toList,bit_readBit]
  let e := fun t => if h : P t then bit (v ⟨t,h⟩) else 0
  change (∑ t ∈ Finset.univ.filter (fun t : {t // P t} => t.val ⊆ s), bit (v t)) =
    ∑ t ∈ s.powerset, e t
  rw [← Finset.sum_filter_of_ne (p := P) (fun t _ h => by
    by_contra no; exact h (by simp [e,no]))]
  refine Finset.sum_bij (fun t _ => t.val) ?_ ?_ ?_ ?_
  · intro t ht
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.mem_filter.mp ht).2,t.property⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro t ht
    have h := Finset.mem_filter.mp ht
    exact ⟨⟨t,h.2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_powerset.mp h.1⟩,rfl⟩
  · intro t _
    simp [e,t.property]

section Table
variable [Fintype α]

/-- A low plane is a linear write of the values of the admitted monomials. -/
noncomputable def encodeRows {d : ℕ} (s : Mask α) : Poly (Coeff α d) :=
  subsetRows s.val

theorem encodeRows_linear {d : ℕ} (s : Mask α) :
    degreeLE (encodeRows (d := d) s) 1 := subsetRows_degree _

theorem encodeRows_exact {d : ℕ} (a : Coeff α d → Bool) (s : Mask α) :
    eval (encodeRows s) a = encode a s := subsetRows_exact _ _

/-- A coefficient is the parity of the values on its nonempty subsets. -/
noncomputable def decodeRows {d : ℕ} (t : Coeff α d) : Poly (Mask α) :=
  subsetRows t.val

theorem decodeRows_linear {d : ℕ} (t : Coeff α d) :
    degreeLE (decodeRows t) 1 := subsetRows_degree _

theorem decodeRows_exact {d : ℕ} (v : Mask α → Bool) (t : Coeff α d) :
    eval (decodeRows t) v = decode v t := subsetRows_exact _ _

/-- Interpret a point of the finite Boolean cube as a subset. -/
def support (x : α → Bool) : Finset α := Finset.univ.filter fun a => x a = true

@[simp] theorem point_support (x : α → Bool) : point (support x) = x := by
  funext a
  cases h : x a <;> simp [point,support,h]

@[simp] theorem support_point (s : Finset α) : support (point s) = s := by
  ext a
  simp [point,support]

/-- Explicit ANF for the evaluation of a seed. -/
noncomputable def expand {d : ℕ} (a : Coeff α d → Bool) : Poly α :=
  ((Finset.univ.filter (fun t : Coeff α d => a t = true)).toList.map fun t => t.val.toList)

omit [DecidableEq α] [Fintype α] in
private theorem bit_eval_monomials (l : List (Finset α)) (x : α → Bool) :
    bit (eval (l.map Finset.toList) x) = (l.map fun t => bit (t.toList.all x)).sum := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    change bit (xor (t.toList.all x) (eval (l.map Finset.toList) x)) = _
    rw [bit_xor,ih]
    rfl

omit [DecidableEq α] in
theorem expand_degree {d : ℕ} (a : Coeff α d → Bool) : degreeLE (expand a) d := by
  intro t ht
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
  simpa using u.property.2

theorem expand_exact {d : ℕ} (a : Coeff α d → Bool) (s : Finset α) :
    eval (expand a) (point s) = evaluate a s := by
  classical
  apply bit_injective
  let ts : Finset (Coeff α d) := Finset.univ.filter (fun t => a t = true)
  have forms : expand a = (ts.toList.map Subtype.val).map Finset.toList := by
    simp [expand,ts]
  rw [evaluate,bit_readBit,forms,bit_eval_monomials,List.map_map,Finset.sum_map_toList]
  have mono (t : Coeff α d) : bit (t.val.toList.all (point s)) = if t.val ⊆ s then 1 else 0 := by
    by_cases h : t.val ⊆ s
    · have e : t.val.toList.all (point s) = true := by
        simpa [List.all_eq_true,point,Finset.subset_iff] using h
      simp [e,h,bit]
    · have e : t.val.toList.all (point s) = false := by
        apply Bool.eq_false_iff.mpr
        simp_all [List.all_eq_true,point,Finset.subset_iff]
      simp [e,h,bit]
  simp only [Function.comp_apply,mono]
  rw [show ts = Finset.univ.filter (fun t => a t = true) by rfl,Finset.sum_filter]
  have same (t : Coeff α d) :
      (if a t = true then if t.val ⊆ s then (1 : ZMod 2) else 0 else 0) =
      if t.val ⊆ s then bit (a t) else 0 := by
    cases a t <;> simp [bit]
  simp_rw [same]
  rw [← Finset.sum_filter]
  have h := congrArg bit (subsetRows_exact a s)
  rw [subsetRows,bit_eval_copies,Finset.sum_map_toList,bit_readBit] at h
  exact h

theorem expand_plane {d : ℕ} (a : Coeff α d → Bool) :
    Plane d (fun x => evaluate a (support x)) := by
  refine ⟨expand a,expand_degree a,?_,?_⟩
  · intro x
    simpa using expand_exact a (support x)
  · have h : support (fun _ : α => false) = ∅ := by simp [support]
    simp [h]

/-- Free coefficients below the cutoff and free evaluation bits above it. -/
abbrev Low (α : Type*) (p w : ℕ) :=
  Σ j : {j : Fin w // j.val < p}, Coeff α (2^j.val.val)

abbrev High (α : Type*) (p w : ℕ) :=
  {j : Fin w // p ≤ j.val} × Mask α

abbrev Wire (α : Type*) (p w : ℕ) := Low α p w ⊕ High α p w

abbrev Column (α : Type*) (w : ℕ) := Fin w × Mask α

noncomputable instance wireFinite (p w : ℕ) : Fintype (Wire α p w) := inferInstance

/-- Reindex a polynomial with named circuit wires. -/
def renamePoly (g : β → α) (p : Poly β) : Poly α :=
  p.map (List.map g)

omit [DecidableEq α] [Fintype α] in
theorem renamePoly_exact (g : β → α) (p : Poly β) (v : α → Bool) :
    eval (renamePoly g p) v = eval p (v ∘ g) := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [renamePoly,List.map_cons,eval,List.foldr_cons,List.all_map,Function.comp_def] at ih ⊢
    rw [ih]

omit [DecidableEq α] [Fintype α] in
theorem renamePoly_degree (g : β → α) (p : Poly β) (d : ℕ) (h : degreeLE p d) :
    degreeLE (renamePoly g p) d := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  simpa using h u hu

/-- Simultaneous linear rows that compute every plane of the oriented code. -/
noncomputable def tableRows (p w : ℕ) (i : Column α w) : Poly (Wire α p w) :=
  if h : i.1.val < p then
    renamePoly (fun t => Sum.inl ⟨⟨i.1,h⟩,t⟩) (encodeRows i.2)
  else lit (Sum.inr (⟨i.1,Nat.le_of_not_gt h⟩,i.2))

theorem tableRows_linear (p w : ℕ) (i : Column α w) :
    degreeLE (tableRows p w i) 1 := by
  unfold tableRows
  split
  · exact renamePoly_degree _ _ _ (encodeRows_linear _)
  · exact degree_lit _

def encodeTable (p w : ℕ) (a : Wire α p w → Bool) (i : Column α w) : Bool :=
  if h : i.1.val < p then encode (fun t => a (Sum.inl ⟨⟨i.1,h⟩,t⟩)) i.2
  else a (Sum.inr (⟨i.1,Nat.le_of_not_gt h⟩,i.2))

theorem tableRows_exact (p w : ℕ) (a : Wire α p w → Bool) (i : Column α w) :
    eval (tableRows p w i) a = encodeTable p w a i := by
  unfold tableRows encodeTable
  split
  · rw [renamePoly_exact,encodeRows_exact]
    rfl
  · exact eval_lit _ _

/-- A table write recovers the seed from the oriented code values. -/
noncomputable def eraseTableRows (p w : ℕ) : Wire α p w → Poly (Column α w)
  | .inl ⟨j,t⟩ => renamePoly (fun s => (j.val,s)) (decodeRows t)
  | .inr (j,s) => lit (j.val,s)

theorem eraseTableRows_linear (p w : ℕ) (i : Wire α p w) :
    degreeLE (eraseTableRows p w i) 1 := by
  rcases i with ⟨j,t⟩ | ⟨j,s⟩
  · exact renamePoly_degree _ _ _ (decodeRows_linear _)
  · exact degree_lit _

def decodeTable (p w : ℕ) (v : Column α w → Bool) : Wire α p w → Bool
  | .inl ⟨j,t⟩ => decode (fun s => v (j.val,s)) t
  | .inr (j,s) => v (j.val,s)

theorem eraseTableRows_exact (p w : ℕ) (v : Column α w → Bool) (i : Wire α p w) :
    eval (eraseTableRows p w i) v = decodeTable p w v i := by
  rcases i with ⟨j,t⟩ | ⟨j,s⟩
  · exact (renamePoly_exact _ _ _).trans (decodeRows_exact _ _)
  · exact eval_lit _ _

omit [Fintype α] in
theorem decodeTable_encodeTable (p w : ℕ) (a : Wire α p w → Bool) :
    decodeTable p w (encodeTable p w a) = a := by
  funext i
  rcases i with ⟨j,t⟩ | ⟨j,s⟩
  · have low (s : Mask α) : encodeTable p w a (j.val,s) =
        encode (fun t => a (Sum.inl ⟨j,t⟩)) s := by
      simp [encodeTable,j.property]
    change decode (fun s => encodeTable p w a (j.val,s)) t = a _
    simp_rw [low]
    exact congrFun (decode_encode _) t
  · simp [decodeTable,encodeTable,not_lt.mpr j.property]

/-- A decoded low plane agrees with the supported input even away from
the nonempty-mask register. -/
theorem planeFromTable {p w : ℕ} (a : Wire α p w → Bool) (j : Fin w) (hj : j.val < p) :
    Plane (2^j.val) (fun x =>
      if h : (support x).Nonempty then encodeTable p w a (j,⟨support x,h⟩) else false) := by
  let coeff : Coeff α (2^j.val) → Bool := fun t => a (Sum.inl ⟨⟨j,hj⟩,t⟩)
  convert expand_plane coeff using 1
  funext x
  by_cases h : (support x).Nonempty
  · simp [h,encodeTable,hj,encode,coeff]
  · have e := Finset.not_nonempty_iff_eq_empty.mp h
    simp [e]

/-- The low-plane predicate on a table whose missing empty entries are zero. -/
def TableCode (p w : ℕ) (v : Column α w → Bool) : Prop :=
  ∀ j : Fin w, j.val < p →
    Plane (2^j.val) (fun x =>
      if h : (support x).Nonempty then v (j,⟨support x,h⟩) else false)

theorem encodeTable_code (p w : ℕ) (a : Wire α p w → Bool) :
    TableCode p w (encodeTable p w a) :=
  fun j hj => planeFromTable a j hj

theorem encodeTable_decodeTable {p w : ℕ} {v : Column α w → Bool} (hv : TableCode p w v) :
    encodeTable p w (decodeTable p w v) = v := by
  funext i
  obtain ⟨j,s⟩ := i
  by_cases h : j.val < p
  · obtain ⟨a,ha,_⟩ := plane_has_seed (hv j h)
    have step (t : Mask α) : encode a t = v (j,t) := by
      simpa [encode,t.property] using ha t.val
    have row : (fun t : Mask α => v (j,t)) = encode a := funext fun t => (step t).symm
    have dec : decode (fun t : Mask α => v (j,t)) = a := by
      rw [row,decode_encode]
    simp only [encodeTable,dite_eq_left h,decodeTable]
    exact (congrArg (fun b => encode b s) dec).trans (step s)
  · simp [encodeTable,h,decodeTable]

/-- The evaluation table is a bijective parametrization of valid codewords. -/
def tableEquiv (p w : ℕ) :
    (Wire α p w → Bool) ≃ {v : Column α w → Bool // TableCode p w v} where
  toFun a := ⟨encodeTable p w a,encodeTable_code p w a⟩
  invFun v := decodeTable p w v.val
  left_inv := decodeTable_encodeTable p w
  right_inv := fun v => Subtype.ext (encodeTable_decodeTable v.property)

/-- Read all bits of a fixed-width word. -/
noncomputable def wordBits (w : ℕ) : BitVec w ≃ (Fin w → Bool) :=
  (bitsEquiv w).symm.toEquiv.trans (Catalyst.Encoding.binary w)

theorem wordBits_apply (w : ℕ) (a : BitVec w) (j : Fin w) :
    wordBits w a j = a.getLsbD j.val := by
  change ((bitsEquiv w) ((bitsEquiv w).symm a)).getLsbD j.val = _
  rw [(bitsEquiv w).apply_symm_apply]

theorem wordBits_symm_apply (w : ℕ) (a : Fin w → Bool) (j : Fin w) :
    ((wordBits w).symm a).getLsbD j.val = a j :=
  (wordBits_apply _ _ _).symm.trans (congrFun ((wordBits w).apply_symm_apply a) j)

/-- Pack the bits of the nonempty evaluations into residue words. -/
noncomputable def tableToWords (v : Column α w → Bool) (x : α → Bool) : BitVec w :=
  if h : (support x).Nonempty then (wordBits w).symm (fun j => v (j,⟨support x,h⟩)) else 0

def wordsToTable (a : (α → Bool) → BitVec w) (i : Column α w) : Bool :=
  (a (point i.2.val)).getLsbD i.1.val

theorem tableToWords_apply (v : Column α w → Bool) (s : Mask α) :
    tableToWords v (point s.val) = (wordBits w).symm (fun j => v (j,s)) := by
  simp [tableToWords,s.property]

theorem wordsToTable_tableToWords (v : Column α w → Bool) :
    wordsToTable (tableToWords v) = v := by
  funext i
  obtain ⟨j,s⟩ := i
  simp only [wordsToTable,tableToWords_apply,wordBits_symm_apply]

theorem tableToWords_wordsToTable (a : (α → Bool) → BitVec w)
    (zero : a (fun _ => false) = 0) : tableToWords (wordsToTable a) = a := by
  funext x
  unfold tableToWords
  split
  · apply (wordBits w).injective
    funext j
    simp only [wordBits_apply,wordBits_symm_apply,wordsToTable,point_support]
  · rename_i h
    have hs : support x = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hx : x = fun _ => false := by
      rw [← point_support x,hs,point_empty]
    rw [hx,zero]

omit [DecidableEq α] in
theorem tableToWords_code {p w : ℕ} {v : Column α w → Bool} (code : TableCode p w v) :
    WordCode p (tableToWords v) := by
  constructor
  · simp [tableToWords,support]
  · intro j hj
    by_cases hw : j < w
    · have eq (x : α → Bool) : (tableToWords v x).getLsbD j =
          if h : (support x).Nonempty then v (⟨j,hw⟩,⟨support x,h⟩) else false := by
        unfold tableToWords
        split
        · exact wordBits_symm_apply w _ ⟨j,hw⟩
        · exact BitVec.getLsbD_zero
      simpa only [eq] using code ⟨j,hw⟩ hj
    · simpa only [BitVec.getLsbD_of_ge _ _ (by omega : w ≤ j)] using Plane.zero (α := α) (2^j)

theorem wordsToTable_code {p w : ℕ} {a : (α → Bool) → BitVec w} (code : WordCode p a) :
    TableCode p w (wordsToTable a) := by
  intro j hj
  have eq (x : α → Bool) :
      (if h : (support x).Nonempty then wordsToTable a (j,⟨support x,h⟩) else false) =
        (a x).getLsbD j.val := by
    split
    · simp [wordsToTable]
    · rename_i h
      have hs : support x = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      have hx : x = fun _ => false := by
        rw [← point_support x,hs,point_empty]
      simp [hx,code.1]
  simpa only [eq] using code.2 j.val hj

noncomputable def wordTableEquiv (p w : ℕ) :
    {v : Column α w → Bool // TableCode p w v} ≃
      {a : (α → Bool) → BitVec w // WordCode p a} where
  toFun v := ⟨tableToWords v.val,tableToWords_code v.property⟩
  invFun a := ⟨wordsToTable a.val,wordsToTable_code a.property⟩
  left_inv v := Subtype.ext (wordsToTable_tableToWords v.val)
  right_inv a := Subtype.ext (tableToWords_wordsToTable a.val a.property.1)

end Table

open SiteCompiler

/-- Parametrize the actual one-hot positions of the coded catalyst. -/
noncomputable def physicalSeedEquiv (k : ℕ) :
    (Wire (Fin k) (lowPlanes k) k → Bool) ≃
      {q : LiveMask k → ZMod (2^k) // physicalCode k q} :=
  (tableEquiv (lowPlanes k) k).trans ((wordTableEquiv (lowPlanes k) k).trans (codeEquiv k).symm)

theorem physicalSeedEquiv_apply (k : ℕ) (a : Wire (Fin k) (lowPlanes k) k → Bool) :
    (physicalSeedEquiv k a).val =
      toPhysical k (tableToWords (encodeTable (lowPlanes k) k a)) := rfl

theorem physicalSeedEquiv_symm_apply (k : ℕ)
    (q : {q : LiveMask k → ZMod (2^k) // physicalCode k q}) :
    (physicalSeedEquiv k).symm q =
      decodeTable (lowPlanes k) k (wordsToTable (oriented k q.val)) := rfl

/-- The nonempty Boolean mask of a physical row. -/
def rowMask (k : ℕ) (i : LiveMask k) : Mask (Fin k) :=
  ⟨support (maskBits k i.val),by
    by_contra h
    have e : support (maskBits k i.val) = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hm : maskBits k i.val = fun _ => false := by
      rw [← point_support (maskBits k i.val),e,point_empty]
    have hz := (positions_nil_iff k (maskBits k i.val)).mpr hm
    exact i.property (by simpa only [toMask_maskBits] using hz)⟩

/-- Select the physical row identified by a subset mask. -/
def maskRow (k : ℕ) (s : Mask (Fin k)) : LiveMask k :=
  ⟨toMask k (point s.val),by
    intro h
    have e : point s.val = fun _ => false := (positions_nil_iff k (point s.val)).mp h
    have empty : s.val = ∅ := by
      rw [← support_point s.val,e]; simp [support]
    exact s.property.ne_empty empty⟩

@[simp] theorem point_rowMask (k : ℕ) (i : LiveMask k) :
    point (rowMask k i).val = maskBits k i.val := point_support _

@[simp] theorem maskBits_maskRow (k : ℕ) (s : Mask (Fin k)) :
    maskBits k (maskRow k s).val = point s.val := maskBits_toMask _ _

@[simp] theorem rowMask_maskRow (k : ℕ) (s : Mask (Fin k)) :
    rowMask k (maskRow k s) = s := Subtype.ext (by simp [rowMask])

@[simp] theorem maskRow_rowMask (k : ℕ) (i : LiveMask k) :
    maskRow k (rowMask k i) = i := Subtype.ext (by simp [maskRow,toMask_maskBits])

/-- A Boolean monomial test for one specified output bit. -/
def matchesBit (p : Poly α) (b : Bool) : Poly α :=
  if b then p else [[]] ++ p

omit [DecidableEq α] in
theorem matchesBit_degree (p : Poly α) (b : Bool) (hp : degreeLE p d) :
    degreeLE (matchesBit p b) d := by
  cases b
  · exact degree_add (by simp [degreeLE]) hp
  · exact hp

omit [DecidableEq α] in
theorem matchesBit_exact (p : Poly α) (b : Bool) (v : α → Bool) :
    eval (matchesBit p b) v = decide (eval p v = b) := by
  cases b
  · change xor true (eval p v) = _
    cases eval p v <;> decide
  · change eval p v = _
    cases eval p v <;> decide

/-- Multiply the tests of all bit coordinates of a label. -/
def multiplyRows : List (Poly α) → Poly α
  | [] => [[]]
  | p::ps => mul p (multiplyRows ps)

omit [DecidableEq α] in
theorem multiplyRows_degree (ps : List (Poly α)) (h : ∀ q ∈ ps, degreeLE q 1) :
    degreeLE (multiplyRows ps) ps.length := by
  induction ps with
  | nil => simp [multiplyRows,degreeLE]
  | cons p ps ih =>
    simp only [multiplyRows,List.length_cons]
    simpa [Nat.add_comm] using degree_mul (h p (by simp)) (ih (fun q hq => h q (by simp [hq])))

omit [DecidableEq α] in
theorem multiplyRows_exact (ps : List (Poly α)) (v : α → Bool) :
    eval (multiplyRows ps) v = ps.all (fun p => eval p v) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [multiplyRows,eval_mul,ih]

abbrev PhysicalColumns (k : ℕ) := LiveMask k × ZMod (2^k)

/-- In each physical row, the one-hot column tests all oriented bits of the
label against their affine parities in the binary seed. -/
noncomputable def oneHotRows (k : ℕ) (i : PhysicalColumns k) :
    Poly (Wire (Fin k) (lowPlanes k) k) :=
  let label := bitsEquiv k (orient k (maskBits k i.1.val) i.2)
  multiplyRows ((Finset.univ : Finset (Fin k)).toList.map fun j =>
    matchesBit (tableRows (lowPlanes k) k (j,rowMask k i.1)) (label.getLsbD j.val))

theorem oneHotRows_degree (k : ℕ) (i : PhysicalColumns k) :
    degreeLE (oneHotRows k i) k := by
  unfold oneHotRows
  have h := multiplyRows_degree
    ((Finset.univ : Finset (Fin k)).toList.map fun j =>
      matchesBit (tableRows (lowPlanes k) k (j,rowMask k i.1))
        ((bitsEquiv k (orient k (maskBits k i.1.val) i.2)).getLsbD j.val))
    (by
      intro t ht
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
      exact matchesBit_degree _ _ (tableRows_linear _ _ _))
  simpa using h

def oneHotWord (k : ℕ) (q : LiveMask k → ZMod (2^k)) (i : PhysicalColumns k) : Bool :=
  decide (q i.1 = i.2)

theorem oneHotRows_exact (k : ℕ) (a : Wire (Fin k) (lowPlanes k) k → Bool)
    (i : PhysicalColumns k) :
    eval (oneHotRows k i) a = oneHotWord k (physicalSeedEquiv k a).val i := by
  let u := bitsEquiv k (orient k (maskBits k i.1.val) i.2)
  let v := (wordBits k).symm (fun j => encodeTable (lowPlanes k) k a (j,rowMask k i.1))
  have hv (j : Fin k) : v.getLsbD j.val = encodeTable (lowPlanes k) k a (j,rowMask k i.1) :=
    wordBits_symm_apply _ _ _
  have unpack : tableToWords (encodeTable (lowPlanes k) k a) (maskBits k i.1.val) = v := by
    rw [← point_rowMask]
    apply tableToWords_apply
  have col : (physicalSeedEquiv k a).val i.1 =
      orient k (maskBits k i.1.val) ((bitsEquiv k).symm v) := by
    rw [physicalSeedEquiv_apply]
    dsimp only [toPhysical]
    rw [unpack]
  have eq : ((physicalSeedEquiv k a).val i.1 = i.2) ↔ v = u := by
    rw [col,← (orient_twice k (maskBits k i.1.val)).injective.eq_iff,
      orient_twice,← (bitsEquiv k).injective.eq_iff, (bitsEquiv k).apply_symm_apply]
  simp only [oneHotRows,multiplyRows_exact,List.all_map,oneHotWord,eq]
  have pred : ((fun p => eval p a) ∘ fun j : Fin k =>
      matchesBit (tableRows (lowPlanes k) k (j,rowMask k i.1)) (u.getLsbD j.val)) =
      fun j => decide (v.getLsbD j.val = u.getLsbD j.val) := by
    funext j
    change eval (matchesBit (tableRows (lowPlanes k) k (j,rowMask k i.1))
      (u.getLsbD j.val)) a = _
    rw [matchesBit_exact,tableRows_exact,← hv]
  rw [show (fun p => eval p a) ∘ _ = _ from pred]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,Finset.mem_toList,Finset.mem_univ,true_implies,decide_eq_true_eq]
  constructor
  · intro h
    apply (wordBits k).injective
    funext j
    simpa only [wordBits_apply] using h j
  · intro h j
    exact congrArg (fun z : BitVec k => z.getLsbD j.val) h

/-- Read an oriented bit as the parity of the corresponding one-hot columns. -/
noncomputable def readColumnRows (k : ℕ) (i : Column (Fin k) k) : Poly (PhysicalColumns k) :=
  let cols := Finset.univ.filter fun u : ZMod (2^k) =>
    (bitsEquiv k (orient k (point i.2.val) u)).getLsbD i.1.val = true
  cols.toList.map fun u => [(maskRow k i.2,u)]

theorem readColumnRows_linear (k : ℕ) (i : Column (Fin k) k) :
    degreeLE (readColumnRows k i) 1 := by
  intro m hm
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hm
  rfl

theorem readColumnRows_exact (k : ℕ) (q : LiveMask k → ZMod (2^k)) (i : Column (Fin k) k) :
    eval (readColumnRows k i) (oneHotWord k q) = wordsToTable (oriented k q) i := by
  apply bit_injective
  let cols := Finset.univ.filter fun u : ZMod (2^k) =>
    (bitsEquiv k (orient k (point i.2.val) u)).getLsbD i.1.val = true
  have rows : readColumnRows k i = (cols.toList.map fun u => (maskRow k i.2,u)).map (fun u => [u]) := by
    simp [readColumnRows,cols]
  rw [rows,bit_eval_copies,List.map_map,Finset.sum_map_toList]
  simp only [Function.comp_apply,oneHotWord,bit,decide_eq_true_eq]
  rw [Finset.sum_ite_eq]
  have label (s : Mask (Fin k)) : wordAt k q (point s.val) = q (maskRow k s) := by
    unfold wordAt maskRow
    split
    · rfl
    · rename_i h
      exact (h (maskRow k s).property).elim
  simp [cols,wordsToTable,oriented,label]

/-- Substitute linear rows into another linear row. -/
def composeLinear {γ : Type*} (rows : β → Poly γ) (p : Poly β) : Poly γ :=
  sum (p.map fun
    | [] => [[]]
    | [t] => rows t
    | _ => [])

omit [DecidableEq α] in
theorem composeLinear_linear {γ : Type*} (rows : β → Poly γ) (p : Poly β)
    (hr : ∀ i, degreeLE (rows i) 1) :
    degreeLE (composeLinear rows p) 1 := by
  apply degree_sum
  intro t ht
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp ht
  rcases m with _ | ⟨u, _ | ⟨v,m⟩⟩
  · simp [degreeLE]
  · exact hr _
  · simp [degreeLE]

omit [DecidableEq α] in
theorem composeLinear_exact {γ : Type*} (rows : β → Poly γ) (p : Poly β)
    (hp : degreeLE p 1) (x : γ → Bool) :
    eval (composeLinear rows p) x = eval p (fun i => eval (rows i) x) := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    have hm := hp m (by simp)
    have tail := ih (fun t ht => hp t (by simp [ht]))
    rcases m with _ | ⟨u, _ | ⟨v,m⟩⟩
    · change eval ([[]] ++ composeLinear rows p) x = _
      rw [eval_add,tail]
      rfl
    · change eval (rows u ++ composeLinear rows p) x = _
      rw [eval_add,tail]
      simp [eval]
    · simp at hm

/-- Direct linear erasure on the one-hot register, with the two linear
transforms composed at compile time. -/
noncomputable def eraseOneHotRows (k : ℕ) (i : Wire (Fin k) (lowPlanes k) k) :
    Poly (PhysicalColumns k) :=
  composeLinear (readColumnRows k) (eraseTableRows (lowPlanes k) k i)

theorem eraseOneHotRows_linear (k : ℕ) (i : Wire (Fin k) (lowPlanes k) k) :
    degreeLE (eraseOneHotRows k i) 1 :=
  composeLinear_linear _ _ (readColumnRows_linear k)

theorem eraseOneHotRows_exact (k : ℕ) (q : {q : LiveMask k → ZMod (2^k) // physicalCode k q})
    (i : Wire (Fin k) (lowPlanes k) k) :
    eval (eraseOneHotRows k i) (oneHotWord k q.val) = (physicalSeedEquiv k).symm q i := by
  rw [eraseOneHotRows,composeLinear_exact _ _ (eraseTableRows_linear _ _ _)]
  simp_rw [readColumnRows_exact]
  exact eraseTableRows_exact _ _ _ _

/-- Source wires include one independent Bell control per physical axis. -/
abbrev ControlledWire (k : ℕ) := Fin k ⊕ Wire (Fin k) (lowPlanes k) k

abbrev ControlledColumn (k : ℕ) := (Fin k ⊕ Fin k) ⊕ PhysicalColumns k

noncomputable instance controlledWireFinite (k : ℕ) : Fintype (ControlledWire k) := inferInstance
noncomputable instance controlledColumnFinite (k : ℕ) : Fintype (ControlledColumn k) := inferInstance

/-- Both Bell halves receive the control. One-hot encoding ignores the control,
which remains available for the phase on reflected labels. -/
noncomputable def controlledEncodeRows (k : ℕ) : ControlledColumn k → Poly (ControlledWire k)
  | .inl (.inl j) | .inl (.inr j) => lit (.inl j)
  | .inr i => (oneHotRows k i).map (List.map Sum.inr)

theorem controlledEncodeRows_degree (k : ℕ) (i : ControlledColumn k) :
    degreeLE (controlledEncodeRows k i) (max k 1) := by
  rcases i with (j|j) | i
  · exact degree_mono (degree_lit _) (le_max_right ..)
  · exact degree_mono (degree_lit _) (le_max_right ..)
  · exact degree_mono (renamePoly_degree _ _ _ (oneHotRows_degree k i)) (le_max_left ..)

noncomputable def controlledEraseRows (k : ℕ) : ControlledWire k → Poly (ControlledColumn k)
  | .inl j => lit (.inl (.inl j))
  | .inr i => (eraseOneHotRows k i).map (List.map Sum.inr)

theorem controlledEraseRows_linear (k : ℕ) (i : ControlledWire k) :
    degreeLE (controlledEraseRows k i) 1 := by
  rcases i with j | i
  · exact degree_lit _
  · exact renamePoly_degree _ _ _ (eraseOneHotRows_linear k i)

noncomputable def controlledEncode (k : ℕ) (a : ControlledWire k → Bool) : ControlledColumn k → Bool :=
  Sum.elim (Sum.elim (a ∘ Sum.inl) (a ∘ Sum.inl))
    (oneHotWord k (physicalSeedEquiv k (a ∘ Sum.inr)).val)

theorem controlledEncodeRows_exact (k : ℕ) (a : ControlledWire k → Bool) :
    (fun i => eval (controlledEncodeRows k i) a) = controlledEncode k a := by
  funext i
  rcases i with (j|j) | i
  · exact eval_lit _ _
  · exact eval_lit _ _
  · exact (renamePoly_exact _ _ _).trans (oneHotRows_exact _ _ _)

theorem controlledEraseRows_exact (k : ℕ) (a : ControlledWire k → Bool) :
    (fun i => eval (controlledEraseRows k i) (controlledEncode k a)) = a := by
  funext i
  rcases i with j | i
  · exact eval_lit _ _
  · change eval (renamePoly Sum.inr (eraseOneHotRows k i)) (controlledEncode k a) = a (.inr i)
    rw [renamePoly_exact]
    change eval (eraseOneHotRows k i)
      (oneHotWord k (physicalSeedEquiv k (a ∘ Sum.inr)).val) = a (.inr i)
    rw [eraseOneHotRows_exact, (physicalSeedEquiv k).symm_apply_apply]
    rfl

end DepthReduction.Efficient.Factory.CodeSeed

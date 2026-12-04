module

public import DepthReduction.TerminalChain
public import DepthReduction.SeedSize

/-! # Writing polynomial parities into an arbitrary target register

Hadamards on the targets conjugate a single bank of signs into an XOR
oracle. This implements the triangular permutation used in a flattened
block, even on dirty targets entangled with the input.
-/

@[expose] public section

namespace DepthReduction.Circuit.CoherentWrite
open Bank

variable {A B : Type*} [DecidableEq A] [DecidableEq B]
abbrev Bits (A : Type*) := A → Bool
variable (f : Bits A → B → Bool)

def move (bs : List B) (x : Bits (A ⊕ B)) : Bits (A ⊕ B) := Sum.elim (x ∘ Sum.inl) fun j =>
  xor (x (.inr j)) (if j ∈ bs then f (x ∘ Sum.inl) j else false)

def sign (q : B) (x : Bits (A ⊕ B)) := Slots.phase (x (.inr q) && f (x ∘ Sum.inl) q)

def signs (bs : List B) (x : Bits (A ⊕ B)) := (bs.map (fun b => sign f b x)).prod

def had (bs : List B) : List (Gate (A ⊕ B)) := bs.map fun q => .H (.inr q)

private theorem sign_fixed (q j : B) (hq : q ≠ j) (x : Bits (A ⊕ B)) (b : Bool) :
    sign f q (Function.update x (.inr j) b) = sign f q x := by
  simp [sign,Function.update_of_ne, hq]

private theorem pull (q : B) (bs : List B) (fresh : q ∉ bs) (ψ : Ket (A ⊕ B)) :
    sweep (had bs) (fun x => sign f q x * ψ x) = fun x => sign f q x * sweep (had bs) ψ x := by
  induction bs generalizing ψ with
  | nil => rfl
  | cons b bs ih =>
    have ne : q ≠ b := by intro eq; simp [eq] at fresh
    have one : (Gate.H (.inr b)).act (fun x => sign f q x * ψ x) =
        fun x => sign f q x * (Gate.H (.inr b)).act ψ x := by
      funext x; simp only [Gate.act,Slots.H,sign_fixed f q b ne]; ring
    simp only [had,List.map_cons,sweep_cons,one]
    exact ih (fun h => fresh (List.mem_cons_of_mem _ h)) _

private theorem move_update (bs : List B) (q : B) (hq : q ∉ bs) (x : Bits (A ⊕ B)) (b : Bool) :
    move f bs (Function.update x (.inr q) b) = Function.update (move f bs x) (.inr q) b := by
  funext j
  cases j with
  | inl a => simp [move,Function.comp_def, Function.update_of_ne]
  | inr j =>
    by_cases e : j = q
    · subst j; simp [move,hq]
    · simp [move,Function.update_of_ne,e]

private theorem single (q : B) (c : Bool) (ψ : Ket (A ⊕ B)) (y : Bits (A ⊕ B)) :
    Slots.H (fun b => Slots.phase (b && c) * (Gate.H (.inr q)).act ψ (Function.update y (.inr q) b))
      (y (.inr q)) = ψ (Function.update y (.inr q) (xor (y (.inr q)) c)) := by
  cases c <;> cases h : y (.inr q) <;>
    simp [Gate.act,Slots.H,Slots.phase,Function.update_idem] <;>
    first | linear_combination (2*ψ (Function.update y (.inr q) false)) * Slots.scale_sq
          | linear_combination (2*ψ (Function.update y (.inr q) true)) * Slots.scale_sq

/-- Conjugate one sign for each output variable. The reversed gate order
lets the proof cancel the two Hadamards of each target in turn. -/
theorem conjugate (bs : List B) (nd : bs.Nodup) (ψ : Ket (A ⊕ B)) (x : Bits (A ⊕ B)) :
    sweep (had bs.reverse) (fun y => signs f bs y * sweep (had bs) ψ y) x = ψ (move f bs x) := by
  induction bs generalizing ψ x with
  | nil =>
    simp only [had,signs,List.reverse_nil,List.map_nil,List.prod_nil,sweep_nil,one_mul]
    congr 1; funext j; cases j <;> simp [move]
  | cons q bs ih =>
    have fresh := (List.nodup_cons.mp nd).1
    have factor (y : Bits (A ⊕ B)) : signs f (q::bs) y = sign f q y * signs f bs y := rfl
    simp only [List.reverse_cons,had,List.map_append,List.map_cons,List.map_nil,sweep_append,
      sweep_cons,sweep_nil,factor,mul_assoc]
    rw [show (List.map (fun q : B => Gate.H (Sum.inr q : A ⊕ B)) bs.reverse) = had bs.reverse from rfl,
      pull f q bs.reverse (by simpa using fresh)]
    have inner := fun y => ih nd.of_cons ((Gate.H (.inr q)).act ψ) y
    simp only [Gate.act] at inner ⊢
    change Slots.H (fun b => sign f q (Function.update x (.inr q) b) * _) (x (.inr q)) = _
    let y := move f bs x
    have yq : y (.inr q) = x (.inr q) := by simp [y,move,fresh]
    have step (b : Bool) : sign f q (Function.update x (.inr q) b) =
        Slots.phase (b && f (x ∘ Sum.inl) q) := by simp [sign]
    have endpt : Function.update y (.inr q) (xor (y (.inr q)) (f (x ∘ Sum.inl) q)) =
        move f (q::bs) x := by
      funext j; cases j with
      | inl a => simp [y,move,Function.comp_def, Function.update_of_ne]
      | inr j =>
        by_cases e : j = q
        · subst j; simp [yq,move]
        · simp [y,move,Function.update_of_ne,e]
    rw [← endpt,← single q (f (x ∘ Sum.inl) q) ψ y]
    apply congrArg₂ Slots.H _ yq.symm
    funext b
    rw [step]
    congr 1
    exact (inner _).trans (congrArg ((Gate.H (Sum.inr q : A ⊕ B)).act ψ) (move_update f bs q fresh x b))

variable [Fintype A] [Fintype B]

/-- Each input monomial acquires the single Fourier target it writes. -/
def row (p : Poly A) (j : B) : Poly (A ⊕ B) :=
  p.map (fun t => t.map Sum.inl ++ [.inr j])

def polynomial (ps : B → Poly A) (bs : List B) := sum (bs.map fun j => row (ps j) j)

def values (ps : B → Poly A) (x : A → Bool) (q : B) := eval (ps q) x

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
private theorem eval_row (p : Poly A) (j : B) (x : Bits (A ⊕ B)) :
    eval (row p j) x = (x (.inr j) && eval p (x ∘ Sum.inl)) := by
  induction p with
  | nil => simp [row,eval]
  | cons t p ih =>
    change xor ((t.map Sum.inl ++ [(Sum.inr j : A ⊕ B)]).all x) (eval (row p j) x) = (x (.inr j) && xor _ _)
    rw [ih]
    cases out : x (.inr j) <;> simp [List.all_map,out,eval]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem eval_signs (ps : B → Poly A) (bs : List B) (x : Bits (A ⊕ B)) :
    Slots.phase (eval (polynomial ps bs) x) = signs (values ps) bs x := by
  have mul_sign (a b : Bool) : Slots.phase (xor a b) = Slots.phase a * Slots.phase b := by
    cases a <;> cases b <;> norm_num [Slots.phase]
  induction bs with
  | nil => simp [polynomial,sum,eval,signs,Slots.phase]
  | cons b bs ih =>
    change Slots.phase (eval (row (ps b) b ++ polynomial ps bs) x) = sign (values ps) b x * _
    rw [eval_add,mul_sign,ih,eval_row]; rfl

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem write_degree (ps : B → Poly A) (d : ℕ) (hd : ∀ j, degreeLE (ps j) d) (bs : List B) :
    degreeLE (polynomial ps bs) (d+1) := by
  apply degree_sum
  intro p hp
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  simpa using hd j u hu

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem write_sites (ps : B → Poly A) (bs : List B) :
    (polynomial ps bs).length = (bs.map (fun j => (ps j).length)).sum := by
  simp [polynomial,sum,row,List.length_flatten,List.map_map,Function.comp_def]

def boundary (bs : List B) (nd : bs.Nodup) : Layer (A ⊕ B) :=
  ⟨had bs, List.Pairwise.map _ (fun q j (ne : q ≠ j) => by simpa [Gate.support] using ne) nd⟩

noncomputable def controls : List B := Finset.univ.toList

noncomputable def compile (ps : B → Poly A) :=
  let bs := controls (B := B)
  let nd := Finset.nodup_toList (Finset.univ : Finset B)
  let p := polynomial ps bs
  parallel [boundary bs nd] ([] : Program (NativeBank.Work p)) ++ NativeBank.compile p ++
    parallel [boundary bs.reverse (List.nodup_reverse.mpr nd)] []

/-- Exact action of a simultaneous nonlinear write, for arbitrary values of
all target qubits. Only the private workspace is initialized. -/
theorem write_exact (ps : B → Poly A) (ψ : Ket (A ⊕ B)) :
    run (compile ps) (cleanInput ψ) = cleanInput (fun x => ψ (move (values ps) controls x)) := by
  let bs := controls (B := B)
  have nd : bs.Nodup := Finset.nodup_toList _
  simp only [compile,run_append,logical_action,NativeBank.compile_exact,run_singleton,boundary]
  apply congrArg cleanInput
  funext x
  have diag (φ : Ket (A ⊕ B)) : NativeBank.action (polynomial ps bs) φ =
      fun y => signs (values ps) bs y * φ y := by
    funext y; exact congrArg (· * φ y) (eval_signs ps bs y)
  exact (congrArg (fun φ => sweep (had bs.reverse) φ x) (diag _)).trans
    (conjugate (values ps) bs nd ψ x)

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
private theorem polynomial_nonempty (ps : B → Poly A) (bs : List B)
    (t : List (A ⊕ B)) (ht : t ∈ polynomial ps bs) : t ≠ [] := by
  obtain ⟨p,hp,hm⟩ := List.mem_flatten.mp ht
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hm
  simp

/-- Each monomial acquires a Fourier target, so all monomials in the
implemented bank are nonempty. -/
theorem depth_tree (ps : B → Poly A) (d : ℕ) (hd : ∀ j, degreeLE (ps j) d) :
    depth (compile ps) ≤ 20 * (Nat.clog 2 (d+1) - 1) + 7 := by
  have dep := NativeBank.compile_depth_positive _ _ (write_degree ps d hd controls)
    (polynomial_nonempty ps controls)
  simp only [compile,depth,List.length_append,parallel,List.length_cons,List.length_nil,
    List.map_nil] at *
  omega

/-- The linear write uses only single-wire signs and controlled-Z. -/
theorem depth_linear (ps : B → Poly A) (hd : ∀ j, degreeLE (ps j) 1) :
    depth (compile ps) ≤ 7 := by
  have dep := depth_tree ps 1 hd
  have log : Nat.clog 2 (1+1) ≤ 1 := Nat.clog_le_of_le_pow (by decide)
  omega

/-- A quadratic write adds one Fourier target to each input monomial,
allowing parallel CCZ signs and two Hadamard boundaries. -/
theorem depth_quadratic (ps : B → Poly A) (hd : ∀ j, degreeLE (ps j) 2) :
    depth (compile ps) ≤ 13 := by
  have dep := NativeBank.compile_depth_cubic _ (write_degree ps 2 hd controls)
    (polynomial_nonempty ps controls)
  simp only [compile,depth,List.length_append,parallel,List.length_cons,List.length_nil,
    List.map_nil] at *
  omega

theorem resources (ps : B → Poly A) (d : ℕ) (hd : ∀ j, degreeLE (ps j) d) :
    depth (compile ps) ≤ 74*(d+1)+14 ∧
      Fintype.card (NativeBank.Work (polynomial ps controls)) ≤
        (controls.map (fun j => (ps j).length)).sum * (2*(d+1)+1) := by
  have h := write_degree ps d hd controls
  have dep := NativeBank.compile_depth _ _ h
  refine ⟨?_,by simpa only [write_sites] using NativeBank.work_width _ _ h⟩
  simp only [compile,depth,List.length_append,parallel,List.length_cons,List.length_nil,
    List.map_nil] at *
  omega

end DepthReduction.Circuit.CoherentWrite

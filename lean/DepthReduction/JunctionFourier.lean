module

public import DepthReduction.Junction
public import DepthReduction.BankLocality

/-! # Fourier contraction of all private writes in a junction

Each target carries the parity of the row labels that address it. This
formulation includes repeated addresses, empty target lists, and rows that
only control a graph phase.
-/

@[expose] public section

namespace DepthReduction.Junction.Fourier
open Bank Slots

private theorem sign_add (u v : Bool) : phase (xor u v) = phase u * phase v := by
  cases u <;> cases v <;> norm_num [phase]

private theorem sign_and_add (b u v : Bool) :
    phase (b && xor u v) = phase (b && u) * phase (b && v) := by
  cases b <;> cases u <;> cases v <;> norm_num [phase]

variable {A B : Type*} [DecidableEq A] [Fintype B]

def mask (wire : B → A) (ws : List A) (b : B) := parity (ws.map fun w => decide (wire b = w))

def labels (wire : B → A) (rows : List (Row A)) (raw : A → Bool) (b : B) :=
  parity (rows.map fun r => eval r.label raw && mask wire r.targets b)

def graph (rows : List (Row A)) (raw : A → Bool) :=
  parity (rows.map fun r => eval r.label raw && eval r.graphPhase raw)

private theorem target_sign (wire : B ↪ A) (ws : List A) (inside : ∀ w ∈ ws, ∃ b, wire b = w)
    (v : A → Bool) (a : Bool) :
    phase (a && parity (ws.map v)) = ∏ b, phase ((v (wire b)) && (a && mask wire ws b)) := by
  classical
  induction ws with
  | nil => simp [mask,parity,phase]
  | cons w ws ih =>
    obtain ⟨i,rfl⟩ := inside w (List.mem_cons_self ..)
    have eq (b : B) : (wire b = wire i) ↔ b = i := wire.injective.eq_iff
    have expand (b : B) : phase (v (wire b) && (a && mask wire (wire i::ws) b)) =
        (if b = i then phase (a && v (wire i)) else 1) *
          phase (v (wire b) && (a && mask wire ws b)) := by
      by_cases h : b = i
      · subst b; cases a <;> cases v (wire i) <;> cases hk : mask wire ws i <;>
          simp_all [mask,parity,phase]
      · simp [mask,parity,eq,h]
    change phase (a && xor (v (wire i)) (parity (ws.map v))) = _
    rw [sign_and_add,ih (fun u hu => inside u (List.mem_cons_of_mem _ hu))]
    simp only [expand,Finset.prod_mul_distrib]
    simp

/-- A valuation can vary on the private wires while the incoming records
and the matching differences retain their values. -/
def Independent (rows : List (Row A)) (raw : A → Bool) (vary : (B → Bool) → A → Bool) :=
  ∀ r ∈ rows, ∀ t, eval r.label (vary t) = eval r.label raw ∧
    eval r.graphPhase (vary t) = eval r.graphPhase raw

private theorem compile_sign (wire : B ↪ A) (rows : List (Row A)) (raw : A → Bool)
    (vary : (B → Bool) → A → Bool) (read : ∀ t b, vary t (wire b) = t b)
    (inside : ∀ r ∈ rows, ∀ w ∈ r.targets, ∃ b, wire b = w) (fresh : Independent rows raw vary)
    (t : B → Bool) :
    phase (eval (compile rows) (vary t)) =
      phase (graph rows raw) * ∏ b, phase (t b && labels wire rows raw b) := by
  induction rows with
  | nil => simp [compile,sum,eval,graph,labels,parity,phase]
  | cons r rs ih =>
    have e := fresh r (List.mem_cons_self ..) t
    have step := target_sign wire r.targets (inside r (List.mem_cons_self ..)) (vary t) (eval r.label raw)
    simp only [read] at step
    have add (b : B) : phase (t b && labels wire (r::rs) raw b) =
        phase (t b && (eval r.label raw && mask wire r.targets b)) * phase (t b && labels wire rs raw b) :=
      sign_and_add ..
    change phase (eval (r.compile ++ compile rs) _) = phase (xor _ (graph rs raw)) * _
    rw [eval_add,sign_add,ih (fun s hs => inside s (List.mem_cons_of_mem _ hs))
      (fun s hs => fresh s (List.mem_cons_of_mem _ hs)),sign_add]
    simp only [Row.compile,eval_mul,eval_add,eval_sum,List.map_map,Function.comp_def,eval_lit,e.1,e.2]
    rw [sign_and_add,step]
    simp only [add,Finset.prod_mul_distrib]
    ring

noncomputable def kernel (out t : B → Bool) :=
  ∏ b, scale * scale * phase (out b && t b)

private theorem orthogonal (x y : Bool) :
    (∑ t : Bool, (scale * scale * phase (x && t)) * phase (t && y)) =
      if x = y then 1 else 0 := by
  cases x <;> cases y <;> norm_num [phase,scale_sq]

/-- Contract all the normalized plus preparations, the compiled phase bank,
and the outgoing Hadamards. The surviving coefficient has the graph phase
alone and all target labels are deterministic. -/
theorem compiled_write [DecidableEq B] (wire : B ↪ A) (rows : List (Row A)) (raw : A → Bool)
    (vary : (B → Bool) → A → Bool) (read : ∀ t b, vary t (wire b) = t b)
    (inside : ∀ r ∈ rows, ∀ w ∈ r.targets, ∃ b, wire b = w) (fresh : Independent rows raw vary)
    (out : B → Bool) :
    (∑ t : B → Bool, kernel out t * phase (eval (compile rows) (vary t))) =
      if out = labels wire rows raw then phase (graph rows raw) else 0 := by
  classical
  simp only [compile_sign wire rows raw vary read inside fresh,kernel]
  conv_lhs =>
    arg 2; ext t
    rw [mul_left_comm,← Finset.prod_mul_distrib]
  rw [← Finset.mul_sum,← Fintype.prod_sum (fun b t =>
    (scale * scale * phase (out b && t)) * phase (t && labels wire rows raw b))]
  simp only [orthogonal,Finset.prod_ite_zero,Finset.mem_univ,true_implies,Finset.prod_const_one]
  by_cases h : out = labels wire rows raw
  · simp [h]
  · simp [h,show ¬∀ b, out b = labels wire rows raw b from fun he => h (funext he)]

end DepthReduction.Junction.Fourier

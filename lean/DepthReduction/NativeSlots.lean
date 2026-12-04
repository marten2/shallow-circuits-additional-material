module

public import DepthReduction.NativeSlotRepetition
public import DepthReduction.CleanCompose

/-! # Native Hadamard boundary for Fourier slots

The parallel native construction realizes the recursive Walsh transform on
arbitrary amplitudes of the complete physical slot register.
-/

@[expose] public section

namespace DepthReduction.Circuit.NativeSlots

def oneH : Program Unit := serial [.H ()]

def hadamards : (k : ℕ) → Program (Wire k)
  | 0 => oneH
  | k+1 => parallel oneH (hadamards k)

theorem hadamards_depth (k : ℕ) : depth (hadamards k) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change depth (parallel oneH (hadamards k)) = 1
    rw [parallel_depth,ih]; rfl

private theorem oneH_run (f : Bool → ℂ) :
    run oneH (fun x => f (x ())) = fun x => Slots.H f (x ()) := by
  funext x
  change Slots.H (fun b => f (Function.update x () b ())) (x ()) = _
  simp

private def delta (b v : Bool) : ℂ := if v = b then 1 else 0

theorem hadamards_exact (k : ℕ) (f : Slots.Word k → ℂ) :
    run (hadamards k) (lift k f) = lift k (Slots.walsh k f) := by
  induction k with
  | zero => exact oneH_run f
  | succ k ih =>
    let head (b : Bool) : Ket Unit := fun x => delta b (x ())
    let part (b : Bool) := lift k (fun w => f (b,w))
    have decomp : lift (k+1) f = tensor (head false) (part false) + tensor (head true) (part true) := by
      funext x
      change f (x (.inl ()), bits k (x ∘ Sum.inr)) =
        delta false (x (.inl ())) * f (false,_) + delta true (x (.inl ())) * f (true,_)
      cases x (.inl ()) <;> simp [delta] <;> rfl
    rw [decomp]
    change run (parallel oneH (hadamards k)) (_ + _) = _
    rw [← linearRun_apply,map_add,linearRun_apply,linearRun_apply,parallel_run,parallel_run]
    rw [show run oneH (head false) = _ from oneH_run (delta false),
      show run oneH (head true) = _ from oneH_run (delta true)]
    dsimp only [part]
    rw [ih,ih]
    funext x
    let b := x (.inl ())
    let w := bits k (x ∘ Sum.inr)
    change Slots.H (delta false) b * Slots.walsh k (fun v => f (false,v)) w +
      Slots.H (delta true) b * Slots.walsh k (fun v => f (true,v)) w =
      Slots.H (fun t => Slots.walsh k (fun v => f (t,v)) w) b
    simp [Slots.H,delta]; ring

open Bank

def positions : (k : ℕ) → List (Wire k)
  | 0 => [()]
  | k+1 => .inl () :: (positions k).map Sum.inr

def parityBank (k : ℕ) : Poly (Wire k) := (positions k).map (fun i => [i])

private theorem eval_heads (xs : List α) (r : α → β) (v : β → Bool) :
    eval (xs.map (fun i => [r i])) v = eval (xs.map (fun i => [i])) (v ∘ r) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,eval,List.foldr_cons] at *; rw [ih]; rfl

theorem parityBank_eval (k : ℕ) (x : Wire k → Bool) :
    eval (parityBank k) x = Slots.parity k (bits k x) := by
  induction k with
  | zero => exact eval_lit () (show Unit → Bool from x)
  | succ k ih =>
    let xx : Unit ⊕ Wire k → Bool := x
    change @eval (Unit ⊕ Wire k) ([[Sum.inl ()]] ++ (((positions k).map Sum.inr).map (fun i => [i]))) xx = _
    rw [eval_add,show eval [[Sum.inl ()]] xx = xx (.inl ()) from eval_lit ..]
    simp only [List.map_map,Function.comp_def]
    rw [eval_heads (positions k) Sum.inr xx]
    exact congrArg (xor (x (.inl ()))) (ih _)

def constBank {A : Type} (b : Bool) : Poly A := if b then [[]] else []

def earlyBank (k : ℕ) (g : Bool → Bool) : Poly (Wire k) :=
  constBank (g false) ++ (if g false = g true then [] else parityBank k)

theorem earlyBank_eval (k : ℕ) (g : Bool → Bool) (x : Wire k → Bool) :
    eval (earlyBank k g) x = g (Slots.parity k (bits k x)) := by
  have c (b) : eval (constBank b) x = b := by cases b <;> rfl
  rw [earlyBank,eval_add,c]
  have empty : eval [] x = false := rfl
  by_cases same : g false = g true
  · rw [ite_eq_left same,empty,Bool.xor_false]
    cases Slots.parity k (bits k x)
    · rfl
    · exact same
  · rw [ite_eq_right same,parityBank_eval]
    cases Slots.parity k (bits k x) <;>
      cases a : g false <;> cases b : g true <;> simp_all

theorem earlyBank_degree (k : ℕ) (g : Bool → Bool) : degreeLE (earlyBank k g) 1 := by
  have c (b : Bool) : degreeLE (constBank (A := Wire k) b) 0 := by cases b <;> simp [constBank,degreeLE]
  apply degree_add (degree_mono (c _) (by decide))
  split
  · simp [degreeLE]
  · intro t ht
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
    exact Nat.le_refl 1

private theorem positions_length (k : ℕ) : (positions k).length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (Sum.inl () :: (positions k).map (Sum.inr (α := Unit))).length = _
    rw [List.length_cons,List.length_map,ih]

theorem earlyBank_length (k : ℕ) (g : Bool → Bool) : (earlyBank k g).length ≤ k+2 := by
  have h : (parityBank k).length = k+1 := by simp [parityBank,positions_length]
  cases h₀ : g false <;> cases h₁ : g true <;> simp [earlyBank,constBank,h₀,h₁,h]

abbrev Work (k : ℕ) (g : Bool → Bool) (q : Poly (Wire k)) :=
  NativeBank.Work (earlyBank k g) ⊕ NativeBank.Work q

noncomputable def junction (k : ℕ) (g : Bool → Bool) (q : Poly (Wire k)) :
    Program (Wire k ⊕ Work k g q) :=
  onSharedData (NativeBank.compile (earlyBank k g) ++ parallel (hadamards k) []) (NativeBank.compile q)

/-- The native junction applies the early sign to the slot parity, takes the
Hadamard boundary and applies the late sign to the individual slots. -/
theorem junction_exact (k : ℕ) (g : Bool → Bool) (q : Poly (Wire k)) (f : Bool → ℂ) :
    run (junction k g q) (cleanInput (lift k (Slots.encode k f))) =
      cleanInput (lift k (Slots.repeatBit k (Slots.diagonal
        (fun b => eval q ((bits k).symm (Slots.copies k b))) (Slots.H (Slots.diagonal g f))))) := by
  let h := fun w => eval q ((bits k).symm w)
  have pre (φ : Ket (Wire k)) : run (NativeBank.compile (earlyBank k g) ++
      parallel (hadamards k) []) (cleanInput φ) =
      cleanInput (run (hadamards k) (NativeBank.action (earlyBank k g) φ)) := by
    rw [run_append,NativeBank.compile_exact,logical_action]
  rw [junction,onSharedData_exact _ _ _ _ pre (NativeBank.compile_exact q)]
  have early : NativeBank.action (earlyBank k g) (lift k (Slots.encode k f)) =
      lift k (Slots.diagonal (g ∘ Slots.parity k) (Slots.encode k f)) := by
    funext x; simp only [NativeBank.action,earlyBank_eval]; rfl
  rw [early,hadamards_exact]
  have late (φ : Slots.Word k → ℂ) : NativeBank.action q (lift k φ) = lift k (Slots.diagonal h φ) := by
    funext x; simp [NativeBank.action,lift,Slots.diagonal,h]
  rw [late,Slots.slot_identity]
  rfl

theorem junction_depth (k : ℕ) (g : Bool → Bool) (q : Poly (Wire k)) (hq : degreeLE q d) :
    depth (junction k g q) ≤ 74*d+99 := by
  rw [junction,onSharedData_depth]
  have hp := NativeBank.compile_depth _ _ (earlyBank_degree k g)
  have hq' := NativeBank.compile_depth _ _ hq
  have hh := parallel_depth (hadamards k) ([] : Program (NativeBank.Work (earlyBank k g)))
  rw [hadamards_depth] at hh
  simp only [depth,List.length_append,List.length_nil,Nat.max_zero] at *
  omega

/-- H on the live bit, one fanout, and a single simultaneous Hadamard layer. -/
def encode (k : ℕ) : Program (Wire k) := repetition k ++ hadamards k

theorem encode_exact (k : ℕ) (f : Bool → ℂ) :
    run (encode k) (input k f) = lift k (Slots.encode k f) := by
  rw [encode,run_append,repetition_exact,hadamards_exact]; rfl

theorem encode_depth (k : ℕ) : depth (encode k) = 3 := by
  have hh := hadamards_depth k
  have h := repetition_depth k
  simp only [encode,depth,List.length_append] at *
  omega

/-- A native input-to-output contraction, including preparation and clean
workspace for both compiled signs. -/
theorem encode_junction (k : ℕ) (g : Bool → Bool) (q : Poly (Wire k)) (f : Bool → ℂ) :
    run (parallel (encode k) [] ++ junction k g q) (cleanInput (input k f)) =
      cleanInput (lift k (Slots.repeatBit k (Slots.diagonal
        (fun b => eval q ((bits k).symm (Slots.copies k b))) (Slots.H (Slots.diagonal g f))))) := by
  rw [run_append,logical_action,encode_exact,junction_exact]

theorem encode_junction_resources (k : ℕ) (g : Bool → Bool) (q : Poly (Wire k)) (hq : degreeLE q d) :
    depth (parallel (encode k) [] ++ junction k g q) ≤ 74*d+102 ∧
      Fintype.card (Wire k ⊕ Work k g q) ≤ (k+1) + (k+2)*3 + q.length*(2*d+1) := by
  constructor
  · have dep := junction_depth k g q hq
    have prep := parallel_depth (encode k) ([] : Program (Work k g q))
    rw [encode_depth] at prep
    simp only [depth,List.length_append,List.length_nil,Nat.max_zero] at *
    omega
  · rw [Fintype.card_sum,wire_card]
    change _ + Fintype.card (NativeBank.Work (earlyBank k g) ⊕ NativeBank.Work q) ≤ _
    rw [Fintype.card_sum,← Nat.add_assoc]
    apply Nat.add_le_add _ (NativeBank.work_width q _ hq)
    exact Nat.add_le_add_left ((NativeBank.work_width _ _ (earlyBank_degree k g)).trans
      (Nat.mul_le_mul_right _ (earlyBank_length k g))) _

end DepthReduction.Circuit.NativeSlots

module

public import DepthReduction.Uniform.TerminalMergeVirtualLocal

/-! # Eliminate a fixed local virtual-read boundary -/

@[expose] public section

namespace DepthReduction.Uniform.VirtualOperand.Local.Routine

variable {cap : ℕ} {In Out Context : Type}

/-- Inline a local tape reader. The fixed context is represented by its
layout, and is shared by the outer and inner phases. The inner runner
uses the actual original input, so it may suspend on its own reads. -/
def handle (enough : 2 ≤ cap) (outer : Routine cap In Out) (c : Layout cap Context)
    (inner : Routine cap (Fin cap × Context) (Fin cap)) :
    Routine cap (In × Fin cap × Context) Out where
  State := (outer.State ⊕ (outer.State × inner.State)) × Fin cap × Context
  layout := .prod (.sum enough outer.layout (.prod outer.layout inner.layout)) (.prod .word c)
  start x := (.inl (outer.start x.1),x.2)
  step
    | (.inl s,len,ctx) => match outer.step s with
      | .done v => .done v
      | .internal s' => .internal (.inl s',len,ctx)
      | .read i resume => if i.val < len.val then
          .internal (.inr (resume,inner.start (i,ctx)),len,ctx)
        else .internal (.inl (outer.answer resume false),len,ctx)
    | (.inr (resume,s),len,ctx) => match inner.step s with
      | .done v => .internal (.inl (outer.answer resume (v.val.testBit 0)),len,ctx)
      | .internal s' => .internal (.inr (resume,s'),len,ctx)
      | .read i next => .read i (.inr (resume,next),len,ctx)
  answer s b := (s.1.map id (fun x => (x.1,inner.answer x.2 b)),s.2)

private theorem handle_inner (enough : 2 ≤ cap) (outer : Routine cap In Out) (c : Layout cap Context)
    (inner : Routine cap (Fin cap × Context) (Fin cap)) (t : Input) (len : Fin cap) (ctx : Context)
    (resume : outer.State) {s : inner.State} {b : Fin cap} {v : Out} (run : inner.Runs t s b)
    (tail : (handle enough outer c inner).Runs t (.inl (outer.answer resume (b.val.testBit 0)),len,ctx) v) :
    (handle enough outer c inner).Runs t (.inr (resume,s),len,ctx) v := by
  induction run with
  | done h => exact .internal (by simp [handle,h]) tail
  | internal h _ ih => exact .internal (by simp [handle,h]) (ih tail)
  | @read s i a value h _ ih =>
    exact Runs.read (p := handle enough outer c inner) (i := i) (a := (Sum.inr (resume,a),len,ctx))
      (by simp [handle,h]) (ih tail)

/-- The resulting routine runs against the original input. The supplied
pure virtual tape is solely a semantic witness in this proof. -/
theorem handle_runs (enough : 2 ≤ cap) (outer : Routine cap In Out) (c : Layout cap Context)
    (inner : Routine cap (Fin cap × Context) (Fin cap)) (t virtual : Input) (len : Fin cap) (ctx : Context)
    (lengthCorrect : len.val = virtual.length)
    (bitCorrect : ∀ i : Fin cap, i.val < len.val → ∃ b : Fin cap,
      inner.Runs t (inner.start (i,ctx)) b ∧ b.val.testBit 0 = virtual.read i.val)
    {s : outer.State} {v : Out} (run : outer.Runs virtual s v) :
    (handle enough outer c inner).Runs t (.inl s,len,ctx) v := by
  induction run with
  | done h => exact .done (by simp [handle,h])
  | internal h _ ih => exact .internal (by simp [handle,h]) ih
  | @read s i resume value h _ ih =>
    by_cases inRange : i.val < len.val
    · obtain ⟨b,hb,eq⟩ := bitCorrect i inRange
      have tail : (handle enough outer c inner).Runs t (.inl (outer.answer resume (b.val.testBit 0)),len,ctx) value := by
        rw [eq]; exact ih
      exact .internal (by simp [handle,h,inRange]) (handle_inner enough outer c inner t len ctx resume hb tail)
    · have off : virtual.read i.val = false := by simp [Input.read,← lengthCorrect,inRange]
      rw [off] at ih
      exact .internal (by simp [handle,h,inRange]) ih

end DepthReduction.Uniform.VirtualOperand.Local.Routine

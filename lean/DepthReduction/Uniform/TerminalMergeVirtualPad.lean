module

public import DepthReduction.Uniform.TerminalMergeVirtualOperand

/-! # Common register slots for a family of fixed local routines -/

@[expose] public section

namespace DepthReduction.Uniform.VirtualOperand

variable {small large cap : ℕ}

def padRegisters (enough : 2 ≤ cap) (r : Registers small cap) : Registers large cap := fun i =>
  if live : i.val < small then r ⟨i.val,live⟩ else zeroWord enough

def cropRegisters (fits : small ≤ large) (r : Registers large cap) : Registers small cap := fun i =>
  r ⟨i.val,i.isLt.trans_le fits⟩

@[simp] theorem crop_padRegisters (enough : 2 ≤ cap) (fits : small ≤ large) (r : Registers small cap) :
    cropRegisters fits (padRegisters enough r) = r := by
  funext i
  simp [cropRegisters,padRegisters,i.isLt]

/-- The selected runner uses a prefix of the common word packet.
Additional slots are issued and returned as zero words. -/
def LocalMachine.pad (m : LocalMachine small cap) (enough : 2 ≤ cap) (fits : small ≤ large) : LocalMachine large cap where
  start n r := padRegisters enough (m.start n r)
  step s := match m.step (cropRegisters fits s) with
    | .done v => .done v
    | .internal u => .internal (padRegisters enough u)
    | .read i u => .read i (padRegisters enough u)
  answer s b := padRegisters enough (m.answer (cropRegisters fits s) b)

theorem LocalRuns.pad (m : LocalMachine small cap) (enough : 2 ≤ cap) (fits : small ≤ large) (t : Input)
    {s : Registers small cap} {v : Fin cap} (run : LocalRuns m t s v) :
    LocalRuns (m.pad enough fits) t (padRegisters enough s) v := by
  induction run with
  | done h => exact .done (by simp [LocalMachine.pad,h])
  | internal h _ ih => exact .internal (by simp [LocalMachine.pad,h]) ih
  | @read s i r v h _ ih =>
    refine LocalRuns.read (i := i) (resume := padRegisters enough r) (by simp [LocalMachine.pad,h]) ?_
    simpa [LocalMachine.pad] using ih

theorem LocalMachine.pad_realizes (m : LocalMachine small cap) (enough : 2 ≤ cap) (fits : small ≤ large)
    (emit : Transducer) (supports : Input → Prop) (h : m.Realizes emit supports) :
    (m.pad enough fits).Realizes emit supports := by
  intro t len r exactLen supported valueFits inside
  obtain ⟨v,run,eq⟩ := h t len r exactLen supported valueFits inside
  exact ⟨v,run.pad m enough fits t,eq⟩

end DepthReduction.Uniform.VirtualOperand

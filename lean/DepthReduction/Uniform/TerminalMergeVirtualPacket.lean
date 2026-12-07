module

public import DepthReduction.Uniform.TerminalMergeVirtualOperand

/-! # The counted packet uniquely stores each virtual stack state -/

@[expose] public section

namespace DepthReduction.Uniform.VirtualOperand

variable {slots cap rounds : ℕ}

theorem State.encode_injective (enough : 2 ≤ cap) :
    Function.Injective (fun c : Lengths cap rounds × State slots cap rounds => c.2.encode enough c.1) := by
  intro a b eq
  rcases a with ⟨cl,l⟩
  rcases b with ⟨cr,r⟩
  have cache : cl = cr := by
    funext j
    exact encodeWord_injective (congrArg (fun p : Packet slots cap rounds => p.lengths j) eq)
  have level : l.level = r.level := by
    simpa only [State.encode,encodeWord_toNat,Fin.val_mk] using congrArg (fun p : Packet slots cap rounds => p.level.toNat) eq
  have savedLen : l.saved.length = r.saved.length := by
    simpa only [State.encode,encodeWord_toNat,Fin.val_mk] using congrArg (fun p : Packet slots cap rounds => p.stackLength.toNat) eq
  have saved : l.saved = r.saved := by
    apply List.ext_getElem savedLen
    intro j lj rj
    funext i
    let index : Fin rounds := ⟨j,lj.trans_le l.saved_le⟩
    have here := congrArg (fun p : Packet slots cap rounds => p.stack index i) eq
    apply encodeWord_injective
    simpa only [State.encode,index,Fin.val_mk,List.getElem?_eq_getElem lj,List.getElem?_eq_getElem rj,Option.getD_some] using here
  have tags := congrArg (fun p : Packet slots cap rounds => p.taskTag) eq
  have word := congrArg (fun p : Packet slots cap rounds => p.payload) eq
  have active (i : Fin slots) := congrArg (fun p : Packet slots cap rounds => p.active i) eq
  have task : l.task = r.task := by
    rcases ll : l.task with (a|a|a) <;> rcases rr : r.task with (b|b|b)
    all_goals try cases a
    all_goals try cases b
    all_goals simp only [State.encode,ll,rr] at tags word active
    all_goals first
      | rfl
      | contradiction
      | exact congrArg Task.answered (encodeWord_injective word)
      | exact congrArg (fun v => Task.request (.bit v)) (encodeWord_injective word)
      | exact congrArg Task.local (funext fun i => encodeWord_injective (active i))
  exact Prod.ext cache (by cases l; cases r; simp_all)

end DepthReduction.Uniform.VirtualOperand

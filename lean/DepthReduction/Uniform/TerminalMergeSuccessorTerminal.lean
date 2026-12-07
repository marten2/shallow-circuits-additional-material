module

public import DepthReduction.Uniform.TerminalMergeSuccessorActive
public import DepthReduction.Uniform.TerminalMergeCompactSuccessor
public import DepthReduction.Uniform.TerminalMergeBase

/-! # The constant-depth terminal child of a raw parent merge -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain CircuitCode Manuscript Merge Paper.Composition TerminalInput
  TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten TerminalOrdinaryElimination
  TerminalCompose TerminalNamedCut TerminalRetainedChain

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- Compile only the active wires of the actual compact successor. Its old
physical spectators are left idle by the subsequent relocation. -/
@[no_expose] def rawSuccessorTerminal (bound : ℕ) : Transducer :=
  (rawNativeTerminal exteriorOldCount).comp (rawCompactMergeSuccessor bound)

/-- The actual successor tape, with its source-derived compact names, emits
a clean active-only terminal circuit when its length has reached the base case. -/
theorem rawSuccessorTerminal_exact (bound : ℕ) (s : RoundState)
    (name : s.chain.Name → ℕ) (inj : Function.Injective name) (cuts : List (List ℕ))
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (symbolic : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun a : s.chain.Register => name a.val))))))
    (base : (Elim.elimChain (factorChildChain (factorExpandedBanks h))).banks.length ≤ 4) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let c := Elim.elimChain (factorChildChain (factorExpandedBanks h))
    let m := (activeNames c).length
    ∃ (d : ℕ) (P : Program (Fin (m+d))),
      (rawSuccessorTerminal bound).output t = Input.ofList (encode P).bits ∧
      read ((rawSuccessorTerminal bound).output t).toList = some ⟨m+d,P⟩ ∧
      depth P ≤ 4*bankDepthBound ∧
      ∀ ψ : Ket c.Register,
        let room := Nat.le_add_right m d
        run P (cleanPrefix room (relabel (activeDepthLayout c) ψ)) =
          cleanPrefix room (relabel (activeDepthLayout c) (execute c.steps ψ)) := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let c := Elim.elimChain (factorChildChain (factorExpandedBanks h))
  let m := (activeNames c).length
  let nameC := compactMergeName c (eliminatedName (factorPositionCode (fun a : s.chain.Register => name a.val)))
  let input := mergeTape (encodedCuts c nameC) (encodedBanks c nameC)
  obtain ⟨compact,_,hd,_,degree,injC,_⟩ := rawCompactMergeSuccessor_output bound s name inj cuts h symbolic
  have bounded : c.Bounded := ⟨base,fun p hp term ht => (degree p hp term ht).trans (by decide : 10 ≤ 12)⟩
  let v : Register := ⟨PEmpty,inferInstance,inferInstance⟩
  let a : RoundState := ⟨c,v⟩
  let num : v.Wire ≃ Fin (Fintype.card v.Wire) := Fintype.equivFin _
  let e := retainedLayout c v num
  let ss := orderedRetainedSteps c v num
  let d := privateWidth ss
  let P := terminalChainProgram ss
  have width : exteriorOldCount.eval input 0 = (activeNames a.chain).length+Fintype.card a.spectators.Wire := by
    change exteriorOldCount.eval input 0 = m + 0
    rw [Nat.add_zero]
    exact exteriorOldCount_eval c nameC injC _
  obtain ⟨decoded,dep,act⟩ := rawNativeTerminal_read exteriorOldCount a nameC injC hd bounded width
  have bytes : (rawSuccessorTerminal bound).output t = Input.ofList (encode P).bits := by
    rw [rawSuccessorTerminal,Transducer.comp_output,show (rawCompactMergeSuccessor bound).output t = input from compact]
    exact rawNativeTerminal_output exteriorOldCount a nameC injC hd bounded width
  refine ⟨d,P,bytes,?_,dep,?_⟩
  · rw [bytes,Input.toList_ofList,read_encode_bits]
    rfl
  · intro ψ
    let lifted (φ : Ket c.Register) : Ket a.old.Wire := fun x => φ (x ∘ Sum.inl)
    have shape (φ : Ket c.Register) : relabel e (lifted φ) = relabel (activeDepthLayout c) φ := by
      funext x
      change φ ((x ∘ e) ∘ Sum.inl) = φ (x ∘ activeDepthLayout c)
      rfl
    have noSpectators : execute a.steps (lifted ψ) = lifted (execute c.steps ψ) := by
      funext x
      let a₀ := x ∘ Sum.inl
      let z : v.Wire → Bool := fun u => nomatch u
      have split : Sum.elim a₀ z = x := by
        funext q
        cases q with
        | inl v => rfl
        | inr v => exact nomatch v
      have eq := congrFun (retained_slices v c.steps (lifted ψ) z) a₀
      rw [split] at eq
      change execute a.steps (lifted ψ) x = _ at eq
      have clear : (fun y => lifted ψ (Sum.elim y z)) = ψ := by funext y; rfl
      rw [clear] at eq
      exact eq
    have active := act (lifted ψ)
    change run P (cleanPrefix (Nat.le_add_right m d) (relabel e (lifted ψ))) =
      cleanPrefix (Nat.le_add_right m d) (relabel e (execute a.steps (lifted ψ))) at active
    rw [noSpectators,shape,shape] at active
    exact active

theorem rawSuccessorTerminal_workspace (bound : ℕ) :
    ∃ C, ∀ n, (rawSuccessorTerminal bound).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawSuccessorTerminal bound).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver

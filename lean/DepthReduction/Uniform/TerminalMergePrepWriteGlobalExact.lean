module

public import DepthReduction.Uniform.TerminalMergePrepWriteGlobalAction
public import DepthReduction.Uniform.TerminalMergePrepWriteGlobalModel

/-! # Exact global XOR action of the source-numbered writer -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalCompose TerminalOrigins HadamardFusion

noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem globalWriteRows_quadratic (c : ActiveChain) (b : GlobalWriteOut c)
    (t : List (GlobalWriteIn c)) (mem : t ∈ globalWriteRows c b) : t.length = 2 := by
  obtain ⟨xs,inRow,rfl⟩ := List.mem_map.mp mem
  rw [List.length_map]
  let P := pairData c b.1
  let occurrence : List (P.KinW ⊕ P.RecT) := xs.map Sum.inl ++ [.inr b.2]
  have present : occurrence ∈ CoherentWrite.polynomial P.uFRows [b.2] := by
    simp only [CoherentWrite.polynomial,Bank.sum,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,
      List.append_nil,CoherentWrite.row]
    exact List.mem_map.mpr ⟨xs,inRow,rfl⟩
  have length3 := prepWritePolynomial_cubic P [b.2] occurrence present
  simp only [occurrence,List.length_append,List.length_map,List.length_cons,List.length_nil,Nat.zero_add] at length3
  omega

set_option maxHeartbeats 650000 in
theorem numberedPrepWriteSandwich_global (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (cubic : Poly (Pos s.chain)) (numbered : Poly (Fin (prepWritePrefix s h rows)))
    (perm : cubic.Perm (actualPrepWriteBank s.chain))
    (numbers : numbered.map (List.map Fin.val) =
      cubic.map (List.map (fun x => (alignedPrepAmbient s h rows order old inj (wl x)).val)))
    (ψ : Ket (Fin (prepWritePrefix s h rows))) :
    let n := prepWritePrefix s h rows
    let targets := (numbered.map (List.map Fin.val)).map fun r => r[2]?.getD 0
    let lay := (Equiv.sumCongr (Equiv.refl (Fin n)) (bankNumbering numbered)).trans finSumFinEquiv
    let gate := sortedBoundary (fun j : Fin (n+(bankSlots numbered).length) => decide (j.val ∈ targets))
    let e := globalWriteNumbering s h rows order old inj
    run ([gate] ++ terminalBankProgram numbered ++ [gate]) (relabel lay (cleanInput ψ)) =
      relabel lay (cleanInput (fun x => ψ (glue e
        (CoherentWrite.move (CoherentWrite.values (globalWriteRows s.chain)) CoherentWrite.controls (x ∘ e)) x))) := by
  let n := prepWritePrefix s h rows
  let targets := (numbered.map (List.map Fin.val)).map fun r => r[2]?.getD 0
  let lay := (Equiv.sumCongr (Equiv.refl (Fin n)) (bankNumbering numbered)).trans finSumFinEquiv
  let small := sortedBoundary (fun j : Fin n => decide (j.val ∈ targets))
  let gate := sortedBoundary (fun j : Fin (n+(bankSlots numbered).length) => decide (j.val ∈ targets))
  let e := globalWriteNumbering s h rows order old inj
  have third (term : List (Fin n)) (live : term ∈ numbered) : term.length = 3 := by
    have place : term.map Fin.val ∈ numbered.map (List.map Fin.val) := List.mem_map.mpr ⟨term,live,rfl⟩
    rw [numbers] at place
    obtain ⟨v,hv,same⟩ := List.mem_map.mp place
    have length := congrArg List.length same
    simpa only [List.length_map,actualPrepWriteBank_cubic _ _ (perm.mem_iff.mp hv)] using length.symm
  have within : ∀ i ∈ targets, i < n := by
    intro i hi
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    have length : 2 < p.length := by rw [third p hp]; decide
    rw [List.getElem?_eq_getElem (by simp only [List.length_map]; exact length),
      Option.getD_some,List.getElem_map]
    exact (p[2]).isLt
  have placed := numberedPrepWriteBank_perm_global s h rows order old inj cubic numbered perm numbers
  have action := numberedCoherentWrite_action (globalWriteRows s.chain) e (globalWriteRows_quadratic s.chain)
    numbered placed ψ
  change run ([gate] ++ terminalBankProgram numbered ++ [gate]) (relabel lay (cleanInput ψ)) = _
  rw [prepWriteSandwich_action numbered targets within]
  exact congrArg (fun v => relabel lay (cleanInput v)) action

end

end DepthReduction.Uniform.TerminalMergeReceiver

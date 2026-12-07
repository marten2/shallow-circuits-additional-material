module

public import DepthReduction.Uniform.TerminalMergeSuccessorAction

/-! # Elimination cleanup with an independent child transcript

The child returns the eliminated logical state, its fixed transcript, and
zero private workspace. Parent exterior gates leave the transcript alone.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain Manuscript Merge Manuscript.Pair Paper.Composition TerminalInput

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- Internally separate the transcript suffix from the clean padding of the
ordinary frame. The numerical coordinates of ordinary gates do not change. -/
def withTranscript {n r : ℕ} (ψ : Ket (Fin n)) (η : Ket (Fin r)) : Ket (Fin (n+r)) :=
  relabel finSumFinEquiv (tensor ψ η)

theorem run_withTranscript {n r : ℕ} (p : Program (Fin n)) (ψ : Ket (Fin n)) (η : Ket (Fin r)) :
    run (p.map (Layer.rename (Fin.castLEEmb (Nat.le_add_right n r)))) (withTranscript ψ η) =
      withTranscript (run p ψ) η := by
  let e : Fin n ⊕ Fin r ≃ Fin (n+r) := finSumFinEquiv
  have move := rename_run e (parallel p ([] : Program (Fin r))) (tensor ψ η)
  rw [parallel_run,run_nil,Pair.parallel_nil_eq,Pair.map_rename_rename] at move
  have same : (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin r).trans e.toEmbedding =
      Fin.castLEEmb (Nat.le_add_right n r) := Function.Embedding.ext (fun _ => rfl)
  rw [same] at move
  exact move

/-- The copy fanout and its uncomputation act on the predecessor frame.
A factored transcript returned by the middle stays on disjoint coordinates,
while both the eliminated copies and the child's private padding go to zero. -/
theorem successorMiddle_records {a : RoundState} {n k N r : ℕ} (e : a.old.Wire ≃ Fin n)
    (copies : Elim.roCopies a.chain ≃ Fin k) (fits : n+k ≤ N) (P : Program (Fin (N+r)))
    (init records : Ket (Fin r))
    (act : ∀ ξ : Ket (Elim.elimEmitter.advance a).old.Wire,
      run P (withTranscript (cleanPrefix fits (relabel (successorLayout e copies) ξ)) init) =
        withTranscript (cleanPrefix fits (relabel (successorLayout e copies)
          (execute (Elim.elimEmitter.advance a).steps ξ))) records)
    (ψ : Ket a.old.Wire) :
    let lift := Fin.castLEEmb (fits.trans (Nat.le_add_right N r))
    let framed := (successorEnter e copies).map (Layer.rename lift) ++ P ++
      (successorLeave e copies).map (Layer.rename lift)
    let room := (Nat.le_add_right n k).trans fits
    run framed (withTranscript (cleanPrefix room (relabel e ψ)) init) =
      withTranscript (cleanPrefix room (relabel e (execute a.steps ψ))) records := by
  let E := successorFrame e copies
  let L : (Elim.elimEmitter.advance a).old.Wire ≃ Elim.NW a := Elim.elimEmitter.layout a
  let lift := Fin.castLEEmb fits
  let ext := Fin.castLEEmb (Nat.le_add_right N r)
  let start := tensor ψ (NativeBank.basis fun _ : Elim.roCopies a.chain => false)
  have shape (φ : Ket (Elim.NW a)) :
      relabel (successorLayout e copies) (relabel L.symm φ) = relabel E φ := by
    funext x
    change φ (x ∘ E ∘ L ∘ L.symm) = φ (x ∘ E)
    congr 1
    funext w
    simp [Function.comp_def]
  have middle (φ : Ket (Elim.NW a)) :
      run P (withTranscript (cleanPrefix fits (relabel E φ)) init) =
        withTranscript (cleanPrefix fits (relabel E (execute (Elim.namedN a) φ))) records := by
    have renamed := rename_execute L (Elim.elimEmitter.advance a).steps (relabel L.symm φ)
    rw [Kernels.relabel_relabel_symm L] at renamed
    have chart : relabel (successorLayout e copies)
        (execute (Elim.elimEmitter.advance a).steps (relabel L.symm φ)) =
          relabel E (execute (Elim.namedN a) φ) := by
      change relabel E (relabel L (execute (Elim.elimEmitter.advance a).steps (relabel L.symm φ))) = _
      rw [← renamed]
      rfl
    have step := act (relabel L.symm φ)
    rw [shape φ,chart] at step
    exact step
  have placed (q : Program (Fin (n+k))) :
      (q.map (Layer.rename lift)).map (Layer.rename ext) =
        q.map (Layer.rename (Fin.castLEEmb (fits.trans (Nat.le_add_right N r)))) := by
    rw [Pair.map_rename_rename]
    congr 1
  change run ((successorEnter e copies).map (Layer.rename (Fin.castLEEmb (fits.trans (Nat.le_add_right N r)))) ++
    P ++ (successorLeave e copies).map (Layer.rename (Fin.castLEEmb (fits.trans (Nat.le_add_right N r)))))
    (withTranscript (cleanPrefix ((Nat.le_add_right n k).trans fits) (relabel e ψ)) init) = _
  rw [← placed,← placed,← cleanPrefix_trans (Nat.le_add_right n k) fits (relabel e ψ),
    ← successorFrame_zero e copies ψ]
  rw [run_append,run_append,run_withTranscript,prefixCircuit_logical,successorEnter,show
    run [(Elim.fanL a).rename E.toEmbedding] (relabel E start) =
      relabel E (run [Elim.fanL a] start) from rename_run E [Elim.fanL a] start]
  rw [middle,run_withTranscript,prefixCircuit_logical,successorLeave,show ∀ φ : Ket (Elim.NW a),
    run [(Elim.hCopiesN a).rename E.toEmbedding,(Elim.fanL a).rename E.toEmbedding] (relabel E φ) =
      relabel E (run [Elim.hCopiesN a,Elim.fanL a] φ) from
        fun φ => rename_run E [Elim.hCopiesN a,Elim.fanL a] φ]
  change withTranscript (cleanPrefix fits (relabel E (run [Elim.hCopiesN a,Elim.fanL a]
    (execute (Elim.namedN a) (run [Elim.fanL a] start))))) records = _
  rw [show start = tensor ψ (NativeBank.basis fun _ : Elim.roCopies a.chain => false) from rfl,
    successorElimination_exact,successorFrame_zero,cleanPrefix_trans]

/-- Apply copy cleanup directly on the parent's numerical extraction chart,
preserving arbitrary parent input and independently retained child records. -/
theorem factorSuccessorMiddle_records (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    {k N r : ℕ} (copies : Elim.roCopies (factorChildChain rows) ≃ Fin k)
    (fits : CanonicalMergeOldWidth s+k ≤ N) (P : Program (Fin (N+r)))
    (init records : Ket (Fin r))
    (act : ∀ ξ : Ket (Elim.elimEmitter.advance (factorChildState s rows)).old.Wire,
      let e := successorLayout (a := factorChildState s rows) (factorMiddleLayout s h rows order old inj) copies
      run P (withTranscript (cleanPrefix fits (relabel e ξ)) init) = withTranscript (cleanPrefix fits
        (relabel e (execute (Elim.elimEmitter.advance (factorChildState s rows)).steps ξ))) records)
    (ψ : Ket (Wl s.chain s.spectators.Wire)) :
    let a := factorChildState s rows
    let e := factorMiddleLayout s h rows order old inj
    let ext := extractionAmbient s h rows order old inj
    let lift := Fin.castLEEmb (fits.trans (Nat.le_add_right N r))
    let framed := (successorEnter (a := a) e copies).map (Layer.rename lift) ++ P ++
      (successorLeave (a := a) e copies).map (Layer.rename lift)
    let room := (Nat.le_add_right (CanonicalMergeOldWidth s) k).trans fits
    run framed (withTranscript (cleanPrefix room (relabel ext ψ)) init) =
      withTranscript (cleanPrefix room
        (relabel ext (execute (W := Wl s.chain s.spectators.Wire) (mergeEmitter.namedSteps s) ψ))) records := by
  let a := factorChildState s rows
  let e : a.old.Wire ≃ Fin (CanonicalMergeOldWidth s) := factorMiddleLayout s h rows order old inj
  let ext := extractionAmbient s h rows order old inj
  let ξ := relabel e.symm (relabel ext ψ)
  have result := successorMiddle_records (a := a) e copies fits P init records act ξ
  have cancel : relabel e ξ = relabel ext ψ := Kernels.relabel_relabel_symm e _
  have move := rename_execute e a.steps ξ
  rw [cancel] at move
  change execute (((factorChildChain rows).steps.map (retain (mergeEmitter.advance s).spectators)).map
    (renameStep e)) (relabel ext ψ) = relabel e (execute a.steps ξ) at move
  rw [factorMiddleLayout_execute s h rows order old inj ψ] at move
  rw [cancel,← move] at result
  exact result

end

end DepthReduction.Uniform.TerminalMergeReceiver

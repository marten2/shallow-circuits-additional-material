module

public import DepthReduction.Uniform.TerminalMergeSuccessor
public import DepthReduction.Uniform.TerminalMergePrefixJoin

/-! # Exact placement of the eliminated successor inside the parent middle -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain Manuscript Merge Paper.Composition TerminalInput

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
attribute [local instance] Merge.decRes

/-- The factor-coded child keeps every spectator of the original next round. -/
def factorChildState (s : RoundState) (rows : List (Poly (Pos s.chain))) : RoundState :=
  ⟨factorChildChain rows,(mergeEmitter.advance s).spectators⟩

/-- The read-only eliminated chart extends an arbitrary numerical parent
chart by a numbered suffix for the elimination copies. -/
def successorFrame {a : RoundState} {n k : ℕ} (e : a.old.Wire ≃ Fin n)
    (copies : Elim.roCopies a.chain ≃ Fin k) : Elim.NW a ≃ Fin (n+k) :=
  (Equiv.sumCongr e copies).trans finSumFinEquiv

/-- The register used by the successor raw operand, on the same physical
coordinates as the fanout and Hadamards. -/
def successorLayout {a : RoundState} {n k : ℕ} (e : a.old.Wire ≃ Fin n)
    (copies : Elim.roCopies a.chain ≃ Fin k) :
    (Elim.elimEmitter.advance a).old.Wire ≃ Fin (n+k) :=
  (Elim.elimEmitter.layout a).trans (successorFrame e copies)

/-- The initial fanout on the numerical frame. -/
def successorEnter {a : RoundState} {n k : ℕ} (e : a.old.Wire ≃ Fin n)
    (copies : Elim.roCopies a.chain ≃ Fin k) : Program (Fin (n+k)) :=
  [((Elim.fanL a).rename (successorFrame e copies).toEmbedding)]

/-- Undo the per-bank Hadamards, then erase the elimination copies. -/
def successorLeave {a : RoundState} {n k : ℕ} (e : a.old.Wire ≃ Fin n)
    (copies : Elim.roCopies a.chain ≃ Fin k) : Program (Fin (n+k)) :=
  [(Elim.hCopiesN a).rename (successorFrame e copies).toEmbedding,
    (Elim.fanL a).rename (successorFrame e copies).toEmbedding]

theorem successorFrame_old {a : RoundState} {n k : ℕ} (e : a.old.Wire ≃ Fin n)
    (copies : Elim.roCopies a.chain ≃ Fin k) (w : a.old.Wire) :
    (successorFrame e copies (.inl w)).val = (e w).val := rfl

theorem successorFrame_copy {a : RoundState} {n k : ℕ} (e : a.old.Wire ≃ Fin n)
    (copies : Elim.roCopies a.chain ≃ Fin k) (w : Elim.roCopies a.chain) :
    (successorFrame e copies (.inr w)).val = n+(copies w).val := rfl

/-- The manuscript elimination identity on every ket, including inputs
entangled with the retained spectators of the parent. -/
theorem successorElimination_exact (a : RoundState) (ψ : Ket a.old.Wire) :
    run [Elim.hCopiesN a,Elim.fanL a] (execute (Elim.namedN a)
      (run [Elim.fanL a] (tensor ψ (NativeBank.basis fun _ => false)))) =
      tensor (execute a.steps ψ) (NativeBank.basis fun _ => false) := by
  classical
  let init : Ket (Elim.roCopies a.chain) := NativeBank.basis fun _ => false
  let L := (linearRun [Elim.hCopiesN a,Elim.fanL a]).comp
    ((executeLinear (Elim.namedN a)).comp ((linearRun [Elim.fanL a]).comp
      (ExtractionClifford.tensorLinear (A := a.old.Wire) init)))
  let R := (ExtractionClifford.tensorLinear (A := a.old.Wire) init).comp (executeLinear a.steps)
  have evalL (φ : Ket a.old.Wire) : L φ = run [Elim.hCopiesN a,Elim.fanL a]
      (execute (Elim.namedN a) (run [Elim.fanL a] (tensor φ init))) := by
    simp only [L,LinearMap.comp_apply,linearRun_apply,executeLinear_apply]
    rfl
  have evalR (φ : Ket a.old.Wire) : R φ = tensor (execute a.steps φ) init := by
    simp only [R,LinearMap.comp_apply,executeLinear_apply]
    rfl
  rw [← evalL,← evalR]
  have span : ψ = ∑ x, ψ x • NativeBank.basis x := by
    funext y
    simp [Finset.sum_apply,NativeBank.basis,mul_ite]
  rw [span,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul,map_smul,evalL,evalR,show [Elim.hCopiesN a,Elim.fanL a] =
    [Elim.hCopiesN a] ++ [Elim.fanL a] from rfl,run_append]
  exact congrArg (fun φ => ψ x • φ) (Elim.measured_eqN a x)

/-- Placing a ket on the predecessor wires and zeroing the copy suffix agrees
with the framed tensor, irrespective of how the copy wires were numbered. -/
theorem successorFrame_zero {a : RoundState} {n k : ℕ} (e : a.old.Wire ≃ Fin n)
    (copies : Elim.roCopies a.chain ≃ Fin k) (ψ : Ket a.old.Wire) :
    relabel (successorFrame e copies) (tensor ψ (NativeBank.basis fun _ => false)) =
      cleanPrefix (Nat.le_add_right n k) (relabel e ψ) := by
  classical
  funext x
  let L := writePrefixLayout n (n+k) (Nat.le_add_right n k)
  have old (w : a.old.Wire) : successorFrame e copies (.inl w) = L (.inl (e w)) := Fin.ext rfl
  have zeros : (fun r : Elim.roCopies a.chain => x (successorFrame e copies (.inr r))) = (fun _ => false) ↔
      (∀ j : Fin (n+k-n), x (L (.inr j)) = false) := by
    rw [writePrefixClean_iff]
    constructor
    · intro hz j last
      obtain ⟨w,rfl⟩ := (successorFrame e copies).surjective j
      cases w with
      | inl v => exact ((e v).isLt.not_ge last).elim
      | inr v => exact congrFun hz v
    · intro hz
      funext r
      exact hz _ (Nat.le_add_right n (copies r).val)
  change ψ (fun w => x (successorFrame e copies (.inl w))) *
      NativeBank.basis (fun _ => false) (fun r => x (successorFrame e copies (.inr r))) = _
  simp only [cleanPrefix,relabel,cleanInput,Function.comp_apply,NativeBank.basis,old]
  by_cases z : ∀ j : Fin (n+k-n), x (L (.inr j)) = false
  · rw [ite_eq_left (zeros.mpr z),ite_eq_left z,mul_one]
    rfl
  · rw [ite_eq_right (mt zeros.mp z),ite_eq_right z,mul_zero]

/-- A clean child acting on the eliminated chain can replace the middle after
adding the three elimination clocks. The whole suffix returns to zero. -/
theorem successorMiddle_clean {a : RoundState} {n k N : ℕ} (e : a.old.Wire ≃ Fin n)
    (copies : Elim.roCopies a.chain ≃ Fin k) (fits : n+k ≤ N) (P : Program (Fin N))
    (act : ∀ ξ : Ket (Elim.elimEmitter.advance a).old.Wire,
      run P (cleanPrefix fits (relabel (successorLayout e copies) ξ)) =
        cleanPrefix fits (relabel (successorLayout e copies) (execute (Elim.elimEmitter.advance a).steps ξ)))
    (ψ : Ket a.old.Wire) :
    let lift := Fin.castLEEmb fits
    let framed := (successorEnter e copies).map (Layer.rename lift) ++ P ++
      (successorLeave e copies).map (Layer.rename lift)
    let room := (Nat.le_add_right n k).trans fits
    run framed (cleanPrefix room (relabel e ψ)) = cleanPrefix room (relabel e (execute a.steps ψ)) := by
  let E := successorFrame e copies
  let L : (Elim.elimEmitter.advance a).old.Wire ≃ Elim.NW a := Elim.elimEmitter.layout a
  let lift := Fin.castLEEmb fits
  let start := tensor ψ (NativeBank.basis fun _ : Elim.roCopies a.chain => false)
  have place (φ : Ket (Elim.NW a)) : relabel (successorLayout e copies) (relabel L.symm φ) = relabel E φ := by
    funext x
    change φ (x ∘ E ∘ L ∘ L.symm) = φ (x ∘ E)
    congr 1
    funext w
    simp [Function.comp_def]
  have middle (φ : Ket (Elim.NW a)) :
      run P (cleanPrefix fits (relabel E φ)) =
        cleanPrefix fits (relabel E (execute (Elim.namedN a) φ)) := by
    have renamed := rename_execute L (Elim.elimEmitter.advance a).steps (relabel L.symm φ)
    rw [show relabel L (relabel L.symm φ) = φ from Kernels.relabel_relabel_symm L φ] at renamed
    have chart : relabel (successorLayout e copies) (execute (Elim.elimEmitter.advance a).steps (relabel L.symm φ)) =
        relabel E (execute (Elim.namedN a) φ) := by
      change relabel E (relabel L (execute (Elim.elimEmitter.advance a).steps (relabel L.symm φ))) = _
      rw [← renamed]
      rfl
    have step := act (relabel L.symm φ)
    rw [place φ,chart] at step
    exact step
  change run ((successorEnter e copies).map (Layer.rename lift) ++ P ++
    (successorLeave e copies).map (Layer.rename lift))
    (cleanPrefix ((Nat.le_add_right n k).trans fits) (relabel e ψ)) = _
  rw [← cleanPrefix_trans (Nat.le_add_right n k) fits (relabel e ψ),← successorFrame_zero e copies ψ]
  rw [run_append,run_append,prefixCircuit_logical,successorEnter,show
    run [(Elim.fanL a).rename E.toEmbedding] (relabel E start) =
      relabel E (run [Elim.fanL a] start) from rename_run E [Elim.fanL a] start]
  rw [middle,prefixCircuit_logical,successorLeave,show ∀ φ : Ket (Elim.NW a),
    run [(Elim.hCopiesN a).rename E.toEmbedding,(Elim.fanL a).rename E.toEmbedding] (relabel E φ) =
      relabel E (run [Elim.hCopiesN a,Elim.fanL a] φ) from
        fun φ => rename_run E [Elim.hCopiesN a,Elim.fanL a] φ]
  change cleanPrefix fits (relabel E (run [Elim.hCopiesN a,Elim.fanL a] (execute (Elim.namedN a)
    (run [Elim.fanL a] start)))) = _
  rw [show start = tensor ψ (NativeBank.basis fun _ : Elim.roCopies a.chain => false) from rfl,
    successorElimination_exact,successorFrame_zero,cleanPrefix_trans]

section Factor

variable (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)

/-- The factor-coded child's old names keep the preceding physical addresses
while the elimination targets occupy the appended interval. -/
theorem factorSuccessor_active_old {k : ℕ} (copies : Elim.roCopies (factorChildChain rows) ≃ Fin k)
    (w : (factorChildChain rows).Register)
    (live : (Sum.inl w : Elim.EName (factorChildChain rows)) ∈ (Elim.elimChain (factorChildChain rows)).wires) :
    let e := factorMiddleLayout s h rows order old inj
    (successorLayout (a := factorChildState s rows) e copies (.inl ⟨.inl w,live⟩)).val =
      (e (.inl w)).val := by
  change (successorFrame (a := factorChildState s rows) (factorMiddleLayout s h rows order old inj) copies
      (Elim.elimEmitter.layout (factorChildState s rows) (.inl ⟨.inl w,live⟩))).val = _
  rw [Elim.elimLayout_inl]
  rfl

theorem factorSuccessor_active_copy {k : ℕ} (copies : Elim.roCopies (factorChildChain rows) ≃ Fin k)
    (r : Elim.roCopies (factorChildChain rows))
    (live : (Sum.inr r : Elim.EName (factorChildChain rows)) ∈ (Elim.elimChain (factorChildChain rows)).wires) :
    let e := factorMiddleLayout s h rows order old inj
    (successorLayout (a := factorChildState s rows) e copies (.inl ⟨.inr r,live⟩)).val =
      CanonicalMergeOldWidth s+(copies r).val := by
  change (successorFrame (a := factorChildState s rows) (factorMiddleLayout s h rows order old inj) copies
      (Elim.elimEmitter.layout (factorChildState s rows) (.inl ⟨.inr r,live⟩))).val = _
  rw [Elim.elimLayout_inl]
  rfl

/-- The linear action needed by the actual parent prefix and suffix. The
recursive successor is allowed to see any entanglement of active and retained
wires, and its temporary workspace is returned to the zero suffix. -/
theorem factorSuccessorMiddle_clean {k N : ℕ} (copies : Elim.roCopies (factorChildChain rows) ≃ Fin k)
    (fits : CanonicalMergeOldWidth s+k ≤ N) (P : Program (Fin N))
    (act : ∀ ξ : Ket (Elim.elimEmitter.advance (factorChildState s rows)).old.Wire,
      let e := successorLayout (a := factorChildState s rows) (factorMiddleLayout s h rows order old inj) copies
      run P (cleanPrefix fits (relabel e ξ)) = cleanPrefix fits (relabel e
        (execute (Elim.elimEmitter.advance (factorChildState s rows)).steps ξ)))
    (ψ : Ket (Wl s.chain s.spectators.Wire)) :
    let a := factorChildState s rows
    let e := factorMiddleLayout s h rows order old inj
    let ext := extractionAmbient s h rows order old inj
    let lift := Fin.castLEEmb fits
    let framed := (successorEnter (a := a) e copies).map (Layer.rename lift) ++ P ++
      (successorLeave (a := a) e copies).map (Layer.rename lift)
    let room := (Nat.le_add_right (CanonicalMergeOldWidth s) k).trans fits
    run framed (cleanPrefix room (relabel ext ψ)) = cleanPrefix room
      (relabel ext (execute (W := Wl s.chain s.spectators.Wire) (mergeEmitter.namedSteps s) ψ)) := by
  let a := factorChildState s rows
  let e : a.old.Wire ≃ Fin (CanonicalMergeOldWidth s) := factorMiddleLayout s h rows order old inj
  let ext := extractionAmbient s h rows order old inj
  let ξ := relabel e.symm (relabel ext ψ)
  have result := successorMiddle_clean (a := a) e copies fits P act ξ
  have cancel : relabel e ξ = relabel ext ψ := Kernels.relabel_relabel_symm e _
  have move := rename_execute e a.steps ξ
  rw [cancel] at move
  change execute (((factorChildChain rows).steps.map (retain (mergeEmitter.advance s).spectators)).map
    (renameStep e)) (relabel ext ψ) = relabel e (execute a.steps ξ) at move
  rw [factorMiddleLayout_execute s h rows order old inj ψ] at move
  rw [cancel,← move] at result
  exact result

end Factor

end

end DepthReduction.Uniform.TerminalMergeReceiver

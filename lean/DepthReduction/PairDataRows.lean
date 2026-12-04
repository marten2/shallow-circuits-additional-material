module

public import DepthReduction.OrderedDataFourier
public import DepthReduction.PairingBranch
public import DepthReduction.SeedRoundState
public import DepthReduction.EntranceAmplitude

/-! # Chronological extraction rows on the retained finite data register -/

@[expose] public section
namespace DepthReduction.Paper.Composition.RoundState
open Circuit Circuit.OrderedData Circuit.ExtractionClifford Circuit.TerminalChain
open Pairing Pairing.RoundLayout OccurrenceGraph NativeBank
noncomputable section
variable (s : RoundState)
local notation "V" => Site s.chain.banks

def rowAxes (v : V) := (List.finRange (term s.chain.banks v).length).map (fun i => s.terminalAxis ⟨v,i⟩)
def priorAxes (v : V) := ((RoundEntrance.sites s.chain.banks).takeWhile (· != v)).flatMap s.rowAxes
def rowOffset (r : s.fresh.Wire → Bool) (v : V) (i : Fin (term s.chain.banks v).length) :=
  offset (s.entranceData ⟨v,i⟩) (s.terminalAxis ⟨v,i⟩).x (s.priorAxes v) r
def rowControl (r : s.fresh.Wire → Bool) (v : V) (i : Fin (term s.chain.banks v).length) :=
  r (s.terminalPort ⟨v,i⟩)

def rowTerm (v : V) := (List.finRange (term s.chain.banks v).length).map (fun i => s.entranceData ⟨v,i⟩)
def rowSites (j : Fin s.chain.banks.length) := (List.finRange s.chain.banks[j.val].length).map (fun i => (⟨j,i⟩ : V))

def roundMask (j : ℕ) : s.old.Wire → Bool :=
  Sum.elim (fun q => RoundEntrance.basisAt s.chain.cut j q.val) (fun _ => false)

def oldLayer (j : ℕ) : Circuit.Layer s.old.Wire :=
  parallelLayer (boundary (fun q : s.chain.Register => s.chain.cut (j+1) q.val)) idle

def upTo : ℕ → Program s.old.Wire
  | 0 => []
  | j+1 => upTo j ++ [s.oldLayer j]

def oldStep (j : Fin s.chain.banks.length) : Step s.old.Wire :=
  ⟨(s.rowSites j).map s.rowTerm,s.oldLayer j⟩

theorem actual_old_steps : s.steps = List.ofFn s.oldStep := by
  apply List.ext_getElem
  · simp [steps,ActiveChain.steps]
  · intro i h₁ h₂
    have hi : i < s.chain.banks.length := by simpa using h₂
    have terms (j : Fin s.chain.banks.length) : (s.rowSites j).map s.rowTerm =
        ((s.chain.restrictBank ⟨s.chain.banks[j.val],List.getElem_mem ..⟩).map (List.map Sum.inl)) := by
      apply List.ext_getElem
      · simp [rowSites,ActiveChain.restrictBank]
      · intro k h₁ h₂
        apply List.ext_getElem
        · simp [rowSites,rowTerm,term,ActiveChain.restrictBank]
        · intro q h₁ h₂; simp [rowSites,rowTerm,term,ActiveChain.restrictBank,entranceData,activeAxis,axisData]
    simp [steps,ActiveChain.steps,oldStep,terms,oldLayer,retain]

private theorem mask_boundary (j : ℕ) (ψ : Ket s.old.Wire) :
    run [s.oldLayer j] ψ = run [boundary (Sum.elim (fun q : s.chain.Register => s.chain.cut (j+1) q.val)
      (fun _ : s.spectators.Wire => false))] ψ := by
  let select := fun q : s.chain.Register => s.chain.cut (j+1) q.val
  have split := Seed.Native.Spatial.boundary_split (Equiv.refl s.old.Wire) (Sum.elim select (fun _ => false))
    select (fun _ => false) (fun _ => rfl) (fun _ => rfl) ψ
  have no : (boundary (fun _ : s.spectators.Wire => false)) = idle := by simp [boundary,idle]
  rw [no] at split
  have iden := rename_run (Equiv.refl s.old.Wire) [s.oldLayer j] ψ
  exact (show run [(s.oldLayer j).rename (Equiv.refl s.old.Wire).toEmbedding] ψ = run [s.oldLayer j] ψ from iden).symm.trans split.symm

private theorem observable_transport {W : Type} [Fintype W] [DecidableEq W] (mask : W → Bool) (q : W) (x : Bool) (ψ : Ket W) :
    run [boundary mask] (observable q x ψ) = observable q (xor x (mask q)) (run [boundary mask] ψ) := by
  have corr (b : Bool) (φ : Ket W) : Branch.action [⟨q,b,true⟩] φ = observable q b φ := by
    funext y; cases b <;> simp [Branch.action,Branch.Letter.act,observable,Branch.toggle,shifted,Slots.phase]
  have c := Branch.boundary_transport mask [⟨q,x,true⟩] ψ
  simpa only [List.map_cons,List.map_nil,Branch.afterCut,corr] using c

private theorem transport (j : ℕ) (q : s.old.Wire) (x : Bool) (ψ : Ket s.old.Wire) :
    run (s.upTo j) (observable q x ψ) =
    observable q (xor x (s.roundMask j q)) (run (s.upTo j) ψ) := by
  induction j with
  | zero =>
    cases q <;> simp [upTo,roundMask,RoundEntrance.basisAt]
  | succ j ih =>
    rw [upTo,run_append,run_append,ih,mask_boundary,observable_transport,mask_boundary]
    cases q <;> simp [roundMask,RoundEntrance.basisAt]

theorem upTo_basis (j : ℕ) : InBasis (s.upTo j) (s.roundMask j) := by
  intro q ψ
  rw [transport]; simp

end
end DepthReduction.Paper.Composition.RoundState

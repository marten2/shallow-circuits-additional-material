module

public import DepthReduction.Uniform.TerminalMergeExteriorResolve

/-! # Emit the retiring work contribution to the output Hadamard clock -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Paper.Composition TerminalInput TerminalMergeRecords
  TerminalSourceNamedFrame TerminalMergeSchedule TerminalNameFlatten

noncomputable section

set_option backward.isDefEq.respectTransparency false

def physicalRetiringW2Cut (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (name : s.chain.Register → ℕ) (inj : Function.Injective name)
    (i : Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain))) : Bool :=
  match (endpointAmbient s h rows name inj).symm i with
  | .inl _ => false
  | .inr w => retiringW2 s.chain (.inr w)

/-- Emit only the retiring W₂ Hadamards from the output layer. -/
def retiringW2Row (banks : Transducer) (oldWidth freshWidth retiredWidth : Query) : Transducer :=
  let width := Query.addLengths oldWidth freshWidth
  exteriorMaskRowSerializer width (freshWorkRoutingMask true width.outputDegree
    (fun k target => exteriorEndpointPositionQuery k banks oldWidth retiredWidth target))

set_option maxHeartbeats 550000 in
theorem retiringW2Row_output (banks : Transducer) (oldWidth freshWidth retiredWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain)))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : s.chain.Register => name a.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (freshExact : freshWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (Res s.chain))
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain)) :
    (retiringW2Row banks oldWidth freshWidth retiredWidth).output (mergeTape cuts (encodedBanks s.chain name)) =
      Input.ofList (putList putGate (sortedBoundaryRow
        (physicalRetiringW2Cut s h rows (fun x => name x.val) (inj.comp Subtype.val_injective)))) := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let width := Query.addLengths oldWidth freshWidth
  let e := endpointAmbient s h rows (fun x => name x.val) (inj.comp Subtype.val_injective)
  let place : Res s.chain ↪ _ := Function.Embedding.inr.trans e.toEmbedding
  let resolve := fun k target => exteriorEndpointPositionQuery k banks oldWidth retiredWidth target
  have size : width.eval t 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain) := by
    change oldWidth.eval t 0 + freshWidth.eval t 0 = _
    rw [oldExact,freshExact]
  apply exteriorMaskRowSerializer_output _ _ _ _ size
  intro i
  have cap := size ▸ width.eval_lt t 0
  have room := i.isLt.trans cap
  rw [freshWorkRoutingMask_eval true _ _ resolve s.chain name inj cuts table hd place i.val room
    (fun J a r room key => exteriorEndpointPositionQuery_eval _ banks oldWidth retiredWidth _
      s name inj cuts table h rows bankExact oldExact retExact r room J a true key)]
  apply congrArg Bool.toNat
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  change (∃ w, (e (.inr w)).val = i.val ∧ retiringW2 s.chain (.inr w) = true) ↔
    (match e.symm i with | .inl _ => false | .inr w => retiringW2 s.chain (.inr w)) = true
  constructor
  · rintro ⟨w,eq,on⟩
    rw [← show e (.inr w) = i from Fin.ext eq,Equiv.symm_apply_apply]
    exact on
  · intro on
    cases pos : e.symm i with
    | inl v => rw [pos] at on; contradiction
    | inr w =>
      exact ⟨w,congrArg Fin.val (show e (.inr w) = i from pos ▸ e.apply_symm_apply i),by simpa only [pos] using on⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver

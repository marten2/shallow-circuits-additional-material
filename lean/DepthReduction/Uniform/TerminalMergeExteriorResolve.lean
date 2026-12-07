module

public import DepthReduction.Uniform.TerminalMergeExteriorCIn
public import DepthReduction.Uniform.TerminalMergeEndpointPosition
public import DepthReduction.Uniform.TerminalMergeFactorDescriptorRank

/-! # Resolve actual Bell and routing endpoints on the common physical chart -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Paper.Composition TerminalInput TerminalMergeRecords
  TerminalNameFlatten TerminalSeedSerialize TerminalSourceNamedFrame TerminalMergeSchedule

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- An endpoint found in the emitted banks uses its active rank. An
unreferenced endpoint uses its inactive allocation from the raw operand. -/
@[no_expose] def exteriorEndpointPositionQuery (k : ℕ) (banks : Transducer)
    (oldWidth retiredWidth target : Query) : Query :=
  chooseQuery (mergeNameOccursQuery k banks target)
    (mergeFactorDescriptorPositionQuery k banks oldWidth target)
    (inactiveEndpointPositionQuery k banks oldWidth retiredWidth target)

set_option maxHeartbeats 550000 in
theorem exteriorEndpointPositionQuery_eval (k : ℕ) (banks : Transducer) (oldWidth retiredWidth target : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain)))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : s.chain.Register => name a.val))))
    (oldWidthExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retiredWidthExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain))
    (r : ℕ) (room : r < ((mergeTape cuts (encodedBanks s.chain name)).length+2)^k)
    (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J) (work : Bool)
    (code : target.eval (mergeTape cuts (encodedBanks s.chain name)) r =
      factorPositionCode (fun a : s.chain.Register => name a.val) (.inr (endpointRes s.chain J a work))) :
    (exteriorEndpointPositionQuery k banks oldWidth retiredWidth target).eval
      (mergeTape cuts (encodedBanks s.chain name)) r =
        (endpointAmbient s h rows (fun a : s.chain.Register => name a.val)
          (inj.comp Subtype.val_injective) (.inr (endpointRes s.chain J a work))).val := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old := fun a : s.chain.Register => name a.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let w := endpointRes s.chain J a work
  let gate := mergeNameOccursQuery k banks target
  have guard : gate.eval t r = (decide (w ∈ retireRoster rows)).toNat := by
    rw [mergeNameOccursQuery_eval k banks target t _ bankExact r room,code,
      decide_eq_decide.mpr (endpointBank_mem rows old oldInj J a work)]
  have check := chooseQuery_eval t r gate
    (mergeFactorDescriptorPositionQuery k banks oldWidth target)
    (inactiveEndpointPositionQuery k banks oldWidth retiredWidth target) (guard ▸ Bool.toNat_le _)
  change (chooseQuery gate _ _).eval t r = _
  rw [check,guard]
  by_cases live : w ∈ retireRoster rows
  · have fix : resourceRelabel h w = w := resourceRelabel_endpointRes h J a work
    have live' : resourceRelabel h w ∈ retireRoster rows := fix.symm ▸ live
    rw [decide_eq_true live,Bool.toNat_true,ite_eq_left rfl,
      mergeFactorDescriptorPositionQuery_retire_eval k s h rows old oldInj banks oldWidth target t r room
        bankExact oldWidthExact w live' (by rw [fix]; exact code)]
    change (finSumFinEquiv (.inr (retireFreshNumbering h rows w))).val =
      (finSumFinEquiv (.inr (endpointFreshNumbering h rows old oldInj w))).val
    rw [endpointFreshNumbering_active h rows old oldInj w live']
  · rw [decide_eq_false live,Bool.toNat_false,ite_eq_right (by decide : (0 : ℕ) ≠ 1)]
    exact inactiveEndpointPositionQuery_eval k banks oldWidth retiredWidth target s name inj cuts table h rows
      bankExact oldWidthExact retiredWidthExact r room J a work live code

/-- The complete input routing clock derived using the active or inactive
endpoint query for each source work descriptor. -/
def resolvedInputRoutingRow (banks : Transducer) (oldWidth freshWidth retiredWidth : Query) : Transducer :=
  inputRoutingRowSerializer (Query.addLengths oldWidth freshWidth)
    (fun k target => exteriorEndpointPositionQuery k banks oldWidth retiredWidth target)

set_option maxHeartbeats 650000 in
theorem resolvedInputRoutingRow_output (banks : Transducer) (oldWidth freshWidth retiredWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain)))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : s.chain.Register => name a.val))))
    (oldWidthExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (freshWidthExact : freshWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (Res s.chain))
    (retiredWidthExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain)) :
    (resolvedInputRoutingRow banks oldWidth freshWidth retiredWidth).output (mergeTape cuts (encodedBanks s.chain name)) =
      Input.ofList (putList putGate (sortedBoundaryRow
        (physicalInputRoutingCut s h rows (fun x => name x.val) (inj.comp Subtype.val_injective)))) := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  apply inputRoutingRowSerializer_output _ _ s h rows name inj cuts table hd
  · change oldWidth.eval t 0 + freshWidth.eval t 0 = _
    rw [oldWidthExact,freshWidthExact]
  · dsimp only
    intro k code J a r room key
    exact exteriorEndpointPositionQuery_eval k banks oldWidth retiredWidth code s name inj cuts table h rows
      bankExact oldWidthExact retiredWidthExact r room J a true key

end

end DepthReduction.Uniform.TerminalMergeReceiver

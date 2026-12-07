module

public import DepthReduction.Uniform.TerminalMergeEndpointScan
public import DepthReduction.Uniform.TerminalMergeRetireMask

/-! # Resolve an endpoint in the actual ambient layout -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition TerminalInput
  TerminalMergeRecords TerminalMergeBanks TerminalNameFlatten TerminalSeedSerialize TerminalNamedCut
  TerminalMergeSchedule TerminalSerializedChain ShorProductCoefficientStream PairingQueries

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

private def atOrigin (q : Query) : Query := .reindex q (smallQuery 0)

/-- The allocated offset is old width, active fresh width, and unused
retirement width, followed by the ranked inactive endpoint. -/
@[no_expose] def inactiveEndpointPositionQuery (k : ℕ) (banks : Transducer)
    (oldWidth retiredWidth target : Query) : Query :=
  let start := Query.arithAt .add (atOrigin (mergeTagCount true 0 banks))
    (.arithAt .sub (atOrigin retiredWidth) (atOrigin (mergeTagCount false 3 banks)))
  .arithAt .add (.arithAt .add (atOrigin oldWidth) start) (inactiveEndpointRankQuery k banks target)

theorem inactiveEndpointPositionQuery_eval (k : ℕ) (banks : Transducer) (oldWidth retiredWidth target : Query)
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
    (absent : endpointRes s.chain J a work ∉ retireRoster rows)
    (code : target.eval (mergeTape cuts (encodedBanks s.chain name)) r =
      factorPositionCode (fun a : s.chain.Register => name a.val) (.inr (endpointRes s.chain J a work))) :
    (inactiveEndpointPositionQuery k banks oldWidth retiredWidth target).eval
      (mergeTape cuts (encodedBanks s.chain name)) r =
        (endpointAmbient s h rows (fun a : s.chain.Register => name a.val)
          (fun a b eq => Subtype.ext (inj eq)) (.inr (endpointRes s.chain J a work))).val := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old := fun a : s.chain.Register => name a.val
  have oldInj : Function.Injective old := fun a b eq => Subtype.ext (inj eq)
  let q : InactiveEndpoint h rows := ⟨⟨endpointRes s.chain J a work,(inactiveEndpoint_iff h rows J a work).2 absent⟩,
    endpointRes_isEndpoint s.chain J a work⟩
  have phys := endpointAmbient_inactive s h rows old oldInj q
  have active : (mergeTagCount true 0 banks).eval t 0 = (retireRoster rows).length := by
    rw [mergeTagCount_eval _ _ banks t _ bankExact,retireRoster_codes rows old oldInj,List.length_map]
  have atZero (value : Query) : (atOrigin value).eval t r = value.eval t 0 := by
    change value.eval t ((smallQuery 0).eval t r) = _
    rw [smallQuery_eval]
  change (atOrigin oldWidth).eval t r + ((atOrigin (mergeTagCount true 0 banks)).eval t r +
      ((atOrigin retiredWidth).eval t r - (atOrigin (mergeTagCount false 3 banks)).eval t r)) +
    (inactiveEndpointRankQuery k banks target).eval t r = _
  rw [atZero,atZero,atZero,atZero,oldWidthExact,retiredWidthExact,active,
    activeRetireCount_eval rows old oldInj banks t bankExact,
    inactiveEndpointRankQuery_eval k banks target s.chain name inj cuts table h rows bankExact r room,code]
  exact phys.symm

theorem inactiveEndpointPositionQuery_workspace (k : ℕ) (banks : Transducer)
    (oldWidth retiredWidth target : Query) :
    ∃ C, ∀ n, (inactiveEndpointPositionQuery k banks oldWidth retiredWidth target).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(inactiveEndpointPositionQuery k banks oldWidth retiredWidth target).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver

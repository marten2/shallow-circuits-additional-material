module

public import DepthReduction.Uniform.TerminalMergeRecursiveRanked
public import DepthReduction.Uniform.TerminalMergePrefixJoin

/-! # Emit the bounded terminal case on a canonical raw successor tape -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain CircuitCode Manuscript Paper.Composition
  TerminalCompose TerminalInput TerminalRetainedChain TerminalMergeRecords TerminalNameFlatten
  TerminalSeedSerialize TerminalSerializedChain TerminalNamedCut SerializedScan

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- A raw operand starts with the cut at time zero. An HD chain has no
Hadamards there, and the terminal parser uses only outgoing cuts. -/
theorem encodedCuts_outgoing (c : ActiveChain) (name : c.Name → ℕ) (hd : IsHD c) :
    encodedCuts c name = [] :: outgoingNamedCuts c name := by
  rw [encodedCuts,outgoingNamedCuts,List.range_succ_eq_map,List.map_cons,List.map_map]
  have zero (w : c.Name) : c.cut 0 w = false := by
    cases t : c.cut 0 w
    · rfl
    · have h := hd.inRange w 0 t
      omega
  have noCut : c.cut 0 = fun _ => false := funext zero
  rw [noCut,List.filter_false,List.map_nil]
  rfl

private def skipTerminalHeader : Transducer := suffixSerializer (unary 0 1)

/-- Restore the two record counts after removing the initial empty cut. -/
@[no_expose] def rawOutgoingTerminalBody : Transducer :=
  let outer := logicalWidthQuery
  let inner := Query.arithAt .sub outer (smallQuery 1)
  let tail := skipTerminalHeader.comp (skipTerminalHeader.comp skipTerminalHeader)
  (unaryStream outer).append ((unaryStream inner).append tail)

theorem rawOutgoingTerminalBody_output (cuts : List (List ℕ)) (banks : NamedBanks)
    (same : cuts.length = banks.length) :
    rawOutgoingTerminalBody.output (mergeTape ([]::cuts) banks) = nestedNameTape (cuts::banks) := by
  let tail := cuts.flatMap putTerm ++ banks.flatMap putBank
  have source : mergeTape ([]::cuts) banks =
      Input.ofList (putNat (banks.length+1) ++ (putNat (cuts.length+1) ++ (putNat 0 ++ tail))) := by
    simp [mergeTape,nestedNameTape,putBank,putList,putTerm,tail,List.append_assoc]
  have target : nestedNameTape (cuts::banks) =
      Input.ofList (putNat (banks.length+1) ++ (putNat cuts.length ++ tail)) := by
    simp [nestedNameTape,putBank,putList,tail,List.append_assoc]
  have first : logicalWidthQuery.eval (mergeTape ([]::cuts) banks) 0 = banks.length+1 := by
    rw [source]
    exact readFirstUnary _ _
  have second : (Query.arithAt .sub logicalWidthQuery (smallQuery 1)).eval (mergeTape ([]::cuts) banks) 0 =
      cuts.length := by
    simp [Query.eval,Arith.eval,first,smallQuery_eval,same]
  have payload :
      (skipTerminalHeader.comp (skipTerminalHeader.comp skipTerminalHeader)).output (mergeTape ([]::cuts) banks) =
        Input.ofList tail := by
    rw [source,Transducer.comp_output,Transducer.comp_output,skipTerminalHeader,
      stripUnary_output,stripUnary_output,stripUnary_output]
  rw [rawOutgoingTerminalBody,Transducer.append_output,Transducer.append_output,unaryStream_output,
    unaryStream_output,first,second,payload,Input.append_ofList,Input.append_ofList,target]

/-- Count active names on the real outgoing frame and subtract from the
old width to get the retained spectator header. -/
@[no_expose] def rawTerminalFrame (oldWidth : Query) : Transducer :=
  let bare := (unaryStream (smallQuery 0)).append rawOutgoingTerminalBody
  let active := queryThrough widthFromNames bare
  let spectators := Query.arithAt .sub oldWidth active
  (unaryStream spectators).append rawOutgoingTerminalBody

theorem rawTerminalFrame_output (oldWidth : Query) (s : RoundState)
    (name : s.chain.Name → ℕ) (inj : Function.Injective name) (hd : IsHD s.chain)
    (wide : oldWidth.eval (mergeTape (encodedCuts s.chain name) (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    (rawTerminalFrame oldWidth).output (mergeTape (encodedCuts s.chain name) (encodedBanks s.chain name)) =
      namedChainInput (Fintype.card s.spectators.Wire) (outgoingNamedCuts s.chain name) (encodedBanks s.chain name) := by
  let cuts := outgoingNamedCuts s.chain name
  let banks := encodedBanks s.chain name
  let t := mergeTape (encodedCuts s.chain name) banks
  let bare := (unaryStream (smallQuery 0)).append rawOutgoingTerminalBody
  let active := queryThrough widthFromNames bare
  have valid : cuts.length = banks.length := by simp [cuts,banks,outgoingNamedCuts,encodedBanks]
  have body : rawOutgoingTerminalBody.output t = nestedNameTape (cuts::banks) := by
    change rawOutgoingTerminalBody.output (mergeTape (encodedCuts s.chain name) banks) = _
    rw [encodedCuts_outgoing s.chain name hd]
    exact rawOutgoingTerminalBody_output cuts banks valid
  have bareOutput : bare.output t = namedChainInput 0 cuts banks := by
    change ((unaryStream (smallQuery 0)).append rawOutgoingTerminalBody).output t = _
    rw [Transducer.append_output,unaryStream_output,smallQuery_eval,body,nestedNameTape,Input.append_ofList]
    rfl
  have activeCount : active.eval t 0 = (activeNames s.chain).length := by
    change widthFromNames.eval (bare.output t) 0 = _
    rw [bareOutput,widthFromNames_eval _ _ _ (outgoingNamedCuts_known s.chain name),
      namedWidth_encoded s.chain name inj,Nat.add_zero]
  have spec : (Query.arithAt .sub oldWidth active).eval t 0 = Fintype.card s.spectators.Wire := by
    change oldWidth.eval t 0 - active.eval t 0 = _
    rw [wide,activeCount]
    omega
  change (rawTerminalFrame oldWidth).output t = namedChainInput _ cuts banks
  rw [rawTerminalFrame,Transducer.append_output,unaryStream_output,spec,body,nestedNameTape,Input.append_ofList]
  rfl

/-- All input bytes come from the current canonical successor, including
its original occurrence names and the derived old width. -/
@[no_expose] def rawNativeTerminal (oldWidth : Query) : Transducer :=
  indexedNamedSerializer.comp (rawTerminalFrame oldWidth)

/-- The raw terminal compiler emits the bytes of its actual numbered program.
This form also permits verified remapping of the individual gate addresses. -/
theorem rawNativeTerminal_output (oldWidth : Query) (s : RoundState)
    (name : s.chain.Name → ℕ) (inj : Function.Injective name) (hd : IsHD s.chain)
    (bounded : s.chain.Bounded)
    (wide : oldWidth.eval (mergeTape (encodedCuts s.chain name) (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    let v := s.spectators
    let num : v.Wire ≃ Fin (Fintype.card v.Wire) := Fintype.equivFin _
    let ss := orderedRetainedSteps s.chain v num
    (rawNativeTerminal oldWidth).output (mergeTape (encodedCuts s.chain name)
      (encodedBanks s.chain name)) = Input.ofList (encode (terminalChainProgram ss)).bits := by
  dsimp only
  rw [rawNativeTerminal,Transducer.comp_output,rawTerminalFrame_output oldWidth s name inj hd wide,
    indexedNamedSerializer,Transducer.comp_output,indexedNamedFrame_retained s.chain name inj s.spectators
      (Fintype.equivFin _),retainedChainTape_exact,terminalChainCode_encode]
  exact indexedChainSerializer_output _ (orderedRetainedSteps_degree s.chain s.spectators (Fintype.equivFin _) bounded)

/-- Decode the exact constant-depth terminal case, with no supplied
rank map. An empty chain occurs when the tick count is zero. -/
theorem rawNativeTerminal_read (oldWidth : Query) (s : RoundState)
    (name : s.chain.Name → ℕ) (inj : Function.Injective name) (hd : IsHD s.chain)
    (bounded : s.chain.Bounded)
    (wide : oldWidth.eval (mergeTape (encodedCuts s.chain name) (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    let v := s.spectators
    let num : v.Wire ≃ Fin (Fintype.card v.Wire) := Fintype.equivFin _
    let n := (activeNames s.chain).length + Fintype.card v.Wire
    let e := retainedLayout s.chain v num
    let ss := orderedRetainedSteps s.chain v num
    let p := terminalChainProgram ss
    read ((rawNativeTerminal oldWidth).output (mergeTape (encodedCuts s.chain name)
      (encodedBanks s.chain name))).toList = some ⟨n+privateWidth ss,p⟩ ∧
    depth p ≤ 4*bankDepthBound ∧
    ∀ ψ : Ket s.old.Wire, run p (cleanPrefix (Nat.le_add_right n _) (relabel e ψ)) =
      cleanPrefix (Nat.le_add_right n _) (relabel e (execute s.steps ψ)) := by
  dsimp only
  let v := s.spectators
  let num : v.Wire ≃ Fin (Fintype.card v.Wire) := Fintype.equivFin _
  let n := (activeNames s.chain).length + Fintype.card v.Wire
  let e := retainedLayout s.chain v num
  let ss := orderedRetainedSteps s.chain v num
  let p := terminalChainProgram ss
  refine ⟨?_,?_,fun ψ => ?_⟩
  · rw [rawNativeTerminal,Transducer.comp_output,rawTerminalFrame_output oldWidth s name inj hd wide,
      indexedNamedSerializer,Transducer.comp_output,indexedNamedFrame_retained s.chain name inj v num,
      retainedChainTape_exact]
    exact indexedChainSerializer_read _ (orderedRetainedSteps_degree s.chain v num bounded)
  · have eq : depth p = (encode p).clocks.length := by simp [depth,encode]
    rw [eq,show encode p = terminalChainCode ss from terminalChainCode_encode ss]
    exact orderedRetainedSteps_depth s.chain v num bounded
  · change run p (relabel (writePrefixLayout n (n+privateWidth ss) _) (cleanInput (relabel e ψ))) =
      relabel (writePrefixLayout n (n+privateWidth ss) _) (cleanInput (relabel e (execute s.steps ψ)))
    rw [writePrefixLayout_chain_clean ss,writePrefixLayout_chain_clean ss,
      show p = terminalChainProgram ss from rfl,terminalChainProgram_clean,orderedRetainedSteps_execute,
      retainedSteps_execute]

/-- The empty terminal case preserves the old width and emits no clocks. -/
theorem rawNativeTerminal_empty_read (oldWidth : Query) (s : RoundState)
    (name : s.chain.Name → ℕ) (inj : Function.Injective name) (hd : IsHD s.chain)
    (empty : s.chain.banks = [])
    (wide : oldWidth.eval (mergeTape (encodedCuts s.chain name) (encodedBanks s.chain name)) 0 =
      Fintype.card s.spectators.Wire) :
    read ((rawNativeTerminal oldWidth).output (mergeTape (encodedCuts s.chain name)
      (encodedBanks s.chain name))).toList =
        some ⟨Fintype.card s.spectators.Wire,([] : Program (Fin (Fintype.card s.spectators.Wire)))⟩ := by
  have count : (activeNames s.chain).length = 0 := by simp [activeNames,empty]
  have width : oldWidth.eval (mergeTape (encodedCuts s.chain name) (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire := by simpa [count] using wide
  have noBanks : encodedBanks s.chain name = [] := by simp [encodedBanks,empty]
  have noCuts : outgoingNamedCuts s.chain name = [] := by simp [outgoingNamedCuts,empty]
  let m := Fintype.card s.spectators.Wire
  have emptySteps : namedSteps m [] [] = [] := rfl
  have code : terminalChainCode ([] : List (Step (Fin (namedWidth m [])))) = ⟨m,[]⟩ := by
    change CircuitCode.mk (namedWidth m [] + 0) [] = _
    simp [namedWidth,flatNames]
  rw [rawNativeTerminal,Transducer.comp_output,rawTerminalFrame_output oldWidth s name inj hd width,
    noBanks,noCuts,indexedNamedSerializer_output _ _ _ (by simp) rfl (by simp),
    emptySteps,code,Input.toList_ofList,read_bits]
  rfl

theorem rawNativeTerminal_workspace (oldWidth : Query) :
    ∃ C, ∀ n, (rawNativeTerminal oldWidth).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawNativeTerminal oldWidth).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver

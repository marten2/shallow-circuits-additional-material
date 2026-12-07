module

public import DepthReduction.Uniform.NativeSeedBank
public import DepthReduction.Uniform.NativeSeedRelay
public import DepthReduction.Uniform.TerminalMergeSource

/-! # Native source banks and physical compiler entry frames -/

@[expose] public section

namespace DepthReduction.Uniform.NativeSeedFrame

open Circuit CircuitCode Seed Manuscript TerminalSeedSerialize TerminalNameFlatten SerializedSeedNames
  TerminalSourceNamedFrame TerminalNamedCut TerminalCompose TerminalSerializedChain
  NativeSeedBank NativeSeedRelay ShorProductExtensionPacking Bank

def relayBanks {n : ℕ} (p : Program (Fin n)) : List (Bank.Poly (Seed.Wire n)) :=
  List.ofFn (fun j : Fin (p.length+1) => Seed.bank (ordinaryBlock p j.val) j.val (ordinaryPrevious p j.val))

@[simp] theorem relayBanks_length {n : ℕ} (p : Program (Fin n)) : (relayBanks p).length = p.length+1 :=
  List.length_ofFn

theorem relayBanks_perm {n : ℕ} (p : Program (Fin n)) :
    List.Forall₂ List.Perm (relayBanks p) (relayChain (ofOrdinary p)).banks := by
  let S := ofOrdinary p
  let banks : List (Bank.Poly (Seed.Wire n)) := (relayChain S).banks
  change List.Forall₂ List.Perm (relayBanks p) banks
  rw [List.forall₂_iff_get]
  have len : banks.length = p.length+1 := (relayed_blocks S).trans
    (congrArg (·+1) (ofOrdinary_tDepth p))
  refine ⟨(relayBanks_length p).trans len.symm, ?_⟩
  intro j hj hk
  have atBlock : j < S.blocks.length := by rwa [S.blocks_length,← relayed_blocks S]
  have same := chainBanks_getElem? 0 (fun _ => []) S.blocks j atBlock
  rw [Nat.zero_add] at same
  have block : Relay.blockAt S j = S.blocks[j] := by
    unfold Relay.blockAt
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem atBlock]
    rfl
  have value : banks[j] = Relay.bankPoly S j := by
    unfold Relay.bankPoly
    rw [block]
    exact Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans same)
  change (relayBanks p)[j].Perm banks[j]
  rw [value]
  simp only [relayBanks,List.getElem_ofFn]
  exact nativeBank_perm_relay p j (by have h := hj; rw [relayBanks_length] at h; omega)

private def bankCount : Query := .arithAt .add sourceDepthQuery (smallQuery 1)

private theorem bankCount_eval {n : ℕ} (p : Program (Fin n)) :
    bankCount.eval (Input.ofList (encode p).bits) 0 = p.length+1 := by
  let t := Input.ofList (encode p).bits
  change sourceDepthQuery.eval t 0 + (smallQuery 1).eval t 0 = _
  rw [(sourceHeader_eval (encode p) 0).2,smallQuery_eval]
  simp [encode]

/-- Write every native seed bank in chronological order. -/
@[no_expose] def emitBanks : Transducer := indexedRecordList bankCount (emitBank bankCount.outputDegree)

theorem emitBanks_output {n : ℕ} (p : Program (Fin n)) (pos : 0 < n) :
    emitBanks.output (Input.ofList (encode p).bits) = nestedNameTape (numericSeedBanks (relayBanks p)) := by
  let t := Input.ofList (encode p).bits
  let banks := numericSeedBanks (relayBanks p)
  let m := emitBank bankCount.outputDegree
  have count : bankCount.eval t 0 = p.length+1 := bankCount_eval p
  have len : banks.length = p.length+1 := by simp [banks,numericSeedBanks]
  have listEq : (List.range (p.length+1)).map (fun j => (indexedOutput bankCount.outputDegree m t j).toList) =
      banks.map putBank := by
    apply List.ext_getElem
    · simp [len]
    · intro j hj hk
      have inside : j < p.length+1 := by simpa using hj
      have fit : j < ((encode p).bits.length+2)^bankCount.outputDegree :=
        inside.trans (count ▸ bankCount.eval_lt t 0)
      have block : banks[j]'(len.symm ▸ inside) =
          (Seed.bank (ordinaryBlock p j) j (ordinaryPrevious p j)).map (List.map wireName) := by
        simp only [banks,numericSeedBanks,relayBanks,List.getElem_map,List.getElem_ofFn]
      simp only [List.getElem_map,List.getElem_range]
      rw [show indexedOutput bankCount.outputDegree m t j = _ from
        emitBank_read p pos bankCount.outputDegree j fit,Input.toList_ofList,block]
  rw [emitBanks,indexedRecordList_output,bankCount_eval]
  change Input.ofList (putNat (p.length+1) ++
    (List.range (p.length+1)).flatMap (fun j => (indexedOutput bankCount.outputDegree m t j).toList)) =
    nestedNameTape banks
  rw [nestedNameTape,putList,len]
  exact congrArg (fun xs => Input.ofList (putNat (p.length+1) ++ xs)) (congrArg List.flatten listEq)

/-- Emit the actual named merge input from the native source, including
all computed cuts. Native fanout width and source depth are unrestricted. -/
def emitMergeFrame : Transducer := sourceNamedFrameAt true logicalWidthQuery (smallQuery 0) emitBanks

theorem emitMergeFrame_output {n : ℕ} (p : Program (Fin n)) (pos : 0 < n) :
    let values := numericSeedBanks (relayBanks p)
    emitMergeFrame.output (Input.ofList (encode p).bits) = namedChainInput 0 (sourceCuts true n values) values :=
  sourceNamedFrameAt_output true logicalWidthQuery (smallQuery 0) emitBanks _ n 0 _
    (sourceWidth_accepted (read_encode_bits p)) (smallQuery_eval _ _ _) (emitBanks_output p pos)

/-- Native source seed monomials fit the terminal compiler degree bound. -/
theorem bankDegree {n : ℕ} (p : Program (Fin n)) :
    ∀ bank ∈ numericSeedBanks (relayBanks p), ∀ term ∈ bank, (term : List ℕ).length ≤ 12 := by
  intro bank hb term ht
  obtain ⟨raw,hr,rfl⟩ := List.mem_map.mp hb
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hr
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp ht
  simp only [relayBanks,List.getElem_ofFn] at eq
  rw [← eq] at hm
  have deg : ∀ c, degreeLE (ordinaryPrevious p i c) 2 := by
    intro c
    by_cases z : i = 0
    · simp [ordinaryPrevious,z,degreeLE]
    · simpa only [ordinaryPrevious,z,ite_false] using Seed.frame_degree (ordinaryBlock p (i-1)) (i-1) c
  have small := Seed.bank_degree (ordinaryBlock p i) i deg m hm
  simpa only [List.length_map] using small.trans (by decide : 4 ≤ 12)

/-- Emit physical terminal gates from raw native source bytes when the
source already fits the terminal schedule's four-bank budget. -/
def emitTerminal : Transducer := sourceTerminalSerializer logicalWidthQuery (smallQuery 0) emitBanks

theorem emitTerminal_read {n : ℕ} (p : Program (Fin n)) (pos : 0 < n) (bound : p.length+1 ≤ 4) :
    let values := numericSeedBanks (relayBanks p)
    let steps := namedSteps 0 (sourceCuts false n values) values
    CircuitCode.read (emitTerminal.output (Input.ofList (encode p).bits)).toList =
      some ⟨namedWidth 0 values+privateWidth steps,terminalChainProgram steps⟩ :=
  sourceTerminalSerializer_read logicalWidthQuery (smallQuery 0) emitBanks _ n 0 _
    (sourceWidth_accepted (read_encode_bits p)) (smallQuery_eval _ _ _) (emitBanks_output p pos)
    (by simpa only [numericSeedBanks,List.length_map,relayBanks_length] using bound) (bankDegree p)

open TerminalChain in
/-- The gate stream implements the terminal executor on every ket of the
compact name chart and restores its private workspace. -/
theorem emitTerminal_clean {n : ℕ} (p : Program (Fin n)) (pos : 0 < n) (bound : p.length+1 ≤ 4)
    (ψ : Ket (Fin (namedWidth 0 (numericSeedBanks (relayBanks p))))) :
    let values := numericSeedBanks (relayBanks p)
    let steps := namedSteps 0 (sourceCuts false n values) values
    CircuitCode.read (emitTerminal.output (Input.ofList (encode p).bits)).toList =
      some ⟨namedWidth 0 values+privateWidth steps,terminalChainProgram steps⟩ ∧
    run (terminalChainProgram steps) (relabel (chainLayout steps) (cleanInput ψ)) =
      relabel (chainLayout steps) (cleanInput (execute steps ψ)) :=
  ⟨emitTerminal_read p pos bound,terminalChainProgram_clean _ ψ⟩

theorem emitMergeFrame_workspace :
    ∃ C : ℕ, ∀ n, emitMergeFrame.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitMergeFrame.workspaceBits_le⟩

open Paper.Composition TerminalMergeRecords

/-- The gate source also determines the original merge-pair records. -/
def sourceMergePair : Query := sourcePairRecordQuery logicalWidthQuery emitBanks

theorem sourceMergePair_eval {n : ℕ} (p : Program (Fin n)) (pos : 0 < n)
    (j : Fin (nPairs (relayChain (ofOrdinary p)))) (w : (relayChain (ofOrdinary p)).Register) :
    let values := numericSeedBanks (relayBanks p)
    let tape := mergeTape (sourceCuts true n values) values
    sourceMergePair.eval (Input.ofList (encode p).bits) (mergePosition tape j.val (wireName w.val)) =
      encodePairRecord (Merge.inPair (relayChain (ofOrdinary p)) j.val w.val)
        (isTwoSided (relayChain (ofOrdinary p)) j.val w.val)
        (ownedBy (relayChain (ofOrdinary p)) j.val w.val)
        (routeTag (route (relayChain (ofOrdinary p)) j.val w.val)) :=
  sourcePairRecordQuery_relayed (ofOrdinary p) logicalWidthQuery emitBanks (Input.ofList (encode p).bits)
    (relayBanks p) (sourceWidth_accepted (read_encode_bits p)) (emitBanks_output p pos) (relayBanks_perm p) j w

end DepthReduction.Uniform.NativeSeedFrame

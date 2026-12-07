module

public import DepthReduction.Uniform.TerminalNamedCutPipeline

/-! # Parse the generated terminal stream at its native entry point -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalNamedCut

open Circuit CircuitCode TerminalChain TerminalCompose TerminalInput TerminalNameFlatten
  TerminalNamedBankEmit TerminalSerializedChain

theorem hadamardRow_sorted (n : ℕ) (ranks : List ℕ) :
    hadamardRow (cutMask n ranks) = sortedBoundaryRow (fun j : Fin n => decide (j.val ∈ ranks)) := by
  have labels : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro i hl hr
      simp [List.finRange]
  have gateMask (j : Fin n) : (cutMask n ranks).read j.val = decide (j.val ∈ ranks) := by
    simp [Input.read,cutMask,j.isLt]
  change ((List.range' 0 n).filter (cutMask n ranks).read).map GateCode.H = _
  rw [← List.range_eq_range',← labels,List.filter_map,List.map_map]
  change (((List.finRange n).filter fun j => (cutMask n ranks).read j.val).map
      fun j => GateCode.H j.val) = _
  have filtered : ((List.finRange n).filter fun j => (cutMask n ranks).read j.val) =
      ((List.finRange n).filter fun j => decide (j.val ∈ ranks)) :=
    List.filter_congr (fun j _ => gateMask j)
  rw [filtered]
  rfl

theorem reifyTerm_exact (n : ℕ) (term : List ℕ) (fits : ∀ r ∈ term, r < n) :
    (term.filterMap (GateCode.decodeWire n)).map Fin.val = term := by
  induction term with
  | nil => rfl
  | cons a term ih =>
    have ha : a < n := fits a (by simp)
    have tail : ∀ r ∈ term, r < n := fun r hr => fits r (List.mem_cons_of_mem _ hr)
    simp [GateCode.decodeWire,ha,ih tail]

def reifyStep (n : ℕ) (pair : List (List ℕ) × List ℕ) : Step (Fin n) :=
  ⟨pair.1.map (List.filterMap (GateCode.decodeWire n)),
    sortedBoundary (fun j => decide (j.val ∈ pair.2))⟩

theorem pairFields_reify (n : ℕ) (p : List (List ℕ) × List ℕ)
    (fits : ∀ term ∈ p.1, ∀ r ∈ term, r < n) :
    pairFields n p = chainFields [reifyStep n p] := by
  have bank : ((reifyStep n p).bank.map (List.map Fin.val)) = p.1 := by
    change (p.1.map (List.filterMap (GateCode.decodeWire n))).map (List.map Fin.val) = _
    rw [List.map_map]
    conv_rhs => rw [← List.map_id p.1]
    apply List.map_congr_left
    intro term h
    exact reifyTerm_exact n term (fits term h)
  have cut : (reifyStep n p).boundary.gates.map GateCode.encode =
      sortedBoundaryRow (fun j : Fin n => decide (j.val ∈ p.2)) := sortedBoundaryRow_encode _
  simp only [pairFields,chainFields,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    bankBytes,boundaryBytes,bank,cut,hadamardRow_sorted]
  rfl

theorem rankedBankNames_bounded (spectators : ℕ) (banks : NamedBanks)
    (bank : List (List ℕ)) (has : bank ∈ rankedBanks (compactRanks banks) banks) :
    ∀ term ∈ bank, ∀ r ∈ term, r < namedWidth spectators banks := by
  obtain ⟨src, mem, rfl⟩ := List.mem_map.mp has
  intro term ht r hr
  obtain ⟨t, inside, rfl⟩ := List.mem_map.mp ht
  obtain ⟨a, here, rfl⟩ := List.mem_map.mp hr
  have aFlat : a ∈ flatNames banks := List.mem_flatMap.mpr ⟨src,mem,List.mem_flatten.mpr ⟨t,inside,here⟩⟩
  have bound : compactRanks banks a < (flatNames banks).dedup.length :=
    List.idxOf_lt_length_of_mem (List.mem_dedup.mpr aFlat)
  exact bound.trans_le (Nat.le_add_right ..)

def namedPairs (cuts : List (List ℕ)) (banks : NamedBanks) : List (List (List ℕ) × List ℕ) :=
  (rankedBanks (compactRanks banks) banks).zip (numberedCuts cuts banks)

def namedSteps (spectators : ℕ) (cuts : List (List ℕ)) (banks : NamedBanks) :
    List (Step (Fin (namedWidth spectators banks))) :=
  (namedPairs cuts banks).map (reifyStep (namedWidth spectators banks))

theorem namedSteps_length (spectators : ℕ) (cuts : List (List ℕ)) (banks : NamedBanks)
    (same : cuts.length = banks.length) :
    (namedSteps spectators cuts banks).length = banks.length := by
  simp [namedSteps,namedPairs,rankedBanks,numberedCuts,same]

theorem namedSteps_fields (spectators : ℕ) (cuts : List (List ℕ)) (banks : NamedBanks) :
    chainFields (namedSteps spectators cuts banks) =
      (namedPairs cuts banks).flatMap (pairFields (namedWidth spectators banks)) := by
  unfold namedSteps
  rw [chainFields,List.flatMap_map]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro p hp
  have bg : p.1 ∈ rankedBanks (compactRanks banks) banks := by
    obtain ⟨i,hi,get⟩ := List.getElem_of_mem hp
    have hit : (namedPairs cuts banks)[i]? = some p := List.getElem?_eq_some_iff.mpr ⟨hi,get⟩
    exact List.mem_of_getElem? (List.getElem?_zip_eq_some.mp hit).1
  exact (pairFields_reify _ _ (rankedBankNames_bounded spectators banks p.1 bg)).symm

theorem namedSteps_degree (spectators : ℕ) (cuts : List (List ℕ)) (banks : NamedBanks)
    (degree : ∀ bank ∈ banks, ∀ term ∈ bank, (term : List ℕ).length ≤ 12) :
    ∀ st ∈ namedSteps spectators cuts banks, ∀ t ∈ st.bank, (t : List (Fin (namedWidth spectators banks))).length ≤ 12 := by
  intro st hs t ht
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
  have bg : p.1 ∈ rankedBanks (compactRanks banks) banks := by
    obtain ⟨i,hi,get⟩ := List.getElem_of_mem hp
    have hit : (namedPairs cuts banks)[i]? = some p := List.getElem?_eq_some_iff.mpr ⟨hi,get⟩
    exact List.mem_of_getElem? (List.getElem?_zip_eq_some.mp hit).1
  obtain ⟨bank,hb,eq⟩ := List.mem_map.mp bg
  obtain ⟨term,hm,rfl⟩ := List.mem_map.mp ht
  rw [← eq] at hm
  obtain ⟨src,hsrc,rfl⟩ := List.mem_map.mp hm
  exact (List.length_filterMap_le ..).trans (by simpa only [List.length_map] using degree bank hb src hsrc)

theorem namedChainSerializer_output (spectators : ℕ) (cuts : List (List ℕ)) (banks : NamedBanks)
    (known : cuts.flatten ⊆ flatNames banks) (same : cuts.length = banks.length)
    (bound : banks.length ≤ 4)
    (degree : ∀ bank ∈ banks, ∀ term ∈ bank, (term : List ℕ).length ≤ 12) :
    namedChainSerializer.output (namedChainInput spectators cuts banks) =
      Input.ofList (terminalChainCode (namedSteps spectators cuts banks)).bits := by
  rw [namedChainSerializer,Transducer.comp_output,namedChainFrameSerializer_output spectators cuts banks known same bound]
  change terminalChainSerializer.output
    (frameTape (namedWidth spectators banks) ((namedPairs cuts banks).flatMap (pairFields (namedWidth spectators banks)))) = _
  rw [← namedSteps_fields spectators cuts banks]
  apply terminalChainSerializer_output
  · rwa [namedSteps_length spectators cuts banks same]
  · exact namedSteps_degree spectators cuts banks degree

/-- A fixed transducer emits the exact native program on the generated
compact name chart, from named banks and named cuts. -/
theorem namedChainSerializer_read (spectators : ℕ) (cuts : List (List ℕ)) (banks : NamedBanks)
    (known : cuts.flatten ⊆ flatNames banks) (same : cuts.length = banks.length)
    (bound : banks.length ≤ 4)
    (degree : ∀ bank ∈ banks, ∀ term ∈ bank, (term : List ℕ).length ≤ 12) :
    CircuitCode.read (namedChainSerializer.output (namedChainInput spectators cuts banks)).toList =
      some ⟨namedWidth spectators banks+privateWidth (namedSteps spectators cuts banks),
        terminalChainProgram (namedSteps spectators cuts banks)⟩ := by
  rw [namedChainSerializer_output spectators cuts banks known same bound degree,Input.toList_ofList,
    ← terminalChainCode_encode,CircuitCode.read_encode_bits]

end DepthReduction.Uniform.TerminalNamedCut

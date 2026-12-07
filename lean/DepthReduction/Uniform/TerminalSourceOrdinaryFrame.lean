module

public import DepthReduction.Uniform.TerminalSourceNamedFrame
public import DepthReduction.Uniform.TerminalSeedBank

/-! # Framed cuts for the ordinary source reconstruction

The source-clock banks and the terminal write-only bank may use their
tape order. Each is a permutation of the corresponding manuscript
diagonal, so the cut support and degree condition are unchanged.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalSourceOrdinaryFrame

open Circuit CircuitCode Manuscript TerminalNameFlatten TerminalSeedBank TerminalSourceNamedFrame
  TerminalSerializedChain TerminalNamedCut TerminalCompose SerializedSeedNames

def tapeRelayBanks {n : ℕ} (p : Program (Fin n)) : List (Bank.Poly (Seed.Wire n)) :=
  List.ofFn fun j : Fin (p.length+1) =>
    if j.val < p.length then bankFromTape n (Input.ofList (encode p).bits) j.val
    else finalBankFromTape n (Input.ofList (encode p).bits) p.length

theorem tapeRelayBanks_length {n : ℕ} (p : Program (Fin n)) :
    (tapeRelayBanks p).length = p.length+1 := List.length_ofFn

private theorem relay_bank_at {n : ℕ} (S : Source n) (j : ℕ)
    (hj : j < (relayChain S).banks.length) :
    (relayChain S).banks[j]? = some (Relay.bankPoly S j) := by
  have h : j < S.blocks.length := by rwa [S.blocks_length, ← relayed_blocks S]
  have bank := chainBanks_getElem? 0 (fun _ => []) S.blocks j h
  rw [Nat.zero_add] at bank
  have located : Relay.blockAt S j = S.blocks[j] := by
    unfold Relay.blockAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    rfl
  unfold Relay.bankPoly
  rw [located]
  exact bank

theorem tapeRelayBanks_perm {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    List.Forall₂ List.Perm (tapeRelayBanks p) (relayChain (ofOrdinary p)).banks := by
  let S := ofOrdinary p
  let banks : List (Bank.Poly (Seed.Wire n)) := (relayChain S).banks
  change List.Forall₂ List.Perm (tapeRelayBanks p) banks
  rw [List.forall₂_iff_get]
  have len : banks.length = p.length+1 := (relayed_blocks S).trans
    (congrArg (·+1) (ofOrdinary_tDepth p))
  refine ⟨(tapeRelayBanks_length p).trans len.symm, ?_⟩
  intro j h₁ h₂
  have bank : banks[j]? = some (Relay.bankPoly S j) := relay_bank_at S j h₂
  have same : banks[j] = Relay.bankPoly S j := by
    exact Option.some.inj ((List.getElem?_eq_getElem h₂).symm.trans bank)
  change (tapeRelayBanks p)[j].Perm banks[j]
  rw [same]
  let f (i : Fin (p.length+1)) := if i.val < p.length then
    bankFromTape n (Input.ofList (encode p).bits) i.val else
      finalBankFromTape n (Input.ofList (encode p).bits) p.length
  have idx : j < (List.ofFn f).length := h₁
  have value := List.getElem_ofFn (f := f) (i := j) idx
  change (tapeRelayBanks p)[j]'h₁ =
    (if j < p.length then bankFromTape n (Input.ofList (encode p).bits) j
      else finalBankFromTape n (Input.ofList (encode p).bits) p.length) at value
  rw [value]
  by_cases h : j < p.length
  · simpa only [h, ite_true] using bankFromTape_relayed p ⟨j,h⟩ ordinary
  · have he : j = p.length := by
      have bound : j < p.length+1 := by simpa only [tapeRelayBanks_length] using h₁
      omega
    subst j
    simpa only [Nat.lt_irrefl, ite_false] using finalBankFromTape_relayed p ordinary

theorem tapeRelayBanks_degree {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    ∀ bank ∈ numericSeedBanks (tapeRelayBanks p), ∀ term ∈ bank, (term : List ℕ).length ≤ 12 := by
  intro bank hb term ht
  obtain ⟨raw, hr, rfl⟩ := List.mem_map.mp hb
  obtain ⟨j, hj, same⟩ := List.mem_iff_getElem.mp hr
  obtain ⟨t, inside, rfl⟩ := List.mem_map.mp ht
  have related := tapeRelayBanks_perm p ordinary
  let banks : List (Bank.Poly (Seed.Wire n)) := (relayChain (ofOrdinary p)).banks
  have perm : List.Forall₂ List.Perm (tapeRelayBanks p) banks := related
  have here : j < banks.length := by rw [← perm.length_eq]; exact hj
  have actual : (tapeRelayBanks p)[j].Perm banks[j] := (List.forall₂_iff_get.mp perm).2 j hj here
  rw [same] at actual
  have hTerm : t ∈ banks[j] := actual.mem_iff.mp inside
  have h : t.length ≤ 4 := relayChain_degreeLE (ofOrdinary p) banks[j] (List.getElem_mem here) t hTerm
  exact (List.length_map ..).trans_le (h.trans (by decide))

/-- Source-native bytes through the exact framing and terminal parser.
Only the verified output of the source bank serializer is supplied. -/
theorem ordinarySourceTerminalSerializer_read {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (banks : Transducer) (spectators : Query) (m : ℕ)
    (exactSpectators : spectators.eval (Input.ofList (encode p).bits) 0 = m)
    (exactBanks : banks.output (Input.ofList (encode p).bits) =
      nestedNameTape (numericSeedBanks (tapeRelayBanks p)))
    (bound : p.length+1 ≤ 4) :
    let values := numericSeedBanks (tapeRelayBanks p)
    let ss := namedSteps m (sourceCuts false n values) values
    CircuitCode.read ((sourceTerminalSerializer logicalWidthQuery spectators banks).output
      (Input.ofList (encode p).bits)).toList =
      some ⟨namedWidth m values+privateWidth ss, terminalChainProgram ss⟩ := by
  let input := Input.ofList (encode p).bits
  have w : logicalWidthQuery.eval input 0 = n :=
    sourceWidth_accepted (read_encode_bits p)
  have length : (numericSeedBanks (tapeRelayBanks p)).length ≤ 4 := by
    simpa only [numericSeedBanks, List.length_map, tapeRelayBanks_length] using bound
  exact sourceTerminalSerializer_read logicalWidthQuery spectators banks input n m _
    w exactSpectators exactBanks length (tapeRelayBanks_degree p ordinary)

/-- The same assembly produces the merge-facing framed tape (with
the leading cut) or the terminal-facing framed tape, for any source
depth for which the supplied bank serializer is correct. -/
theorem ordinarySourceNamedFrame_output {n : ℕ} (p : Program (Fin n)) (merge : Bool)
    (banks : Transducer) (spectators : Query) (m : ℕ)
    (exactSpectators : spectators.eval (Input.ofList (encode p).bits) 0 = m)
    (exactBanks : banks.output (Input.ofList (encode p).bits) =
      nestedNameTape (numericSeedBanks (tapeRelayBanks p))) :
    let values := numericSeedBanks (tapeRelayBanks p)
    (sourceNamedFrameAt merge logicalWidthQuery spectators banks).output (Input.ofList (encode p).bits) =
      namedChainInput m (sourceCuts merge n values) values :=
  sourceNamedFrameAt_output merge logicalWidthQuery spectators banks _ n m _
    (sourceWidth_accepted (read_encode_bits p)) exactSpectators exactBanks

open TerminalChain in
/-- At the terminal seam the decoded program cleans its private work
on every input of the compact name chart. -/
theorem ordinarySourceTerminalSerializer_clean {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (banks : Transducer) (spectators : Query) (m : ℕ)
    (exactSpectators : spectators.eval (Input.ofList (encode p).bits) 0 = m)
    (exactBanks : banks.output (Input.ofList (encode p).bits) =
      nestedNameTape (numericSeedBanks (tapeRelayBanks p)))
    (bound : p.length+1 ≤ 4)
    (ψ : Ket (Fin (namedWidth m (numericSeedBanks (tapeRelayBanks p))))) :
    let values := numericSeedBanks (tapeRelayBanks p)
    let ss := namedSteps m (sourceCuts false n values) values
    CircuitCode.read ((sourceTerminalSerializer logicalWidthQuery spectators banks).output
      (Input.ofList (encode p).bits)).toList =
      some ⟨namedWidth m values+privateWidth ss, terminalChainProgram ss⟩ ∧
    run (terminalChainProgram ss) (relabel (chainLayout ss) (cleanInput ψ)) =
      relabel (chainLayout ss) (cleanInput (execute ss ψ)) :=
  ⟨ordinarySourceTerminalSerializer_read p ordinary banks spectators m exactSpectators exactBanks bound,
    terminalChainProgram_clean _ ψ⟩

end DepthReduction.Uniform.TerminalSourceOrdinaryFrame

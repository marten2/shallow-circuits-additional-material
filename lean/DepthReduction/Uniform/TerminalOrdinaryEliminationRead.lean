module

public import DepthReduction.Uniform.TerminalOrdinaryElimination
public import DepthReduction.Uniform.TerminalMergeBanksLookup
public import DepthReduction.Uniform.TerminalIndexedVirtual

/-! # Ordered sender coordinates in the ordinary source bank tape

Read the bank, monomial, and literal at a shared runtime request. Each
view is obtained from the checked ordinary source bank generator. The
address is preserved when a smaller virtual tape is read.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalOrdinaryElimination

open Circuit CircuitCode SerializedScan Manuscript TerminalNameFlatten TerminalNamedCut
  TerminalSerializedChain TerminalSeedSerialize TerminalSourceOrdinaryComplete
  TerminalSourceOrdinaryFrame TerminalSourceNamedFrame SerializedSeedNames
  ShorProductCandidateTape ShorProductExtensionPacking ShorWideStream
  ShorProductCoefficientStream

private theorem queryDegreePositive (q : Query) : 0 < q.outputDegree := by
  induction q <;> simp only [Query.outputDegree] <;> first | omega | exact Nat.mul_pos (by omega) (by omega)

def sourceBankTape (degree : ℕ) (bank : Query) : Transducer :=
  reindexTape degree (indexedPrecompose bank.outputDegree
    (TerminalMergeBanks.indexedBank bank.outputDegree) ordinaryBanks) bank

theorem sourceBankTape_output {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (degree : ℕ) (bank : Query) (i b : ℕ)
    (fit : i < ((encode p).bits.length+2)^degree)
    (bVal : bank.eval (Input.ofList (encode p).bits) i = b)
    (bFit : b < (numericSeedBanks (tapeRelayBanks p)).length) :
    indexedOutput degree (sourceBankTape degree bank) (Input.ofList (encode p).bits) i =
      Input.ofList (putBank (numericSeedBanks (tapeRelayBanks p))[b]) := by
  let t := Input.ofList (encode p).bits
  let banks := numericSeedBanks (tapeRelayBanks p)
  have br : b < (t.length+2)^bank.outputDegree := bVal ▸ bank.eval_lt t i
  have bInner : b < ((ordinaryBanks.output t).length+2)^bank.outputDegree := by
    have enough : banks.length ≤ (ordinaryBanks.output t).length := by
      rw [ordinaryBanks_output p ordinary]
      simp [banks,nestedNameTape,Input.ofList,putList,putNat]
    have growth : (ordinaryBanks.output t).length+2 ≤
        ((ordinaryBanks.output t).length+2)^bank.outputDegree := by
      simpa only [Nat.pow_one] using
        Nat.pow_le_pow_right (show 0 < (ordinaryBanks.output t).length+2 by omega)
          (Nat.succ_le_of_lt (queryDegreePositive bank))
    have hb : b < banks.length := bFit
    omega
  rw [sourceBankTape,reindexTape_output _ _ _ _ _ _ _ fit br bVal,
    indexedPrecompose_output _ _ _ _ _ _ br bInner,ordinaryBanks_output p ordinary,
    TerminalMergeBanks.indexedBank_output _ _ _ (by rwa [ordinaryBanks_output p ordinary] at bInner),
    List.getElem?_eq_getElem bFit,Option.map_some,Option.getD_some]

def sourceTermTape (degree : ℕ) (bank mono : Query) : Transducer :=
  indexedComp degree (TerminalMergeBanks.framedRecord TerminalNamedCut.walkTerm)
    (indexedJoin degree (indexedUnaryValue degree mono) (sourceBankTape degree bank))

theorem sourceTermTape_output {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (degree : ℕ) (bank mono : Query) (i b m : ℕ)
    (fit : i < ((encode p).bits.length+2)^degree)
    (bVal : bank.eval (Input.ofList (encode p).bits) i = b)
    (mVal : mono.eval (Input.ofList (encode p).bits) i = m)
    (bFit : b < (numericSeedBanks (tapeRelayBanks p)).length)
    (mFit : m < ((numericSeedBanks (tapeRelayBanks p))[b] : List (List ℕ)).length) :
    indexedOutput degree (sourceTermTape degree bank mono) (Input.ofList (encode p).bits) i =
      Input.ofList (putTerm (numericSeedBanks (tapeRelayBanks p))[b][m]) := by
  rw [sourceTermTape,indexedComp_output _ _ _ _ _ fit,indexedJoin_output _ _ _ _ _ fit,
    indexedUnaryValue_output _ _ _ _ fit,mVal,sourceBankTape_output p ordinary degree bank i b fit bVal bFit,
    Input.append_ofList]
  exact TerminalMergeBanks.framedRecord_output putTerm TerminalNamedCut.walkTerm walkTerm_scans _ m mFit

def sourceLiteralTape (degree : ℕ) (bank mono literal : Query) : Transducer :=
  indexedComp degree (TerminalMergeBanks.framedRecord walkLiteral)
    (indexedJoin degree (indexedUnaryValue degree literal) (sourceTermTape degree bank mono))

def sourceLiteralQuery (degree : ℕ) (bank mono literal : Query) : Query :=
  let tape := sourceLiteralTape degree bank mono literal
  .pullbackAt degree logicalWidthQuery tape.lengthQuery tape.bitQuery

theorem unaryHeader_eval (a : ℕ) (tail : List Bool) :
    logicalWidthQuery.eval (Input.ofList (putNat a++tail)) 0 = a := by
  let t := Input.ofList (putNat a++tail)
  let cap := (t.length+2)^2
  have wide : t.length+2 ≤ cap := by
    simpa using Nat.pow_le_pow_right (show 0 < t.length+2 by omega) (by decide : 1 ≤ (2:ℕ))
  let hp : 0 < cap := by omega
  let s : Fin 2 → Fin cap := fun _ => ⟨0,hp⟩
  change ((unary 0 1).run hp t 0 s 1).val = _
  exact (unary_correct t 0 (by omega : 1 < cap) s 0 1 (by decide) [] tail a rfl
    (by omega : t.length < cap) rfl).2.1

theorem sourceLiteralQuery_eval {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (degree : ℕ) (bank mono literal : Query) (i b m a : ℕ)
    (fit : i < ((encode p).bits.length+2)^degree)
    (bVal : bank.eval (Input.ofList (encode p).bits) i = b)
    (mVal : mono.eval (Input.ofList (encode p).bits) i = m)
    (aVal : literal.eval (Input.ofList (encode p).bits) i = a)
    (bFit : b < (numericSeedBanks (tapeRelayBanks p)).length)
    (mFit : m < ((numericSeedBanks (tapeRelayBanks p))[b] : List (List ℕ)).length)
    (aFit : a < ((numericSeedBanks (tapeRelayBanks p))[b][m] : List ℕ).length) :
    (sourceLiteralQuery degree bank mono literal).eval (Input.ofList (encode p).bits) i =
      (numericSeedBanks (tapeRelayBanks p))[b][m][a] := by
  change logicalWidthQuery.eval (indexedOutput degree (sourceLiteralTape degree bank mono literal)
    (Input.ofList (encode p).bits) i) 0 = _
  rw [sourceLiteralTape,indexedComp_output _ _ _ _ _ fit,indexedJoin_output _ _ _ _ _ fit,
    indexedUnaryValue_output _ _ _ _ fit,aVal,sourceTermTape_output p ordinary degree bank mono
      i b m fit bVal mVal bFit mFit,Input.append_ofList,putTerm,
    TerminalMergeBanks.framedRecord_output putNat walkLiteral walkLiteral_scans _ a aFit]
  simpa only [List.append_nil] using unaryHeader_eval (numericSeedBanks (tapeRelayBanks p))[b][m][a] []

def bankSizeQuery (degree : ℕ) (bank : Query) : Query :=
  let view := sourceBankTape degree bank
  .pullbackAt degree logicalWidthQuery view.lengthQuery view.bitQuery

theorem bankSizeQuery_eval {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (degree : ℕ) (bank : Query) (i b : ℕ) (fit : i < ((encode p).bits.length+2)^degree)
    (bVal : bank.eval (Input.ofList (encode p).bits) i = b)
    (bFit : b < (numericSeedBanks (tapeRelayBanks p)).length) :
    (bankSizeQuery degree bank).eval (Input.ofList (encode p).bits) i =
      ((numericSeedBanks (tapeRelayBanks p))[b] : List (List ℕ)).length := by
  change logicalWidthQuery.eval (indexedOutput degree (sourceBankTape degree bank)
    (Input.ofList (encode p).bits) i) 0 = _
  rw [sourceBankTape_output p ordinary degree bank i b fit bVal bFit,putBank,putList,unaryHeader_eval]

def arityQuery (degree : ℕ) (bank mono : Query) : Query :=
  let view := sourceTermTape degree bank mono
  .pullbackAt degree logicalWidthQuery view.lengthQuery view.bitQuery

theorem arityQuery_eval {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (degree : ℕ) (bank mono : Query) (i b m : ℕ) (fit : i < ((encode p).bits.length+2)^degree)
    (bVal : bank.eval (Input.ofList (encode p).bits) i = b)
    (mVal : mono.eval (Input.ofList (encode p).bits) i = m)
    (bFit : b < (numericSeedBanks (tapeRelayBanks p)).length)
    (mFit : m < ((numericSeedBanks (tapeRelayBanks p))[b] : List (List ℕ)).length) :
    (arityQuery degree bank mono).eval (Input.ofList (encode p).bits) i =
      ((numericSeedBanks (tapeRelayBanks p))[b][m] : List ℕ).length := by
  change logicalWidthQuery.eval (indexedOutput degree (sourceTermTape degree bank mono)
    (Input.ofList (encode p).bits) i) 0 = _
  rw [sourceTermTape_output p ordinary degree bank mono i b m fit bVal mVal bFit mFit,
    putTerm,putList,unaryHeader_eval]

end DepthReduction.Uniform.TerminalOrdinaryElimination

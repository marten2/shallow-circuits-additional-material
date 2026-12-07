module

public import DepthReduction.Uniform.TerminalMergeOverlayRows
public import DepthReduction.Uniform.TerminalMergeCompactEntrySupport
public import DepthReduction.Uniform.TerminalMergeCompactEntryAlphabet
public import DepthReduction.Uniform.TerminalMergeCollectedTransfer

/-! # Exact decoding and action for the six-clock runtime overlay -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit CircuitCode Manuscript Manuscript.Pair
open RuntimeEntryOverlay (Legal)
open ShorIntervalTreeClock (gates)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- Each row contains one block per round. The first three clocks use
the original transfer's address formula. The last three use the
relocated compact-entry rows without altering their gate order. -/
def ordinaryOverlayRows {n k : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (entry : Fin k → Program (Fin (ordinaryCollectedDenseWidth p ord k)))
    (c r : ℕ) : List GateCode :=
  if c < 3 then transferClockBlock (ordinaryTransferValue (Input.ofList (encode p).bits)) n k c r
  else if h : r < k then ((encode (entry ⟨r,h⟩)).clocks[c-3]?).getD []
  else []

private theorem range_clockJoin {A : Type} (f : ℕ → A) :
    (List.range 6).map f = (List.range 3).map f ++ (List.range 3).map (fun c => f (c+3)) := rfl

private theorem overlay_decode_append (W : ℕ) (as bs : List (List GateCode)) (p q : Program (Fin W))
    (hp : read (⟨W,as⟩ : CircuitCode).bits = some ⟨W,p⟩)
    (hq : read (⟨W,bs⟩ : CircuitCode).bits = some ⟨W,q⟩) :
    read (⟨W,as++bs⟩ : CircuitCode).bits = some ⟨W,p++q⟩ := by
  have dec (xs : List (List GateCode)) (r : Program (Fin W))
      (h : read (⟨W,xs⟩ : CircuitCode).bits = some ⟨W,r⟩) :
      xs.mapM (decodeClock W) = some r := by
    rw [read_bits] at h
    change Option.map (fun v => (⟨W,v⟩ : Σ n, Program (Fin n))) (xs.mapM (decodeClock W)) = _ at h
    cases seen : xs.mapM (decodeClock W) with
    | none => rw [seen] at h; cases h
    | some v =>
      rw [seen] at h
      exact congrArg some (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj h)).2)
  rw [read_bits]
  change Option.map (fun v => (⟨W,v⟩ : Σ n, Program (Fin n))) ((as++bs).mapM (decodeClock W)) = _
  rw [List.mapM_append,dec as p hp,dec bs q hq]
  rfl

/-- The streamed row order decodes to the transfer and all input
exteriors with phase one on arbitrary ambient kets. This proof works
for any source-relocated entries with the checked ownership answers. -/
theorem ordinaryOverlay_read {n k : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (entry : Fin k → Program (Fin (ordinaryCollectedDenseWidth p ord k)))
    (three : ∀ i, depth (entry i) = 3)
    (owned : ∀ i w, Relay.Touches (entry i) w →
      ordinaryEntryRound p ord k (ordinaryDenseCollectedChart p ord k w) = i.val)
    (action : ∀ i ξ, run ((entry i).map (Layer.rename (ordinaryDenseCollectedChart p ord k))) ξ =
      run (collectedEntryProgram (ordinaryPreparationSet p ord k) n i (ordinaryCollectedRoundOrigins p ord k i)) ξ) :
    let W := ordinaryCollectedDenseWidth p ord k
    let ops := ordinaryPreparationSet p ord k
    let rows := ordinaryOverlayRows p ord entry
    ∃ (q : Program (Fin W)),
      read (RuntimeEntryOverlay.code W k rows).bits = some ⟨W,q⟩ ∧ depth q = 6 ∧
      ∀ ξ, run (q.map (Layer.rename (ordinaryDenseCollectedChart p ord k))) ξ =
        run (collectedEntryProduct ops n (ordinaryCollectedRoundOrigins p ord k) (batchResourceTransfer ops n)) ξ := by
  intro W ops rows
  let root := Input.ofList (encode p).bits
  let chart := ordinaryDenseCollectedChart p ord k
  let label : Fin k ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  let r := fun i : Fin k => collectedEntryProgram ops n i (ordinaryCollectedRoundOrigins p ord k i)
  obtain ⟨compact,compactDepth,compactRows,compactAction⟩ := ownedClockOverlay_encode entry label
    (fun w => ordinaryEntryRound p ord k (chart w)) owned three (List.finRange k) (List.nodup_finRange k)
  obtain ⟨transfer,transferRead,transferDepth,transferAction⟩ := ordinaryDenseTransferRows_read p ord k
  let tr := (List.range 3).map (fun c => (List.range k).flatMap (transferClockBlock (ordinaryTransferValue root) n k c))
  change read (⟨W,tr⟩ : CircuitCode).bits = _ at transferRead
  have clocks : (RuntimeEntryOverlay.code W k rows).clocks = tr ++ (encode compact).clocks := by
    change (List.range 6).map (RuntimeEntryOverlay.row k rows) = _
    rw [range_clockJoin,compactRows]
    apply congrArg₂ List.append
    · apply List.map_congr_left
      intro c hc
      have valid : c < 3 := List.mem_range.mp hc
      change (List.range k).flatMap (rows c) = _
      apply List.flatMap_congr
      intro r _
      simp only [rows,ordinaryOverlayRows,ite_eq_left valid,root]
    · apply List.map_congr_left
      intro c hc
      change (List.range k).flatMap (ordinaryOverlayRows p ord entry (c+3)) = _
      rw [← List.map_coe_finRange_eq_range,List.flatMap_map]
      apply List.flatMap_congr
      intro i _
      rw [ordinaryOverlayRows,ite_eq_right (by omega : ¬c+3 < 3),dite_eq_left i.isLt,Nat.add_sub_cancel]
  let q := transfer ++ compact
  refine ⟨q,?_,?_,?_⟩
  · have codeEq : RuntimeEntryOverlay.code W k rows = ⟨W,tr ++ (encode compact).clocks⟩ := by
      exact congrArg (CircuitCode.mk W) clocks
    rw [codeEq]
    exact overlay_decode_append W tr _ transfer compact transferRead (read_encode_bits compact)
  · change depth (transfer ++ compact) = 6
    change transfer.length = 3 at transferDepth
    change compact.length = 3 at compactDepth
    simp only [depth,List.length_append,transferDepth,compactDepth]
  · have fold (l : List (Fin k)) (ξ : Ket (OrdinaryEntryAmbient p ord k)) :
        run ((l.flatMap entry).map (Layer.rename chart)) ξ = run (l.flatMap r) ξ := by
      induction l generalizing ξ with
      | nil => rfl
      | cons i l ih =>
        rw [List.flatMap_cons,List.map_append,List.flatMap_cons,run_append,run_append,ih]
        exact congrArg (run (l.flatMap r)) (action i ξ)
    intro ξ
    change run ((transfer ++ compact).map (Layer.rename chart)) ξ = _
    rw [List.map_append,run_append,transferAction,renameRun_congr chart compact _ compactAction,fold]
    exact ((collectedEntryProduct_exact ops n (ordinaryCollectedRoundOrigins p ord k)
      (batchResourceTransfer ops n) (fun _ => rfl)).2 ξ).symm

end

end DepthReduction.Uniform.TerminalMergeReceiver

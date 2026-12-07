module

public import DepthReduction.Uniform.TerminalMergeGlobalExitAxis
public import DepthReduction.Uniform.TerminalMergeRuntimeExitAxis

/-! # The routed global correction axis reader uses the ordinary source -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver.GlobalExitAxis

open Circuit CircuitCode Manuscript Merge Manuscript.Pair TransferExecutor

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- Controlled-axis codes with both ports in the common physical chart. -/
def ordinaryRows {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (k r : ℕ) : List ExitAxisCode :=
  (RuntimeExitAxis.codes p ord r).map fun a =>
    ⟨a.x,RuntimeAddress.portValue p ord k r a.control,RuntimeAddress.portValue p ord k r a.target⟩

def ordinaryHandler (C E j k : ℕ) (root : Input) :=
  handler (RuntimeAddress.handler C E j root) (RuntimeExitAxis.handler C E j root)
    RuntimeExitAxis.Request.count RuntimeExitAxis.Request.field k

/-- Requests are taken from the encoded circuit, including the factor-bank
numbering used for each local resource and the predecessor's origin record. -/
theorem ordinaryHandler_realizes_of_fits (C E j : ℕ) {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (fits : PaddedCompilerGraphFits j (paddingSize C E (Input.ofList (encode p).bits).length)
      (Input.ofList (encode p).bits)) (k : ℕ) (valid : k ≤ j+1) :
    (ordinaryHandler C E j k (Input.ofList (encode p).bits)).Realizes (answer (ordinaryRows p ord k) k) := by
  let root := Input.ofList (encode p).bits
  let address := RuntimeAddress.handler C E j root
  let localRead := RuntimeExitAxis.handler C E j root
  apply handler_realizes address localRead RuntimeExitAxis.Request.count RuntimeExitAxis.Request.field k
    (ordinaryRows p ord k)
  · intro r hr
    let i : Fin (j+1) := ⟨r, hr.trans_le valid⟩
    simpa only [ordinaryRows,List.length_map] using RuntimeExitAxis.count_runs C E j p ord fits i
  · intro r hr a ha f
    let i : Fin (j+1) := ⟨r, hr.trans_le valid⟩
    let i' : Fin k := ⟨r,hr⟩
    have length : (ordinaryRows p ord k r).length = (RuntimeExitAxis.codes p ord r).length :=
      List.length_map _
    let axis : Fin (RuntimeExitAxis.codes p ord r).length := ⟨a,length ▸ ha⟩
    let raw := (RuntimeExitAxis.codes p ord r)[a]
    have read := RuntimeExitAxis.field_runs C E j p ord fits i axis f
    simp only [ordinaryRows,List.getElem_map]
    cases f with
    | opcode => exact read
    | control => exact ⟨raw.control,read,RuntimeAddress.port_runs C E j p ord fits k valid i' raw.control⟩
    | target => exact ⟨raw.target,read,RuntimeAddress.port_runs C E j p ord fits k valid i' raw.target⟩



/-- Read the requested occurrence, counting the deepest round first. -/
theorem ordinaryHandler_nth_of_fits (C E j : ℕ) {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (fits : PaddedCompilerGraphFits j (paddingSize C E (Input.ofList (encode p).bits).length)
      (Input.ofList (encode p).bits)) (k : ℕ) (valid : k ≤ j+1)
    (axis : Fin (RuntimeExit.blocks (ordinaryRows p ord k) k).length) (f : ExitAxisField) :
    let root := Input.ofList (encode p).bits
    CallRuns (ordinaryHandler C E j k root).step ((ordinaryHandler C E j k root).start (.field axis.val f))
      (f.value (RuntimeExit.blocks (ordinaryRows p ord k) k)[axis.val]) := by
  apply ordinaryHandler_realizes_of_fits C E j p ord fits k valid
  rw [answer,List.getElem?_eq_getElem axis.isLt]
  rfl

private theorem callRuns_unique {S : Type} {step : S → Call S} {s : S} {v u : ℕ}
    (left : CallRuns step s v) (right : CallRuns step s u) : v = u := by
  induction left generalizing u with
  | ret h =>
    cases right with
    | ret h' => exact Call.return.inj (h.symm.trans h')
    | more h' _ => rw [h] at h'; cases h'
  | more h _ ih =>
    cases right with
    | ret h' => rw [h] at h'; cases h'
    | more h' next =>
      have same := Call.continue.inj (h.symm.trans h')
      cases same
      exact ih next

/-- The arithmetic source address is exactly the dense embedding read
by the same handler. Both reports use the same local gate port. -/
theorem ordinaryPortValue_placement_of_fits (C E j : ℕ) {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (fits : PaddedCompilerGraphFits j (paddingSize C E (Input.ofList (encode p).bits).length)
      (Input.ofList (encode p).bits)) (k : ℕ) (valid : k ≤ j+1) (i : Fin k) :
    let ops := ordinaryPreparationSet p ord k
    ∃ e : Fin (CanonicalMergeOldWidth (ops i).state) ↪ Fin (ordinaryCollectedDenseWidth p ord k),
      e.trans (ordinaryDenseCollectedChart p ord k) =
        collectedRoundPlacement ops n i (ordinaryCollectedRoundOrigins p ord k i) ∧
      ∀ x, RuntimeAddress.portValue p ord k i.val x.val = (e x).val := by
  intro ops
  obtain ⟨_,found⟩ := RuntimeAddress.ordinaryHandler_exact_of_fits C E j p ord fits k valid
  obtain ⟨e,exact_,chart⟩ := found i
  exact ⟨e,chart,fun x => callRuns_unique (RuntimeAddress.port_runs C E j p ord fits k valid i x.val) (exact_ x)⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver.GlobalExitAxis

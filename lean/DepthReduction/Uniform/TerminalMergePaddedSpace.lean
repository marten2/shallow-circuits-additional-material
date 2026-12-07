module

public import DepthReduction.Uniform.TerminalMergePaddedStream
public import DepthReduction.Uniform.TerminalMergePaddedPacket

/-! # Workspace of the fixed padded evaluator on the actual source -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit CircuitCode TerminalSeedSerialize MergeViewDriver

noncomputable section

/-- A fixed source query for the largest local input view. -/
def paddedViewBoundQuery (C E : ℕ) : Query :=
  let n : Query := .counter ⟨0,0,.set 0 .length⟩
  let frame : Query := .arithAt .add (.arithAt .mul (smallQuery 3) (paddedSizeQuery C E)) (smallQuery 1)
  .arithAt .add n (.arithAt .sub frame n)

theorem paddedViewBoundQuery_eval (C E : ℕ) (root : Input) (i : ℕ) :
    (paddedViewBoundQuery C E).eval root i = paddedViewBound C E root.length := by
  let n : Query := .counter ⟨0,0,.set 0 .length⟩
  have read : n.eval root i = root.length := by
    change root.length % (root.length+2)^1 = _
    rw [pow_one,Nat.mod_eq_of_lt (by omega)]
  change n.eval root i + ((smallQuery 3).eval root i * (paddedSizeQuery C E).eval root i +
    (smallQuery 1).eval root i - n.eval root i) = _
  rw [read,smallQuery_eval,smallQuery_eval,paddedSizeQuery_eval]
  unfold paddedViewBound
  omega

/-- Capacity, padding, and the round cutoff can all be computed before
streaming by ordinary fixed queries on the same input. -/
def paddedCapacityQuery (C E : ℕ) : Query :=
  paddedPowerQuery (.arithAt .add (paddedViewBoundQuery C E) (smallQuery 2))
    (paddedTableDegree (paddedStage C E)+1)

theorem paddedCapacityQuery_eval (C E : ℕ) (root : Input) (i : ℕ) :
    (paddedCapacityQuery C E).eval root i =
      paddedTableCapacity (paddedStage C E) (paddedViewBound C E root.length) := by
  rw [paddedCapacityQuery,paddedPowerQuery_eval]
  change ((paddedViewBoundQuery C E).eval root i+(smallQuery 2).eval root i)^_ = _
  rw [paddedViewBoundQuery_eval,smallQuery_eval]
  rfl

def paddedSetupBits (C E N : ℕ) :=
  ordinaryMergeRoundCount.workspaceBits N + (paddedSizeQuery C E).workspaceBits N +
    (paddedCapacityQuery C E).workspaceBits N

theorem paddedSetupBits_le (C E : ℕ) :
    ∃ B, ∀ N, paddedSetupBits C E N ≤ B * Nat.clog 2 (N+2) := by
  let charge := fun q : Query => q.workWords*q.workDegree
  refine ⟨charge ordinaryMergeRoundCount + charge (paddedSizeQuery C E) + charge (paddedCapacityQuery C E),?_⟩
  intro N
  simp only [paddedSetupBits,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add (Query.workspaceBits_le _ _) (Query.workspaceBits_le _ _))
    (Query.workspaceBits_le _ _)

/-- Costs the injective phase packet, initial queries, and five scalar
words for machine parameters. A capacity-sized positive integer itself
can use one more bit than a register below that capacity. -/
def paddedCompilerBits (C E N j : ℕ) :=
  let code := paddedStage C E
  let cap := paddedTableCapacity code (paddedViewBound C E N)
  Padded.Packet.bits (paddedTableSlots code) cap (2*j+2) +
    paddedSetupBits C E N + 5*(Nat.clog 2 cap + 1) + Nat.clog 2 (2*j+3)

/-- All overhead other than the saved local register rows is logarithmic
on a shallow source. The remaining factor charges the actual number of
rounds, including sources that stop after one pass. -/
theorem ordinaryPaddedCompiler_space (K C E : ℕ) :
    ∃ B, ∀ {n : ℕ} (p : Program (Fin n)) (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let root := Input.ofList (encode p).bits
      let j := ordinaryMergeRoundCount.eval root 0
      paddedCompilerBits C E root.length j ≤ B*(j+1)*Nat.clog 2 (root.length+2) := by
  obtain ⟨A,word⟩ := paddedCapacity_wordBits C E
  obtain ⟨D,setup⟩ := paddedSetupBits_le C E
  let slots := paddedTableSlots (paddedStage C E)
  refine ⟨72*K + 8 + (3*slots+8)*A + D,?_⟩
  intro n p shallow root j
  let s := 2*j+2
  let H := Nat.clog 2 (root.length+2)
  let W := Nat.clog 2 (paddedTableCapacity (paddedStage C E) (paddedViewBound C E root.length))
  have pos : 1 ≤ H := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).2
    (show 2^0 < root.length+2 by omega)
  have nFit : n ≤ root.length := by change n ≤ (encode p).bits.length; simp [bits,encode,putNat,putList]
  have lg : (n+2).log2 ≤ H := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_le_clog _ _).trans (Nat.clog_mono_right 2 (Nat.add_le_add_right nFit 2))
  have ids : (s+1)*Nat.clog 2 s+Nat.clog 2 (s+1) ≤ 36*K*H :=
    (ordinaryCallerOrdinalBits p shallow).trans (Nat.mul_le_mul_left _ lg)
  have depth : Nat.clog 2 (s+1) ≤ 36*K*H := by omega
  have base : W ≤ A*H := word _
  have small := setup root.length
  have overhead : (s+1)*Nat.clog 2 s + Nat.clog 2 (s+1) + 3 +
      (paddedSetupBits C E root.length + 5 + Nat.clog 2 (s+1)) ≤ (72*K+8+D)*H := by
    change paddedSetupBits C E root.length ≤ D*H at small
    calc
      _ = ((s+1)*Nat.clog 2 s+Nat.clog 2 (s+1)) + Nat.clog 2 (s+1) +
          paddedSetupBits C E root.length + 8 := by ring
      _ ≤ 36*K*H + 36*K*H + D*H + 8*H := Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add ids depth) small) (Nat.le_mul_of_pos_right _ pos)
      _ = _ := by ring
  have rows : (s+1)*slots+8 ≤ (3*slots+8)*(j+1) := by
    dsimp [s]
    nlinarith
  have wide := Nat.mul_le_mul rows base
  have order : (72*K+8+D)*H ≤ ((72*K+8+D)*H)*(j+1) := Nat.le_mul_of_pos_right _ (by omega)
  change (s+1)*Nat.clog 2 s+Nat.clog 2 (s+1)+3+((s+1)*slots+3)*W+
    paddedSetupBits C E root.length+5*(W+1)+Nat.clog 2 (s+1) ≤ _
  calc
    _ = ((s+1)*Nat.clog 2 s + Nat.clog 2 (s+1) + 3 +
      (paddedSetupBits C E root.length+5+Nat.clog 2 (s+1))) + ((s+1)*slots+8)*W := by ring
    _ ≤ ((72*K+8+D)*H)*(j+1) + ((3*slots+8)*(j+1))*(A*H) :=
      Nat.add_le_add (overhead.trans order) wide
    _ = _ := by change _ = (72*K+8+(3*slots+8)*A+D)*(j+1)*H; ring

/-- Even the saved-register field on its own exceeds strict logspace
for the fixed rectangular packet. This prices the storage reservation
on actual inputs and makes no lower-bound assertion about other encodings. -/
theorem ordinaryPaddedCompiler_savedRows_exceed (C E B : ℕ) :
    ∃ (n : ℕ) (p : Program (Fin n)),
      (∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) ∧ (p.length+1)^2 ≤ (n+2).log2 ∧
      let root := Input.ofList (encode p).bits
      let j := ordinaryMergeRoundCount.eval root 0
      let code := paddedStage C E
      let cap := paddedTableCapacity code (paddedViewBound C E root.length)
      B*Nat.clog 2 (root.length+2) < (2*j+2)*paddedTableSlots code*Nat.clog 2 cap := by
  obtain ⟨n,p,ordinary,shallow,h⟩ := fixedWidthRoundArray_exceeds B
  refine ⟨n,p,ordinary,shallow,?_⟩
  intro root j code cap
  let size := paddedViewBound C E root.length
  have room : root.length+2 ≤ cap :=
    (Nat.add_le_add_right (le_max_left root.length _) 2).trans
      (Nat.le_self_pow (Nat.succ_ne_zero (paddedTableDegree code)) (size+2))
  have pos : 1 ≤ paddedTableSlots code := by
    let m := code .seed false
    have first : 1 ≤ (VirtualOperand.Local.transducerRoutine (show 2 ≤ 2 by decide) m).layout.slots := by
      change 1 ≤ _ + _ + 1
      omega
    exact first.trans (paddedTableLocalSlots_le (by decide : 2 ≤ 2) code .seed false)
  have rows : j ≤ (2*j+2)*paddedTableSlots code :=
    (show j ≤ 2*j+2 by omega).trans (Nat.le_mul_of_pos_right _ pos)
  exact h.trans_le (Nat.mul_le_mul rows (Nat.clog_mono_right 2 room))

/-- The same fixed code and family constants give the exact output
and the accounted variable-round workspace bound. -/
theorem ordinaryPaddedCompiler_endpoint (K : ℕ) :
    ∃ C E B : ℕ, ∀ {n : ℕ} (p : Program (Fin n))
      (_ : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
      (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let root := Input.ofList (encode p).bits
      let j := ordinaryMergeRoundCount.eval root 0
      let code := paddedStage C E
      let size := paddedViewBound C E root.length
      Padded.Writes (Padded.tick (paddedTablePlan code j size) (paddedTableEnough code size) root
        (paddedInternalWord C E root.length) (compilerGraphTarget j))
        (some (Padded.initial (compilerGraphTarget j))) ((ordinaryFixedMergeCompiler j).output root).toList ∧
      paddedCompilerBits C E root.length j ≤ B*(j+1)*Nat.clog 2 (root.length+2) := by
  obtain ⟨C,E,run⟩ := ordinaryPaddedCompiler_stream K
  obtain ⟨B,space⟩ := ordinaryPaddedCompiler_space K C E
  exact ⟨C,E,B,fun p ord shallow => ⟨run p ord shallow,space p shallow⟩⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver

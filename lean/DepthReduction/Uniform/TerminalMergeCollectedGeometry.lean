module

public import DepthReduction.Uniform.TerminalMergeRuntimeAddress
public import DepthReduction.Uniform.TerminalMergePaddedCompactEntry
public import DepthReduction.Uniform.TerminalMergeShallowStream
public import DepthReduction.HadamardFree

/-! # Source bounds for the collected physical dimensions and local packets -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit CircuitCode Bank Manuscript Paper.Composition TerminalSourceOrdinaryFrame TerminalOrdinaryElimination
  TerminalInput TerminalSerializedChain TerminalSeedSerialize MergeViewDriver VirtualOperand.Local

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The round limit cannot exceed the number of source clocks plus one. -/
theorem ordinaryMergeRoundCount_le_depth {n : ℕ} (p : Program (Fin n)) :
    ordinaryMergeRoundCount.eval (Input.ofList (encode p).bits) 0 ≤ p.length+1 := by
  have banks : (ordinaryBodyState p).chain.banks.length = p.length+1 := by
    rw [show (ordinaryBodyState p).chain.banks.length = (Elim.elimChain (orderedRelayChain p)).banks.length from rfl,
      Elim.elim_length]
    exact tapeRelayBanks_length p
  rw [ordinaryMergeRoundCount_eval,banks]
  have high := passes_power (p.length+1)
  have low := Nat.lt_two_pow_self (n := passes (p.length+1))
  omega

theorem ordinaryMergeRoundCount_le_input {n : ℕ} (p : Program (Fin n)) :
    let root := Input.ofList (encode p).bits
    ordinaryMergeRoundCount.eval root 0 ≤ root.length+1 := by
  intro root
  apply (ordinaryMergeRoundCount_le_depth p).trans
  change p.length+1 ≤ (encode p).bits.length+1
  simp [bits,encode,putNat,putList]
  omega

/-- The halving count is logarithmic in the actual number of source clocks. -/
theorem ordinaryMergeRoundCount_le_log {n : ℕ} (p : Program (Fin n)) :
    ordinaryMergeRoundCount.eval (Input.ofList (encode p).bits) 0 ≤ (p.length+2).log2 := by
  have banks : (ordinaryBodyState p).chain.banks.length = p.length+1 := by
    rw [show (ordinaryBodyState p).chain.banks.length = (Elim.elimChain (orderedRelayChain p)).banks.length from rfl,
      Elim.elim_length]
    exact tapeRelayBanks_length p
  rw [ordinaryMergeRoundCount_eval,banks,Nat.log2_eq_log_two]
  apply max_le
  · exact Nat.le_log_of_pow_le (by decide) (by simp)
  · exact Nat.le_log_of_pow_le (by decide) ((passes_power _).trans (by omega))

/-- On the shallow-source family the replay uses at most a double logarithm
of the input length in rounds. -/
theorem ordinaryMergeRoundCount_shallow_log (K : ℕ) {n : ℕ} (p : Program (Fin n))
    (shallow : (p.length+1)^2 ≤ K*(n+2).log2) :
    let root := Input.ofList (encode p).bits
    ordinaryMergeRoundCount.eval root 0 ≤ (K*(root.length+2).log2+1).log2 := by
  intro root
  have nFit : n ≤ root.length := by
    change n ≤ (encode p).bits.length
    simp [bits,encode,putNat,putList]
  have clocks : p.length+1 ≤ K*(n+2).log2 :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans shallow
  refine (ordinaryMergeRoundCount_le_log p).trans ?_
  simp only [Nat.log2_eq_log_two]
  apply Nat.log_mono_right
  rw [Nat.log2_eq_log_two] at clocks
  change p.length+1+1 ≤ _
  exact Nat.add_le_add_right (clocks.trans (Nat.mul_le_mul_left _
    (Nat.log_mono_right (Nat.add_le_add_right nFit 2)))) _

/-- The caller's padding accounts for every operand in the actual graph. -/
theorem operandTapeAt_padFits_of_fits (C E j : ℕ) (root : Input)
    (fits : PaddedCompilerGraphFits j (paddingSize C E root.length) root)
    (i : ℕ) (valid : i ≤ j) : 2*(operandTapeAt root i).length+1 ≤ paddingSize C E root.length := by
  let v : MergeVertex j := ⟨i,by omega⟩
  have before : v ≠ compilerGraphTarget j := by
    intro eq
    have h := congrArg Fin.val eq
    change i = 2*j+1 at h
    omega
  have room := fits v before
  rw [compilerGraphTape,ite_eq_left valid] at room
  exact room

theorem operandTapeAt_length_le_of_fits (C E j : ℕ) (root : Input)
    (fits : PaddedCompilerGraphFits j (paddingSize C E root.length) root)
    (i : ℕ) (valid : i ≤ j) : (operandTapeAt root i).length ≤ paddingSize C E root.length := by
  have room := operandTapeAt_padFits_of_fits C E j root fits i valid
  omega

/-- The numerical width is a sum of four fixed local query families.
Their output exponent is independent of the selected family size. -/
def denseWidthDegree : ℕ :=
  max (max (PreparationWidthField.declared.query.outputDegree) (PreparationWidthField.fresh.query.outputDegree))
    (max (PreparationWidthField.exteriorOld.query.outputDegree) copyWidthField.outputDegree)

/-- The explicit width before absorbing the runtime round bound. -/
theorem denseWidth_le_of_fits (C E j : ℕ) (root : Input)
    (fits : PaddedCompilerGraphFits j (paddingSize C E root.length) root)
    (k : ℕ) (valid : k ≤ j+1) (live_le : logicalWidthQuery.eval root 0 ≤ root.length) :
    RuntimeAddress.denseWidth root k ≤
      root.length+(3*k+1)*(paddingSize C E root.length+2)^denseWidthDegree := by
  let B := (paddingSize C E root.length+2)^denseWidthDegree
  have prefixBound (q : Query) (deg : q.outputDegree ≤ denseWidthDegree) (r : ℕ) (room : r ≤ j+1) :
      RuntimeAddress.prefixValue root q r ≤ r*B := by
    change ∑ i ∈ Finset.range r, q.eval (operandTapeAt root i) 0 ≤ _
    calc
      _ ≤ ∑ _ ∈ Finset.range r, B := by
        apply Finset.sum_le_sum
        intro i mem
        have bound := operandTapeAt_length_le_of_fits C E j root fits i
          (by have hi := Finset.mem_range.mp mem; omega)
        exact (q.eval_lt _ _).le.trans ((Nat.pow_le_pow_left (by omega) _).trans
          (Nat.pow_le_pow_right (by omega) deg))
      _ = r*B := by simp
  have declared := prefixBound PreparationWidthField.declared.query ((le_max_left ..).trans (le_max_left ..)) k valid
  have fresh := prefixBound PreparationWidthField.fresh.query ((le_max_right ..).trans (le_max_left ..)) k valid
  have seed := prefixBound PreparationWidthField.exteriorOld.query ((le_max_left ..).trans (le_max_right ..)) 1 (by omega)
  have copies := prefixBound copyWidthField ((le_max_right ..).trans (le_max_right ..)) k valid
  change logicalWidthQuery.eval root 0 + RuntimeAddress.prefixValue root PreparationWidthField.declared.query k +
    RuntimeAddress.prefixValue root PreparationWidthField.fresh.query k +
    RuntimeAddress.prefixValue root PreparationWidthField.exteriorOld.query 1 + RuntimeAddress.prefixValue root copyWidthField k ≤
    root.length+(3*k+1)*B
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  omega

def denseWidthCoefficient (C : ℕ) : ℕ := 4*(2*C+3)^denseWidthDegree+1

def denseWidthExponent (E : ℕ) : ℕ := E*denseWidthDegree+1

/-- The dense chart used by the source emitter has polynomial width in
its unary-coded original input. The coefficients do not depend on the round. -/
theorem ordinaryCollectedDenseWidth_le_of_fits (C E : ℕ) {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (k : ℕ) :
    let root := Input.ofList (encode p).bits
    let j := ordinaryMergeRoundCount.eval root 0
    k ≤ j+1 → PaddedCompilerGraphFits j (paddingSize C E root.length) root →
    ordinaryCollectedDenseWidth p ord k ≤ denseWidthCoefficient C*(root.length+2)^denseWidthExponent E := by
  intro root j valid fits
  let X := root.length+2
  let A := (2*C+3)^denseWidthDegree
  have one : 1 ≤ X^E := Nat.one_le_pow _ _ (by dsimp [X]; omega)
  have pad : paddingSize C E root.length+2 ≤ (2*C+3)*X^E := by
    change 2*(C*X^E)+1+2 ≤ _
    rw [Nat.add_mul,← Nat.mul_assoc]
    have positive := Nat.mul_le_mul_left 3 one
    rw [Nat.mul_one] at positive
    omega
  have localWidth : (paddingSize C E root.length+2)^denseWidthDegree ≤ A*X^(E*denseWidthDegree) := by
    apply (Nat.pow_le_pow_left pad _).trans_eq
    rw [Nat.mul_pow,Nat.pow_mul]
  have inputWidth : n ≤ root.length := by
    change n ≤ (encode p).bits.length
    simp [bits,encode,putNat,putList]
  have live : logicalWidthQuery.eval root 0 ≤ root.length := (RuntimeAddress.ordinaryLiveWidth_eq p).trans_le inputWidth
  have round : j ≤ root.length+1 := ordinaryMergeRoundCount_le_input p
  have factor : 3*k+1 ≤ 4*X := by dsimp [X]; omega
  have len : root.length ≤ X^denseWidthExponent E :=
    (by dsimp [X]; omega : root.length ≤ X).trans (Nat.le_self_pow (by simp [denseWidthExponent]) _)
  rw [← RuntimeAddress.ordinaryDenseWidth_eq p ord]
  calc
    _ ≤ root.length+(3*k+1)*(paddingSize C E root.length+2)^denseWidthDegree :=
      denseWidth_le_of_fits C E j root fits k valid live
    _ ≤ X^denseWidthExponent E+(4*X)*(A*X^(E*denseWidthDegree)) :=
      Nat.add_le_add len (Nat.mul_le_mul factor localWidth)
    _ = denseWidthCoefficient C*X^denseWidthExponent E := by
      change X^(E*denseWidthDegree+1)+(4*X)*(A*X^(E*denseWidthDegree)) = (4*A+1)*X^(E*denseWidthDegree+1)
      rw [pow_succ]
      ring

/-- The final exit chart incorporates the exact linear detour and all phase
edges. Its polynomial degree is at most three times the local degree. -/
theorem ordinaryCollectedExitWidth_le_of_fits (C E : ℕ) {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (k v : ℕ) :
    let root := Input.ofList (encode p).bits
    let j := ordinaryMergeRoundCount.eval root 0
    let W := ordinaryCollectedDenseWidth p ord k
    k ≤ j+1 → PaddedCompilerGraphFits j (paddingSize C E root.length) root →
    v ≤ 2*W+(1+W)*W^2 →
    v ≤ (denseWidthCoefficient C+2)^3*(root.length+2)^(3*denseWidthExponent E) := by
  intro root j W valid fits dim
  let X := root.length+2
  let B := denseWidthExponent E
  let A := denseWidthCoefficient C
  have shape : 2*W+(1+W)*W^2 ≤ (W+2)^3 := by
    exact Nat.le.intro (by ring : 2*W+(1+W)*W^2+(5*W^2+10*W+8) = (W+2)^3)
  have one : 1 ≤ X^B := Nat.one_le_pow _ _ (by dsimp [X]; omega)
  have dense : W ≤ A*X^B := ordinaryCollectedDenseWidth_le_of_fits C E p ord k valid fits
  have grow : W+2 ≤ (A+2)*X^B := by
    rw [Nat.add_mul]
    exact Nat.add_le_add dense (by simpa using Nat.mul_le_mul_left 2 one)
  calc
    v ≤ (W+2)^3 := dim.trans shape
    _ ≤ ((A+2)*X^B)^3 := Nat.pow_le_pow_left grow _
    _ = (A+2)^3*X^(3*B) := by rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm B 3]

/-- Choose one padding and one geometry bound for the whole shallow source
family. The input is the original ordinary encoding. -/
theorem ordinaryCollectedGeometry_shallow (K : ℕ) :
    ∃ C E : ℕ, ∀ {n : ℕ} (p : Program (Fin n))
      (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let root := Input.ofList (encode p).bits
      let j := ordinaryMergeRoundCount.eval root 0
      PaddedCompilerGraphFits j (paddingSize C E root.length) root ∧
      ∀ k, k ≤ j+1 →
        let W := ordinaryCollectedDenseWidth p ord k
        W ≤ denseWidthCoefficient C*(root.length+2)^denseWidthExponent E ∧
        2*W+(1+W)*W^2 ≤ (denseWidthCoefficient C+2)^3*(root.length+2)^(3*denseWidthExponent E) := by
  obtain ⟨C,E,h⟩ := ordinaryCompilerGraph_shallow_tape_bound K
  refine ⟨C,E,?_⟩
  intro n p ord shallow root j
  have nFit : n ≤ root.length := by
    change n ≤ (encode p).bits.length
    simp [bits,encode,putNat,putList]
  have bound (v : MergeVertex j) : (compilerGraphTape j root v).length ≤ C*(root.length+2)^E :=
    ((h p ord shallow v).2).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have fits := paddedCompilerGraphFits_of_bound j C E root bound
  refine ⟨fits,?_⟩
  intro k valid W
  exact ⟨ordinaryCollectedDenseWidth_le_of_fits C E p ord k valid fits,
    ordinaryCollectedExitWidth_le_of_fits C E p ord k _ valid fits (Nat.le_refl _)⟩

/-- A canonical native encoding has polynomial length in physical width and
depth, even if a clock contains a full-width fanout. -/
theorem canonicalNativeBits_length_le {w : ℕ} (p : Program (Fin w)) (d : ℕ) (dep : depth p ≤ d) :
    (encode p).bits.length ≤ w+2+2*d+d*w*(w*w+2*w+7) := by
  have count : (p.map fun l => l.gates.length).sum ≤ p.length*w := by
    rw [← List.length_flatMap]
    simpa only [Fintype.card_fin] using HadamardFree.gate_count p
  exact (bits_encode_length_le p).trans (by
    gcongr
    · exact dep
    · exact count.trans (Nat.mul_le_mul_right w dep))

/-- The selected final routine may be any fixed transducer. This changes the
local degree, while the same polynomial padded-view bound prices every input. -/
theorem paddedTable_wordBits (code : MergeOperation → Bool → Transducer) (C E : ℕ) :
    ∃ B, ∀ N, Nat.clog 2 (paddedTableCapacity code (paddedViewBound C E N)) ≤ B*Nat.clog 2 (N+2) := by
  obtain ⟨A,capacity⟩ := paddedCapacity_wordBits C E
  let d := paddedTableDegree code+1
  refine ⟨A*d,?_⟩
  intro N
  let size := paddedViewBound C E N
  let old := paddedTableCapacity (paddedStage C E) size
  let H := Nat.clog 2 (N+2)
  have big : size+2 ≤ old := Nat.le_self_pow (Nat.succ_ne_zero (paddedTableDegree (paddedStage C E))) _
  apply Nat.clog_le_of_le_pow
  calc
    paddedTableCapacity code size = (size+2)^d := rfl
    _ ≤ old^d := Nat.pow_le_pow_left big _
    _ ≤ (2^(A*H))^d := Nat.pow_le_pow_left
      ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
        (Nat.pow_le_pow_right (by decide) (capacity N))) _
    _ = 2^((A*d)*H) := by rw [← Nat.pow_mul]; congr 1; ring

/-- The caller index and the graph vertex fit a bounded number of input words. -/
theorem paddedLocalStageBits_le (N j : ℕ) (rounds : j ≤ N+1) :
    Nat.clog 2 (2*j+3) ≤ 3*Nat.clog 2 (N+2) := by
  have square := Nat.mul_le_mul_right (N+2) (show 2 ≤ N+2 by omega)
  have cube := Nat.mul_le_mul_right (N+2) square
  have total : 2*j+3 ≤ (N+2)^3 := by nlinarith
  apply Nat.clog_le_of_le_pow
  rw [Nat.mul_comm 3 (Nat.clog 2 (N+2)),Nat.pow_mul]
  exact total.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _)

/-- The replay accounts for the writer's actual packet, including the saved
rows at all graph stages. -/
theorem paddedLocalPacketBits_le (code : MergeOperation → Bool → Transducer) (C E : ℕ) :
    ∃ B, ∀ N j, j ≤ N+1 →
      Padded.Packet.bits (paddedTableSlots code) (paddedTableCapacity code (paddedViewBound C E N)) (2*j+2) ≤
        B*(j+1)*Nat.clog 2 (N+2) := by
  obtain ⟨A,word⟩ := paddedTable_wordBits code C E
  let m := paddedTableSlots code
  refine ⟨15+(3*m+3)*A,?_⟩
  intro N j rounds
  let H := Nat.clog 2 (N+2)
  let L := j+1
  let s := 2*j+2
  let W := Nat.clog 2 (paddedTableCapacity code (paddedViewBound C E N))
  have hpos : 1 ≤ H := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).2
    (show 2^0 < N+2 by omega)
  have hL : 1 ≤ L := by dsimp [L]; omega
  have addr : Nat.clog 2 (s+1) ≤ 3*H := paddedLocalStageBits_le N j rounds
  have graph : Nat.clog 2 s ≤ 3*H := (Nat.clog_mono_right 2 (Nat.le_succ s)).trans addr
  have sites : s+1 ≤ 3*L := by dsimp [s,L]; omega
  have regs : (s+1)*m+3 ≤ (3*m+3)*L := by nlinarith [Nat.mul_le_mul_right m sites]
  have head : (s+1)*Nat.clog 2 s + Nat.clog 2 (s+1)+3 ≤ 15*L*H := by
    calc
      _ ≤ (3*L)*(3*H)+3*H+3 := Nat.add_le_add_right
        (Nat.add_le_add (Nat.mul_le_mul sites graph) addr) _
      _ ≤ _ := by nlinarith [Nat.mul_le_mul hL hpos,Nat.mul_le_mul_right H hL]
  change (s+1)*Nat.clog 2 s + Nat.clog 2 (s+1)+3+((s+1)*m+3)*W ≤ _
  calc
    _ ≤ 15*L*H + ((3*m+3)*L)*(A*H) := Nat.add_le_add head (Nat.mul_le_mul regs (word N))
    _ = _ := by change _ = (15+(3*m+3)*A)*L*H; ring

abbrev paddedLocalByteCapacity (emitter : Transducer) (C E N : ℕ) : ℕ :=
  paddedTableCapacity (paddedLocalOutputCode emitter C E) (paddedViewBound C E N)

/-- The selected local writer's complete output fits its bounded word. -/
theorem paddedLocalOutput_length_lt (emitter : Transducer) (C E j : ℕ) (root : Input)
    (i : Fin (j+1)) (fits : PaddedCompilerGraphFits j (paddingSize C E root.length) root) :
    (emitter.output (operandTapeAt root i.val)).length < paddedLocalByteCapacity emitter C E root.length := by
  let t := operandTapeAt root i.val
  let P := paddingSize C E root.length
  let size := paddedViewBound C E root.length
  let code := paddedLocalOutputCode emitter C E
  have live := operandTapeAt_padFits_of_fits C E j root fits i.val (by omega)
  have len : (paddedTape P t).length ≤ size := by
    rw [paddedTape_length_of_fit P t live]
    exact (by omega : P ≤ 3*P+1).trans (le_max_right ..)
  have degree := paddedTableDegree_le code .terminal true
  change transducerDegree (emitter.comp TerminalMergeVirtualPair.left) ≤ paddedTableDegree code at degree
  change (emitter.output t).length < (size+2)^(paddedTableDegree code+1)
  rw [← paddedTape_left_output P t,← Transducer.comp_output]
  change (emitter.comp TerminalMergeVirtualPair.left).lengthQuery.eval (paddedTape P t) 0 < _
  apply (Query.eval_lt ..).trans_le
  exact ((Nat.pow_le_pow_left (Nat.add_le_add_right len 2) _).trans
    (Nat.pow_le_pow_right (by omega) ((Query.outputDegree_le_workDegree _).trans
      ((le_max_left ..).trans (degree.trans (Nat.le_succ _))))))

/-- The word size used by a general padded final writer is itself computed
by a fixed query. -/
def paddedLocalByteCapacityQuery (emitter : Transducer) (C E : ℕ) : Query :=
  paddedPowerQuery (.arithAt .add (paddedViewBoundQuery C E) (smallQuery 2))
    (paddedTableDegree (paddedLocalOutputCode emitter C E)+1)

theorem paddedLocalByteCapacityQuery_eval (emitter : Transducer) (C E : ℕ) (root : Input) (i : ℕ) :
    (paddedLocalByteCapacityQuery emitter C E).eval root i = paddedLocalByteCapacity emitter C E root.length := by
  rw [paddedLocalByteCapacityQuery,paddedPowerQuery_eval]
  change ((paddedViewBoundQuery C E).eval root i+(smallQuery 2).eval root i)^_ = _
  rw [paddedViewBoundQuery_eval,smallQuery_eval]
  rfl

/-- Charge the writer packet, bounded scalar state and setup queries. -/
def paddedLocalOutputBits (emitter : Transducer) (C E N j : ℕ) : ℕ :=
  let code := paddedLocalOutputCode emitter C E
  let cap := paddedLocalByteCapacity emitter C E N
  Padded.Packet.bits (paddedTableSlots code) cap (2*j+2) +
    8*(Nat.clog 2 cap+1)+2*Nat.clog 2 (2*j+3) + ordinaryMergeRoundCount.workspaceBits N +
    (paddedSizeQuery C E).workspaceBits N + (paddedLocalByteCapacityQuery emitter C E).workspaceBits N

theorem paddedLocalOutputBits_le (emitter : Transducer) (C E : ℕ) :
    ∃ B, ∀ N j, j ≤ N+1 → paddedLocalOutputBits emitter C E N j ≤ B*(j+1)*Nat.clog 2 (N+2) := by
  let code := paddedLocalOutputCode emitter C E
  obtain ⟨A,word⟩ := paddedTable_wordBits code C E
  obtain ⟨P,packet⟩ := paddedLocalPacketBits_le code C E
  let charge := fun a : Query => a.workWords*a.workDegree
  let setup := charge ordinaryMergeRoundCount + charge (paddedSizeQuery C E) +
    charge (paddedLocalByteCapacityQuery emitter C E)
  refine ⟨P+8*(A+1)+6+setup,?_⟩
  intro N j rounds
  let H := Nat.clog 2 (N+2)
  let L := j+1
  let W := Nat.clog 2 (paddedLocalByteCapacity emitter C E N)
  have hpos : 1 ≤ H := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).2
    (show 2^0 < N+2 by omega)
  have hL : 1 ≤ L := by dsimp [L]; omega
  have counter : W+1 ≤ (A+1)*H := by
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (word N) hpos
  have setupBound : ordinaryMergeRoundCount.workspaceBits N +
      (paddedSizeQuery C E).workspaceBits N + (paddedLocalByteCapacityQuery emitter C E).workspaceBits N ≤ setup*H := by
    simp only [setup,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Query.workspaceBits_le _ _) (Query.workspaceBits_le _ _))
      (Query.workspaceBits_le _ _)
  change Padded.Packet.bits (paddedTableSlots code) (paddedLocalByteCapacity emitter C E N) (2*j+2) +
    8*(W+1)+2*Nat.clog 2 (2*j+3) + ordinaryMergeRoundCount.workspaceBits N +
    (paddedSizeQuery C E).workspaceBits N + (paddedLocalByteCapacityQuery emitter C E).workspaceBits N ≤ _
  calc
    _ ≤ P*L*H+8*((A+1)*H)+2*(3*H)+setup*H := by
      have added := Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (packet N j rounds) (Nat.mul_le_mul_left 8 counter))
          (Nat.mul_le_mul_left 2 (paddedLocalStageBits_le N j rounds))) setupBound
      simpa only [Nat.add_assoc] using added
    _ ≤ _ := by
      have grow := Nat.mul_le_mul_left ((8*(A+1)+6+setup)*H) hL
      calc
        _ = P*L*H+((8*(A+1)+6+setup)*H)*1 := by ring
        _ ≤ P*L*H+((8*(A+1)+6+setup)*H)*L := Nat.add_le_add_left grow _
        _ = _ := by change _ = (P+8*(A+1)+6+setup)*L*H; ring

/-- The scalar routine runs with a fixed polynomial enlargement of the
selected final writer's local word. -/
def paddedLocalReadCapacityQuery (emitter : Transducer) (q : Query) (C E : ℕ) : Query :=
  paddedPowerQuery (.arithAt .add (paddedLocalByteCapacityQuery emitter C E) (smallQuery 2)) (q.workDegree+5)

theorem paddedLocalReadCapacityQuery_eval (emitter : Transducer) (q : Query) (C E : ℕ) (root : Input) (i : ℕ) :
    (paddedLocalReadCapacityQuery emitter q C E).eval root i =
      compactEntryReadCapacity q (paddedLocalByteCapacity emitter C E root.length) := by
  rw [paddedLocalReadCapacityQuery,paddedPowerQuery_eval]
  change ((paddedLocalByteCapacityQuery emitter C E).eval root i+(smallQuery 2).eval root i)^_ = _
  rw [paddedLocalByteCapacityQuery_eval,smallQuery_eval]
  rfl

/-- Charging the suspended local query and one live writer packet suffices
for the replay layout used by the local scalar readers. -/
def paddedLocalReadBits (emitter : Transducer) (q : Query) (C E N j : ℕ) : ℕ :=
  let cap := compactEntryReadCapacity q (paddedLocalByteCapacity emitter C E N)
  let m := (transducerRoutine (show 2 ≤ 2 by decide) ⟨q,q⟩).layout.slots
  paddedLocalOutputBits emitter C E N j + (m+8)*(Nat.clog 2 cap+1) +
    (paddedLocalReadCapacityQuery emitter q C E).workspaceBits N

theorem paddedLocalReadBits_le (emitter : Transducer) (q : Query) (C E : ℕ) :
    ∃ B, ∀ N j, j ≤ N+1 → paddedLocalReadBits emitter q C E N j ≤ B*(j+1)*Nat.clog 2 (N+2) := by
  obtain ⟨A,word⟩ := paddedTable_wordBits (paddedLocalOutputCode emitter C E) C E
  obtain ⟨P,writer⟩ := paddedLocalOutputBits_le emitter C E
  let m := (transducerRoutine (show 2 ≤ 2 by decide) ⟨q,q⟩).layout.slots
  let d := q.workDegree+5
  let setup := (paddedLocalReadCapacityQuery emitter q C E).workWords*
    (paddedLocalReadCapacityQuery emitter q C E).workDegree
  refine ⟨P+(m+8)*(d*(A+1)+1)+setup,?_⟩
  intro N j rounds
  let H := Nat.clog 2 (N+2)
  let L := j+1
  let W := paddedLocalByteCapacity emitter C E N
  let b := Nat.clog 2 W
  let R := compactEntryReadCapacity q W
  have hpos : 1 ≤ H := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).2
    (show 2^0 < N+2 by omega)
  have hL : 1 ≤ L := by dsimp [L]; omega
  have reader : Nat.clog 2 R ≤ d*(b+1) := by
    have big : 2 ≤ W := paddedTableEnough _ _
    have base : W+2 ≤ 2^(b+1) := by
      rw [pow_succ]
      exact (by omega : W+2 ≤ W*2).trans (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _))
    apply Nat.clog_le_of_le_pow
    change (W+2)^d ≤ _
    rw [Nat.mul_comm d (b+1),Nat.pow_mul]
    exact Nat.pow_le_pow_left base _
  have one : b+1 ≤ (A+1)*H := by
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (word N) hpos
  have price : Nat.clog 2 R+1 ≤ (d*(A+1)+1)*H := by
    calc
      _ ≤ d*(b+1)+1 := Nat.add_le_add_right reader _
      _ ≤ d*((A+1)*H)+H := Nat.add_le_add (Nat.mul_le_mul_left _ one) hpos
      _ = _ := by ring
  have sourceSetup : (paddedLocalReadCapacityQuery emitter q C E).workspaceBits N ≤ setup*H :=
    Query.workspaceBits_le _ _
  change paddedLocalOutputBits emitter C E N j + (m+8)*(Nat.clog 2 R+1) +
    (paddedLocalReadCapacityQuery emitter q C E).workspaceBits N ≤ _
  calc
    _ ≤ P*L*H+(m+8)*((d*(A+1)+1)*H)+setup*H :=
      Nat.add_le_add (Nat.add_le_add (writer N j rounds) (Nat.mul_le_mul_left _ price)) sourceSetup
    _ ≤ _ := by
      have grow := Nat.mul_le_mul_left (((m+8)*(d*(A+1)+1)+setup)*H) hL
      calc
        _ = P*L*H+(((m+8)*(d*(A+1)+1)+setup)*H)*1 := by ring
        _ ≤ P*L*H+(((m+8)*(d*(A+1)+1)+setup)*H)*L := Nat.add_le_add_left grow _
        _ = _ := by change _ = (P+(m+8)*(d*(A+1)+1)+setup)*L*H; ring

/-- The selected writer and its scalar caller use the explicit replay charge
on the shallow-source family. -/
theorem paddedLocalReadBits_shallow (emitter : Transducer) (q : Query) (C E K : ℕ) :
    ∃ B, ∀ {n : ℕ} (p : Program (Fin n)) (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let root := Input.ofList (encode p).bits
      let j := ordinaryMergeRoundCount.eval root 0
      paddedLocalReadBits emitter q C E root.length j ≤
        B*((K*(root.length+2).log2+1).log2+1)*Nat.clog 2 (root.length+2) := by
  obtain ⟨B,h⟩ := paddedLocalReadBits_le emitter q C E
  refine ⟨B,?_⟩
  intro n p shallow root j
  exact (h root.length j (ordinaryMergeRoundCount_le_input p)).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (ordinaryMergeRoundCount_shallow_log K p shallow) _)))

end

end DepthReduction.Uniform.TerminalMergeReceiver

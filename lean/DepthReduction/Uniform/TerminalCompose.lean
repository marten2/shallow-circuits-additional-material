module

public import DepthReduction.Uniform.TerminalMiddleBank
public import DepthReduction.Uniform.TerminalOriginTape

/-! # Terminal-bank composition on one numbered layout

The two scatter rows use logical-before-private numbering and the
middle uses the same private slots shifted by the logical width. The
completed encoding has an exact decoder and arbitrary-ket semantics. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalCompose

open Circuit CircuitCode TerminalSource TerminalOrigins TerminalMiddleBank

def bankOrigins {n : ℕ} (bank : Bank.Poly (Fin n)) :
    Fin (bankSlots bank).length → Option (Fin n) :=
  fun j => NativeBank.origin bank ((bankNumbering bank).symm j)

/-- Scatter controls include all logical wires, in order. A source
with no copies contributes a fanout with an empty target list. -/
def scatterRow (n : ℕ) (records : List ℕ) : List GateCode :=
  (List.finRange n).map fun a => .fanout a.val (emittedTargets n records a.val)

def bankScatterRow {n : ℕ} (bank : Bank.Poly (Fin n)) : List GateCode :=
  scatterRow n (originRecords (bankOrigins bank))

private theorem targetsFrom_lower (control base : ℕ) (records : List ℕ) :
    ∀ j ∈ targetsFrom control base records, base ≤ j := by
  induction records generalizing base with
  | nil => simp [targetsFrom]
  | cons a records ih =>
    intro j hj
    by_cases active : a = control+1
    · simp only [targetsFrom, active, ite_true, List.mem_cons] at hj
      rcases hj with rfl | hj
      · rfl
      · exact (Nat.le_succ _).trans (ih _ _ hj)
    · simp only [targetsFrom, active, ite_false] at hj
      exact (Nat.le_succ _).trans (ih _ _ hj)

private theorem targetsFrom_increasing (control base : ℕ) (records : List ℕ) :
    (targetsFrom control base records).Pairwise (· < ·) := by
  induction records generalizing base with
  | nil => simp [targetsFrom]
  | cons a records ih =>
    by_cases active : a = control+1
    · simp only [targetsFrom, active, ite_true, List.pairwise_cons]
      refine ⟨?_, ih (base+1)⟩
      intro j hj
      exact targetsFrom_lower control (base+1) records j hj
    · simpa only [targetsFrom, active, ite_false] using ih (base+1)

private theorem encode_scatterGate {n m : ℕ} (src : Fin m → Option (Fin n)) (a : Fin n) :
    GateCode.encode ((generatedGate src a).rename
      (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n+m)).toEmbedding) =
      .fanout a.val (emittedTargets n (originRecords src) a.val) := by
  let f := (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n+m)).toEmbedding
  let ports := (Scatter.targets src a).map f
  let actual := ((List.finRange (n+m)).filter (· ∈ ports)).map Fin.val
  let expected := emittedTargets n (originRecords src) a.val
  rw [generatedGate_eq]
  change GateCode.fanout (f (.inl a)).val actual = GateCode.fanout a.val expected
  have control : (f (.inl a)).val = a.val := rfl
  rw [control]
  congr 1
  have possible (v : ℕ) : v ∈ actual ↔ v ∈ expected := by
    change v ∈ ((List.finRange (n+m)).filter (· ∈ ports)).map Fin.val ↔ v ∈ expected
    have h : v ∈ expected ↔ v ∈ ports.image Fin.val := by
      rw [← List.mem_toFinset, show expected.toFinset = ports.image Fin.val from
        emittedTargets_physical src a]
    rw [h, Finset.mem_image]
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  have sortedActual : actual.Pairwise (· < ·) := by
    have sorted : (List.finRange (n+m)).Pairwise (fun i j => i.val < j.val) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj h
      simpa using h
    exact List.pairwise_map.mpr (sorted.filter _)
  have sortedExpected : expected.Pairwise (· < ·) := by
    change (emittedTargets _ _ _).Pairwise _
    rw [emittedTargets_eq n _ _ a.isLt]
    exact targetsFrom_increasing _ _ _
  have perm := (List.perm_ext_iff_of_nodup (sortedActual.imp (fun h => ne_of_lt h))
    (sortedExpected.imp (fun h => ne_of_lt h))).2 possible
  exact perm.eq_of_sortedLE (List.sortedLE_iff_pairwise.mpr (sortedActual.imp (fun h => h.le)))
    (List.sortedLE_iff_pairwise.mpr (sortedExpected.imp (fun h => h.le)))

theorem scatterRow_encode {n m : ℕ} (src : Fin m → Option (Fin n)) :
    (Layer.rename (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n+m)).toEmbedding
      (generatedLayer src)).gates.map GateCode.encode = scatterRow n (originRecords src) := by
  unfold scatterRow
  change (((List.finRange n).map (generatedGate src)).map
    (Gate.rename (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n+m)).toEmbedding)).map GateCode.encode = _
  simp only [List.map_map]
  apply List.map_congr_left
  intro a _
  exact encode_scatterGate src a

def embeddedMiddle {n : ℕ} (bank : Bank.Poly (Fin n)) :
    Program (Fin n ⊕ Fin (bankSlots bank).length) :=
  parallel ([] : Program (Fin n)) (numberedMiddle bank)

private theorem middle_transport {n : ℕ} (bank : Bank.Poly (Fin n)) :
    let lay := Equiv.sumCongr (Equiv.refl (Fin n)) (bankNumbering bank)
    (parallel ([] : Program (Fin n)) (NativeBank.privateProgram bank)).map
      (Layer.rename lay.toEmbedding) = embeddedMiddle bank := by
  let localChart := (bankNumbering bank).toEmbedding
  let lay := Equiv.sumCongr (Equiv.refl (Fin n)) (bankNumbering bank)
  simp only [embeddedMiddle, numberedMiddle]
  generalize NativeBank.privateProgram bank = p
  change (parallel ([] : Program (Fin n)) p).map (Layer.rename lay.toEmbedding) =
    parallel [] (p.map (Layer.rename localChart))
  simp only [Circuit.parallel, List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply, parallelLayer, idle, Layer.rename, Layer.mk.injEq,
    List.map_nil, List.nil_append, List.map_map]
  apply List.map_congr_left
  intro g _
  cases g <;> simp [Gate.rename, Finset.map_map] <;> first | rfl | (constructor <;> rfl)

/-- Combine disjoint middle clocks, using the exact numbered private
layout of the generated scatter targets. -/
def terminalBankCode {n : ℕ} (bank : Bank.Poly (Fin n)) : CircuitCode :=
  let middle := CircuitCode.parallelCode ⟨n, []⟩ (middleBankCode bank)
  let row := bankScatterRow bank
  ⟨middle.width, [row] ++ middle.clocks ++ [row]⟩

noncomputable def terminalBankProgram {n : ℕ} (bank : Bank.Poly (Fin n)) :
    Program (Fin (n+(bankSlots bank).length)) :=
  (TerminalRouting.numberedBank bank (Equiv.refl _) (bankNumbering bank)).map
    (Layer.rename finSumFinEquiv.toEmbedding)

theorem terminalBankCode_encode {n : ℕ} (bank : Bank.Poly (Fin n)) :
    CircuitCode.encode (terminalBankProgram bank) = terminalBankCode bank := by
  have inner := encode_parallel_offset
    (finSumFinEquiv : Fin n ⊕ Fin (bankSlots bank).length ≃ Fin (n+(bankSlots bank).length)).toEmbedding
    rfl (fun _ => rfl) (fun _ => rfl) ([] : Program (Fin n)) (numberedMiddle bank)
  change CircuitCode.encode ((embeddedMiddle bank).map (Layer.rename finSumFinEquiv.toEmbedding)) = _ at inner
  have fan : (fun j => (NativeBank.origin bank ((bankNumbering bank).symm j)).map
      (Equiv.refl (Fin n))) = bankOrigins bank := by
    funext j
    unfold bankOrigins
    cases NativeBank.origin bank ((bankNumbering bank).symm j) <;> rfl
  have hc := congrArg CircuitCode.clocks inner
  change (((embeddedMiddle bank).map (Layer.rename finSumFinEquiv.toEmbedding)).map
    (fun l => l.gates.map GateCode.encode)) =
    (CircuitCode.parallelCode ⟨n, []⟩ (middleBankCode bank)).clocks at hc
  simp only [terminalBankProgram, TerminalRouting.numberedBank, fan, middle_transport,
    CircuitCode.encode, terminalBankCode, bankScatterRow]
  apply congrArg (CircuitCode.mk (n+(bankSlots bank).length))
  simp only [List.map_append, List.map_cons, List.map_nil, scatterRow_encode, hc]

/-- The complete numerical encoding validates through the ordinary gate
decoder and returns the exact program on the shared physical layout. -/
theorem terminalBankCode_decode {n : ℕ} (bank : Bank.Poly (Fin n)) :
    (terminalBankCode bank).decode = some (terminalBankProgram bank) := by
  have h := congrArg CircuitCode.clocks (terminalBankCode_encode bank)
  change (terminalBankCode bank).clocks.mapM (CircuitCode.decodeClock (n+(bankSlots bank).length)) =
    some (terminalBankProgram bank)
  rw [← h]
  exact CircuitCode.decode_encode _

theorem terminalBankProgram_action {n : ℕ} (bank : Bank.Poly (Fin n))
    (ψ : Ket (Fin n ⊕ NativeBank.Work bank)) :
    let lay := (Equiv.sumCongr (Equiv.refl (Fin n)) (bankNumbering bank)).trans finSumFinEquiv
    run (terminalBankProgram bank) (relabel lay ψ) =
      relabel lay (run (NativeBank.compile bank) ψ) := by
  let e := Equiv.sumCongr (Equiv.refl (Fin n)) (bankNumbering bank)
  let f := (finSumFinEquiv : Fin n ⊕ Fin (bankSlots bank).length ≃ Fin (n+(bankSlots bank).length))
  have comp (ξ : Ket (Fin n ⊕ NativeBank.Work bank)) :
      relabel (e.trans f) ξ = relabel f (relabel e ξ) := rfl
  change _ = relabel (e.trans f) _
  rw [comp, comp, terminalBankProgram, rename_run]
  exact congrArg (relabel f) (generatedBank_action bank (Equiv.refl _) (bankNumbering bank) ψ)

theorem terminalBankCode_depth {n : ℕ} (bank : Bank.Poly (Fin n)) :
    (terminalBankCode bank).clocks.length = depth (NativeBank.compile bank) := by
  have h := congrArg (fun code => code.clocks.length) (terminalBankCode_encode bank)
  simp only [CircuitCode.encode, List.length_map] at h
  change depth (terminalBankProgram bank) = _ at h
  rw [← h]
  simp [terminalBankProgram, TerminalRouting.numberedBank, nativeBank_scatter_boundaries, depth]

section TerminalTick

open TerminalChain

/-- The local layout numbers the logical block first, then the selected
bank's private wires in postorder. -/
def bankLayout {n : ℕ} (bank : Bank.Poly (Fin n)) :
    (Fin n ⊕ NativeBank.Work bank) ≃ Fin (n+(bankSlots bank).length) :=
  (Equiv.sumCongr (Equiv.refl (Fin n)) (bankNumbering bank)).trans finSumFinEquiv

def logicalEmbedding (n m : ℕ) : Fin n ↪ Fin (n+m) :=
  ⟨Fin.castAdd m, fun _ _ h => Fin.ext (congrArg (fun j : Fin (n+m) => j.val) h)⟩

/-- The outgoing boundary uses only the numbered logical coordinates. -/
def terminalTickCode {n : ℕ} (step : Step (Fin n)) : CircuitCode :=
  let bank := terminalBankCode step.bank
  ⟨bank.width, bank.clocks ++ [step.boundary.gates.map GateCode.encode]⟩

noncomputable def terminalTickProgram {n : ℕ} (step : Step (Fin n)) :
    Program (Fin (n+(bankSlots step.bank).length)) :=
  terminalBankProgram step.bank ++
    [step.boundary.rename (logicalEmbedding n (bankSlots step.bank).length)]

theorem terminalTickCode_encode {n : ℕ} (step : Step (Fin n)) :
    CircuitCode.encode (terminalTickProgram step) = terminalTickCode step := by
  have bk := congrArg CircuitCode.clocks (terminalBankCode_encode step.bank)
  change ((terminalBankProgram step.bank).map (fun l => l.gates.map GateCode.encode)) =
    (terminalBankCode step.bank).clocks at bk
  change CircuitCode.mk (n+(bankSlots step.bank).length)
    ((terminalTickProgram step).map fun l => l.gates.map GateCode.encode) =
    CircuitCode.mk (n+(bankSlots step.bank).length) _
  apply congrArg (CircuitCode.mk (n+(bankSlots step.bank).length))
  simp only [terminalTickProgram, List.map_append, List.map_cons, List.map_nil, bk]
  congr 2
  simp only [Layer.rename, List.map_map]
  apply List.map_congr_left
  intro g _
  have h := encode_rename_offset 0 (logicalEmbedding n (bankSlots step.bank).length)
    (fun j => (Nat.zero_add j.val).symm) g
  cases g <;> simpa [Function.comp_def, GateCode.encode, GateCode.mapWires] using h

theorem terminalTickCode_decode {n : ℕ} (step : Step (Fin n)) :
    (terminalTickCode step).decode = some (terminalTickProgram step) := by
  have h := congrArg CircuitCode.clocks (terminalTickCode_encode step)
  change (terminalTickCode step).clocks.mapM
    (CircuitCode.decodeClock (n+(bankSlots step.bank).length)) = some (terminalTickProgram step)
  rw [← h]
  exact CircuitCode.decode_encode _

private theorem terminalTick_boundary {n : ℕ} (step : Step (Fin n)) :
    (parallel [step.boundary] ([] : Program (NativeBank.Work step.bank))).map
        (Layer.rename (bankLayout step.bank).toEmbedding) =
      [step.boundary.rename (logicalEmbedding n (bankSlots step.bank).length)] := by
  simp only [Circuit.parallel, List.map_nil, List.map_cons, List.cons.injEq, and_true]
  simp only [parallelLayer, Layer.rename, Layer.mk.injEq, idle, List.map_nil, List.append_nil,
    List.map_map]
  apply List.map_congr_left
  intro g _
  cases g <;> simp [Gate.rename, Finset.map_map] <;> first | rfl | (constructor <;> rfl)

theorem terminalTickProgram_action {n : ℕ} (st : Step (Fin n))
    (ψ : Ket (Fin n ⊕ NativeBank.Work st.bank)) :
    run (terminalTickProgram st) (relabel (bankLayout st.bank) ψ) =
      relabel (bankLayout st.bank) (run (tick st) ψ) := by
  have mid := terminalBankProgram_action st.bank ψ
  change run (terminalBankProgram st.bank) (relabel (bankLayout st.bank) ψ) =
    relabel (bankLayout st.bank) (run (NativeBank.compile st.bank) ψ) at mid
  rw [terminalTickProgram, tick, run_append, run_append, mid,
    ← terminalTick_boundary, rename_run]

theorem terminalTickCode_depth {n : ℕ} (st : Step (Fin n)) :
    (terminalTickCode st).clocks.length = depth (tick st) := by
  change ((terminalBankCode st.bank).clocks ++ [st.boundary.gates.map GateCode.encode]).length = _
  rw [List.length_append, terminalBankCode_depth]
  simp [tick, depth, parallel]

theorem terminalTickCode_depth_twelve {n : ℕ} (st : Step (Fin n))
    (arity : Bank.degreeLE st.bank 12) :
    (terminalTickCode st).clocks.length ≤ bankDepthBound := by
  rw [terminalTickCode_depth]
  have h := TerminalChain.depth_bound [st] (by simpa using arity)
  rw [TerminalChain.compile, onSharedData_depth] at h
  simpa [depth, TerminalChain.compile] using h

end TerminalTick

section TerminalChain

open TerminalChain

/-- The chain shares logical wires and assigns a disjoint contiguous
private interval to each bank, in step order. -/
abbrev privateWidth {n : ℕ} : List (Step (Fin n)) → ℕ
  | [] => 0
  | st :: ss => (bankSlots st.bank).length + privateWidth ss

def auxLayout {n : ℕ} : (ss : List (Step (Fin n))) → Aux ss ≃ Fin (privateWidth ss)
  | [] => finZeroEquiv.symm
  | st :: ss =>
    (Equiv.sumCongr (bankNumbering st.bank) (auxLayout ss)).trans finSumFinEquiv

def chainLayout {n : ℕ} (ss : List (Step (Fin n))) :
    (Fin n ⊕ Aux ss) ≃ Fin (n + privateWidth ss) :=
  (Equiv.sumCongr (Equiv.refl _) (auxLayout ss)).trans finSumFinEquiv

def shiftAfter (n offset i : ℕ) : ℕ :=
  if i < n then i else i + offset

theorem shiftAfter_strict (n offset : ℕ) : StrictMono (shiftAfter n offset) := by
  intro a b h
  unfold shiftAfter
  split <;> split <;> omega

def leftEmbedding (n left right : ℕ) : Fin (n+left) ↪ Fin (n+(left+right)) :=
  ⟨Fin.castLE (by omega), fun _ _ h => Fin.ext (congrArg (fun i : Fin (n+(left+right)) => i.val) h)⟩

def rightEmbedding (n left right : ℕ) : Fin (n+right) ↪ Fin (n+(left+right)) :=
  ⟨fun i => ⟨shiftAfter n left i.val, by
    have h := i.isLt
    unfold shiftAfter
    split <;> omega⟩,
   fun _ _ h => Fin.ext ((shiftAfter_strict n left).injective
     (congrArg (fun i : Fin (n+(left+right)) => i.val) h))⟩

/-- Encoding commutes with order-preserving embeddings, including
piecewise offsets that leave all logical labels fixed. -/
theorem encode_increasing_embedding {w v : ℕ} (f : ℕ → ℕ) (hf : StrictMono f)
    (e : Fin w ↪ Fin v) (ordinal : ∀ i, (e i).val = f i.val) (g : Gate (Fin w)) :
    GateCode.encode (g.rename e) = (GateCode.encode g).mapWires f := by
  cases g with
  | H q | S q | T q => simp [Gate.rename, GateCode.encode, GateCode.mapWires, ordinal]
  | cnot c t h => simp [Gate.rename, GateCode.encode, GateCode.mapWires, ordinal]
  | fanout c ports h =>
    let left := ((List.finRange v).filter (· ∈ ports.map e)).map Fin.val
    let right := (((List.finRange w).filter (· ∈ ports)).map Fin.val).map f
    change GateCode.fanout (e c).val left = GateCode.fanout (f c.val) right
    rw [ordinal c]
    congr 1
    have same (k : ℕ) : k ∈ left ↔ k ∈ right := by
      simp only [left, right, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq, Finset.mem_map]
      constructor
      · rintro ⟨x, ⟨j, hj, rfl⟩, rfl⟩
        exact ⟨j.val, ⟨j, hj, rfl⟩, (ordinal j).symm⟩
      · rintro ⟨x, ⟨j, hj, rfl⟩, rfl⟩
        exact ⟨e j, ⟨j, hj, rfl⟩, ordinal j⟩
    have numbered (r : ℕ) (s : Finset (Fin r)) :
        (((List.finRange r).filter (· ∈ s)).map Fin.val).Pairwise (· < ·) := by
      have increasing : (List.finRange r).Pairwise (fun i j : Fin r => i.val < j.val) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj h
        simpa using h
      exact List.pairwise_map.mpr (increasing.filter _)
    have ha : left.Pairwise (· < ·) := numbered _ _
    have hb : right.Pairwise (· < ·) := List.pairwise_map.mpr ((numbered _ _).imp (fun h => hf h))
    have perm := (List.perm_ext_iff_of_nodup (ha.imp (fun h => ne_of_lt h))
      (hb.imp (fun h => ne_of_lt h))).2 same
    exact perm.eq_of_sortedLE (List.sortedLE_iff_pairwise.mpr (ha.imp (fun h => h.le)))
      (List.sortedLE_iff_pairwise.mpr (hb.imp (fun h => h.le)))

/-- In a chain, later private labels shift past the first bank's
workspace. Logical labels never shift and no idle clock is inserted. -/
def terminalChainClocks {n : ℕ} : List (Step (Fin n)) → List (List GateCode)
  | [] => []
  | st :: ss => (terminalTickCode st).clocks ++
      (terminalChainClocks ss).map (List.map (GateCode.mapWires (shiftAfter n (bankSlots st.bank).length)))

def terminalChainCode {n : ℕ} (ss : List (Step (Fin n))) : CircuitCode :=
  ⟨n+privateWidth ss, terminalChainClocks ss⟩

noncomputable def terminalChainProgram {n : ℕ} :
    (ss : List (Step (Fin n))) → Program (Fin (n+privateWidth ss))
  | [] => []
  | st :: ss =>
    (terminalTickProgram st).map (Layer.rename (leftEmbedding n (bankSlots st.bank).length (privateWidth ss))) ++
    (terminalChainProgram ss).map (Layer.rename (rightEmbedding n (bankSlots st.bank).length (privateWidth ss)))

private theorem encode_program_embedding {w v : ℕ} (f : ℕ → ℕ) (hf : StrictMono f)
    (e : Fin w ↪ Fin v) (ho : ∀ i, (e i).val = f i.val) (p : Program (Fin w)) :
    (CircuitCode.encode (p.map (Layer.rename e))).clocks =
      (CircuitCode.encode p).clocks.map (List.map (GateCode.mapWires f)) := by
  simp only [CircuitCode.encode, List.map_map]
  apply List.map_congr_left
  intro row _
  change (row.gates.map (Gate.rename e)).map GateCode.encode =
    (row.gates.map GateCode.encode).map (GateCode.mapWires f)
  simp only [List.map_map]
  apply List.map_congr_left
  intro gate _
  exact encode_increasing_embedding f hf e ho gate

private theorem mapWires_id (g : GateCode) : g.mapWires id = g := by
  cases g <;> simp [GateCode.mapWires]

theorem terminalChainCode_encode {n : ℕ} (ss : List (Step (Fin n))) :
    CircuitCode.encode (terminalChainProgram ss) = terminalChainCode ss := by
  induction ss with
  | nil => rfl
  | cons st ss ih =>
    have lhs := encode_program_embedding id strictMono_id
      (leftEmbedding n (bankSlots st.bank).length (privateWidth ss)) (fun _ => rfl) (terminalTickProgram st)
    have rhs := encode_program_embedding (shiftAfter n (bankSlots st.bank).length) (shiftAfter_strict _ _)
      (rightEmbedding n (bankSlots st.bank).length (privateWidth ss)) (fun _ => rfl) (terminalChainProgram ss)
    rw [terminalTickCode_encode] at lhs
    rw [ih] at rhs
    change CircuitCode.mk (n+privateWidth (st::ss))
      ((terminalChainProgram (st::ss)).map (fun l => l.gates.map GateCode.encode)) =
      CircuitCode.mk (n+privateWidth (st::ss)) _
    apply congrArg (CircuitCode.mk (n+privateWidth (st::ss)))
    simp only [terminalChainProgram]
    rw [List.map_append]
    change (CircuitCode.encode ((terminalTickProgram st).map
        (Layer.rename (leftEmbedding n (bankSlots st.bank).length (privateWidth ss))))).clocks ++
      (CircuitCode.encode ((terminalChainProgram ss).map
        (Layer.rename (rightEmbedding n (bankSlots st.bank).length (privateWidth ss))))).clocks = _
    rw [lhs, rhs]
    have h : GateCode.mapWires id = id := funext mapWires_id
    simp [terminalChainCode, terminalChainClocks, h]

theorem terminalChainCode_decode {n : ℕ} (ss : List (Step (Fin n))) :
    (terminalChainCode ss).decode = some (terminalChainProgram ss) := by
  have h := congrArg CircuitCode.clocks (terminalChainCode_encode ss)
  change (terminalChainCode ss).clocks.mapM (CircuitCode.decodeClock (n+privateWidth ss)) =
    some (terminalChainProgram ss)
  rw [← h]
  exact CircuitCode.decode_encode _

theorem terminalChainCode_depth {n : ℕ} (ss : List (Step (Fin n))) :
    (terminalChainCode ss).clocks.length = depth (compile ss) := by
  induction ss with
  | nil => rfl
  | cons st ss ih =>
    change ((terminalTickCode st).clocks ++
      (terminalChainCode ss).clocks.map (List.map (GateCode.mapWires _))).length = depth (onSharedData _ _)
    rw [List.length_append, List.length_map, terminalTickCode_depth, ih, onSharedData_depth]

theorem terminalChainCode_depth_bound {n : ℕ} (ss : List (Step (Fin n)))
    (arity : ∀ st ∈ ss, Bank.degreeLE st.bank 12) :
    (terminalChainCode ss).clocks.length ≤ ss.length*bankDepthBound := by
  rw [terminalChainCode_depth]
  exact TerminalChain.depth_bound ss arity

private theorem relabel_inv {A B : Type} (e : A ≃ B) (ψ : Ket A) :
    relabel e.symm (relabel e ψ) = ψ := by
  funext x
  apply congrArg ψ
  funext j
  exact congrArg x (e.symm_apply_apply j)

private theorem appendWork_action_congr {D A B : Type} [DecidableEq D] [DecidableEq A]
    [DecidableEq B] [Fintype B] {p q : Program (D ⊕ A)}
    (same : ∀ ψ, run p ψ = run q ψ) (ψ : Ket (D ⊕ (A ⊕ B))) :
    run (appendWork p) ψ = run (appendWork q) ψ := by
  let e := Equiv.sumAssoc D A B
  have h : relabel e (relabel e.symm ψ) = ψ :=
    relabel_inv e.symm ψ
  rw [← h, appendWork, appendWork, rename_run, rename_run]
  apply congrArg (relabel e)
  funext x
  let y := x ∘ Sum.inr
  have localEq := Spectator.parallel_slice p (relabel e.symm ψ) y
  have localEq' := Spectator.parallel_slice q (relabel e.symm ψ) y
  have eq := localEq.trans ((same _).trans localEq'.symm)
  have split : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
    funext i
    cases i <;> rfl
  simpa only [Spectator.slice, y, split] using congrFun eq (x ∘ Sum.inl)

private theorem shared_action_congr {D A B : Type} [DecidableEq D] [DecidableEq A]
    [DecidableEq B] [Fintype A] [Fintype B] {p p' : Program (D ⊕ A)} {q q' : Program (D ⊕ B)}
    (hp : ∀ ψ, run p ψ = run p' ψ) (hq : ∀ ψ, run q ψ = run q' ψ)
    (ψ : Ket (D ⊕ (A ⊕ B))) :
    run (onSharedData p q) ψ = run (onSharedData p' q') ψ := by
  rw [onSharedData, onSharedData, run_append, run_append, appendWork_action_congr hp]
  let e := (swapWork : D ⊕ (B ⊕ A) ≃ D ⊕ (A ⊕ B))
  have h : relabel e (relabel e.symm (run (appendWork p') ψ)) = run (appendWork p') ψ :=
    relabel_inv e.symm _
  change run ((appendWork q).map (Layer.rename e.toEmbedding)) _ =
    run ((appendWork q').map (Layer.rename e.toEmbedding)) _
  rw [← h, rename_run, rename_run, appendWork_action_congr hq]

private noncomputable def unnumberedTick {n : ℕ} (st : Step (Fin n)) :
    Program (Fin n ⊕ NativeBank.Work st.bank) :=
  (terminalTickProgram st).map (Layer.rename (bankLayout st.bank).symm.toEmbedding)

private theorem unnumberedTick_action {n : ℕ} (st : Step (Fin n))
    (ψ : Ket (Fin n ⊕ NativeBank.Work st.bank)) :
    run (unnumberedTick st) ψ = run (tick st) ψ := by
  let e := bankLayout st.bank
  calc
    _ = run (unnumberedTick st) (relabel e.symm (relabel e ψ)) :=
      congrArg (run (unnumberedTick st)) (relabel_inv e ψ).symm
    _ = relabel e.symm (run (terminalTickProgram st) (relabel e ψ)) := rename_run e.symm _ _
    _ = _ := by rw [terminalTickProgram_action, relabel_inv]

private noncomputable def unnumberedChain {n : ℕ} :
    (ss : List (Step (Fin n))) → Program (Fin n ⊕ Aux ss)
  | [] => []
  | st :: ss => onSharedData (unnumberedTick st) (unnumberedChain ss)

private theorem unnumberedChain_action {n : ℕ} (ss : List (Step (Fin n))) (ψ : Ket (Fin n ⊕ Aux ss)) :
    run (unnumberedChain ss) ψ = run (compile ss) ψ := by
  induction ss with
  | nil => rfl
  | cons st ss ih => exact shared_action_congr (unnumberedTick_action st) ih ψ

private theorem renameLayer_comp {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (e : A ↪ B) (f : B ↪ C) (l : Layer A) :
    (l.rename e).rename f = l.rename (e.trans f) := by
  simp only [Layer.rename, Layer.mk.injEq, List.map_map]
  apply List.map_congr_left
  intro g _
  cases g <;> simp [Gate.rename, Finset.map_map]

private theorem renameProgram_comp {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (e : A ↪ B) (f : B ↪ C) (p : Program A) :
    (p.map (Layer.rename e)).map (Layer.rename f) = p.map (Layer.rename (e.trans f)) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro l _
  exact renameLayer_comp e f l

private def leftPlace (D A B : Type) : (D ⊕ A) ↪ (D ⊕ (A ⊕ B)) :=
  Function.Embedding.inl.trans (Equiv.sumAssoc D A B).toEmbedding

private def rightPlace (D A B : Type) : (D ⊕ B) ↪ (D ⊕ (A ⊕ B)) :=
  (leftPlace D B A).trans (swapWork (L := D) (A := B) (B := A)).toEmbedding

private theorem appendWork_map {D A B : Type} [DecidableEq D] [DecidableEq A] [DecidableEq B]
    (p : Program (D ⊕ A)) :
    (appendWork (B := B) p) = p.map (Layer.rename (leftPlace D A B)) := by
  have pad : parallel p ([] : Program B) =
      p.map (Layer.rename (Function.Embedding.inl : (D ⊕ A) ↪ (D ⊕ A) ⊕ B)) := by
    cases p with
    | nil => rfl
    | cons l ls => simp [Circuit.parallel, parallelLayer, idle, Layer.rename]
  rw [appendWork, pad, renameProgram_comp]
  rfl

private theorem shared_map {D A B : Type} [DecidableEq D] [DecidableEq A] [DecidableEq B]
    (p : Program (D ⊕ A)) (q : Program (D ⊕ B)) :
    onSharedData p q =
      p.map (Layer.rename (leftPlace D A B)) ++ q.map (Layer.rename (rightPlace D A B)) := by
  rw [onSharedData, appendWork_map, appendWork_map, renameProgram_comp]
  rfl

private theorem leftPlace_flat {n : ℕ} (st : Step (Fin n)) (ss : List (Step (Fin n))) :
    (leftPlace (Fin n) (NativeBank.Work st.bank) (Aux ss)).trans (chainLayout (st::ss)).toEmbedding =
      (bankLayout st.bank).toEmbedding.trans (leftEmbedding n (bankSlots st.bank).length (privateWidth ss)) := by
  ext x
  cases x with
  | inl i => rfl
  | inr i => rfl

private theorem rightPlace_flat {n : ℕ} (st : Step (Fin n)) (ss : List (Step (Fin n))) :
    (rightPlace (Fin n) (NativeBank.Work st.bank) (Aux ss)).trans (chainLayout (st::ss)).toEmbedding =
      (chainLayout ss).toEmbedding.trans (rightEmbedding n (bankSlots st.bank).length (privateWidth ss)) := by
  ext x
  cases x with
  | inl i =>
    change i.val = shiftAfter n (bankSlots st.bank).length i.val
    exact (ite_eq_left i.isLt).symm
  | inr i =>
    change n+((bankSlots st.bank).length+(auxLayout ss i).val) =
      shiftAfter n (bankSlots st.bank).length (n+(auxLayout ss i).val)
    simp only [shiftAfter, ite_eq_right (by omega : ¬ n + (auxLayout ss i).val < n)]
    omega

private theorem unnumberedTick_back {n : ℕ} (st : Step (Fin n))
    {w : Type} [DecidableEq w] (e : Fin (n+(bankSlots st.bank).length) ↪ w) :
    (unnumberedTick st).map (Layer.rename ((bankLayout st.bank).toEmbedding.trans e)) =
      (terminalTickProgram st).map (Layer.rename e) := by
  rw [unnumberedTick, renameProgram_comp]
  have equiv : (bankLayout st.bank).symm.toEmbedding.trans
      ((bankLayout st.bank).toEmbedding.trans e) = e := by
    ext x
    change e ((bankLayout st.bank) ((bankLayout st.bank).symm x)) = e x
    rw [Equiv.apply_symm_apply]
  rw [equiv]

private theorem terminalChainProgram_layout {n : ℕ} (ss : List (Step (Fin n))) :
    (unnumberedChain ss).map (Layer.rename (chainLayout ss).toEmbedding) = terminalChainProgram ss := by
  induction ss with
  | nil => rfl
  | cons st ss ih =>
    rw [unnumberedChain, shared_map, List.map_append, renameProgram_comp, renameProgram_comp,
      leftPlace_flat, rightPlace_flat, unnumberedTick_back, ← renameProgram_comp, ih]
    rfl

/-- Exact action of the complete typed terminal circuit on the common
Fin layout, for every ambient ket of the original nested wire type. -/
theorem terminalChainProgram_action {n : ℕ} (ss : List (Step (Fin n))) (ψ : Ket (Fin n ⊕ Aux ss)) :
    run (terminalChainProgram ss) (relabel (chainLayout ss) ψ) =
      relabel (chainLayout ss) (run (compile ss) ψ) := by
  rw [← terminalChainProgram_layout, rename_run, unnumberedChain_action]

theorem terminalChainProgram_clean {n : ℕ} (ss : List (Step (Fin n))) (ψ : Ket (Fin n)) :
    run (terminalChainProgram ss) (relabel (chainLayout ss) (cleanInput ψ)) =
      relabel (chainLayout ss) (cleanInput (execute ss ψ)) := by
  rw [terminalChainProgram_action, exact_action]

end TerminalChain

end DepthReduction.Uniform.TerminalCompose

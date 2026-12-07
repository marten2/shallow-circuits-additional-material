module

public import DepthReduction.Uniform.TerminalMergePreparationRouting

/-! # The three native transfer rows in ordinary round and rank order -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit CircuitCode Manuscript Paper.Composition TerminalSeedSerialize
  Exact.ParallelKetFamilies BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Each address pair gives the staging wire first and the permanent wire second. -/
def transferWireRow (back : Bool) (pairs : List (ℕ × ℕ)) : List GateCode :=
  pairs.map fun (src,dst) => if back then .cnot dst src else .cnot src dst

def transferRowsCode (width : ℕ) (pairs : List (ℕ × ℕ)) : CircuitCode :=
  ⟨width,[transferWireRow false pairs,transferWireRow true pairs,transferWireRow false pairs]⟩

variable {b k : ℕ} {w : Query} (ops : Fin k → PreparationOperand b w)
local instance : DecidableEq (StagedResource ops) := Classical.decEq _
local instance : DecidableEq (StagedPad ops) := Classical.decEq _

/-- Round major order, then the native extraction rank inside each round. -/
def transferResourceOrder : List (StagedResource ops) :=
  (List.finRange k).flatMap fun i => (List.finRange (ops i).freshWidth).map fun r =>
    ⟨i,(ops i).extracted.fresh.symm r⟩

private theorem transferResourceOrder_mem (r : StagedResource ops) : r ∈ transferResourceOrder ops := by
  obtain ⟨i,v⟩ := r
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr
    ⟨(ops i).extracted.fresh v,List.mem_finRange _,by simp⟩⟩

private theorem transferResourceOrder_nodup : (transferResourceOrder ops).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    apply (List.nodup_finRange _).map
    intro r s eq
    exact (ops i).extracted.fresh.symm.injective (heq_iff_eq.mp (Sigma.mk.inj_iff.mp eq).2)
  · apply (List.nodup_finRange k).imp
    intro i j ne r h h'
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨y,_,eq⟩ := List.mem_map.mp h'
    exact ne (congrArg Sigma.fst eq).symm

def transferAddress (live : ℕ) (r : StagedResource ops) : ℕ × ℕ :=
  ((batchTransferLayout ops live (.inl (.inl r))).val,
   (batchTransferLayout ops live (.inl (.inr r))).val)

def ordinaryTransferPairList {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (k : ℕ) : List (ℕ × ℕ) :=
  let ops := ordinaryPreparationSet p ordinary k
  (transferResourceOrder ops).map (transferAddress ops n)

/-- These are exactly the address pairs from the fixed-round queries on the
original ordinary input, in the order used by all three row encodings. -/
theorem ordinaryTransferPairList_coordinates {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (k : ℕ) :
    let ops := ordinaryPreparationSet p ordinary k
    let t := Input.ofList (encode p).bits
    ordinaryTransferPairList p ordinary k = (List.finRange k).flatMap fun i =>
      (List.finRange (ops i).freshWidth).map fun r =>
        ((ordinaryTransferSourceQuery i.val).eval t r.val,
          (ordinaryTransferDestinationQuery k i.val).eval t r.val) := by
  simp only [ordinaryTransferPairList,transferResourceOrder,List.map_flatMap,List.map_map]
  apply List.flatMap_congr
  intro i _
  apply congrArg₂ List.map _ rfl
  funext r
  exact Prod.ext (ordinaryTransferQueries_eval p ordinary i r).1.symm
    (ordinaryTransferQueries_eval p ordinary i r).2.symm

theorem ordinaryTransferPairList_length {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (k : ℕ) :
    (ordinaryTransferPairList p ordinary k).length = ∑ i, (ordinaryPreparationSet p ordinary k i).freshWidth := by
  rw [ordinaryTransferPairList_coordinates]
  simp only [List.length_flatMap,List.length_map,List.length_finRange]
  exact (Fin.sum_univ_def _).symm

private abbrev leftWire (live : ℕ) (r : StagedResource ops) :=
  batchTransferLayout ops live (.inl (.inl r))

private abbrev rightWire (live : ℕ) (r : StagedResource ops) :=
  batchTransferLayout ops live (.inl (.inr r))

private theorem apart (live : ℕ) (r : StagedResource ops) : leftWire ops live r ≠ rightWire ops live r :=
  (batchTransferLayout ops live).injective.ne (by simp)

private def typedTransferGate (live : ℕ) (back : Bool) (r : StagedResource ops) :
    Gate (Fin (routedPreparationWidth ops live)) :=
  if back then .cnot (rightWire ops live r) (leftWire ops live r) (apart ops live r).symm
  else .cnot (leftWire ops live r) (rightWire ops live r) (apart ops live r)

/-- The existing bank SWAP uses singleton fanout gates. -/
def transferCnotAsFanout {N : ℕ} : Gate (Fin N) → Gate (Fin N)
  | .cnot s t h => .fanout s {t} (by simpa using h)
  | g => g

private theorem transferCnotAsFanout_support {N : ℕ} (g : Gate (Fin N)) :
    (transferCnotAsFanout g).support = g.support := by
  cases g <;> rfl

private theorem transferCnotAsFanout_sweep {N : ℕ} (gs : List (Gate (Fin N))) (ψ : Ket (Fin N)) :
    sweep (gs.map transferCnotAsFanout) ψ = sweep gs ψ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g tail ih =>
    simp only [List.map_cons,sweep_cons,ih]
    cases g <;> rfl

private noncomputable def referenceLayer (live : ℕ) (back : Bool) :
    Layer (Fin (routedPreparationWidth ops live)) :=
  let row := Scatter.layer (some : StagedResource ops → Option (StagedResource ops))
  (parallelLayer (if back then row.rename (Equiv.sumComm _ _).toEmbedding else row) idle).rename
    (batchTransferLayout ops live).toEmbedding

private theorem referenceProgram (live : ℕ) : batchResourceTransfer ops live =
    [referenceLayer ops live false,referenceLayer ops live true,referenceLayer ops live false] := by
  unfold batchResourceTransfer
  rfl

private theorem scatterGate_targets {A : Type} [DecidableEq A] [Fintype A] (r : A) :
    Scatter.targets (some : A → Option A) r = {Sum.inr r} := by
  ext q
  cases q <;> simp [Scatter.targets,eq_comm]

private theorem referenceLayer_gates (live : ℕ) (back : Bool) :
    (referenceLayer ops live back).gates =
      (Finset.univ.toList : List (StagedResource ops)).map fun r =>
        transferCnotAsFanout (typedTransferGate ops live back r) := by
  have gates (r : StagedResource ops) : Scatter.gate (some : StagedResource ops → Option (StagedResource ops)) r =
      Gate.fanout (Sum.inl r : StagedResource ops ⊕ StagedResource ops) {Sum.inr r} (by simp) := by
    simp only [Scatter.gate,Gate.fanout.injEq,true_and]
    exact scatterGate_targets r
  cases back <;> simp only [referenceLayer,typedTransferGate,Bool.false_eq_true,ite_true,ite_false,
      parallelLayer,idle,Layer.rename,List.map_nil,List.append_nil,Scatter.layer,List.map_map]
  all_goals
    apply congrArg₂ List.map _ rfl
    funext r
    simp only [Function.comp_def,gates,Gate.rename,transferCnotAsFanout,Finset.map_singleton,
      Function.Embedding.inl_apply,Equiv.coe_toEmbedding,Equiv.sumComm_apply,Sum.swap,Sum.elim_inl,Sum.elim_inr]

private theorem transferGates_perm (live : ℕ) (back : Bool) :
    (((transferResourceOrder ops).map (typedTransferGate ops live back)).map transferCnotAsFanout).Perm
      (referenceLayer ops live back).gates := by
  rw [referenceLayer_gates,List.map_map]
  apply List.Perm.map
  apply (List.perm_ext_iff_of_nodup (transferResourceOrder_nodup ops) (Finset.nodup_toList _)).mpr
  intro r
  exact ⟨fun _ => Finset.mem_toList.mpr (Finset.mem_univ _),fun _ => transferResourceOrder_mem ops r⟩

private def typedTransferLayer (live : ℕ) (back : Bool) :
    Layer (Fin (routedPreparationWidth ops live)) where
  gates := (transferResourceOrder ops).map (typedTransferGate ops live back)
  disjoint := by
    have dis := ((transferGates_perm ops live back).pairwise_iff (fun d => d.symm)).mpr
      (referenceLayer ops live back).disjoint
    rw [List.pairwise_map] at dis
    simpa only [transferCnotAsFanout_support] using dis

private def typedTransferProgram (live : ℕ) : Program (Fin (routedPreparationWidth ops live)) :=
  [typedTransferLayer ops live false,typedTransferLayer ops live true,typedTransferLayer ops live false]

private theorem typedTransferGate_code (live : ℕ) (back : Bool) (r : StagedResource ops) :
    GateCode.encode (typedTransferGate ops live back r) =
      (if back then GateCode.cnot (transferAddress ops live r).2 (transferAddress ops live r).1
      else GateCode.cnot (transferAddress ops live r).1 (transferAddress ops live r).2) := by
  cases back <;> rfl

private theorem typedTransferProgram_code (live : ℕ) :
    transferRowsCode (routedPreparationWidth ops live) ((transferResourceOrder ops).map (transferAddress ops live)) =
      encode (typedTransferProgram ops live) := by
  simp only [transferRowsCode,transferWireRow,typedTransferProgram,encode,List.map_cons,List.map_nil,
    typedTransferLayer,List.map_map,Function.comp_def,typedTransferGate_code]

private theorem typedTransferLayer_action (live : ℕ) (back : Bool) (ψ : Ket (Fin (routedPreparationWidth ops live))) :
    sweep (typedTransferLayer ops live back).gates ψ = sweep (referenceLayer ops live back).gates ψ := by
  rw [← transferCnotAsFanout_sweep]
  apply copySweep_perm (transferGates_perm ops live back)
  rw [List.pairwise_map]
  simpa only [transferCnotAsFanout_support,typedTransferLayer] using (typedTransferLayer ops live back).disjoint

/-- Decode the exact physical address list. The permutation statement compares
native CNOTs with the singleton fanouts in each existing SWAP layer, and the
ket statement holds on the entire ambient Hilbert space. -/
theorem transferRowsCode_decodes (live : ℕ) (pairs : List (ℕ × ℕ))
    (coordinates : pairs = (transferResourceOrder ops).map (transferAddress ops live)) :
    ∃ tr : Program (Fin (routedPreparationWidth ops live)),
      (transferRowsCode (routedPreparationWidth ops live) pairs).decode = some tr ∧
      depth tr = 3 ∧
      List.Forall₂ (fun l ref => (l.gates.map transferCnotAsFanout).Perm ref.gates)
        tr (batchResourceTransfer ops live) ∧
      ∀ ψ, run tr ψ = run (batchResourceTransfer ops live) ψ := by
  have decoded : (transferRowsCode (routedPreparationWidth ops live) pairs).decode =
      some (typedTransferProgram ops live) := by
    subst pairs
    change (transferRowsCode (routedPreparationWidth ops live) _).clocks.mapM
      (decodeClock (routedPreparationWidth ops live)) = some _
    rw [congrArg CircuitCode.clocks (typedTransferProgram_code ops live)]
    exact decode_encode _
  refine ⟨typedTransferProgram ops live,decoded,rfl,?_,?_⟩
  · rw [referenceProgram]
    exact .cons (transferGates_perm ops live false) (.cons (transferGates_perm ops live true)
      (.cons (transferGates_perm ops live false) .nil))
  · intro ψ
    rw [referenceProgram,typedTransferProgram]
    simp only [run_cons,run_nil,typedTransferLayer_action]

/-- With a zero destination, the decoded transfer clears the entire staging
bank and places the exact prepared resource tensor into permanent storage. -/
theorem ordinaryTransferRows_clean {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (k : ℕ) :
    let ops := ordinaryPreparationSet p ordinary k
    let χ := productKet fun i => (ops i).outputResource
    let z := NativeBank.basis (fun _ : StagedResource ops => false)
    let q := NativeBank.basis (fun _ : StagedPad ops => false)
    ∃ tr : Program (Fin (routedPreparationWidth ops n)),
      (transferRowsCode (routedPreparationWidth ops n) (ordinaryTransferPairList p ordinary k)).decode = some tr ∧
      depth tr = 3 ∧
      (∀ ψ, run tr ψ = run (batchResourceTransfer ops n) ψ) ∧
      ∀ ψ : Ket (Fin n),
        run tr (relabel (batchDestinationLayout ops n) (tensor (tensor ψ (tensor χ q)) z)) =
          relabel (batchDestinationLayout ops n) (tensor (tensor ψ (tensor z q)) χ) := by
  let ops := ordinaryPreparationSet p ordinary k
  obtain ⟨tr,h,dep,_,action⟩ := transferRowsCode_decodes ops n (ordinaryTransferPairList p ordinary k) rfl
  refine ⟨tr,h,dep,action,fun ψ => ?_⟩
  rw [action,batchResourceTransfer_exact]

/-- The circuit bytes used by an ordinary source emitter are accepted by the
public reader and execute the same physical transfer. -/
theorem ordinaryTransferRows_read {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (k : ℕ) :
    let ops := ordinaryPreparationSet p ordinary k
    let width := routedPreparationWidth ops n
    ∃ tr : Program (Fin width),
      read (transferRowsCode width (ordinaryTransferPairList p ordinary k)).bits = some ⟨width,tr⟩ ∧
      depth tr = 3 ∧ ∀ ψ, run tr ψ = run (batchResourceTransfer ops n) ψ := by
  obtain ⟨tr,h,dep,act,_⟩ := ordinaryTransferRows_clean p ordinary k
  refine ⟨tr,?_,dep,act⟩
  rw [read_bits,h]
  rfl

end

end DepthReduction.Uniform.TerminalMergeReceiver

module

public import DepthReduction.Exact.SumCosetPrep
public import DepthReduction.Exact.RadixColumn
public import DepthReduction.Uniform.ShorWeightedCopy

/-! # Numbered unary radix columns in signed-coset preparation -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountPrepRadix

open Circuit Exact.SumCosetPrep

def slots (b : ℕ) : ℕ := 2^b-1

/-- On each row, bit (i) owns the contiguous interval of length (2^i)
starting at (2^i-1). -/
def digitChart (b : ℕ) : DigitCopies b ≃ Fin (slots b) where
  toFun z := ⟨2^z.1.val-1+z.2.val, by
    have p : 0 < 2^z.1.val := Nat.two_pow_pos _
    have step : 2^(z.1.val+1) ≤ 2^b :=
      Nat.pow_le_pow_right (by decide) z.1.isLt
    rw [pow_succ] at step
    have inside := z.2.isLt
    unfold slots
    omega⟩
  invFun s := by
    let v := s.val+1
    let i := v.log2
    have pos : v ≠ 0 := by dsimp [v]; omega
    have lt : i < b := by
      apply (Nat.log2_lt pos).mpr
      have bound := s.isLt
      unfold slots at bound
      dsimp [v]
      omega
    refine ⟨⟨i,lt⟩,⟨v-2^i,?_⟩⟩
    have below := (Nat.log2_lt pos).mp (show v.log2 < i+1 by dsimp [i]; omega)
    rw [pow_succ] at below
    change v-2^i < 2^i
    omega
  left_inv z := by
    rcases z with ⟨i,j⟩
    let p := 2^i.val
    let v := p-1+j.val+1
    have pp : 0 < p := Nat.two_pow_pos _
    have jp : j.val < p := j.isLt
    have vp : v = p+j.val := by dsimp [v]; omega
    have vz : v ≠ 0 := by omega
    have low : i.val ≤ v.log2 := (Nat.le_log2 vz).mpr (show p ≤ v by omega)
    have high : v.log2 < i.val+1 := by
      apply (Nat.log2_lt vz).mpr
      rw [pow_succ]
      change v < p*2
      omega
    have ie : v.log2 = i.val := by omega
    have e : (⟨v.log2, by omega⟩ : Fin b) = i := Fin.ext ie
    dsimp only
    change (⟨⟨v.log2,_⟩,⟨v-2^v.log2,_⟩⟩ : DigitCopies b) = ⟨i,j⟩
    apply Sigma.ext e
    apply (Fin.heq_ext_iff (congrArg (fun x : Fin b => 2^x.val) e)).mpr
    change v-2^v.log2 = j.val
    rw [ie]
    change v-p = j.val
    omega
  right_inv s := by
    apply Fin.ext
    change 2^(s.val+1).log2-1 + (s.val+1-2^(s.val+1).log2) = s.val
    have low := (Nat.le_log2 (show s.val+1 ≠ 0 by omega)).mp
      (le_refl (s.val+1).log2)
    have pos := Nat.two_pow_pos ((s.val+1).log2)
    omega

def inputs (b : ℕ) : ℕ := (2^b+1)*b
def work (b : ℕ) : ℕ := (2^b+1)*slots b
def width (b : ℕ) : ℕ := inputs b + work b

def dataChart (b : ℕ) : ColumnInput b ≃ Fin (inputs b) := finProdFinEquiv

def workChart (b : ℕ) : ColumnUnary b ≃ Fin (work b) :=
  (Equiv.prodCongr (Equiv.refl _) (digitChart b)).trans finProdFinEquiv

def view (b : ℕ) : (ColumnInput b ⊕ ColumnUnary b) ≃ Fin (width b) :=
  (Equiv.sumCongr (dataChart b) (workChart b)).trans finSumFinEquiv

theorem data_index (b : ℕ) (j : ColumnInput b) :
    (view b (.inl j)).val = j.2.val + b*j.1.val := rfl

theorem work_index (b : ℕ) (j : ColumnUnary b) :
    (view b (.inr j)).val =
      inputs b + (2^j.2.1.val-1+j.2.2.val + slots b*j.1.val) := rfl

theorem work_formula (b : ℕ) : work b = (2^b)^2-1 := by
  let B := 2^b
  have Bpos : 0 < B := Nat.two_pow_pos _
  have sub : B-1+1 = B := by omega
  have mul : (B+1)*(B-1)+1 = B^2 := by nlinarith
  change (B+1)*(B-1) = B^2-1
  omega

def countChart (b : ℕ) : ColumnUnary b ≃ Fin (Exact.RadixColumn.Size b) :=
  (workChart b).trans (finCongr (work_formula b))

def orderedDuplicate {b : ℕ} (x : ColumnInput b → Bool) : Fin (Exact.RadixColumn.Size b) → Bool :=
  x ∘ source ∘ (countChart b).symm

/-- The ordered input of the physical count bank has exactly the same
weight as the existing radix column on every input word. -/
theorem orderedDuplicate_weight {b : ℕ} (x : ColumnInput b → Bool) :
    Exact.WeightProbe.weight (orderedDuplicate x) =
      Exact.WeightProbe.weight (Exact.RadixColumn.duplicate x) := by
  change (∑ i, (orderedDuplicate x i).toNat) =
    ∑ i, (Exact.RadixColumn.duplicate x i).toNat
  apply Fintype.sum_equiv ((countChart b).symm.trans (unaryNumbering b))
  intro i
  simp [orderedDuplicate, Exact.RadixColumn.duplicate, Function.comp_def]

def wireBase {b : ℕ} (j : ColumnInput b) : ℕ :=
  inputs b + slots b*j.1.val + (2^j.2.val-1)

def record {b : ℕ} (j : ColumnInput b) : ShorWeightedCopy.WeightRecord :=
  ⟨(dataChart b j).val, wireBase j, 2^j.2.val⟩

def orderedInputs (b : ℕ) : List (ColumnInput b) :=
  (List.finRange (inputs b)).map (dataChart b).symm

theorem orderedInputs_complete (b : ℕ) (j : ColumnInput b) :
    j ∈ orderedInputs b := by
  apply List.mem_map.mpr
  exact ⟨dataChart b j, List.mem_finRange _, (dataChart b).symm_apply_apply _⟩

theorem orderedInputs_nodup (b : ℕ) : (orderedInputs b).Nodup :=
  (List.nodup_finRange _).map (dataChart b).symm.injective

def numberedSource (b : ℕ) : Fin (work b) → Option (Fin (inputs b)) :=
  fun w => some (dataChart b (source ((workChart b).symm w)))

/-- The physical layer uses increasing source IDs and the consecutive
scratch intervals selected by the radix column. -/
def layer (b : ℕ) : Layer (Fin (width b)) :=
  (TerminalSource.generatedLayer (numberedSource b)).rename
    (finSumFinEquiv : Fin (inputs b) ⊕ Fin (work b) ≃ Fin (width b)).toEmbedding

theorem layer_transport (b : ℕ) (ψ : Ket (ColumnInput b ⊕ ColumnUnary b)) :
    run [layer b] (relabel (view b) ψ) =
      relabel (view b) (run [unaryLayer b] ψ) := by
  let e := Equiv.sumCongr (dataChart b) (workChart b)
  let f : Fin (inputs b) ⊕ Fin (work b) ≃ Fin (width b) := finSumFinEquiv
  change run [((TerminalSource.generatedLayer (numberedSource b)).rename f.toEmbedding)]
    (relabel f (relabel e ψ)) = relabel f (relabel e (run [unaryLayer b] ψ))
  have transported := TerminalSource.generatedLayer_transport (some ∘ (source (b := b)))
    (dataChart b) (workChart b) ψ
  rw [show [((TerminalSource.generatedLayer (numberedSource b)).rename f.toEmbedding)] =
    [TerminalSource.generatedLayer (numberedSource b)].map (Layer.rename f.toEmbedding) from rfl,
    rename_run]
  exact congrArg (relabel f) transported

theorem load (b : ℕ) (ψ : Ket (ColumnInput b)) :
    run [layer b] (relabel (view b) (cleanInput ψ)) =
      relabel (view b) (unaryInput ψ) := by
  rw [layer_transport, unary_load]

theorem unload (b : ℕ) (ψ : Ket (ColumnInput b)) :
    run [layer b] (relabel (view b) (unaryInput ψ)) =
      relabel (view b) (cleanInput ψ) := by
  rw [layer_transport, unary_erase]

theorem layer_gate_count (b : ℕ) : (layer b).gates.length = inputs b := by
  simp [layer, Layer.rename, TerminalSource.generatedLayer]

private theorem work_at {b : ℕ} (j : ColumnInput b) (i : Fin (2^j.2.val)) :
    (view b (.inr ⟨j.1,⟨j.2,i⟩⟩)).val = wireBase j + i.val := by
  rw [work_index]
  change inputs b + (2^j.2.val-1+i.val+slots b*j.1.val) =
    inputs b + slots b*j.1.val + (2^j.2.val-1) + i.val
  omega

private theorem base_fits {b : ℕ} (j : ColumnInput b) :
    wireBase j + 2^j.2.val ≤ width b := by
  let P := 2^j.2.val
  have pos : 0 < P := Nat.two_pow_pos _
  let z : Fin P := ⟨P-1,by omega⟩
  have fit := (view b (.inr ⟨j.1,⟨j.2,z⟩⟩)).isLt
  rw [work_at] at fit
  change wireBase j + (P-1) < width b at fit
  omega

private theorem target_membership {b : ℕ} (j : ColumnInput b) (q : Fin (width b)) :
    q ∈ ShorWeightedCopy.targetSet (width b) (wireBase j) (2^j.2.val) ↔
      ∃ w : ColumnUnary b, source w = j ∧ view b (.inr w) = q := by
  simp only [ShorWeightedCopy.targetSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨lo,hi⟩
    let i : Fin (2^j.2.val) := ⟨q.val-wireBase j,by omega⟩
    exact ⟨⟨j.1,⟨j.2,i⟩⟩,rfl,Fin.ext (by rw [work_at]; change wireBase j+(q.val-wireBase j)=q.val; omega)⟩
  · rcases j with ⟨r,k⟩
    rintro ⟨⟨r',k',z⟩,eq,rfl⟩
    have row : r' = r := congrArg Prod.fst eq
    have digit : k' = k := congrArg Prod.snd eq
    subst r'
    subst k'
    rw [work_at (r,k) z]
    change wireBase (r,k) ≤ wireBase (r,k)+z.val ∧
      wireBase (r,k)+z.val < wireBase (r,k)+2^k.val
    have fit := z.isLt
    omega

private theorem gate_decode {b : ℕ} (a : Fin (inputs b)) :
    GateCode.decode (width b) ((record ((dataChart b).symm a)).gate) =
      some ((TerminalSource.generatedGate (numberedSource b) a).rename
        (finSumFinEquiv : Fin (inputs b) ⊕ Fin (work b) ≃ Fin (width b)).toEmbedding) := by
  let j := (dataChart b).symm a
  let f : Fin (inputs b) ⊕ Fin (work b) ≃ Fin (width b) := finSumFinEquiv
  let q := f (.inl a)
  have qval : q.val = (dataChart b j).val := by
    change a.val = _
    simp [j]
  have off : q.val < wireBase j := by
    change a.val < wireBase j
    unfold wireBase
    have lt := a.isLt
    omega
  change GateCode.decode (width b)
    (ShorWeightedCopy.gateCode (dataChart b j).val (wireBase j) (2^j.2.val)) = _
  rw [← qval, ShorWeightedCopy.gateCode_decode q _ _ off (base_fits j),
    TerminalSource.generatedGate_eq]
  have htargets : (Scatter.targets (numberedSource b) a).map f.toEmbedding =
      ShorWeightedCopy.targetSet (width b) (wireBase j) (2^j.2.val) := by
    ext v
    simp only [Scatter.targets, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, Function.Embedding.inr_apply, Equiv.coe_toEmbedding]
    rw [target_membership]
    constructor
    · rintro ⟨x,⟨w,hw,rfl⟩,rfl⟩
      refine ⟨(workChart b).symm w,?_ ,?_⟩
      · exact (dataChart b).injective (Option.some.inj hw |>.trans
          ((dataChart b).apply_symm_apply a).symm)
      · change f (.inr (workChart b ((workChart b).symm w))) = f (.inr w)
        simp
    · rintro ⟨w,hw,rfl⟩
      refine ⟨.inr (workChart b w),⟨workChart b w,?_,rfl⟩,rfl⟩
      simp [numberedSource,hw,j]
  unfold Scatter.gate Gate.rename
  change some (Gate.fanout q _ _) =
    some (Gate.fanout q ((Scatter.targets (numberedSource b) a).map f.toEmbedding) _)
  congr 2
  exact htargets.symm

def layerRecords (b : ℕ) : List ShorWeightedCopy.WeightRecord := (orderedInputs b).map record

def layerCode (b : ℕ) : CircuitCode := ShorWeightedCopy.layerCode (width b) (layerRecords b)

theorem layerCode_decode (b : ℕ) : (layerCode b).decode = some [layer b] := by
  have gates : ((layerRecords b).map ShorWeightedCopy.WeightRecord.gate).mapM
      (GateCode.decode (width b)) = some (layer b).gates := by
    simp only [layerRecords, orderedInputs, layer, Layer.rename,
      TerminalSource.generatedLayer, List.map_map]
    generalize List.finRange (inputs b) = as
    induction as with
    | nil => rfl
    | cons a as ih => simp [gate_decode, ih]; rfl
  have valid : CircuitCode.decodeClock (width b)
      ((layerRecords b).map ShorWeightedCopy.WeightRecord.gate) = some (layer b) := by
    unfold CircuitCode.decodeClock
    rw [gates]
    change (if h : (layer b).gates.Pairwise (fun g h => Disjoint g.support h.support)
      then some (⟨(layer b).gates,h⟩ : Layer (Fin (width b))) else none) = _
    rw [dite_eq_left (layer b).disjoint]
  change [((layerRecords b).map ShorWeightedCopy.WeightRecord.gate)].mapM
    (CircuitCode.decodeClock (width b)) = _
  simp [List.mapM_cons, valid]

theorem emitLayer_roundtrip (b : ℕ) :
    (CircuitCode.parse (ShorWeightedCopy.emitLayer.compute
      (ShorWeightedCopy.layerRecord (width b) (layerRecords b)))) = some (layerCode b) ∧
    (layerCode b).decode = some [layer b] := by
  exact ⟨by rw [layerCode, ShorWeightedCopy.emitLayer_compute, CircuitCode.parse_bits],
    layerCode_decode b⟩

end DepthReduction.Uniform.ShorCountPrepRadix

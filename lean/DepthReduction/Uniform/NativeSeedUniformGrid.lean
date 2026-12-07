module

public import DepthReduction.Uniform.NativeSeedReadOnly
public import DepthReduction.Manuscript.Relay.Pass

/-! # Uniform grid layout and ordered native relay state

Assigns every wire of the relayed seed construction (`Manuscript.Relay`) for an
arbitrary native `q : Program (Fin m)` (including unbounded fanout) to a closed-form
coordinate in `Fin (gridWidth m q.length)`, with data wires occupying `[0, m)`.
-/

@[expose] public section

namespace DepthReduction.Uniform.NativeSeedUniform

open Bank Circuit Circuit.TerminalChain Manuscript Manuscript.Relay
  Paper.Composition Seed SerializedSeedNames NativeSeedFrame NativeSeedReadOnly
  TerminalMergeRecords TerminalSeedSerialize TerminalSourceNamedFrame

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-! ## Uniform grid dimensions and closed-form wire coordinates -/

/-- Number of `(stage, qubit)` pairs across all `D + 1` stages. -/
def blockSize (m D : ℕ) : ℕ := (D + 1) * m

/-- Logical register width used by the 5-clock linear write `rowsAll`. -/
def rowWidth (m D : ℕ) : ℕ := 4 * blockSize m D

/-- Total width of the uniform relay grid (data wires at `[0, m)`). -/
def gridWidth (m D : ℕ) : ℕ :=
  m + 20 * blockSize m D + rowWidth m D * rowWidth m D

theorem data_le_gridWidth (m D : ℕ) : m ≤ gridWidth m D := by
  unfold gridWidth; omega

def offChoiIn (m _D : ℕ) : ℕ := m
def offChoiOut (m D : ℕ) : ℕ := m + blockSize m D
def offTIn (m D : ℕ) : ℕ := m + 2 * blockSize m D
def offGadget (m D : ℕ) : ℕ := m + 3 * blockSize m D
def offSource (m D : ℕ) : ℕ := m + 13 * blockSize m D
def offWrite (m D : ℕ) : ℕ := m + 15 * blockSize m D
def offDummyRead (m D : ℕ) : ℕ := m + 17 * blockSize m D
def offDummyTarget (m D : ℕ) : ℕ := m + 18 * blockSize m D
def offParityWork (m D : ℕ) : ℕ := m + 20 * blockSize m D

theorem stageQubit_lt {m D : ℕ} (j : Fin (D + 1)) (r : Fin m) :
    j.val * m + r.val < blockSize m D := by
  have hj := j.isLt; have hr := r.isLt
  have h1 : j.val * m + r.val < (j.val + 1) * m := by rw [Nat.succ_mul]; omega
  exact h1.trans_le (Nat.mul_le_mul_right m (by omega))

theorem stageCoord_lt {m D : ℕ} (j : Fin (D + 1)) (i : Seed.Coord m) :
    j.val * (2 * m) + coordCode i < 2 * blockSize m D := by
  have hj := j.isLt; have hc := coordCode_lt i
  have h1 : j.val * (2 * m) + coordCode i < (j.val + 1) * (2 * m) := by nlinarith
  have h2 : (j.val + 1) * (2 * m) ≤ (D + 1) * (2 * m) := Nat.mul_le_mul_right _ (by omega)
  have h3 : (D + 1) * (2 * m) = 2 * blockSize m D := by unfold blockSize; ring
  omega

theorem stageGadget_lt {m D : ℕ} (j : Fin (D + 1)) (r : Fin m) (col : Fin 5) (rail : Bool) :
    ((j.val * m + r.val) * 5 + col.val) * 2 + rail.toNat < 10 * blockSize m D := by
  have hsq := stageQubit_lt j r
  have hc := col.isLt
  have hr : rail.toNat < 2 := by cases rail <;> decide
  omega

/-- Data wire `r ∈ [0, m)`. -/
def dataWire (m D : ℕ) (r : Fin m) : Fin (gridWidth m D) :=
  ⟨r.val, lt_of_lt_of_le r.isLt (data_le_gridWidth m D)⟩

/-- Input half of stage `j`'s Choi state. -/
def choiInWire (m D : ℕ) (j : Fin (D + 1)) (r : Fin m) : Fin (gridWidth m D) :=
  ⟨offChoiIn m D + (j.val * m + r.val), by
    have := stageQubit_lt j r; unfold offChoiIn gridWidth; omega⟩

/-- Output half of stage `j`'s Choi state. -/
def choiOutWire (m D : ℕ) (j : Fin (D + 1)) (r : Fin m) : Fin (gridWidth m D) :=
  ⟨offChoiOut m D + (j.val * m + r.val), by
    have := stageQubit_lt j r; unfold offChoiOut gridWidth; omega⟩

/-- Input half of the `T`-Choi state at `(j, r)` (idle if `(j, r)` is not a `T` site). -/
def tInWire (m D : ℕ) (j : Fin (D + 1)) (r : Fin m) : Fin (gridWidth m D) :=
  ⟨offTIn m D + (j.val * m + r.val), by
    have := stageQubit_lt j r; unfold offTIn gridWidth; omega⟩

/-- Gadget vertex `(col < 5, rail)` at `(j, r)` (`col = 4` is `col4`; idle if not a `T` site). -/
def gadgetWire (m D : ℕ) (j : Fin (D + 1)) (r : Fin m) (col : Fin 5) (rail : Bool) :
    Fin (gridWidth m D) :=
  ⟨offGadget m D + (((j.val * m + r.val) * 5 + col.val) * 2 + rail.toNat), by
    have := stageGadget_lt j r col rail; unfold offGadget gridWidth; omega⟩

/-- Native shift wire `s_{j+1, i}`. -/
def sourceWire (m D : ℕ) (j : Fin (D + 1)) (i : Seed.Coord m) : Fin (gridWidth m D) :=
  ⟨offSource m D + (j.val * (2 * m) + coordCode i), by
    have := stageCoord_lt j i; unfold offSource gridWidth; omega⟩

/-- Label target wire `t_{j+1, i}`. -/
def writeWire (m D : ℕ) (j : Fin (D + 1)) (i : Seed.Coord m) : Fin (gridWidth m D) :=
  ⟨offWrite m D + (j.val * (2 * m) + coordCode i), by
    have := stageCoord_lt j i; unfold offWrite gridWidth; omega⟩

/-- Idle read wire used for non-T slots in `gridRowsRoute`. -/
def dummyReadWire (m D : ℕ) (j : Fin (D + 1)) (r : Fin m) : Fin (gridWidth m D) :=
  ⟨offDummyRead m D + (j.val * m + r.val), by
    have := stageQubit_lt j r; unfold offDummyRead gridWidth; omega⟩

/-- Idle target wire used for padding `gridRowsRoute`. -/
def dummyTargetWire (m D : ℕ) (idx : Fin (2 * blockSize m D)) : Fin (gridWidth m D) :=
  ⟨offDummyTarget m D + idx.val, by
    have := idx.isLt; unfold offDummyTarget gridWidth; omega⟩

/-- Clean incidence scratch wire for `LinearExitCircuit.write`. -/
def parityWorkWire (m D : ℕ) (idx : Fin (rowWidth m D * rowWidth m D)) : Fin (gridWidth m D) :=
  ⟨offParityWork m D + idx.val, by
    have := idx.isLt; unfold offParityWork gridWidth; omega⟩

/-! ## Injectivity of individual grid block constructors -/

private theorem stageQubit_inj {m D : ℕ} {j j' : Fin (D + 1)} {r r' : Fin m}
    (h : j.val * m + r.val = j'.val * m + r'.val) : j = j' ∧ r = r' := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) r.isLt
  have h1 : (j.val * m + r.val) / m = j.val := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
  have h2 : (j'.val * m + r'.val) / m = j'.val := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt r'.isLt, Nat.zero_add]
  have hj : j = j' := Fin.ext (by rw [← h1, ← h2, h])
  subst hj
  exact ⟨rfl, Fin.ext (by omega)⟩

private theorem stageCoord_inj {m D : ℕ} {j j' : Fin (D + 1)} {i i' : Seed.Coord m}
    (h : j.val * (2 * m) + coordCode i = j'.val * (2 * m) + coordCode i') : j = j' ∧ i = i' := by
  have hc := coordCode_lt i; have hc' := coordCode_lt i'
  have hm : 0 < 2 * m := by omega
  have h1 : (j.val * (2 * m) + coordCode i) / (2 * m) = j.val := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hc, Nat.zero_add]
  have h2 : (j'.val * (2 * m) + coordCode i') / (2 * m) = j'.val := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hc', Nat.zero_add]
  have hj : j = j' := Fin.ext (by rw [← h1, ← h2, h])
  subst hj
  exact ⟨rfl, coordCode_injective (by omega)⟩

private theorem stageGadget_inj {m D : ℕ} {j j' : Fin (D + 1)} {r r' : Fin m}
    {c c' : Fin 5} {b b' : Bool}
    (h : ((j.val * m + r.val) * 5 + c.val) * 2 + b.toNat =
      ((j'.val * m + r'.val) * 5 + c'.val) * 2 + b'.toNat) :
    j = j' ∧ r = r' ∧ c = c' ∧ b = b' := by
  have hb : b.toNat < 2 := by cases b <;> decide
  have hb' : b'.toNat < 2 := by cases b' <;> decide
  have eqB : b = b' := by cases b <;> cases b' <;> simp_all <;> omega
  subst eqB
  have h1 : (j.val * m + r.val) * 5 + c.val = (j'.val * m + r'.val) * 5 + c'.val := by omega
  have hc := c.isLt; have hc' := c'.isLt
  have eqC : c = c' := Fin.ext (by omega)
  subst eqC
  obtain ⟨rfl, rfl⟩ := stageQubit_inj (by omega : j.val * m + r.val = j'.val * m + r'.val)
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem dataWire_inj {m D : ℕ} {r r' : Fin m} (h : dataWire m D r = dataWire m D r') : r = r' :=
  Fin.ext (by simpa [dataWire] using congrArg Fin.val h)

theorem choiInWire_inj {m D : ℕ} {j j' : Fin (D + 1)} {r r' : Fin m}
    (h : choiInWire m D j r = choiInWire m D j' r') : j = j' ∧ r = r' :=
  stageQubit_inj (by have := congrArg Fin.val h; simp [choiInWire] at this; exact this)

theorem choiOutWire_inj {m D : ℕ} {j j' : Fin (D + 1)} {r r' : Fin m}
    (h : choiOutWire m D j r = choiOutWire m D j' r') : j = j' ∧ r = r' :=
  stageQubit_inj (by have := congrArg Fin.val h; simp [choiOutWire] at this; exact this)

theorem tInWire_inj {m D : ℕ} {j j' : Fin (D + 1)} {r r' : Fin m}
    (h : tInWire m D j r = tInWire m D j' r') : j = j' ∧ r = r' :=
  stageQubit_inj (by have := congrArg Fin.val h; simp [tInWire] at this; exact this)

theorem gadgetWire_inj {m D : ℕ} {j j' : Fin (D + 1)} {r r' : Fin m} {c c' : Fin 5} {b b' : Bool}
    (h : gadgetWire m D j r c b = gadgetWire m D j' r' c' b') :
    j = j' ∧ r = r' ∧ c = c' ∧ b = b' :=
  stageGadget_inj (by have := congrArg Fin.val h; simp [gadgetWire] at this; exact this)

theorem sourceWire_inj {m D : ℕ} {j j' : Fin (D + 1)} {i i' : Seed.Coord m}
    (h : sourceWire m D j i = sourceWire m D j' i') : j = j' ∧ i = i' :=
  stageCoord_inj (by have := congrArg Fin.val h; simp [sourceWire] at this; exact this)

theorem writeWire_inj {m D : ℕ} {j j' : Fin (D + 1)} {i i' : Seed.Coord m}
    (h : writeWire m D j i = writeWire m D j' i') : j = j' ∧ i = i' :=
  stageCoord_inj (by have := congrArg Fin.val h; simp [writeWire] at this; exact this)

theorem dummyReadWire_inj {m D : ℕ} {j j' : Fin (D + 1)} {r r' : Fin m}
    (h : dummyReadWire m D j r = dummyReadWire m D j' r') : j = j' ∧ r = r' :=
  stageQubit_inj (by have := congrArg Fin.val h; simp [dummyReadWire] at this; exact this)

theorem dummyTargetWire_inj {m D : ℕ} {a b : Fin (2 * blockSize m D)}
    (h : dummyTargetWire m D a = dummyTargetWire m D b) : a = b :=
  Fin.ext (by have := congrArg Fin.val h; simp [dummyTargetWire] at this; exact this)

theorem parityWorkWire_inj {m D : ℕ} {a b : Fin (rowWidth m D * rowWidth m D)}
    (h : parityWorkWire m D a = parityWorkWire m D b) : a = b :=
  Fin.ext (by have := congrArg Fin.val h; simp [parityWorkWire] at this; exact this)

/-! ## Closed-form numeric map from `wireName` to grid coordinate -/

/-- Closed-form arithmetic translation of `SerializedSeedNames.wireName` onto
`Fin (gridWidth m D)` for `source`, `write`, and `bell` wires. -/
def seedWireToGrid (m D name : ℕ) : ℕ :=
  let half := name / 2
  let s := SerializedSeedNames.stride m
  let stage := half / s
  let field := half % s
  if field < 2 * m then
    offSource m D + (stage * (2 * m) + field)
  else if field < 4 * m then
    offWrite m D + (stage * (2 * m) + (field - 2 * m))
  else
    let bc := field - 4 * m
    let r := bc / 8
    let rem := bc % 8
    let b1 := rem / 4
    let b2 := (rem / 2) % 2
    let rail := rem % 2
    let col := 2 * b1 + (1 - b2)
    offGadget m D + (((stage * m + r) * 5 + col) * 2 + rail)

private theorem wireName_half_fields {m stage field : ℕ} (h : field < SerializedSeedNames.stride m) :
    let name := 2 * (stage * SerializedSeedNames.stride m + field)
    (name / 2) / SerializedSeedNames.stride m = stage ∧
    (name / 2) % SerializedSeedNames.stride m = field := by
  have hs : 0 < SerializedSeedNames.stride m := by simp [SerializedSeedNames.stride]
  simp only [Nat.mul_div_cancel_left _ (show 0 < 2 by decide)]
  rw [Nat.mul_comm stage, Nat.add_comm, Nat.add_mul_div_left _ _ hs,
    Nat.div_eq_of_lt h, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  exact ⟨rfl, rfl⟩

theorem seedWireToGrid_source {m D : ℕ} (j : Fin (D + 1)) (i : Seed.Coord m) :
    seedWireToGrid m D (wireName (Seed.Wire.source j.val i)) = (sourceWire m D j i).val := by
  have hc := coordCode_lt i
  have hf : coordCode i < SerializedSeedNames.stride m := by
    simp [SerializedSeedNames.stride]; omega
  obtain ⟨hst, hfl⟩ := wireName_half_fields hf (stage := j.val)
  unfold seedWireToGrid
  simp only [wireName, hst, hfl, hc, ite_true, sourceWire]

theorem seedWireToGrid_write {m D : ℕ} (j : Fin (D + 1)) (i : Seed.Coord m) :
    seedWireToGrid m D (wireName (Seed.Wire.write j.val i)) = (writeWire m D j i).val := by
  have hc := coordCode_lt i
  have hf : 2 * m + coordCode i < SerializedSeedNames.stride m := by
    simp [SerializedSeedNames.stride]; omega
  obtain ⟨hst, hfl⟩ := wireName_half_fields hf (stage := j.val)
  have h1 : ¬ 2 * m + coordCode i < 2 * m := by omega
  have h2 : 2 * m + coordCode i < 4 * m := by omega
  unfold seedWireToGrid
  simp only [wireName, hst, hfl, h1, h2, ite_false, ite_true, Nat.add_sub_cancel_left, writeWire]

theorem seedWireToGrid_bell {m D : ℕ} (j : Fin (D + 1)) (r : Fin m) (c : Fin 4) (rail : Bool) :
    seedWireToGrid m D (wireName (Seed.Wire.bell j.val r (colBits c).1 (colBits c).2 rail)) =
      (gadgetWire m D j r c.castSucc rail).val := by
  have hb := bellCode_lt r (colBits c).1 (colBits c).2 rail
  have hf : 4 * m + bellCode r (colBits c).1 (colBits c).2 rail < SerializedSeedNames.stride m := by
    simp [SerializedSeedNames.stride]; omega
  obtain ⟨hst, hfl⟩ := wireName_half_fields hf (stage := j.val)
  have h1 : ¬ 4 * m + bellCode r (colBits c).1 (colBits c).2 rail < 2 * m := by omega
  have h2 : ¬ 4 * m + bellCode r (colBits c).1 (colBits c).2 rail < 4 * m := by omega
  unfold seedWireToGrid
  simp only [wireName, hst, hfl, h1, h2, ite_false, Nat.add_sub_cancel_left, gadgetWire]
  have hrem : 4 * (colBits c).1.toNat + 2 * (colBits c).2.toNat + rail.toNat < 8 := by
    fin_cases c <;> cases rail <;> decide
  have hbc : bellCode r (colBits c).1 (colBits c).2 rail =
      8 * r.val + (4 * (colBits c).1.toNat + 2 * (colBits c).2.toNat + rail.toNat) := by
    unfold bellCode; omega
  have hdiv : bellCode r (colBits c).1 (colBits c).2 rail / 8 = r.val := by
    rw [hbc, Nat.mul_add_div (by decide : 0 < 8), Nat.div_eq_of_lt hrem, Nat.add_zero]
  have hmod : bellCode r (colBits c).1 (colBits c).2 rail % 8 =
      4 * (colBits c).1.toNat + 2 * (colBits c).2.toNat + rail.toNat := by
    rw [hbc, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
  rw [hdiv, hmod]
  have hcol : 2 * ((4 * (colBits c).1.toNat + 2 * (colBits c).2.toNat + rail.toNat) / 4) +
      (1 - (4 * (colBits c).1.toNat + 2 * (colBits c).2.toNat + rail.toNat) / 2 % 2) = c.val ∧
      (4 * (colBits c).1.toNat + 2 * (colBits c).2.toNat + rail.toNat) % 2 = rail.toNat := by
    fin_cases c <;> cases rail <;> decide
  rw [hcol.1, hcol.2]
  rfl

/-! ## Ordered native relay chain (without `Seed.ordinary`) -/

/-- The relayed chain in the exact bank order produced by `NativeSeedFrame.relayBanks`,
valid for arbitrary native programs including unbounded fanout. -/
def orderedNativeRelayChain {m : ℕ} (q : Program (Fin m)) : ActiveChain where
  Name := Seed.Wire m
  banks := NativeSeedFrame.relayBanks q
  cut := (relayChain (ofOrdinary q)).cut

theorem orderedNativeRelayChain_length {m : ℕ} (q : Program (Fin m)) :
    (orderedNativeRelayChain q).banks.length = q.length + 1 :=
  NativeSeedFrame.relayBanks_length q

theorem orderedNativeRelayChain_perm {m : ℕ} (q : Program (Fin m)) :
    List.Forall₂ List.Perm (orderedNativeRelayChain q).banks (relayChain (ofOrdinary q)).banks :=
  NativeSeedFrame.relayBanks_perm q

theorem orderedNativeRelayChain_wires {m : ℕ} (q : Program (Fin m)) :
    (orderedNativeRelayChain q).wires = (relayChain (ofOrdinary q)).wires := by
  ext w
  simp only [ActiveChain.wires, List.mem_toFinset]
  exact (supportPerm (orderedNativeRelayChain_perm q)).mem_iff

/-- Exact register bijection between the ordered native relay chain and `relayChain (ofOrdinary q)`. -/
def orderedNativeRelayRegisterEquiv {m : ℕ} (q : Program (Fin m)) :
    (orderedNativeRelayChain q).Register ≃ (relayChain (ofOrdinary q)).Register where
  toFun a := ⟨a.val, (orderedNativeRelayChain_wires q) ▸ a.property⟩
  invFun a := ⟨a.val, (orderedNativeRelayChain_wires q).symm ▸ a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem orderedNativeRelayRegisterEquiv_val {m : ℕ} (q : Program (Fin m))
    (a : (orderedNativeRelayChain q).Register) :
    (orderedNativeRelayRegisterEquiv q a).val = a.val := rfl

@[simp] theorem orderedNativeRelayRegisterEquiv_symm_val {m : ℕ} (q : Program (Fin m))
    (a : (relayChain (ofOrdinary q)).Register) :
    ((orderedNativeRelayRegisterEquiv q).symm a).val = a.val := rfl

theorem orderedNativeRelayChain_isHD {m : ℕ} (q : Program (Fin m)) :
    IsHD (orderedNativeRelayChain q) := by
  have hd := relayChain_isHD (ofOrdinary q)
  have rel := orderedNativeRelayChain_perm q
  have hlen : (orderedNativeRelayChain q).banks.length = (relayChain (ofOrdinary q)).banks.length :=
    (List.forall₂_iff_get.mp rel).1
  refine ⟨hd.unique, fun a b hb => hlen ▸ hd.inRange a b hb, ?_⟩
  intro j p hp t ht a ha b hb
  have hj : j < (orderedNativeRelayChain q).banks.length := (List.getElem?_eq_some_iff.mp hp).1
  have hjb : j < (relayChain (ofOrdinary q)).banks.length := hlen ▸ hj
  have hget : (orderedNativeRelayChain q).banks[j] = p := (List.getElem?_eq_some_iff.mp hp).2
  have hperm := (List.forall₂_iff_get.mp rel).2 j hj hjb
  simp only [List.get_eq_getElem] at hperm
  rw [hget] at hperm
  exact hd.local' j _ (List.getElem?_eq_getElem hjb) t (hperm.subset ht) a ha b hb

theorem orderedNativeRelayChain_degreeLE {m : ℕ} (q : Program (Fin m)) :
    DegreeLE (orderedNativeRelayChain q) 12 := by
  intro p hp t ht
  have hb := NativeSeedFrame.bankDegree q (p.map (List.map wireName))
    (List.mem_map_of_mem hp) (t.map wireName) (List.mem_map_of_mem ht)
  simpa only [List.length_map] using hb

theorem orderedNativeRelayChain_encodedBanks {m : ℕ} (q : Program (Fin m)) :
    encodedBanks (orderedNativeRelayChain q) wireName = numericSeedBanks (relayBanks q) := rfl

theorem orderedNativeRelayChain_cutTable {m : ℕ} (q : Program (Fin m)) :
    CutTable (orderedNativeRelayChain q) wireName
      (sourceCuts true m (numericSeedBanks (relayBanks q))) := by
  intro i w
  exact rawCut_relay_perm (ofOrdinary q) (relayBanks q) (relayBanks_perm q) i
    (orderedNativeRelayRegisterEquiv q w)

/-! ## Chain-wire embedding into the uniform grid -/

def stageOfSite {m : ℕ} (q : Program (Fin m)) (j : Fin (ofOrdinary q).tDepth) : Fin (q.length + 1) :=
  ⟨j.val, by have h1 := j.isLt; have h2 := ofOrdinary_tDepth q; omega⟩

/-- Map a `ChainWire (ofOrdinary q)` to its grid wire in `Fin (gridWidth m q.length)`. -/
def chainWireToGrid {m : ℕ} (q : Program (Fin m)) :
    ChainWire (ofOrdinary q) → Fin (gridWidth m q.length)
  | .inl (j, i) => sourceWire m q.length (j.cast (congrArg (· + 1) (ofOrdinary_tDepth q))) i
  | .inr (.inl (j, i)) => writeWire m q.length (j.cast (congrArg (· + 1) (ofOrdinary_tDepth q))) i
  | .inr (.inr (g, c, rail)) => gadgetWire m q.length (stageOfSite q g.1) g.2.1 c.castSucc rail

theorem chainWireToGrid_val_eq_seedWireToGrid {m : ℕ} (q : Program (Fin m))
    (w : ChainWire (ofOrdinary q)) :
    (chainWireToGrid q w).val = seedWireToGrid m q.length (wireName (ChainWire.toWire (ofOrdinary q) w)) := by
  rcases w with ⟨j, i⟩ | ⟨j, i⟩ | ⟨g, c, rail⟩
  · exact (seedWireToGrid_source (j.cast (congrArg (· + 1) (ofOrdinary_tDepth q))) i).symm
  · exact (seedWireToGrid_write (j.cast (congrArg (· + 1) (ofOrdinary_tDepth q))) i).symm
  · exact (seedWireToGrid_bell (stageOfSite q g.1) g.2.1 c rail).symm

theorem chainWireToGrid_injective {m : ℕ} (q : Program (Fin m)) :
    Function.Injective (chainWireToGrid q) := by
  rintro (⟨j, i⟩ | ⟨j, i⟩ | ⟨⟨j, r, hr⟩, c, rail⟩)
    (⟨j', i'⟩ | ⟨j', i'⟩ | ⟨⟨j', r', hr'⟩, c', rail'⟩) h
  · obtain ⟨hj, rfl⟩ := sourceWire_inj h
    have : j = j' := Fin.ext (by simpa using congrArg Fin.val hj)
    subst this; rfl
  · exfalso
    have hval := congrArg Fin.val h
    have hc := stageCoord_lt (j.cast (congrArg (· + 1) (ofOrdinary_tDepth q))) i
    simp [chainWireToGrid, sourceWire, writeWire, offSource, offWrite] at hval hc; omega
  · exfalso
    have hval := congrArg Fin.val h
    have hg := stageGadget_lt (stageOfSite q j') r' c'.castSucc rail'
    simp [chainWireToGrid, sourceWire, gadgetWire, offSource, offGadget] at hval hg; omega
  · exfalso
    have hval := congrArg Fin.val h
    have hc := stageCoord_lt (j'.cast (congrArg (· + 1) (ofOrdinary_tDepth q))) i'
    simp [chainWireToGrid, sourceWire, writeWire, offSource, offWrite] at hval hc; omega
  · obtain ⟨hj, rfl⟩ := writeWire_inj h
    have : j = j' := Fin.ext (by simpa using congrArg Fin.val hj)
    subst this; rfl
  · exfalso
    have hval := congrArg Fin.val h
    have hg := stageGadget_lt (stageOfSite q j') r' c'.castSucc rail'
    simp [chainWireToGrid, writeWire, gadgetWire, offWrite, offGadget] at hval hg; omega
  · exfalso
    have hval := congrArg Fin.val h
    have hg := stageGadget_lt (stageOfSite q j) r c.castSucc rail
    simp [chainWireToGrid, sourceWire, gadgetWire, offSource, offGadget] at hval hg; omega
  · exfalso
    have hval := congrArg Fin.val h
    have hg := stageGadget_lt (stageOfSite q j) r c.castSucc rail
    simp [chainWireToGrid, writeWire, gadgetWire, offWrite, offGadget] at hval hg; omega
  · obtain ⟨hj, rfl, hc, rfl⟩ := gadgetWire_inj h
    have hj' : j = j' := Fin.ext (by simpa [stageOfSite] using congrArg Fin.val hj)
    have hc' : c = c' := Fin.ext (by simpa using congrArg Fin.val hc)
    subst hj' hc'; rfl

/-- Embedding of `(orderedNativeRelayChain q).Register` into `Fin (gridWidth m q.length)`. -/
def seedGridEmb {m : ℕ} (q : Program (Fin m)) :
    (orderedNativeRelayChain q).Register ↪ Fin (gridWidth m q.length) where
  toFun w := chainWireToGrid q ((chainEquiv (ofOrdinary q)).symm (orderedNativeRelayRegisterEquiv q w))
  inj' _ _ h :=
    (orderedNativeRelayRegisterEquiv q).injective
      ((chainEquiv (ofOrdinary q)).symm.injective (chainWireToGrid_injective q h))

theorem seedGridEmb_val {m : ℕ} (q : Program (Fin m)) (w : (orderedNativeRelayChain q).Register) :
    (seedGridEmb q w).val = seedWireToGrid m q.length (wireName w.val) := by
  have h := chainWireToGrid_val_eq_seedWireToGrid q
    ((chainEquiv (ofOrdinary q)).symm (orderedNativeRelayRegisterEquiv q w))
  have hto : ChainWire.toWire (ofOrdinary q)
      ((chainEquiv (ofOrdinary q)).symm (orderedNativeRelayRegisterEquiv q w)) = w.val := by
    have := congrArg Subtype.val ((chainEquiv (ofOrdinary q)).apply_symm_apply
      (orderedNativeRelayRegisterEquiv q w))
    simpa only [chainEquiv_apply, orderedNativeRelayRegisterEquiv_val] using this
  rw [hto] at h
  exact h

/-- All grid wires outside the active chain register. -/
abbrev GridSpectator {m : ℕ} (q : Program (Fin m)) : Paper.Composition.Register :=
  ⟨{ x : Fin (gridWidth m q.length) // ∀ w : (orderedNativeRelayChain q).Register, seedGridEmb q w ≠ x },
   inferInstance, inferInstance⟩

/-- The `RoundState` formed by the ordered native relay chain and the remaining grid wires. -/
def nativeGridState {m : ℕ} (q : Program (Fin m)) : RoundState :=
  ⟨orderedNativeRelayChain q, GridSpectator q⟩

/-- Exact equivalence between `(nativeGridState q).old.Wire` and `Fin (gridWidth m q.length)`. -/
def gridEquiv {m : ℕ} (q : Program (Fin m)) :
    (nativeGridState q).old.Wire ≃ Fin (gridWidth m q.length) := by
  classical
  refine Equiv.ofBijective (Sum.elim (seedGridEmb q) Subtype.val) ⟨?_, ?_⟩
  · rintro (a | a) (b | b) h
    · exact congrArg Sum.inl ((seedGridEmb q).injective h)
    · exact (b.property a h).elim
    · exact (a.property b h.symm).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  · intro x
    by_cases h : ∃ w, seedGridEmb q w = x
    · obtain ⟨w, rfl⟩ := h; exact ⟨.inl w, rfl⟩
    · exact ⟨.inr ⟨x, fun w hw => h ⟨w, hw⟩⟩, rfl⟩

@[simp] theorem gridEquiv_inl {m : ℕ} (q : Program (Fin m))
    (w : (orderedNativeRelayChain q).Register) :
    gridEquiv q (.inl w) = seedGridEmb q w := rfl

@[simp] theorem gridEquiv_inr {m : ℕ} (q : Program (Fin m))
    (x : (GridSpectator q).Wire) :
    gridEquiv q (.inr x) = x.val := rfl

theorem gridEquiv_inl_val {m : ℕ} (q : Program (Fin m))
    (w : (orderedNativeRelayChain q).Register) :
    (gridEquiv q (.inl w)).val = seedWireToGrid m q.length (wireName w.val) :=
  seedGridEmb_val q w

/-! ## Core relay wires (`Glob S` without `ChoiWork` and `RowPorts`) -/

section CoreRelay

variable {m : ℕ} (q : Program (Fin m))

/-- The auxiliary relay wires excluding `ChoiWork` and `RowPorts`. -/
abbrev CoreAux (S : Source m) :=
  (Fin (S.tDepth + 1) × Seed.Native.Register m) ⊕ S.TSite ⊕ (S.TSite × Bool)

/-- The dropped clean-work wires of `Manuscript.Relay.Aux`: `ChoiWork` and `RowPorts`. -/
abbrev DroppedAux (S : Source m) :=
  (Σ j : Fin (S.tDepth + 1), Seed.Native.Spread.ChoiWork (S.cliff j) (S.cliff_ok j)) ⊕
    (Σ j : Fin (S.tDepth + 1), RowPorts S j)

/-- The core global wires of `Manuscript.Relay`: chain register, data wires, and `CoreAux`. -/
abbrev CoreGlob (S : Source m) := ChainWire S ⊕ (Fin m ⊕ CoreAux S)

set_option synthInstance.maxSize 2048 in
instance instDecEqCoreAux (S : Source m) : DecidableEq (CoreAux S) := inferInstance
set_option synthInstance.maxSize 2048 in
instance instDecEqDroppedAux (S : Source m) : DecidableEq (DroppedAux S) := inferInstance
set_option synthInstance.maxSize 2048 in
instance instDecEqCoreGlob (S : Source m) : DecidableEq (CoreGlob S) := inferInstance
set_option synthInstance.maxSize 2048 in
noncomputable instance instFintypeCoreAux (S : Source m) : Fintype (CoreAux S) := inferInstance
set_option synthInstance.maxSize 2048 in
noncomputable instance instFintypeDroppedAux (S : Source m) : Fintype (DroppedAux S) := inferInstance
set_option synthInstance.maxSize 2048 in
noncomputable instance instFintypeCoreGlob (S : Source m) : Fintype (CoreGlob S) := inferInstance

/-- Split `Aux S` into `CoreAux S ⊕ DroppedAux S`. -/
def auxSplitEquiv (S : Source m) : Aux S ≃ CoreAux S ⊕ DroppedAux S where
  toFun
    | .inl ⟨j, .inl r⟩ => .inl (.inl (j, r))
    | .inl ⟨j, .inr w⟩ => .inr (.inl ⟨j, w⟩)
    | .inr (.inl g) => .inl (.inr (.inl g))
    | .inr (.inr (.inl (g, b))) => .inl (.inr (.inr (g, b)))
    | .inr (.inr (.inr ⟨j, e⟩)) => .inr (.inr ⟨j, e⟩)
  invFun
    | .inl (.inl (j, r)) => .inl ⟨j, .inl r⟩
    | .inl (.inr (.inl g)) => .inr (.inl g)
    | .inl (.inr (.inr (g, b))) => .inr (.inr (.inl (g, b)))
    | .inr (.inl ⟨j, w⟩) => .inl ⟨j, .inr w⟩
    | .inr (.inr ⟨j, e⟩) => .inr (.inr (.inr ⟨j, e⟩))
  left_inv x := by rcases x with ⟨j, r | w⟩ | g | ⟨g, b⟩ | ⟨j, e⟩ <;> rfl
  right_inv x := by rcases x with (⟨j, r⟩ | g | ⟨g, b⟩) | (⟨j, w⟩ | ⟨j, e⟩) <;> rfl

/-- Split `Glob S` into `CoreGlob S ⊕ DroppedAux S`. -/
def globSplitEquiv (S : Source m) : Glob S ≃ CoreGlob S ⊕ DroppedAux S where
  toFun
    | .inl c => .inl (.inl c)
    | .inr (.inl r) => .inl (.inr (.inl r))
    | .inr (.inr a) => match auxSplitEquiv S a with
      | .inl ca => .inl (.inr (.inr ca))
      | .inr da => .inr da
  invFun
    | .inl (.inl c) => .inl c
    | .inl (.inr (.inl r)) => .inr (.inl r)
    | .inl (.inr (.inr ca)) => .inr (.inr ((auxSplitEquiv S).symm (.inl ca)))
    | .inr da => .inr (.inr ((auxSplitEquiv S).symm (.inr da)))
  left_inv x := by
    rcases x with c | r | a
    · rfl
    · rfl
    · dsimp only
      cases h : auxSplitEquiv S a with
      | inl ca =>
        change Sum.inr (Sum.inr ((auxSplitEquiv S).symm (.inl ca))) = Sum.inr (Sum.inr a)
        rw [← h, (auxSplitEquiv S).symm_apply_apply a]
      | inr da =>
        change Sum.inr (Sum.inr ((auxSplitEquiv S).symm (.inr da))) = Sum.inr (Sum.inr a)
        rw [← h, (auxSplitEquiv S).symm_apply_apply a]
  right_inv x := by
    rcases x with (c | r | ca) | da
    · rfl
    · rfl
    · simp [(auxSplitEquiv S).apply_symm_apply (.inl ca)]
    · simp [(auxSplitEquiv S).apply_symm_apply (.inr da)]

/-- Map every wire of `CoreGlob (ofOrdinary q)` onto the uniform grid `Fin (gridWidth m q.length)`. -/
def coreToGridFun : CoreGlob (ofOrdinary q) → Fin (gridWidth m q.length)
  | .inl c => chainWireToGrid q c
  | .inr (.inl r) => dataWire m q.length r
  | .inr (.inr (.inl (j, .inl r))) =>
    choiInWire m q.length (j.cast (congrArg (· + 1) (ofOrdinary_tDepth q))) r
  | .inr (.inr (.inl (j, .inr r))) =>
    choiOutWire m q.length (j.cast (congrArg (· + 1) (ofOrdinary_tDepth q))) r
  | .inr (.inr (.inr (.inl g))) =>
    tInWire m q.length (stageOfSite q g.1) g.2.1
  | .inr (.inr (.inr (.inr (g, b)))) =>
    gadgetWire m q.length (stageOfSite q g.1) g.2.1 4 b

private theorem coreToGrid_block_bounds :
    ∀ x : CoreGlob (ofOrdinary q),
      let w := (coreToGridFun q x).val
      let N := blockSize m q.length
      match x with
      | .inl (.inl _) => m + 13 * N ≤ w ∧ w < m + 15 * N
      | .inl (.inr (.inl _)) => m + 15 * N ≤ w ∧ w < m + 17 * N
      | .inl (.inr (.inr _)) => m + 3 * N ≤ w ∧ w < m + 13 * N
      | .inr (.inl _) => w < m
      | .inr (.inr (.inl (_, .inl _))) => m ≤ w ∧ w < m + N
      | .inr (.inr (.inl (_, .inr _))) => m + N ≤ w ∧ w < m + 2 * N
      | .inr (.inr (.inr (.inl _))) => m + 2 * N ≤ w ∧ w < m + 3 * N
      | .inr (.inr (.inr (.inr _))) => m + 3 * N ≤ w ∧ w < m + 13 * N := by
  intro x
  rcases x with (⟨j, i⟩ | ⟨j, i⟩ | ⟨g, c, b⟩) | r | (⟨j, r | r⟩ | g | ⟨g, b⟩)
  · have := stageCoord_lt (j.cast (congrArg (· + 1) (ofOrdinary_tDepth q))) i
    simp only [coreToGridFun, chainWireToGrid, sourceWire, offSource]; omega
  · have := stageCoord_lt (j.cast (congrArg (· + 1) (ofOrdinary_tDepth q))) i
    simp only [coreToGridFun, chainWireToGrid, writeWire, offWrite]; omega
  · have := stageGadget_lt (stageOfSite q g.1) g.2.1 c.castSucc b
    simp only [coreToGridFun, chainWireToGrid, gadgetWire, offGadget]; omega
  · exact r.isLt
  · have := stageQubit_lt (j.cast (congrArg (· + 1) (ofOrdinary_tDepth q))) r
    simp only [coreToGridFun, choiInWire, offChoiIn]; omega
  · have := stageQubit_lt (j.cast (congrArg (· + 1) (ofOrdinary_tDepth q))) r
    simp only [coreToGridFun, choiOutWire, offChoiOut]; omega
  · have := stageQubit_lt (stageOfSite q g.1) g.2.1
    simp only [coreToGridFun, tInWire, offTIn]; omega
  · have := stageGadget_lt (stageOfSite q g.1) g.2.1 4 b
    simp only [coreToGridFun, gadgetWire, offGadget]; omega

theorem coreToGridFun_injective : Function.Injective (coreToGridFun q) := by
  intro a b h
  have ha := coreToGrid_block_bounds q a
  have hb := coreToGrid_block_bounds q b
  have hv := congrArg Fin.val h
  rcases a with (⟨ja, ia⟩ | ⟨ja, ia⟩ | ⟨ga, ca, ba⟩) | ra | (⟨ja, ra | ra⟩ | ga | ⟨ga, ba⟩) <;>
    rcases b with (⟨jb, ib⟩ | ⟨jb, ib⟩ | ⟨gb, cb, bb⟩) | rb | (⟨jb, rb | rb⟩ | gb | ⟨gb, bb⟩) <;>
    simp only at ha hb
  all_goals try omega
  · dsimp only [coreToGridFun] at h
    exact congrArg Sum.inl (chainWireToGrid_injective q h)
  · dsimp only [coreToGridFun] at h
    exact congrArg Sum.inl (chainWireToGrid_injective q h)
  · dsimp only [coreToGridFun] at h
    exact congrArg Sum.inl (chainWireToGrid_injective q h)
  · exfalso
    dsimp only [coreToGridFun, chainWireToGrid] at h
    obtain ⟨_, _, hc, _⟩ := gadgetWire_inj h
    have hcv := congrArg Fin.val hc
    have := ca.isLt; simp at hcv; omega
  · dsimp only [coreToGridFun] at h
    exact congrArg (Sum.inr ∘ Sum.inl) (dataWire_inj h)
  · dsimp only [coreToGridFun] at h
    obtain ⟨hj, rfl⟩ := choiInWire_inj h
    have : ja = jb := Fin.ext (by simpa using congrArg Fin.val hj)
    subst this; rfl
  · dsimp only [coreToGridFun] at h
    obtain ⟨hj, rfl⟩ := choiOutWire_inj h
    have : ja = jb := Fin.ext (by simpa using congrArg Fin.val hj)
    subst this; rfl
  · dsimp only [coreToGridFun] at h
    obtain ⟨hj, hr⟩ := tInWire_inj h
    have hj' : ga.1 = gb.1 := Fin.ext (by simpa [stageOfSite] using congrArg Fin.val hj)
    have hga : ga = gb := by
      rcases ga with ⟨j1, r1, h1⟩; rcases gb with ⟨j2, r2, h2⟩
      simp only at hj' hr; subst hj' hr; rfl
    subst hga; rfl
  · exfalso
    dsimp only [coreToGridFun, chainWireToGrid] at h
    obtain ⟨_, _, hc, _⟩ := gadgetWire_inj h
    have hcv := congrArg Fin.val hc
    have := cb.isLt; simp at hcv; omega
  · dsimp only [coreToGridFun] at h
    obtain ⟨hj, hr, _, rfl⟩ := gadgetWire_inj h
    have hj' : ga.1 = gb.1 := Fin.ext (by simpa [stageOfSite] using congrArg Fin.val hj)
    have hga : ga = gb := by
      rcases ga with ⟨j1, r1, h1⟩; rcases gb with ⟨j2, r2, h2⟩
      simp only at hj' hr; subst hj' hr; rfl
    subst hga; rfl

/-- Embedding of `CoreGlob (ofOrdinary q)` into `Fin (gridWidth m q.length)`. -/
def coreToGrid : CoreGlob (ofOrdinary q) ↪ Fin (gridWidth m q.length) :=
  ⟨coreToGridFun q, coreToGridFun_injective q⟩

/-- Grid wires outside `CoreGlob (ofOrdinary q)` (non-T slots, dummy slots, `parityWork`). -/
abbrev UnusedGrid := { x : Fin (gridWidth m q.length) // ∀ c : CoreGlob (ofOrdinary q), coreToGrid q c ≠ x }

/-- Full decomposition `CoreGlob (ofOrdinary q) ⊕ UnusedGrid q ≃ Fin (gridWidth m q.length)`. -/
def gridDecomp : CoreGlob (ofOrdinary q) ⊕ UnusedGrid q ≃ Fin (gridWidth m q.length) := by
  classical
  refine Equiv.ofBijective (Sum.elim (coreToGrid q) Subtype.val) ⟨?_, ?_⟩
  · rintro (a | a) (b | b) h
    · exact congrArg Sum.inl ((coreToGrid q).injective h)
    · exact (b.property a h).elim
    · exact (a.property b h.symm).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  · intro x
    by_cases h : ∃ c, coreToGrid q c = x
    · obtain ⟨c, rfl⟩ := h; exact ⟨.inl c, rfl⟩
    · exact ⟨.inr ⟨x, fun c hc => h ⟨c, hc⟩⟩, rfl⟩

@[simp] theorem gridDecomp_inl (c : CoreGlob (ofOrdinary q)) :
    gridDecomp q (.inl c) = coreToGrid q c := rfl

@[simp] theorem gridDecomp_inr (u : UnusedGrid q) :
    gridDecomp q (.inr u) = u.val := rfl

/-- Entry wire of qubit `r` into stage `j` on the uniform grid. -/
def entryWire (j : Fin (q.length + 1)) (r : Fin m) : Fin (gridWidth m q.length) :=
  if h0 : j.val = 0 then dataWire m q.length r
  else if (Seed.ofPhysical (q[j.val - 1]'(by have := j.isLt; omega))).rotation r = .T then
    gadgetWire m q.length ⟨j.val - 1, by have := j.isLt; omega⟩ r 4 false
  else
    choiOutWire m q.length ⟨j.val - 1, by have := j.isLt; omega⟩ r

private theorem physical_rot_ne_invT (l : Circuit.Layer (Fin m)) (r : Fin m) :
    (Seed.ofPhysical l).rotation r ≠ .invT := by
  simp only [Seed.ofPhysical]
  split <;> decide

/-- Every `T`-site of `ofOrdinary q` has rotation `.T` (never `.invT`). -/
theorem ofOrdinary_rot_eq (j : Fin (q.length + 1)) (r : Fin m) :
    Relay.rot (ofOrdinary q) j.val r =
      if h : j.val < q.length then (Seed.ofPhysical q[j.val]).rotation r else .identity := by
  unfold Relay.rot ofOrdinary
  by_cases h : j.val < q.length
  · simp [h, ordinaryStage]
  · simp [h]

theorem ofOrdinary_rot_ne_identity_iff (j : ℕ) (r : Fin m) :
    Relay.rot (ofOrdinary q) j r ≠ .identity ↔
      ∃ h : j < q.length, (Seed.ofPhysical q[j]).rotation r = .T := by
  unfold Relay.rot ofOrdinary
  by_cases h : j < q.length
  · simp only [List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some, ordinaryStage, h,
      exists_true_left]
    cases hr : (Seed.ofPhysical q[j]).rotation r with
    | identity => simp
    | T => simp
    | invT => exact (physical_rot_ne_invT q[j] r hr).elim
  · simp [h]

theorem ofOrdinary_siteRotation (g : (ofOrdinary q).TSite) :
    Relay.siteRotation (ofOrdinary q) g = .T := by
  have hne := g.2.2
  have hlt : g.1.val < q.length := by
    have h1 := g.1.isLt; have h2 := ofOrdinary_tDepth q; omega
  have hstage : ((ofOrdinary q).stage g.1).rot g.2.1 = (Seed.ofPhysical q[g.1.val]).rotation g.2.1 := by
    simp [Source.stage, ofOrdinary, ordinaryStage]
  unfold Relay.siteRotation
  rw [hstage] at hne ⊢
  cases hr : (Seed.ofPhysical q[g.1.val]).rotation g.2.1 with
  | identity => exact (hne hr).elim
  | T => rfl
  | invT => exact (physical_rot_ne_invT q[g.1.val] g.2.1 hr).elim

/-- The core wire corresponding to a `Glob S` wire that does not lie in `DroppedAux S`. -/
theorem globSplit_entry (j : Fin ((ofOrdinary q).tDepth + 1)) (r : Fin m) :
    ∃ c : CoreGlob (ofOrdinary q),
      globSplitEquiv (ofOrdinary q) (Relay.entry (ofOrdinary q) j r) = .inl c ∧
      coreToGrid q c = entryWire q (j.cast (congrArg (· + 1) (ofOrdinary_tDepth q))) r := by
  unfold Relay.entry entryWire
  by_cases h0 : j.val = 0
  · refine ⟨.inr (.inl r), ?_, ?_⟩
    · simp [h0, gData, globSplitEquiv]
    · simp [h0, coreToGrid, coreToGridFun]
  · simp only [h0, dite_false]
    have hlt : j.val - 1 < q.length := by
      have h1 := j.isLt; have h2 := ofOrdinary_tDepth q; omega
    have hne0 : j ≠ 0 := fun hj => h0 (congrArg Fin.val hj)
    by_cases hT : (Seed.ofPhysical q[j.val - 1]).rotation r = .T
    · have hr : Relay.rot (ofOrdinary q) (j.val - 1) r ≠ .identity :=
        (ofOrdinary_rot_ne_identity_iff q (j.val - 1) r).mpr ⟨hlt, hT⟩
      refine ⟨.inr (.inr (.inr (.inr (Relay.site (ofOrdinary q) ⟨r, hr⟩, false)))), ?_, ?_⟩
      · simp [hr, gCol4, sCol4, siteToGlob, globSplitEquiv, auxSplitEquiv]
      · simp [hne0, hT, coreToGrid, coreToGridFun, stageOfSite, Relay.site]
    · have hr : ¬ Relay.rot (ofOrdinary q) (j.val - 1) r ≠ .identity := by
        intro hne
        obtain ⟨_, hT'⟩ := (ofOrdinary_rot_ne_identity_iff q (j.val - 1) r).mp hne
        exact hT hT'
      refine ⟨.inr (.inr (.inl (⟨j.val - 1, by have := j.isLt; omega⟩, .inr r))), ?_, ?_⟩
      · simp [hr, gChoiOut, sChoiOut, sChoi, siteToGlob, globSplitEquiv, auxSplitEquiv]
      · simp [hne0, hT, coreToGrid, coreToGridFun]

end CoreRelay

end

end DepthReduction.Uniform.NativeSeedUniform

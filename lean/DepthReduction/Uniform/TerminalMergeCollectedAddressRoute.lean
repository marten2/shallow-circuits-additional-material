module

public import DepthReduction.Uniform.TerminalMergeCollectedRoundOrigins
public import DepthReduction.Uniform.SerializedCircuitRoute
public import DepthReduction.Uniform.TerminalMergeSecondFactorRead

/-! # Route all entry gate fields from one numbered address table -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit CircuitCode TerminalMergeVirtualPair TerminalMergeSchedule TerminalNamedCut
  TerminalSeedSerialize TerminalSerializedChain SerializedCircuitRoute

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

def collectedAddressTape (width : ℕ) (addresses : List ℕ) : Input :=
  Input.ofList ((width :: addresses).flatMap putNat)

def collectedAddressInput (c : CircuitCode) (width : ℕ) (addresses : List ℕ) : Input :=
  frame (Input.ofList c.bits) (collectedAddressTape width addresses)

/-- In the right frame, field zero declares the ambient width. The
remaining unary fields map every valid local port exactly once. -/
@[no_expose] def collectedAddressPort (q : Query) : Query :=
  let addr := .reindex (queryThrough ordinalField right) (.arithAt .add q (smallQuery 1))
  chooseQuery (lessQuery q (declaredCircuitWidth left)) addr (smallQuery 0)

@[no_expose] def collectedAddressRoute : Transducer :=
  routeCircuit left (queryThrough logicalWidthQuery right) collectedAddressPort

def collectedAddressList {n width : ℕ} (e : Fin n ↪ Fin width) : List ℕ :=
  (List.finRange n).map (fun i => (e i).val)

theorem collectedAddressRoute_read (c : CircuitCode) {width : ℕ} (e : Fin c.width ↪ Fin width)
    (p : Program (Fin c.width)) (decoded : c.decode = some p) :
    read (collectedAddressRoute.output (collectedAddressInput c width (collectedAddressList e))).toList =
      some ⟨width,p.map (Layer.rename e)⟩ := by
  let addresses := collectedAddressList e
  let t := collectedAddressInput c width addresses
  let addr := fun j : ℕ => if fit : j < c.width then (e ⟨j,fit⟩).val else 0
  have size : addresses.length = c.width := by simp [addresses,collectedAddressList]
  have leftBytes : left.output t = Input.ofList c.bits := left_output ..
  have rightBytes : right.output t = Input.ofList ((width :: addresses).flatMap putNat) := right_output ..
  have widthValue (i : ℕ) : (queryThrough logicalWidthQuery right).eval t i = width := by
    change logicalWidthQuery.eval (right.output t) i = width
    rw [rightBytes]
    exact readFirstUnary width (addresses.flatMap putNat)
  have localWidth (i : ℕ) : (declaredCircuitWidth left).eval t i = c.width := by
    apply declaredCircuitWidth_eval left t p _ i
    rw [leftBytes,Input.toList_ofList,read_bits,decoded]
    rfl
  have table (q : Query) (i : ℕ) : (collectedAddressPort q).eval t i = addr (q.eval t i) := by
    let j := q.eval t i
    rw [collectedAddressPort,chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _),
      lessQuery_eval,localWidth]
    by_cases valid : j < c.width
    · rw [show (decide (q.eval t i < c.width)).toNat = 1 by simp [j,valid],ite_eq_left rfl]
      change ordinalField.eval (right.output t) (q.eval t i + (smallQuery 1).eval t i) = _
      rw [smallQuery_eval,rightBytes]
      let good : Fin (width :: addresses).length := ⟨j+1,by simpa only [List.length_cons,size,Nat.add_lt_add_iff_right]⟩
      change ordinalField.eval (Input.ofList ((width :: addresses).flatMap putNat)) good.val = _
      rw [ordinalField_eval,show addr j = (e ⟨j,valid⟩).val by simp only [addr,dite_eq_left valid]]
      simp [good,addresses,collectedAddressList]
    · rw [show (decide (q.eval t i < c.width)).toNat = 0 by simp [j,valid],ite_eq_right (by decide : (0 : ℕ) ≠ 1),
        smallQuery_eval,show addr j = 0 by simp only [addr,dite_eq_right valid]]
  have fit (j : ℕ) (_ : j < c.bits.length) : addr j ≤ width := by
    dsimp only [addr]
    split
    · exact (e _).isLt.le
    · omega
  have exactAddr (j : Fin c.width) : addr j.val = (e j).val := by
    simp only [addr,dite_eq_left j.isLt]
  exact routeCircuit_read left _ _ t c width addr p e leftBytes widthValue table fit exactAddr decoded

end

end DepthReduction.Uniform.TerminalMergeReceiver

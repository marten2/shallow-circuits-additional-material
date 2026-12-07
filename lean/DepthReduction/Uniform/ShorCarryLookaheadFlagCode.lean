module

public import DepthReduction.Uniform.ShorCarryLookaheadFlags

/-! # Numeric gate records for the parallel generate/propagate stage -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCarryLookahead

open Circuit CircuitCode ShorIntervalTreeClock

set_option backward.isDefEq.respectTransparency false

def flagTemplate : List (List GateCode) :=
  toffoliCode 0 1 3 ++ [[.cnot 0 4],[.cnot 1 4]]

theorem flagTemplate_depth : flagTemplate.length = 12 := rfl

def flagClock (n k : ℕ) : List GateCode :=
  (List.range n).flatMap (fun j => (flagTemplate[k]?.getD []).map (GateCode.mapWires (fun a => a*n+j)))

def flagClockCount (n : ℕ) : ℕ := if n=0 then 0 else 12

def flagCode (n : ℕ) : CircuitCode :=
  ⟨5*n,(List.range (flagClockCount n)).map (flagClock n)⟩

private theorem localClocks (n : ℕ) (j : Fin n) (k : ℕ) (hk : k<12) :
    ((gates flagSite k).map (Gate.rename (portEmbedding (flagPorts n) j))).map GateCode.encode =
      (flagTemplate[k]?.getD []).map (GateCode.mapWires (fun a => a*n+j.val)) := by
  let e := portEmbedding (flagPorts n) j
  have addr (a : Fin 5) : (e a).val = a.val*n+j.val := flagChart_value n j a
  change ((gates flagSite k).map (Gate.rename e)).map GateCode.encode = _
  rw [← rename_gates,flagSite,List.map_append,toffoli_rename]
  have order : e 0 < e 3 := by
    change (e 0).val < (e 3).val
    rw [addr,addr]
    have := j.isLt
    omega
  by_cases fit : k<10
  · have hc : k < (toffoliLayers (e 0) (e 1) (e 3) (e.injective.ne (by decide)) (e.injective.ne (by decide))
        (e.injective.ne (by decide))).length := by
      change k < toffoliDepth
      exact fit
    rw [gates,List.getElem?_append_left hc]
    simp only [flagTemplate,List.getElem?_append_left (show k<(toffoliCode 0 1 3).length from fit)]
    have raw := toffoli_code_clock (e 0) (e 1) (e 3)
      (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide)) order fit
    unfold gates at raw
    rw [raw]
    rw [addr,addr,addr]
    interval_cases k <;> simp [toffoliCode,GateCode.mapWires]
  · have hc : (toffoliLayers (e 0) (e 1) (e 3) (e.injective.ne (by decide)) (e.injective.ne (by decide))
        (e.injective.ne (by decide))).length ≤ k := by
      change 10 ≤ k
      omega
    rw [gates,List.getElem?_append_right hc]
    have tc : (toffoliLayers (e 0) (e 1) (e 3) (e.injective.ne (by decide)) (e.injective.ne (by decide))
        (e.injective.ne (by decide))).length = 10 := rfl
    rw [tc]
    simp only [flagTemplate,List.getElem?_append_right (show (toffoliCode 0 1 3).length ≤ k from by change 10 ≤ k; omega)]
    interval_cases k <;> simp [Circuit.serial,Layer.rename,Gate.rename,GateCode.encode,toffoliCode,GateCode.mapWires,addr]

private theorem flagProgram_clock (n k : ℕ) (fit : k<12) :
    (gates (flagProgram n) k).map GateCode.encode = flagClock n k := by
  unfold flagProgram flagClock
  rw [family_gates,List.map_flatMap,← List.map_coe_finRange_eq_range]
  simp only [List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  exact localClocks n j k fit

theorem flagProgram_depth (n : ℕ) : depth (flagProgram n) = flagClockCount n := by
  have le : depth (flagProgram n) ≤ 12 :=
    FamilyPreparation.program_depth _ _ _ _ _ _ (fun _ _ => flagSite_depth.le)
  cases n with
  | zero => rfl
  | succ n =>
    apply Nat.le_antisymm le
    unfold flagProgram FamilyPreparation.program
    change _ ≤ ((parallel (FamilyPreparation.runTogether _ _ _) []).map (Layer.rename _)).length
    rw [List.length_map]
    change _ ≤ depth (parallel _ _)
    rw [parallel_depth]
    apply le_trans _ (le_max_left _ _)
    have nonempty : (List.finRange (n+1)).length > 0 := by simp
    generalize List.finRange (n+1) = rs at *
    cases rs with
    | nil => simp at nonempty
    | cons j js =>
      change 12 ≤ depth (parallel flagSite _)
      rw [parallel_depth,flagSite_depth]
      exact le_max_left _ _

theorem flagCode_encode (n : ℕ) : flagCode n = encode (flagProgram n) := by
  unfold flagCode encode
  congr 1
  apply List.ext_getElem (by simpa [depth] using (flagProgram_depth n).symm)
  intro k x y
  have fit : k < flagClockCount n := by simpa using x
  have fit' : k < 12 := by cases n <;> simpa [flagClockCount] using fit
  simp only [List.getElem_map,List.getElem_range]
  have h := flagProgram_clock n k fit'
  simpa [gates,List.getElem?_eq_getElem (show k < (flagProgram n).length by simpa using y)] using h.symm

end DepthReduction.Uniform.ShorCarryLookahead

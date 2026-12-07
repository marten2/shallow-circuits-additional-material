module

public import DepthReduction.Uniform.CounterLayout
public import DepthReduction.Uniform.SerializedEmit
public import DepthReduction.Uniform.SerializedSerial
public import DepthReduction.Uniform.SerializedParallelBounds

/-! # Header and registers for serialized parallel composition -/

@[expose] public section

namespace DepthReduction.Uniform.SerializedScan

open CircuitCode SerializedEmit

def parallelInput (p q : CircuitCode) : Input := Input.ofList (p.bits ++ q.bits)

def parallelPrefix (p q : CircuitCode) : List Bool :=
  putNat (p.width+q.width) ++ putNat (max p.clocks.length q.clocks.length)

def leftPrefix (p : CircuitCode) : List Bool :=
  putNat p.width ++ putNat p.clocks.length

def rightPrefix (p q : CircuitCode) : List Bool := p.bits ++ leftPrefix q

def inputPorts : Fin 8 ↪ Fin 20 := Fin.castLEEmb (by decide)

def arrangeParallel : Code 20 :=
  .seq (.set 17 (.reg 1))
    (.seq (.set 11 (.reg 7))
      (.seq (.set 12 (.reg 5))
        (.seq (.set 13 (.reg 3))
          (.seq (.set 3 (.reg 0))
            (.seq (.set 2 (.arith .add (.arith .add (.reg 11) (.reg 12)) (.const 2)))
              (.seq (.set 0 (.const 0)) (.seq (.set 1 (.const 0)) (.set 10 (.const 0)))))))))

def selectClockCount : Code 20 :=
  .branch (.arith .less (.reg 12) (.reg 13)) (.set 18 (.reg 13)) (.set 18 (.reg 12))

def parallelHeader : Code 20 :=
  .seq (pairedHeader.place inputPorts)
    (.seq arrangeParallel (.seq selectClockCount
      (.seq (writeSum 0 1 16 11 17) (writeUnary 0 1 18))))

theorem parallelCode_bits (p q : CircuitCode) :
    (parallelCode p q).bits = parallelPrefix p q ++
      (parallelRows p.clocks (q.clocks.map (List.map (GateCode.mapWires (p.width + ·))))).flatMap (putList putGate) := by
  rw [bits_header_payload]
  simp only [parallelCode,parallelPrefix,payload,parallelRows_length,List.length_map,List.append_assoc]

theorem parallelInput_lt (p q : CircuitCode) : (parallelInput p q).length <
    ((parallelInput p q).length+2)^2 := by
  let n := (parallelInput p q).length
  change n < (n+2)^2
  nlinarith

private theorem selectClockCount_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (hcap : 1 < cap) (s : Fin 20 → Fin cap) :
    let u := selectClockCount.run (by omega : 0 < cap) input pos s
    (u 18).val = max (s 12).val (s 13).val ∧ ∀ j, j ≠ 18 → u j = s j := by
  let h : 0 < cap := by omega
  have test : ((Expr.arith .less (.reg 12) (.reg 13)).eval h input pos s).val =
      if (s 12).val < (s 13).val then 1 else 0 := by
    change (Arith.eval .less (s 12).val (s 13).val)%cap = _
    simp only [Arith.eval]
    split <;> simp [Nat.mod_eq_of_lt hcap]
  simp only [selectClockCount,Code.run,test]
  by_cases lt : (s 12).val < (s 13).val
  · simp only [lt,ite_true,Nat.one_ne_zero,ite_false,Expr.eval]
    exact ⟨by simp [max_eq_right lt.le],fun _ hj => Function.update_of_ne hj _ _⟩
  · simp only [lt,ite_false,Expr.eval]
    exact ⟨by simp [max_eq_left (Nat.le_of_not_gt lt)],fun _ hj => Function.update_of_ne hj _ _⟩

set_option maxHeartbeats 1000000 in
/-- Decode the paired input's headers, then emit exactly the combined
width and the larger clock count. Both cursors remain on the input. -/
theorem parallelHeader_correct {cap : ℕ} (p q : CircuitCode) (pos : ℕ)
    (hcap : 4 < cap) (posFit : pos < cap)
    (fits : (parallelInput p q).length < cap)
    (room : (parallelCode p q).bits.length < cap) :
    let input := parallelInput p q
    let hp : 0 < cap := by omega
    let s : Fin 20 → Fin cap := fun _ => ⟨0,hp⟩
    let u := parallelHeader.run hp input pos s
    (u 0).val = (parallelPrefix p q).length ∧
    (u 1).val = ((Input.ofList (parallelPrefix p q)).read pos).toNat ∧
    (u 2).val = (leftPrefix p).length ∧ (u 3).val = (rightPrefix p q).length ∧
    (u 10).val = 0 ∧ (u 11).val = p.width ∧
    (u 12).val = p.clocks.length ∧ (u 13).val = q.clocks.length ∧
    (u 18).val = max p.clocks.length q.clocks.length := by
  let input := parallelInput p q
  have hp : 0 < cap := by omega
  have cap1 : 1 < cap := by omega
  let s : Fin 20 → Fin cap := fun _ => ⟨0,hp⟩
  let a := (pairedHeader.place inputPorts).run hp input pos s
  let b := pairedHeader.run hp input pos (s ∘ inputPorts)
  have agree (j : Fin 8) : a (inputPorts j) = b j :=
    congrFun (Code.run_place inputPorts hp input pos s pairedHeader).1 j
  obtain ⟨b0,b1,_,b3,b5,b7⟩ :=
    pairedHeader_correct p q pos hcap fits (s ∘ inputPorts) rfl
  have a0 : (a 0).val = (rightPrefix p q).length := by
    have v : (a 0).val = _ := (congrArg Fin.val (agree 0)).trans b0
    simpa only [rightPrefix,leftPrefix,List.length_append,Nat.add_assoc] using v
  have a1 : (a 1).val = q.width := (congrArg Fin.val (agree 1)).trans b1
  have a3 : (a 3).val = q.clocks.length := (congrArg Fin.val (agree 3)).trans b3
  have a5 : (a 5).val = p.clocks.length := (congrArg Fin.val (agree 5)).trans b5
  have a7 : (a 7).val = p.width := (congrArg Fin.val (agree 7)).trans b7
  have lengthLeft : (leftPrefix p).length = p.width+p.clocks.length+2 := by
    simp only [leftPrefix,putNat,List.length_append,List.length_replicate,List.length_singleton]
    omega
  have leftFit : (leftPrefix p).length < cap := by
    have le : (leftPrefix p).length ≤ input.length := by
      change _ ≤ (p.bits ++ q.bits).length
      rw [bits_header_payload p]
      simp only [leftPrefix,List.length_append]
      omega
    exact le.trans_lt fits
  have sumFit : p.width+p.clocks.length < cap := by omega
  have two : 2 < cap := by omega
  let v := arrangeParallel.run hp input pos a
  have v0 : (v 0).val = 0 := rfl
  have v1 : (v 1).val = 0 := rfl
  have v2 : (v 2).val = (leftPrefix p).length := by
    change ((((a 7).val+(a 5).val)%cap + 2%cap)%cap) = _
    rw [a7,a5,Nat.mod_eq_of_lt sumFit,Nat.mod_eq_of_lt two,← lengthLeft,Nat.mod_eq_of_lt leftFit]
  have v3 : (v 3).val = (rightPrefix p q).length := a0
  have v10 : (v 10).val = 0 := rfl
  have v11 : (v 11).val = p.width := a7
  have v12 : (v 12).val = p.clocks.length := a5
  have v13 : (v 13).val = q.clocks.length := a3
  have v17 : (v 17).val = q.width := a1
  let w := selectClockCount.run hp input pos v
  obtain ⟨size,frame⟩ := selectClockCount_correct input pos cap1 v
  have w18 : (w 18).val = max p.clocks.length q.clocks.length := by simpa only [v12,v13] using size
  have w11 : (w 11).val = p.width := (congrArg Fin.val (frame 11 (by decide))).trans v11
  have w17 : (w 17).val = q.width := (congrArg Fin.val (frame 17 (by decide))).trans v17
  let first := putNat (p.width+q.width)
  have headFit : first.length+(putNat (max p.clocks.length q.clocks.length)).length < cap := by
    rw [parallelCode_bits] at room
    simp only [parallelPrefix,List.length_append] at room
    exact (Nat.le_add_right ..).trans_lt room
  have firstFit : first.length < cap := by omega
  let a' := (writeSum 0 1 16 11 17).run hp input pos w
  have wz : (w 0).val = 0 := (congrArg Fin.val (frame 0 (by decide))).trans v0
  have wb : (w 1).val = 0 := (congrArg Fin.val (frame 1 (by decide))).trans v1
  obtain ⟨a'0,a'1,af⟩ := writeSum_correct input pos cap1 posFit w 0 1 16 11 17
    (by decide) (by decide) (by decide) []
    wz (by simpa [Input.read,Input.ofList] using wb)
    (by simpa only [w11,w17,List.length_nil,Nat.zero_add] using firstFit)
  have a'18 : (a' 18).val = max p.clocks.length q.clocks.length :=
    (congrArg Fin.val (af 18 (by decide) (by decide) (by decide))).trans w18
  obtain ⟨prefixLen,prefixBit,bf⟩ := writeUnary_correct input pos cap1 posFit a' 0 1 18
    (by decide) (by decide) first
    (by simpa only [first,w11,w17,List.nil_append] using a'0)
    (by simpa only [first,w11,w17,List.nil_append] using a'1)
    (by simpa only [a'18] using headFit)
  simp only [parallelHeader,Code.run]
  refine ⟨by simpa only [parallelPrefix,first,a'18] using prefixLen,
    by simpa only [parallelPrefix,first,a'18] using prefixBit,?_⟩
  have preserved (j : Fin 20) (j0 : j ≠ 0) (j1 : j ≠ 1) (j16 : j ≠ 16) (j18 : j ≠ 18) :
      ((writeUnary 0 1 18).run hp input pos a' j).val = (v j).val :=
    congrArg Fin.val ((bf j j0 j1).trans ((af j j0 j1 j16).trans (frame j j18)))
  exact ⟨(preserved 2 (by decide) (by decide) (by decide) (by decide)).trans v2,
    (preserved 3 (by decide) (by decide) (by decide) (by decide)).trans v3,
    (preserved 10 (by decide) (by decide) (by decide) (by decide)).trans v10,
    (preserved 11 (by decide) (by decide) (by decide) (by decide)).trans v11,
    (preserved 12 (by decide) (by decide) (by decide) (by decide)).trans v12,
    (preserved 13 (by decide) (by decide) (by decide) (by decide)).trans v13,
    (congrArg Fin.val (bf 18 (by decide) (by decide))).trans a'18⟩

end DepthReduction.Uniform.SerializedScan

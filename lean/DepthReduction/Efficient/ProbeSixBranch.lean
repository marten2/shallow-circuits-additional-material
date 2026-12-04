module

public import DepthReduction.Efficient.NativeProbeSix
public import DepthReduction.SwapReadout

/-! # Normalized branch of the native six-qubit detector -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix
open Circuit Seed Seed.Native

variable {C : Type} [Fintype C] [DecidableEq C]

private theorem xor_sign (a b : Bool) : Slots.phase (xor a b) = Slots.phase a * Slots.phase b := by
  cases a <;> cases b <;> norm_num [Slots.phase]

private theorem read_sign (x y : Word 6) :
    character x y = Slots.phase (xor (y 0 && x 0) (xor (y 1 && x 1)
      (xor (y 2 && x 2) (xor (y 3 && x 3) (xor (y 4 && x 4) (y 5 && x 5)))))) := by
  simp only [character,Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one,xor_sign,Bool.and_comm]
  rfl

omit [Fintype C] [DecidableEq C] in
theorem merged_phase (controls : List C) (c : C → Bool) (x y : Word 6) :
    character x y * Slots.phase (addresses.graphBit (controls.map Sum.inl) (Sum.elim c x)) =
      Slots.phase (Efficient.Probe.exponent (x 0) (x 1)
        ((controls[0]?.map c).getD true) ((controls[1]?.map c).getD true)
        ((controls[2]?.map c).getD true)
        (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (x 2) (x 3) (x 4) (x 5)) := by
  rw [mul_comm,read_sign,← xor_sign]
  simpa only [addresses,ite_true,Bool.false_eq_true,ite_false,Sum.elim_inr,List.getElem?_map,Option.map_map,
    Function.comp_def,Sum.elim_inl] using
    congrArg Slots.phase (Efficient.Probe.graph_exponent (addresses (C := C)) (controls.map Sum.inl)
      (Sum.elim c x) (y 0) (y 1) (y 2) (y 3) (y 4) (y 5))

private abbrev SixBits := Bool × Bool × Bool × Bool × Bool × Bool

private def bitWord : SixBits ≃ Word 6 where
  toFun x := ![x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2]
  invFun x := (x 0,x 1,x 2,x 3,x 4,x 5)
  left_inv x := by rcases x with ⟨a,b,d,e,f,g⟩; rfl
  right_inv x := by funext i; fin_cases i <;> rfl

private theorem scale_ten : Slots.scale ^ 6 * Slots.scale ^ 4 = (1:ℂ)/32 := by
  rw [← pow_add,show 6+4 = 2*5 by decide,pow_mul,pow_two,Slots.scale_sq]
  norm_num

/-- Two encoded eigenbits and four plus states on the six physical ports.
The control amplitude is kept as a separate spectator factor. -/
noncomputable def readoutInput (ψ : Ket C) (a b : Bool) : Ket (Register C) := fun w =>
  if w (.inr 0) = a ∧ w (.inr 1) = b then Slots.scale^4 * ψ (w ∘ Sum.inl) else 0

private theorem rational_sign (b : Bool) : (Efficient.Probe.phase b : ℂ) = Slots.phase b := by
  cases b <;> norm_num [Efficient.Probe.phase,Slots.phase]

/-- The physical circuit has exactly the scalar and the two Pauli errors
of the six-qubit path calculation on each control slice. -/
theorem branch_action (controls : List C) (ψ : Ket C) (c : C → Bool)
    (a b : Bool) (y : Word 6) :
    run (runReadout controls) (cleanInput (readoutInput ψ a b))
      (Sum.elim (Sum.elim c y) fun _ => false) =
      (Efficient.Probe.branch a b ((controls[0]?.map c).getD true)
        ((controls[1]?.map c).getD true) ((controls[2]?.map c).getD true)
        (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) : ℂ) * ψ c := by
  classical
  rw [runReadout_exact]
  have regroup (x : Word 6) :
      character x y * (Slots.phase (addresses.graphBit (controls.map Sum.inl) (Sum.elim c x)) *
        readoutInput ψ a b (Sum.elim c x)) =
      Slots.phase (Efficient.Probe.exponent (x 0) (x 1)
        ((controls[0]?.map c).getD true) ((controls[1]?.map c).getD true)
        ((controls[2]?.map c).getD true)
        (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (x 2) (x 3) (x 4) (x 5)) *
        readoutInput ψ a b (Sum.elim c x) := by
    rw [← mul_assoc,merged_phase]
  simp_rw [regroup]
  let exp (i j k l u v : Bool) := Efficient.Probe.exponent i j
    ((controls[0]?.map c).getD true) ((controls[1]?.map c).getD true)
    ((controls[2]?.map c).getD true) (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) k l u v
  let weight (x : Word 6) := Slots.phase (exp (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) *
    readoutInput ψ a b (Sum.elim c x)
  change Slots.scale ^ 6 * (∑ x, weight x) = _
  rw [← bitWord.sum_comp weight]
  have term (w : SixBits) : weight (bitWord w) =
      if w.1 = a then if w.2.1 = b then
        Slots.phase (exp w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2) *
          (Slots.scale^4 * ψ c) else 0 else 0 := by
    rcases w with ⟨i,j,k,l,u,v⟩
    change _ * (if i = a ∧ j = b then Slots.scale^4 * ψ c else 0) = _
    rw [ite_and]
    split_ifs <;> first | rfl | simp
  simp_rw [term]
  simp only [Fintype.sum_prod_type,Finset.sum_ite_irrel,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    Finset.sum_const_zero]
  simp_rw [← Finset.sum_mul]
  let A := ∑ k : Bool, ∑ l : Bool, ∑ u : Bool, ∑ v : Bool, Slots.phase (exp a b k l u v)
  change Slots.scale ^ 6 * (A * (Slots.scale^4 * ψ c)) = _
  calc
    _ = (Slots.scale ^ 6 * Slots.scale ^ 4) * A * ψ c := by ring
    _ = _ := by
      rw [scale_ten]
      simp only [A,Fintype.sum_bool,Efficient.Probe.branch,Efficient.Probe.sumBit,
        Rat.cast_div,Rat.cast_add,Rat.cast_ofNat,rational_sign,exp]
      ring

/-- Bell decoding converts the physical readout into the conditional swap
and the two record-dependent Pauli errors. -/
theorem swap_action (controls : List C) (c : C → Bool) (y : Word 6) (ψ : SwapReadout.PairKet) :
    let h₁ := (controls[0]?.map c).getD true
    let h₂ := (controls[1]?.map c).getD true
    let h₃ := (controls[2]?.map c).getD true
    SwapReadout.decode (fun a b =>
      run (runReadout controls) (cleanInput (readoutInput (fun _ => 1) a b))
        (Sum.elim (Sum.elim c y) fun _ => false) * SwapReadout.encode ψ a b) =
      fun i j => (Slots.phase (Efficient.Probe.scalar h₃ (y 2) (y 3) (y 4) (y 5)) / 8) *
        SwapReadout.action (h₁ && h₂ && h₃)
          (Efficient.Probe.err (y 0) (y 4) (y 3) h₁ h₃)
          (Efficient.Probe.err (y 1) (y 5) (y 2) h₂ h₃) ψ i j := by
  simp only [branch_action,mul_one]
  exact SwapReadout.six_qubit ..

end DepthReduction.Efficient.ProbeSix

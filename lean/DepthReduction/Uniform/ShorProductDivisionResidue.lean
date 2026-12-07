module

public import DepthReduction.Uniform.ShorCRTInverse
public import DepthReduction.Uniform.CounterLayout
public import DepthReduction.Uniform.ShorProductHalve

/-! # Local quotient residue from four short fields

The tape contains the auxiliary modulus and the residues of the
numerator, known remainder and divisor. A bounded search obtains
the local inverse. The machine never stores a wide operand.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductDivisionResidue

open CircuitCode SerializedScan ShorTables ShorCRTInverse

/-- The four scalars are bounded, so unary layout costs polynomial
length and allows the existing checked field reader to be reused. -/
def residueTape (p numerator remainder divisor : ℕ) : Input :=
  Input.ofList (putNat p ++ putNat numerator ++ putNat remainder ++ putNat divisor)

def readResidueFields : Code 7 :=
  .seq (unary 0 1) (.seq (unary 0 5) (.seq (unary 0 2) (unary 0 3)))

def localInversePorts : Fin 5 ↪ Fin 7 := Fin.castLEEmb (by decide)

/-- Keep the modulus and reduced difference outside the inverse-search
registers, then compute the product in the same small residue system. -/
def quotientScan : Code 7 :=
  .seq readResidueFields (.seq (.set 6 (.reg 1))
    (.seq (.set 5 (.arith .mod (.arith .sub (.arith .add (.reg 5) (.reg 1)) (.reg 2)) (.reg 1)))
      (.seq (inverseCore.place localInversePorts)
        (.set 0 (.arith .mod (.arith .mul (.reg 5) (.reg 4)) (.reg 6))))))

def quotientResidueQuery : Query := .counter ⟨6, 2, quotientScan⟩

private theorem readResidueFields_correct (p y r d cap : ℕ) (large : 1 < cap)
    (fits : (residueTape p y r d).length < cap) :
    let t := residueTape p y r d
    let h : 0 < cap := by omega
    let z : Fin 7 → Fin cap := fun _ => ⟨0,h⟩
    let s := readResidueFields.run h t 0 z
    (s 1).val = p ∧ (s 5).val = y ∧ (s 2).val = r ∧ (s 3).val = d := by
  let t := residueTape p y r d
  let h : 0 < cap := by omega
  let z : Fin 7 → Fin cap := fun _ => ⟨0,h⟩
  let a := (unary 0 1).run h t 0 z
  let b := (unary 0 5).run h t 0 a
  let c := (unary 0 2).run h t 0 b
  let e := (unary 0 3).run h t 0 c
  obtain ⟨a0,a1,_⟩ := unary_correct t 0 large z 0 1 (by decide) []
    (putNat y ++ putNat r ++ putNat d) p (by simp [t,residueTape,List.append_assoc]) fits rfl
  obtain ⟨b0,b5,bframe⟩ := unary_correct t 0 large a 0 5 (by decide) (putNat p)
    (putNat r ++ putNat d) y (by simp [t,residueTape,List.append_assoc]) fits
      (by simpa only [List.length_nil,Nat.zero_add] using a0)
  obtain ⟨c0,c2,cframe⟩ := unary_correct t 0 large b 0 2 (by decide) (putNat p ++ putNat y)
    (putNat d) r (by simp [t,residueTape,List.append_assoc]) fits
      (by simpa only [List.length_append] using b0)
  obtain ⟨_,e3,eframe⟩ := unary_correct t 0 large c 0 3 (by decide) (putNat p ++ putNat y ++ putNat r)
    [] d (by simp [t,residueTape,List.append_assoc]) fits (by simpa only [List.length_append] using c0)
  change (e 1).val = p ∧ (e 5).val = y ∧ (e 2).val = r ∧ (e 3).val = d
  exact ⟨(congrArg Fin.val ((eframe 1 (by decide) (by decide)).trans
      ((cframe 1 (by decide) (by decide)).trans (bframe 1 (by decide) (by decide))))).trans a1,
    (congrArg Fin.val ((eframe 5 (by decide) (by decide)).trans
      (cframe 5 (by decide) (by decide)))).trans b5,
    (congrArg Fin.val (eframe 2 (by decide) (by decide))).trans c2,e3⟩

theorem quotientResidueQuery_eval (p y r d : ℕ) (ppos : 0 < p)
    (hy : y < p) (hr : r < p) (hd : d < p) (cop : d.Coprime p) :
    quotientResidueQuery.eval (residueTape p y r d) 0 =
      ((y+p-r)*inverseResidue p d cop)%p := by
  let t := residueTape p y r d
  let c := (t.length+2)^3
  have base : (t.length+2)^2 ≤ c := Nat.pow_le_pow_right (by omega) (by decide)
  have small : t.length+2 ≤ (t.length+2)^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have size : t.length+2 ≤ c := small.trans base
  have pc : p ≤ t.length := by simp [t,residueTape,Input.ofList,putNat]
  have big : 2 < c := by omega
  have large : 1 < c := by omega
  have fit : t.length < c := by omega
  have pfit : p < c := by omega
  have square : p*p ≤ c := by
    apply le_trans _ base
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have ysum : y+p < c := by
    have u : y ≤ t.length := by omega
    have twice : 2*t.length < (t.length+2)^2 := by rw [pow_two]; nlinarith
    omega
  have h : 0 < c := by omega
  let z : Fin 7 → Fin c := fun _ => ⟨0,h⟩
  let s := readResidueFields.run h t 0 z
  obtain ⟨s1,s5,s2,s3⟩ := readResidueFields_correct p y r d c large fit
  have s1' : (s 1).val = p := s1
  have s2' : (s 2).val = r := s2
  have s3' : (s 3).val = d := s3
  have s5' : (s 5).val = y := s5
  let a := (.set 6 (.reg 1) : Code 7).run h t 0 s
  let b := (.set 5 (.arith .mod (.arith .sub (.arith .add (.reg 5) (.reg 1)) (.reg 2)) (.reg 1))
    : Code 7).run h t 0 a
  have a1 : (a 1).val = p := by simp [a,Code.run,s1']
  have a2 : (a 2).val = r := by simp [a,Code.run,s2']
  have a3 : (a 3).val = d := by simp [a,Code.run,s3']
  have a5 : (a 5).val = y := by simp [a,Code.run,s5']
  have a6 : (a 6).val = p := by simp [a,Code.run,Expr.eval,s1']
  have b1 : (b 1).val = p := by simp [b,Code.run,a1]
  have b3 : (b 3).val = d := by simp [b,Code.run,a3]
  have b6 : (b 6).val = p := by simp [b,Code.run,a6]
  have b5 : (b 5).val = (y+p-r)%p := by
    change (((((a 5).val+(a 1).val)%c-(a 2).val)%c)%(a 1).val)%c = _
    rw [a5,a1,a2,Nat.mod_eq_of_lt ysum,Nat.mod_eq_of_lt (show y+p-r < c by omega),
      Nat.mod_eq_of_lt ((Nat.mod_lt (y+p-r) ppos).trans pfit)]
  let u := inverseResidue p d cop
  obtain ⟨ufit,unique⟩ := inverseResidue_match p d cop ppos
  have result : ((inverseCore.run h t 0 (b ∘ localInversePorts)) 4).val = u := by
    apply inverseCore_run t 0 h big _ p d u ppos b1 b3 hd ufit pfit square
    simpa only [Nat.mod_eq_of_lt hd] using unique
  let f := (inverseCore.place localInversePorts).run h t 0 b
  obtain ⟨placed,frame⟩ := Code.run_place localInversePorts h t 0 b inverseCore
  have inv : (f 4).val = u := by
    have e := congrFun placed 4
    change f 4 = inverseCore.run h t 0 (b ∘ localInversePorts) 4 at e
    rw [e,result]
  have outside (j : Fin 7) (hj : 5 ≤ j.val) : j ∉ Set.range localInversePorts := by
    rintro ⟨i,eq⟩
    have iv := i.isLt
    have je : i.val = j.val := congrArg Fin.val eq
    omega
  have diff : (f 5).val = (y+p-r)%p :=
    (congrArg Fin.val (frame 5 (outside 5 (by decide)))).trans b5
  have modulus : (f 6).val = p :=
    (congrArg Fin.val (frame 6 (outside 6 (by decide)))).trans b6
  have product : ((y+p-r)%p)*u < c :=
    (Nat.mul_lt_mul_of_lt_of_le (Nat.mod_lt _ ppos) ufit.le ppos).trans_le square
  have remainder : ((y+p-r)%p)*u%p < c := (Nat.mod_lt _ ppos).trans pfit
  change ((((f 5).val*(f 4).val)%c)%(f 6).val)%c = _
  rw [inv,diff,modulus,Nat.mod_eq_of_lt product,Nat.mod_eq_of_lt remainder]
  conv_rhs => rw [Nat.mul_mod]
  rw [Nat.mod_eq_of_lt ufit]

theorem quotientResidueQuery_workspace (n : ℕ) :
    quotientResidueQuery.workspaceBits n ≤
      quotientResidueQuery.workWords*quotientResidueQuery.workDegree*Nat.clog 2 (n+2) :=
  quotientResidueQuery.workspaceBits_le n

theorem quotientResidueQuery_cast (p y r d : ℕ) (ppos : 0 < p)
    (hy : y < p) (hr : r < p) (hd : d < p) (cop : d.Coprime p) :
    (quotientResidueQuery.eval (residueTape p y r d) 0 : ZMod p) =
      ((y : ZMod p) - (r : ZMod p))*(inverseResidue p d cop : ZMod p) := by
  rw [quotientResidueQuery_eval p y r d ppos hy hr hd cop, ZMod.natCast_mod,
    Nat.cast_mul, Nat.cast_sub (show r ≤ y+p by omega), Nat.cast_add, ZMod.natCast_self, add_zero]

theorem inverseField_cast (p d : ℕ) (ppos : 0 < p) (hd : d < p) (cop : d.Coprime p) :
    (d : ZMod p)*(inverseResidue p d cop : ZMod p) = 1 := by
  obtain ⟨u, matchInv⟩ := inverseResidue_match p d cop ppos
  rw [← Nat.cast_mul, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
  simpa only [Nat.mod_eq_of_lt hd] using (matchInv (inverseResidue p d cop) u).mpr rfl

/-- Feed the three short coordinates of the numerator, its known
remainder, and the divisor. The returned natural is the canonical
residue of the exact quotient. -/
theorem quotientResidueQuery_quotient (p x divisor : ℕ) (ppos : 0 < p)
    (cop : divisor.Coprime p) :
    quotientResidueQuery.eval (residueTape p (x%p) ((x%divisor)%p) (divisor%p)) 0 =
      (x/divisor)%p := by
  let y := x%p
  let r := (x%divisor)%p
  let d := divisor%p
  have yd : y < p := Nat.mod_lt _ ppos
  have rd : r < p := Nat.mod_lt _ ppos
  have dd : d < p := Nat.mod_lt _ ppos
  have dc : d.Coprime p := (Nat.gcd_rec p divisor).symm.trans cop.symm
  let u : ZMod p := (inverseResidue p d dc : ZMod p)
  have mulInv : (divisor : ZMod p)*u = 1 := by
    rw [← ZMod.natCast_mod divisor p]
    exact inverseField_cast p d ppos dd dc
  let v := quotientResidueQuery.eval (residueTape p y r d) 0
  have fits : v < p := by
    dsimp only [v]
    rw [quotientResidueQuery_eval p y r d ppos yd rd dd dc]
    exact Nat.mod_lt _ ppos
  have cast : (v : ZMod p) = ((x/divisor : ℕ) : ZMod p) := by
    have scan := quotientResidueQuery_cast p y r d ppos yd rd dd dc
    change (v : ZMod p) = _ at scan
    change (v : ZMod p) = ((x/divisor : ℕ) : ZMod p)
    rw [scan, show (y : ZMod p) = (x : ZMod p) from ZMod.natCast_mod _ _,
      show (r : ZMod p) = (x%divisor : ℕ) from ZMod.natCast_mod _ _]
    exact (ShorProductHalve.quotientResidue x divisor p u mulInv).symm
  exact (ZMod.val_natCast_of_lt fits).symm.trans
    ((congrArg ZMod.val cast).trans (ZMod.val_natCast p (x/divisor)))

end DepthReduction.Uniform.ShorProductDivisionResidue

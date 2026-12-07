module

public import DepthReduction.Uniform.ShorProductNumeratorSourceContext
public import DepthReduction.Uniform.ShorProductCandidateTape

/-! # Mechanical emission of a column parity gather

The input consists of three unary dimensions. The generated native
clocks reverse disjoint fanout stars by Hadamard conjugation.
The occurrence matrix is row major, with a separate target column bank.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorParityEmit

open Circuit CircuitCode SerializedScan ShorProductCoefficientStream
open ShorProductNumeratorSourceContext ShorProductCandidateTape

/-- Spectator width, row count, then column count. -/
def dimensions (a r c : ℕ) : Input := Input.ofList (putNat a ++ putNat r ++ putNat c)

theorem dimensionsValues (a r c p : ℕ) :
    let t := dimensions a r c
    contextModulus.eval t p = a ∧ contextDividend.eval t p = r ∧ contextCount.eval t p = c := by
  let t := dimensions a r c
  let cap := (t.length+2)^2
  have large : t.length+2 < cap := by dsimp [cap]; rw [pow_two]; nlinarith
  let h : 0 < cap := by omega
  let z : Fin 4 → Fin cap := fun _ => ⟨0,h⟩
  let u := (unary 0 1).run h t p z
  let v := (unary 0 2).run h t p u
  let w := (unary 0 3).run h t p v
  obtain ⟨u0,u1,_⟩ := unary_correct t p (by omega) z 0 1 (by decide) []
    (putNat r ++ putNat c) a (by simp [t,dimensions,List.append_assoc]) (by omega) rfl
  obtain ⟨v0,v2,vf⟩ := unary_correct t p (by omega) u 0 2 (by decide) (putNat a)
    (putNat c) r (by simp [t,dimensions,List.append_assoc]) (by omega)
    (by simpa only [List.length_nil,Nat.zero_add] using u0)
  obtain ⟨_,w3,wf⟩ := unary_correct t p (by omega) v 0 3 (by decide) (putNat a ++ putNat r)
    [] c (by simp [t,dimensions]) (by omega) (by simpa only [List.length_append] using v0)
  change (w 1).val = a ∧ (w 2).val = r ∧ (w 3).val = c
  exact ⟨(congrArg Fin.val ((wf 1 (by decide) (by decide)).trans (vf 1 (by decide) (by decide)))).trans u1,
    (congrArg Fin.val (wf 2 (by decide) (by decide))).trans v2,w3⟩

private def k : ℕ → Query := smallConstant
private def spectator : Query := contextModulus
private def rows : Query := contextDividend
private def cols : Query := contextCount
private def stride : Query := .arithAt .add rows (k 3)
private def matrixWidth : Query := .arithAt .mul rows cols
private def activeWidth : Query := .arithAt .add matrixWidth cols
private def width : Query := .arithAt .add spectator activeWidth
private def address : Query := .counter ⟨0,3,.set 0 .position⟩

private def choose (flag t f : Query) : Query :=
  .arithAt .add (.arithAt .mul flag t) (.arithAt .mul (.arithAt .sub (k 1) flag) f)

private theorem choose_eval (flag t f : Query) (i : Input) (p : ℕ) (h : flag.eval i p ≤ 1) :
    (choose flag t f).eval i p = if flag.eval i p = 1 then t.eval i p else f.eval i p := by
  change flag.eval i p*t.eval i p+((k 1).eval i p-flag.eval i p)*f.eval i p = _
  rw [show (k 1).eval i p = 1 from smallConstant_eval _ _ _ (by decide)]
  by_cases b : flag.eval i p = 1
  · simp [b]
  · simp [show flag.eval i p = 0 by omega]

private def headerField : Query := choose (.arithAt .less address (k 1)) width (k 3)

private def header : Transducer := unaryBank (k 2) headerField

private def unaryField (q : Query) : Transducer := unaryBank (k 1) q

private def hadField : Query :=
  .arithAt .mul (.arithAt .mod address (k 2))
    (.arithAt .add spectator (.arithAt .div address (k 2)))

private def hadBody : Transducer := unaryBank (.arithAt .mul (k 2) activeWidth) hadField

private def hadClock : Transducer := (unaryField activeWidth).append hadBody

private def starField : Query :=
  let column := Query.arithAt .div address stride
  let slot := Query.arithAt .mod address stride
  let before := fun n => Query.arithAt .less slot (k n)
  choose (before 1) (k 4)
    (choose (before 2) (.arithAt .add (.arithAt .add spectator matrixWidth) column)
      (choose (before 3) rows
        (.arithAt .add (.arithAt .add spectator (.arithAt .mul cols (.arithAt .sub slot (k 3)))) column)))

private def starBody : Transducer := unaryBank (.arithAt .mul cols stride) starField

private def starClock : Transducer := (unaryField cols).append starBody

/-- The generator uses arithmetic addresses and a fixed loop over fields.
It takes no gate description as input. -/
@[no_expose] def emit : Transducer := header.append (hadClock.append (starClock.append hadClock))

/-- Explicit numeric wiring of the generated circuit. -/
def schedule (a r c : ℕ) : CircuitCode :=
  let had := (List.range (r*c+c)).map (fun i => GateCode.H (a+i))
  let stars := (List.range c).map (fun j =>
    GateCode.fanout (a+r*c+j) ((List.range r).map (fun i => a+c*i+j)))
  ⟨a+r*c+c,[had,stars,had]⟩

private theorem dimValues (a r c p : ℕ) :
    let t := dimensions a r c
    spectator.eval t p = a ∧ rows.eval t p = r ∧ cols.eval t p = c ∧
      stride.eval t p = r+3 ∧ matrixWidth.eval t p = r*c ∧
      activeWidth.eval t p = r*c+c ∧ width.eval t p = a+r*c+c := by
  let t := dimensions a r c
  obtain ⟨av,rv,cv⟩ := dimensionsValues a r c p
  have ar : spectator.eval t p = a := av
  have rr : rows.eval t p = r := rv
  have cr : cols.eval t p = c := cv
  have s : stride.eval t p = r+3 := by
    change rows.eval t p+(k 3).eval t p = _
    rw [rr,show (k 3).eval t p = 3 from smallConstant_eval _ _ _ (by decide)]
  have m : matrixWidth.eval t p = r*c := by
    change rows.eval t p*cols.eval t p = _
    rw [rr,cr]
  have ac : activeWidth.eval t p = r*c+c := by
    change matrixWidth.eval t p+cols.eval t p = _
    rw [m,cr]
  have wd : width.eval t p = a+r*c+c := by
    change spectator.eval t p+activeWidth.eval t p = _
    rw [ar,ac]; omega
  exact ⟨ar,rr,cr,s,m,ac,wd⟩

private theorem address_eval (t : Input) (p : ℕ) (fit : p < (t.length+2)^4) :
    address.eval t p = p := Nat.mod_eq_of_lt fit

private theorem length_dimensions (a r c : ℕ) : (dimensions a r c).length = a+r+c+3 := by
  simp [dimensions,Input.ofList,putNat]
  omega

private theorem header_output (a r c : ℕ) :
    header.output (dimensions a r c) = Input.ofList (putNat (a+r*c+c) ++ putNat 3) := by
  let t := dimensions a r c
  have get (i : ℕ) (hi : i < 2) : headerField.eval t i = if i = 0 then a+r*c+c else 3 := by
    have hfit : i < (t.length+2)^4 := hi.trans_le (show 2 ≤ (t.length+2)^4 from
      (show 2 ≤ 2^4 by decide).trans (Nat.pow_le_pow_left (by omega) 4))
    have htag : (.arithAt .less address (k 1) : Query).eval t i = if i = 0 then 1 else 0 := by
      change (if address.eval t i < (k 1).eval t i then 1 else 0) = _
      rw [address_eval t i hfit,show (k 1).eval t i = 1 from smallConstant_eval _ _ _ (by decide)]
      simp
    rw [headerField,choose_eval _ _ _ _ _ (by rw [htag]; split <;> decide),htag,
      (dimValues a r c i).2.2.2.2.2.2,show (k 3).eval t i = 3 from smallConstant_eval _ _ _ (by decide)]
    split <;> simp_all
  rw [header,unaryBank_output,show (k 2).eval t 0 = 2 from smallConstant_eval _ _ _ (by decide),
    show List.range 2 = [0,1] by decide]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  change Input.ofList (putNat (headerField.eval t 0) ++ putNat (headerField.eval t 1)) = _
  rw [get 0 (by decide),get 1 (by decide)]
  simp

private theorem unaryField_output (t : Input) (q : Query) :
    (unaryField q).output t = Input.ofList (putNat (q.eval t 0)) := by
  rw [unaryField,unaryBank_output,show (k 1).eval t 0 = 1 from smallConstant_eval _ _ _ (by decide)]
  simp [show List.range 1 = [0] by decide]

private theorem flatMap_congr_left {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ i ∈ xs, f i = g i) : xs.flatMap f = xs.flatMap g :=
  congrArg List.flatten (List.map_congr_left h)

/-- Linear traversal of equally sized records agrees with row/field
traversal, with division and remainder decoding the indices. -/
private theorem range_blocks {α : Type} (n b : ℕ) (positive : 0 < b) (F : ℕ → ℕ → List α) :
    (List.range (n*b)).flatMap (fun i => F (i/b) (i%b)) =
      (List.range n).flatMap (fun i => (List.range b).flatMap (F i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,List.range_add,List.flatMap_append,ih,List.range_succ,List.flatMap_append,
      List.flatMap_singleton,List.flatMap_map]
    congr 1
    apply flatMap_congr_left
    intro i hi
    have small := List.mem_range.mp hi
    rw [Nat.add_comm,Nat.mul_comm n b,Nat.add_mul_div_left _ _ positive,
      Nat.div_eq_of_lt small,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]

private theorem hadBody_output (a r c : ℕ) :
    hadBody.output (dimensions a r c) =
      Input.ofList (((List.range (r*c+c)).map (fun i => GateCode.H (a+i))).flatMap putGate) := by
  let t := dimensions a r c
  let n := r*c+c
  have eval (i : ℕ) (hi : i < 2*n) : hadField.eval t i = (i%2)*(a+i/2) := by
    have ln := length_dimensions a r c
    change t.length = _ at ln
    have room : 2*n < (t.length+2)^4 := by
      have lower : 2*n < (t.length+2)^2 := by
        rw [ln]
        dsimp [n]
        nlinarith [Nat.zero_le (r^2),Nat.zero_le (c^2),Nat.zero_le (a^2)]
      exact lower.trans_le (Nat.pow_le_pow_right (by omega) (by decide))
    change address.eval t i%(k 2).eval t i *
      (spectator.eval t i+address.eval t i/(k 2).eval t i) = _
    rw [address_eval t i (hi.trans room),show (k 2).eval t i = 2 from smallConstant_eval _ _ _ (by decide),
      (dimValues a r c i).1]
  have cnt : (.arithAt .mul (k 2) activeWidth : Query).eval t 0 = 2*n := by
    change (k 2).eval t 0 * activeWidth.eval t 0 = _
    rw [show (k 2).eval t 0 = 2 from smallConstant_eval _ _ _ (by decide),
      (dimValues a r c 0).2.2.2.2.2.1]
  rw [hadBody,unaryBank_output,cnt,List.flatMap_map]
  congr 1
  calc
    _ = (List.range (n*2)).flatMap (fun i => putNat ((i%2)*(a+i/2))) := by
      rw [Nat.mul_comm n 2]
      apply flatMap_congr_left
      intro i h
      rw [eval i (List.mem_range.mp h)]
    _ = _ := by
      rw [range_blocks n 2 (by decide) (fun j l => putNat (l*(a+j)))]
      apply flatMap_congr_left
      intro i _
      simp [show List.range 2 = [0,1] by decide,putGate]

private theorem starBody_output (a r c : ℕ) :
    starBody.output (dimensions a r c) =
      Input.ofList (((List.range c).map (fun j =>
        GateCode.fanout (a+r*c+j) ((List.range r).map (fun i => a+c*i+j)))).flatMap putGate) := by
  let t := dimensions a r c
  let F := fun col slot => if slot = 0 then 4 else if slot = 1 then a+r*c+col
    else if slot = 2 then r else a+c*(slot-3)+col
  let b := r+3
  have ev (i : ℕ) (hi : i < c*b) : starField.eval t i = F (i/b) (i%b) := by
    have ln := length_dimensions a r c
    change t.length = _ at ln
    have room : c*b < (t.length+2)^4 := by
      have lower : c*b < (t.length+2)^2 := by
        rw [ln]
        dsimp [b]
        nlinarith [Nat.zero_le (r^2),Nat.zero_le (c^2),Nat.zero_le (a^2)]
      exact lower.trans_le (Nat.pow_le_pow_right (by omega) (by decide))
    obtain ⟨av,rv,_,sv,mv,_,_⟩ := dimValues a r c i
    have col : (.arithAt .div address stride : Query).eval t i = i/b := by
      change address.eval t i / stride.eval t i = _
      rw [address_eval t i (hi.trans room),sv]
    have sl : (.arithAt .mod address stride : Query).eval t i = i%b := by
      change address.eval t i % stride.eval t i = _
      rw [address_eval t i (hi.trans room),sv]
    let before := fun n => Query.arithAt .less (.arithAt .mod address stride) (k n)
    have flag (j : ℕ) (hj : j < 32) :
        (before j).eval t i = if i%b < j then 1 else 0 := by
      change (if (.arithAt .mod address stride : Query).eval t i < (k j).eval t i
        then 1 else 0) = _
      rw [sl,show (k j).eval t i = j from smallConstant_eval _ _ _ hj]
    have flagSmall (j : ℕ) (hj : j < 32) : (before j).eval t i ≤ 1 := by
      rw [flag j hj]; split <;> decide
    rw [starField,choose_eval _ _ _ _ _ (flagSmall 1 (by decide)),
      choose_eval _ _ _ _ _ (flagSmall 2 (by decide)),choose_eval _ _ _ _ _ (flagSmall 3 (by decide)),
      flag 1 (by decide),flag 2 (by decide),flag 3 (by decide)]
    -- Keep the bounded subqueries opaque while substituting their values.
    change (if (if i%b < 1 then 1 else 0 : ℕ) = 1 then (k 4).eval t i else
      if (if i%b < 2 then 1 else 0 : ℕ) = 1 then
        spectator.eval t i + matrixWidth.eval t i + (.arithAt .div address stride : Query).eval t i
      else if (if i%b < 3 then 1 else 0 : ℕ) = 1 then rows.eval t i
      else spectator.eval t i+cols.eval t i*((.arithAt .mod address stride : Query).eval t i -
        (k 3).eval t i)+(.arithAt .div address stride : Query).eval t i) = _
    rw [show (k 4).eval t i = 4 from smallConstant_eval _ _ _ (by decide),av,mv,col,rv,
      (dimValues a r c i).2.2.1,sl,show (k 3).eval t i = 3 from smallConstant_eval _ _ _ (by decide)]
    dsimp [F]
    by_cases z : i%b = 0
    · simp [z]
    by_cases o : i%b = 1
    · simp [o]
    by_cases tw : i%b = 2
    · simp [tw]
    simp [z,o,tw,show ¬ i%b < 1 by omega,show ¬ i%b < 2 by omega,show ¬ i%b < 3 by omega]
  have cnt : (.arithAt .mul cols stride : Query).eval t 0 = c*b := by
    change cols.eval t 0 * stride.eval t 0 = _
    rw [(dimValues a r c 0).2.2.1,(dimValues a r c 0).2.2.2.1]
  rw [starBody,unaryBank_output,cnt,List.flatMap_map]
  congr 1
  calc
    _ = (List.range (c*b)).flatMap (fun i => putNat (F (i/b) (i%b))) := by
      apply flatMap_congr_left
      intro i h
      rw [ev i (List.mem_range.mp h)]
    _ = _ := by
      rw [range_blocks c b (by dsimp [b]; omega) (fun j l => putNat (F j l))]
      apply flatMap_congr_left
      intro j _
      rw [show b = 3+r by dsimp [b]; omega,List.range_add,List.flatMap_append,
        List.flatMap_map,show List.range 3 = [0,1,2] by decide]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,putGate,putList,
        List.length_map,List.length_range,List.flatMap_map,List.append_assoc]
      have tail : (List.range r).flatMap (fun i => putNat (F j (3+i))) =
          (List.range r).flatMap (fun i => putNat (a+c*i+j)) := by
        apply flatMap_congr_left
        intro i _
        simp [F,show ¬3+i=1 by omega,show ¬3+i=2 by omega]
      rw [tail]
      simp [F]

theorem emit_output (a r c : ℕ) :
    emit.output (dimensions a r c) = Input.ofList (schedule a r c).bits := by
  simp only [emit,hadClock,starClock,Transducer.append_output,header_output,
    unaryField_output,hadBody_output,starBody_output]
  simp [Input.append_ofList,schedule,CircuitCode.bits,putList,
    (dimValues a r c 0).2.2.2.2.2.1,(dimValues a r c 0).2.2.1,List.append_assoc]

theorem emit_workspace : ∃ C, ∀ n, emit.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emit.workspaceBits_le⟩

end DepthReduction.Uniform.ShorParityEmit

module

public import DepthReduction.Uniform.ShorIntervalTreeCode
public import DepthReduction.Uniform.ShorIntervalTreeOffsetQuery
public import DepthReduction.Uniform.ShorCountPrepRadixEmit
public import DepthReduction.Uniform.TerminalSeedSerializeBank

/-! # Variable-level native interval tree emission -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalTreeClock

open Circuit CircuitCode ShorIntervalSource ShorCountingReadout
open TerminalSeedSerialize ShorProductCoefficientStream ShorProductExtensionPacking ShorWideCorrectionTape

private def wireFields {A : Type} (N : ℕ → A) (a b t : A) : List (List A) :=
  [[N 0,t,N 3,a,b],
    [N 1,a,N 3,t,b],
    [N 4,b,N 2,a,t],
    [N 2,a,N 2,b,N 2,t],
    [N 1,b,N 3,t,a],
    [N 2,a,N 3,b,t],
    [N 1,t,N 3,a,b],
    [N 1,b,N 3,t,a],
    [N 2,a,N 2,b,N 2,t],
    [N 0,t]]

private def numericFields (a b t k : ℕ) : List ℕ := (wireFields id a b t)[k]?.getD []

private theorem numericFields_length (a b t k : ℕ) : (numericFields a b t k).length ≤ 6 := by
  by_cases fit : k < 10
  · interval_cases k <;> simp [numericFields,wireFields]
  · have eq : (wireFields id a b t)[k]? = none := List.getElem?_eq_none
      (by simpa [wireFields] using Nat.le_of_not_gt fit)
    simp [numericFields,eq]

private theorem numericFields_bits (a b t k : ℕ) :
    (numericFields a b t k).flatMap putNat =
      ((toffoliCode a b t)[k]?.getD []).flatMap putGate := by
  by_cases fit : k < 10
  · interval_cases k <;> simp [numericFields,wireFields,toffoliCode,putGate,putList,List.append_assoc]
  · have eq : (wireFields id a b t)[k]? = none := List.getElem?_eq_none
      (by simpa [wireFields] using Nat.le_of_not_gt fit)
    have eq' : (toffoliCode a b t)[k]? = none := List.getElem?_eq_none
      (by simpa [toffoliCode] using Nat.le_of_not_gt fit)
    simp [numericFields,eq,eq']

private theorem flatRectangle (m n : ℕ) (f : ℕ → List α) :
    (List.range (m*n)).flatMap f =
      (List.range m).flatMap (fun i => (List.range n).flatMap (fun j => f (i*n+j))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,List.range_add,List.flatMap_append,List.flatMap_map,ih,
      List.range_succ,List.flatMap_append]
    simp

private theorem rangeClip (n m : ℕ) (le : n ≤ m) (f : ℕ → List α) :
    (List.range m).flatMap (fun j => if j < n then f j else []) = (List.range n).flatMap f := by
  conv_lhs => rw [show m=n+(m-n) by omega,List.range_add,List.flatMap_append,List.flatMap_map]
  have pre : (List.range n).flatMap (fun j => if j<n then f j else []) = (List.range n).flatMap f := by
    apply List.flatMap_congr
    intro j h
    simp [List.mem_range.mp h]
  have post : (List.range (m-n)).flatMap
      (fun j => if n+j<n then f (n+j) else []) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro j _
    simp
  rw [pre,post,List.append_nil]

private theorem fieldsPad (xs : List ℕ) (le : xs.length ≤ 6) :
    (List.range 6).flatMap (fun f => if f < xs.length then putNat (xs[f]?.getD 0) else []) =
      xs.flatMap putNat := by
  rw [rangeClip xs.length 6 le]
  have v : (List.range xs.length).map (fun j => xs[j]?.getD 0) = xs := by
    apply List.ext_getElem (by simp)
    intro j hj target
    simp [List.getElem?_eq_getElem target]
  conv_rhs => rw [← v,List.flatMap_map]

private def rectSize (w h : ℕ) : ℕ := 1+clauseRows w*2^h*6

private def levelDepth (up : Bool) (h i : ℕ) := if up then i/10 else h-1-i/10
private def levelAbove (up : Bool) (h i : ℕ) := if up then h-1-i/10 else i/10

private theorem shape_of_clock (up : Bool) (h i : ℕ) (step : i/10 < h) :
    levelDepth up h i+1+levelAbove up h i = h := by
  cases up <;> simp [levelAbove,levelDepth] <;> omega

private def clockFields (up : Bool) (w h i g : ℕ) : Option ℕ :=
  let d := levelDepth up h i
  let p := levelAbove up h i
  let k := i%10
  let s := (g-1)/6
  let f := (g-1)%6
  let row := s/2^h
  let j := s%2^h
  if g = 0 then some (clauseRows w * (2^p * siteClockGateCount k))
  else if j < 2^p then
    (numericFields (portAddress w d p row j 0) (portAddress w d p row j 1)
      (portAddress w d p row j 2) k)[f]?
  else none

private theorem clockFields_row (up : Bool) (w h i : ℕ) (clock : i < 10*h) :
    (List.range (rectSize w h)).flatMap
      (fun j => ((clockFields up w h i j).map putNat).getD []) =
      putList putGate (frameClockCode w (levelDepth up h i) (levelAbove up h i) (i%10)) := by
  let d := levelDepth up h i
  let p := levelAbove up h i
  let k := i%10
  let S := 2^h
  have sr : 2^p ≤ S := by
    apply Nat.pow_le_pow_right (by decide)
    cases up <;> dsimp [p,levelAbove] <;> omega
  have hr (r j f : ℕ) (hj : j < S) (hf : f < 6) :
      clockFields up w h i (1+(r*S+j)*6+f) =
        if j < 2^p then (numericFields (portAddress w d p r j 0)
          (portAddress w d p r j 1) (portAddress w d p r j 2) k)[f]? else none := by
    have first : (1+(r*S+j)*6+f-1) = (r*S+j)*6+f := by omega
    have m : ((r*S+j)*6+f)%6 = f := by rw [Nat.mul_comm (r*S+j),Nat.mul_add_mod,Nat.mod_eq_of_lt hf]
    have div : ((r*S+j)*6+f)/6 = r*S+j := by
      rw [Nat.mul_comm (r*S+j),Nat.mul_add_div (by decide),Nat.div_eq_of_lt hf,Nat.add_zero]
    have q : 0 < S := Nat.two_pow_pos _
    have row : (r*S+j)/S = r := by
      rw [Nat.mul_comm r S,Nat.mul_add_div q,Nat.div_eq_of_lt hj,Nat.add_zero]
    have node : (r*S+j)%S = j := by
      rw [Nat.mul_comm r S,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
    simp [clockFields,first,m,div,S,row,node,d,p,k]
  have payload : ((List.range (clauseRows w*S*6)).map (1+·)).flatMap
      (fun j => ((clockFields up w h i j).map putNat).getD []) =
      (frameClockCode w d p k).flatMap putGate := by
    rw [List.flatMap_map,flatRectangle (clauseRows w*S) 6,flatRectangle (clauseRows w) S]
    unfold frameClockCode
    rw [List.flatMap_assoc]
    have finRows : (List.finRange (clauseRows w)).map Fin.val = List.range (clauseRows w) := by
      apply List.ext_getElem (by simp)
      intro j _ _
      simp
    rw [← finRows,List.flatMap_map]
    apply List.flatMap_congr
    intro r _
    have whole : (List.range S).flatMap (fun j =>
        (List.range 6).flatMap (fun f => ((clockFields up w h i (1+((r.val*S+j)*6+f))).map putNat).getD [])) =
        (List.range S).flatMap (fun j => if j<2^p then
          ((toffoliCode (portAddress w d p r.val j 0) (portAddress w d p r.val j 1)
            (portAddress w d p r.val j 2))[k]?.getD []).flatMap putGate else []) := by
      apply List.flatMap_congr
      intro j h
      let xs := numericFields (portAddress w d p r.val j 0) (portAddress w d p r.val j 1)
        (portAddress w d p r.val j 2) k
      by_cases act : j < 2^p
      · rw [ite_eq_left act,← numericFields_bits]
        rw [← fieldsPad xs (numericFields_length _ _ _ _)]
        apply List.flatMap_congr
        intro f hf
        rw [show 1+((r.val*S+j)*6+f)=1+(r.val*S+j)*6+f by omega,
          hr r.val j f (List.mem_range.mp h) (List.mem_range.mp hf),ite_eq_left act]
        by_cases existsField : f < xs.length
        · rw [ite_eq_left existsField]
          change (xs[f]?.map putNat).getD [] = _
          rw [List.getElem?_eq_getElem existsField]
          rfl
        · rw [ite_eq_right existsField]
          change (xs[f]?.map putNat).getD [] = _
          rw [List.getElem?_eq_none (by omega)]
          rfl
      · rw [ite_eq_right act]
        apply List.flatMap_eq_nil_iff.mpr
        intro f hf
        rw [show 1+((r.val*S+j)*6+f)=1+(r.val*S+j)*6+f by omega,
          hr r.val j f (List.mem_range.mp h) (List.mem_range.mp hf),ite_eq_right act]
        rfl
    rw [List.flatMap_assoc]
    change _ = (List.range (2^p)).flatMap _
    rw [whole,rangeClip _ _ sr]
  rw [rectSize,List.range_add,List.flatMap_append]
  change _ ++ ((List.range (clauseRows w*S*6)).map (1+·)).flatMap _ = _
  rw [payload,putList,frameClockCode_gates]
  simp [show List.range 1=[0] from rfl,clockFields,d,p,k]

private def seek (slot : Query) : List Query → Query
  | [] => smallQuery 0
  | q :: qs => chooseQuery (eqQuery slot (smallQuery 0)) q
      (seek (.arithAt .sub slot (smallQuery 1)) qs)

private theorem seek_eval (slot : Query) (qs : List Query) (t : Input) (i : ℕ) :
    (seek slot qs).eval t i =
      (qs[slot.eval t i]?.map (fun q => q.eval t i)).getD 0 := by
  induction qs generalizing slot with
  | nil => simp [seek]
  | cons q qs ih =>
    have bit : (eqQuery slot (smallQuery 0)).eval t i ≤ 1 := by
      rw [eqQuery_eval]
      cases decide (slot.eval t i = (smallQuery 0).eval t i) <;> decide
    rw [seek,chooseQuery_eval _ _ _ _ _ bit,eqQuery_eval,ih]
    cases h : slot.eval t i with
    | zero => simp
    | succ v => simp [h,Query.eval,Arith.eval]

private def N := smallQuery
private def add := Query.arithAt .add
private def sub := Query.arithAt .sub
private def mul := Query.arithAt .mul
private def div := Query.arithAt .div
private def mod := Query.arithAt .mod
private def less := Query.arithAt .less

private def len : Query := .counter ⟨0,0,.set 0 .length⟩
private def side := add len (N 1)
private def rowCount := mul side len
private def twiceLeaves : Query := .reindex rowCountPower (N 0)
private def leaves := div twiceLeaves (N 2)
private def nodesPerRow := sub twiceLeaves (N 1)
private def prefixWidth :=
  add (add (add (mul (N 2) len) (N 1)) (mul rowCount side))
    (add (add rowCount (mul (mul len (N 2)) side)) side)
private def totalWidth := add prefixWidth (mul rowCount nodesPerRow)
private def treeHeight : Query :=
  .reindex (.pullback ShorCRTBankQuery.maximalExponentQuery leaves (blankLength leaves).bitQuery) (N 2)
private def totalClocks := mul (N 10) treeHeight
private def blockWidth := add (N 1) (mul (mul rowCount leaves) (N 6))
private def totalFields := add (N 2) (mul totalClocks blockWidth)
private def fieldStride :=
  add (add totalWidth totalClocks) (add (mul (N 3) (mul rowCount leaves)) (N 8))

private def fieldIndex := packedOffset 0 totalFields.outputDegree
private def rel := sub fieldIndex (N 2)
private def clockIndex := div rel blockWidth
private def tick := mod clockIndex (N 10)
private def clockField := mod rel blockWidth
private def within := sub clockField (N 1)
private def siteIndex := div within (N 6)
private def siteField := mod within (N 6)
private def row := div siteIndex leaves
private def rank := mod siteIndex leaves
private def above (up : Bool) : Query :=
  if up then sub (sub treeHeight (N 1)) (div clockIndex (N 10)) else div clockIndex (N 10)
private def sites (up : Bool) : Query :=
  .reindex (.pullback ShorCountPrepRadix.twoPowAt leaves (blankLength leaves).bitQuery) (above up)

private def port (up : Bool) (k : ℕ) : Query :=
  let index := add (mul (N 3) (add (mul (add leaves (N 2)) (sites up)) rank)) (N k)
  add (add prefixWidth (mul nodesPerRow row))
    (.reindex (.pullback subtreePortAt leaves (blankLength leaves).bitQuery) index)

private def table (up : Bool) := wireFields N (port up 0) (port up 1) (port up 2)
private def gateCount :=
  seek tick ((List.range 10).map (N ∘ siteClockGateCount))

private def live (up : Bool) : Query :=
  chooseQuery (less fieldIndex (N 2)) (N 1)
    (chooseQuery (eqQuery clockField (N 0)) (N 1)
      (mul (less rank (sites up))
        (less siteField (seek tick ((table up).map (N ∘ List.length))))))

private def field (up : Bool) : Query :=
  chooseQuery (eqQuery fieldIndex (N 0)) totalWidth
    (chooseQuery (eqQuery fieldIndex (N 1)) totalClocks
      (chooseQuery (eqQuery clockField (N 0)) (mul rowCount (mul (sites up) gateCount))
        (chooseQuery (less rank (sites up)) (seek tick ((table up).map (seek siteField))) (N 0))))

/-- A rectangle of candidate fields. Only the two circuit header fields,
each clock's gate count, and the live site payload fields are emitted.
The input bits are unused; the input length is the interval word width. -/
@[no_expose] def emitTreeWidth (up : Bool) : Transducer :=
  maskedUnaryBank 0 totalFields fieldStride (live up) (field up)

theorem emitTreeWidth_workspace (up : Bool) :
    ∃ C, ∀ n, (emitTreeWidth up).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitTreeWidth up).workspaceBits_le⟩

private theorem height_eval (t : Input) (i : ℕ) (positive : 0 < t.length) :
    treeHeight.eval t i = height t.length := by
  have L : leaves.eval t 0 = 2^height t.length := by
    simp [leaves,div,twiceLeaves,N,Query.eval,Arith.eval,rowCountPower_eval,height,pow_succ]
  let v := (blankLength leaves).output t
  have len_v : v.length = 2^height t.length := L
  have hpos : 0 < height t.length := Nat.clog_pos (by decide) (by omega)
  have b2 : 2 ≤ v.length := by
    rw [len_v]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hpos
  change ShorCRTBankQuery.maximalExponentQuery.eval v ((N 2).eval t i) = _
  rw [show (N 2).eval t i = 2 from smallQuery_eval _ _ _,
      ShorCRTBankQuery.maximalExponentQuery_eval v 2 le_rfl b2,len_v,
      Nat.log_pow (by decide : 1 < 2)]

private theorem len_eval (t : Input) (i : ℕ) : len.eval t i = t.length := by
  change t.length%(t.length+2)^1 = _
  rw [pow_one,Nat.mod_eq_of_lt (by omega)]

private theorem rowCount_eval (t : Input) (i : ℕ) : rowCount.eval t i = clauseRows t.length := by
  simp [rowCount,side,mul,add,N,Query.eval,Arith.eval,len_eval]

private theorem leaves_eval (t : Input) (i : ℕ) :
    leaves.eval t i = 2^height t.length := by
  simp [leaves,div,twiceLeaves,N,Query.eval,Arith.eval,rowCountPower_eval,height,pow_succ]

private theorem nodesPerRow_eval (t : Input) (i : ℕ) :
    nodesPerRow.eval t i = rowNodes t.length := by
  simp [nodesPerRow,sub,twiceLeaves,N,Query.eval,Arith.eval,rowCountPower_eval,rowNodes,height,← nodes_formula]

private theorem prefixWidth_eval (t : Input) (i : ℕ) :
    prefixWidth.eval t i = scatterWidth t.length+flagWidth t.length := by
  simp only [prefixWidth,rowCount_eval,side,mul,add,N,Query.eval,Arith.eval,len_eval,smallQuery_eval]
  simp only [scatterWidth,flagWidth,railWires,literalWires,gatherWires,gatherRows]
  omega

private theorem totalWidth_eval (t : Input) (i : ℕ) :
    totalWidth.eval t i = frameWidth t.length := by
  simp [totalWidth,prefixWidth_eval,rowCount_eval,nodesPerRow_eval,add,mul,Query.eval,Arith.eval]

private theorem totalClocks_eval (t : Input) (i : ℕ) (positive : 0 < t.length) :
    totalClocks.eval t i = 10*height t.length := by
  simp [totalClocks,mul,N,Query.eval,Arith.eval,height_eval t i positive]

private theorem blockWidth_eval (t : Input) (i : ℕ) :
    blockWidth.eval t i = rectSize t.length (height t.length) := by
  simp [blockWidth,add,mul,N,Query.eval,Arith.eval,leaves_eval,rowCount_eval,rectSize]

private theorem totalFields_eval (t : Input) (i : ℕ) (positive : 0 < t.length) :
    totalFields.eval t i = 2+(10*height t.length)*rectSize t.length (height t.length) := by
  simp [totalFields,add,mul,N,Query.eval,Arith.eval,blockWidth_eval,totalClocks_eval t i positive]

private theorem fi_eval (t : Input) (i : ℕ)
    (bound : i < totalFields.eval t 0) :
    fieldIndex.eval t (addressOf t totalFields.outputDegree 0 i) = i :=
  (packedSplit_eval 0 totalFields.outputDegree t 0 i (by simp)
    (bound.trans (totalFields.eval_lt _ _))).2

private theorem chooseEq (t : Input) (i : ℕ) (a b u v : Query) :
    (chooseQuery (eqQuery a b) u v).eval t i =
      if a.eval t i = b.eval t i then u.eval t i else v.eval t i := by
  have bit : (eqQuery a b).eval t i ≤ 1 := by
    rw [eqQuery_eval]
    cases decide (a.eval t i = b.eval t i) <;> decide
  rw [chooseQuery_eval _ _ _ _ _ bit,eqQuery_eval]
  split <;> simp_all

private theorem less_eval (t : Input) (i : ℕ) (a b : Query) :
    (less a b).eval t i = (decide (a.eval t i < b.eval t i)).toNat := by
  by_cases h : a.eval t i < b.eval t i <;> simp [less,Query.eval,Arith.eval,h]

private theorem chooseLess (t : Input) (i : ℕ) (a b u v : Query) :
    (chooseQuery (less a b) u v).eval t i =
      if a.eval t i < b.eval t i then u.eval t i else v.eval t i := by
  have bit : (less a b).eval t i ≤ 1 := by
    rw [less_eval]
    cases decide (a.eval t i < b.eval t i) <;> decide
  rw [chooseQuery_eval _ _ _ _ _ bit,less_eval]
  split <;> simp_all


private def fieldSpec (up : Bool) (w h f : ℕ) : Option ℕ :=
  if f=0 then some (frameWidth w) else
    if f=1 then some (10*h) else
      clockFields up w h ((f-2)/(rectSize w h)) ((f-2)%(rectSize w h))

private theorem query_fields (up : Bool) (t : Input) (positive : 0 < t.length)
    (f : ℕ) (valid : f < totalFields.eval t 0) :
    let i := addressOf t totalFields.outputDegree 0 f
    (0 < (live up).eval t i) = (fieldSpec up t.length (height t.length) f).isSome ∧
    (field up).eval t i = (fieldSpec up t.length (height t.length) f).getD 0 := by
  let i := addressOf t totalFields.outputDegree 0 f
  let w := t.length
  let h := height w
  let B := 2^h
  let c := (f-2)/rectSize w h
  let g := (f-2)%rectSize w h
  let r := ((g-1)/6)/B
  let j := ((g-1)/6)%B
  let k := c%10
  let d := levelDepth up h c
  let p := levelAbove up h c
  let slot := (g-1)%6
  have atField : fieldIndex.eval t i = f := fi_eval t f valid
  change (0 < (live up).eval t i) = _ ∧ (field up).eval t i = _
  rcases (show f=0 ∨ f=1 ∨ 2 ≤ f by omega) with z | o | after
  · simp [live,field,fieldSpec,chooseEq,chooseLess,atField,z,N,totalWidth_eval]
  · simp [live,field,fieldSpec,chooseEq,chooseLess,atField,o,N,totalClocks_eval _ _ positive]
  have inClocks : c < 10*h := by
    have b : 0 < rectSize w h := by unfold rectSize; omega
    have hi := valid
    rw [totalFields_eval t 0 positive] at hi
    change f < 2 + (10*h)*rectSize w h at hi
    apply (Nat.div_lt_iff_lt_mul b).mpr
    omega
  have bound : c/10 < h := by omega
  have shape : d+1+p=h := by cases up <;> dsimp [d,p,levelDepth,levelAbove] <;> omega
  have kFit : k < 10 := Nat.mod_lt _ (by decide)
  have cEq : clockIndex.eval t i = c := by
    simp [clockIndex,rel,div,sub,N,Query.eval,Arith.eval,atField,blockWidth_eval,c,w,h]
  have gEq : clockField.eval t i = g := by
    simp [clockField,rel,mod,sub,N,Query.eval,Arith.eval,atField,blockWidth_eval,g,w,h]
  have rEq : row.eval t i = r := by
    simp [row,siteIndex,within,div,sub,N,Query.eval,Arith.eval,gEq,leaves_eval,r,B,w,h]
  have jEq : rank.eval t i = j := by
    simp [rank,siteIndex,within,div,mod,sub,N,Query.eval,Arith.eval,gEq,leaves_eval,j,B,w,h]
  have slEq : siteField.eval t i = slot := by
    simp [siteField,within,mod,sub,N,Query.eval,Arith.eval,gEq,slot]
  have kEq : tick.eval t i = k := by simp [tick,mod,N,Query.eval,Arith.eval,cEq,k]
  have pEq : (above up).eval t i = p := by
    cases up <;> simp [above,div,sub,N,Query.eval,Arith.eval,cEq,height_eval t i positive,p,levelAbove,h,w]
  let tape := (blankLength leaves).output t
  have L : tape.length=B := leaves_eval t 0
  have S : (sites up).eval t i = 2^p := by
    change ShorCountPrepRadix.twoPowAt.eval tape ((above up).eval t i) = _
    rw [pEq,ShorCountPrepRadix.twoPowAt_eval]
    have hpow : 2^p ≤ B := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have G : gateCount.eval t i = siteClockGateCount k := by
    rw [gateCount,seek_eval,kEq,List.getElem?_map,
      List.getElem?_eq_getElem (by simpa using kFit),List.getElem_range]
    simp [N,Function.comp_def]
  have afterSpec : fieldSpec up w h f = clockFields up w h c g := by
    simp [fieldSpec,show f ≠ 0 by omega,show f ≠ 1 by omega,c,g]
  change (0 < (live up).eval t i) = (fieldSpec up w h f).isSome ∧ _ = (fieldSpec up w h f).getD 0
  rw [afterSpec]
  by_cases header : g=0
  · simp [live,field,chooseEq,chooseLess,atField,gEq,header,N,mul,Query.eval,Arith.eval,
      show ¬ f<2 from by omega,show f ≠ 0 by omega,show f ≠ 1 by omega,
      rowCount_eval,S,G,clockFields,w,p,k]
  by_cases active : j < 2^p
  · have portEq (x : Fin 3) : (port up x.val).eval t i = portAddress w d p r j x := by
      let pos := portPosition tape (2^p) j x
      have atP : subtreePortAt.eval tape pos = subtreeOffset d p j + localPort d x :=
        subtreePortAt_eval tape d p j x (L.trans (by rw [shape])) active
      have coord : (add (mul (N 3) (add (mul (add leaves (N 2)) (sites up)) rank))
          (N x.val)).eval t i = pos := by
        simp [add,mul,N,Query.eval,Arith.eval,leaves_eval,S,jEq,pos,portPosition,offsetPosition,L,B,h,w]
      simp only [port,add,mul,Query.eval,Arith.eval,prefixWidth_eval,nodesPerRow_eval,rEq]
      change _ + subtreePortAt.eval tape _ = _
      have coordValue := coord
      simp only [add,mul,Query.eval,Arith.eval] at coordValue
      rw [coordValue,atP,portAddress]
      simp [w,Nat.add_assoc]
    let a := portAddress w d p r j 0
    let b := portAddress w d p r j 1
    let u := portAddress w d p r j 2
    let xs := numericFields a b u k
    have ea : (port up 0).eval t i = a := portEq 0
    have eb : (port up 1).eval t i = b := portEq 1
    have ec : (port up 2).eval t i = u := portEq 2
    have mapped : (table up).map (List.map (fun q : Query => q.eval t i)) = wireFields id a b u := by
      simp [table,wireFields,N,ea,eb,ec]
    have hit : k < (table up).length := by simpa [table,wireFields] using kFit
    have selected : ((table up)[k].map (fun q : Query => q.eval t i)) = xs := by
      change _ = (wireFields id a b u)[k]?.getD []
      rw [← mapped,List.getElem?_map,List.getElem?_eq_getElem hit]
      rfl
    have vals : (seek tick ((table up).map (seek siteField))).eval t i = xs[slot]?.getD 0 := by
      rw [seek_eval,kEq,List.getElem?_map,List.getElem?_eq_getElem hit]
      simp only [Option.map_some,Option.getD_some,seek_eval,slEq,← selected,List.getElem?_map]
    have clen : (seek tick ((table up).map (smallQuery ∘ List.length))).eval t i = xs.length := by
      rw [seek_eval,kEq,List.getElem?_map,List.getElem?_eq_getElem hit]
      simp [← selected]
    have ptr : clockFields up w h c g = xs[slot]? := by
      simp [clockFields,header,active,d,p,k,r,j,slot,a,b,u,xs,B]
    have hasSlot : (xs[slot]?.isSome : Prop) = (slot < xs.length) := by simp
    simp [live,field,chooseEq,chooseLess,atField,gEq,header,N,mul,Query.eval,Arith.eval,
      show ¬ f<2 from by omega,show f ≠ 0 by omega,show f ≠ 1 by omega,
      less_eval,jEq,S,active,clen,slEq,vals,ptr,hasSlot]
    by_cases q : slot < xs.length <;> simp [q]
  · simp [live,field,chooseEq,chooseLess,atField,gEq,header,N,mul,less_eval,Query.eval,Arith.eval,
      show ¬ f<2 from by omega,show f ≠ 0 by omega,show f ≠ 1 by omega,
      jEq,S,active,clockFields,j,B,p]

private theorem fieldSpec_bits (up : Bool) (w h : ℕ) :
    (List.range (2+(10*h)*rectSize w h)).flatMap (fun f => ((fieldSpec up w h f).map putNat).getD []) =
      (frameTreeCode up w h).bits := by
  let block := rectSize w h
  have bp : 0 < block := by unfold block rectSize; omega
  rw [List.range_add,List.flatMap_append,List.flatMap_map,flatRectangle (10*h) block]
  have payload :
      (List.range (10*h)).flatMap (fun i => (List.range block).flatMap (fun j =>
        ((fieldSpec up w h (2+(i*block+j))).map putNat).getD [])) =
      (frameTreeCode up w h).clocks.flatMap (putList putGate) := by
    simp only [frameTreeCode,List.flatMap_map]
    apply List.flatMap_congr
    intro i clock
    have clock := List.mem_range.mp clock
    change _ = putList putGate (frameClockCode w (levelDepth up h i) (levelAbove up h i) (i%10))
    rw [← clockFields_row up w h i clock]
    apply List.flatMap_congr
    intro j hj
    have small : j < block := List.mem_range.mp hj
    have I : (2+(i*block+j)-2)/block = i := by
      rw [Nat.add_sub_cancel_left,Nat.mul_comm i block,Nat.mul_add_div bp,
        Nat.div_eq_of_lt small,Nat.add_zero]
    have J : (2+(i*block+j)-2)%block = j := by
      rw [Nat.add_sub_cancel_left,Nat.mul_comm i block,Nat.mul_add_mod,Nat.mod_eq_of_lt small]
    have zero : 2+(i*block+j) ≠ 0 := by omega
    have one : 2+(i*block+j) ≠ 1 := by omega
    simp only [fieldSpec,ite_eq_right zero,ite_eq_right one]
    change (Option.map putNat (clockFields up w h ((2+(i*block+j)-2)/block) ((2+(i*block+j)-2)%block))).getD [] = _
    rw [I,J]
  rw [payload]
  simp [CircuitCode.bits,frameTreeCode,putList,fieldSpec,show List.range 2=[0,1] from rfl,List.append_assoc,toffoliDepth]

private theorem numericFields_bound {a b c k W : ℕ} (aa : a < W) (bb : b < W) (cc : c < W)
    (q : ℕ) (mem : q ∈ numericFields a b c k) : q < W+5 := by
  by_cases fit : k < 10
  · interval_cases k <;> simp [numericFields,wireFields] at mem <;> omega
  · have eq : (wireFields id a b c)[k]? = none := List.getElem?_eq_none
      (by simpa [wireFields] using Nat.le_of_not_gt fit)
    simp [numericFields,eq] at mem

private theorem fieldSpec_bound (up : Bool) (w h f : ℕ)
    (fit : nodes h = rowNodes w) (range : f < 2+(10*h)*rectSize w h)
    (active : (fieldSpec up w h f).isSome) :
    (fieldSpec up w h f).getD 0 < frameWidth w+10*h+(3*(clauseRows w*2^h)+8) := by
  rcases (show f=0 ∨ f=1 ∨ 2≤f by omega) with rfl | rfl | rest
  · simp [fieldSpec]; omega
  · simp [fieldSpec]; omega
  let block := rectSize w h
  let i := (f-2)/block
  let g := (f-2)%block
  let p := levelAbove up h i
  let d := levelDepth up h i
  let k := i%10
  let B := 2^h
  have bp : 0 < block := by unfold block rectSize; omega
  have iph : i < 10*h := by
    change (f-2)/block < 10*h
    change f < 2+(10*h)*block at range
    exact (Nat.div_lt_iff_lt_mul bp).mpr (by omega)
  have step : i/10 < h :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by simpa [Nat.mul_comm] using iph)
  have dp : d+1+p=h := shape_of_clock up h i step
  have ph : p ≤ h := by omega
  have sp : 2^p ≤ B := Nat.pow_le_pow_right (by decide) ph
  have count : siteClockGateCount k ≤ 3 := by
    have kk : k < 10 := Nat.mod_lt _ (by decide)
    interval_cases k <;> decide
  have header : clauseRows w*(2^p*siteClockGateCount k) ≤ 3*(clauseRows w*B) := by
    calc
      _ ≤ clauseRows w * (B*3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul sp count)
      _ = _ := by ring
  have forms : fieldSpec up w h f = clockFields up w h i g := by
    simp [fieldSpec,show f ≠ 0 by omega,show f ≠ 1 by omega,i,g,block]
  rw [forms] at active ⊢
  by_cases hg : g = 0
  · rw [clockFields,ite_eq_left hg]
    change clauseRows w*(2^p*siteClockGateCount k) < frameWidth w+10*h+(3*(clauseRows w*B)+8)
    exact header.trans_lt (by omega)
  · let s := (g-1)/6
    let j := s%B
    let row := s/B
    have rowFit : row < clauseRows w := by
      have gb : g < block := Nat.mod_lt _ bp
      have ss : s < clauseRows w*B := by change _ < 1+clauseRows w*B*6 at gb; dsimp [s]; omega
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr ss
    let r : Fin (clauseRows w) := ⟨row,rowFit⟩
    have jSmall : j < 2^p := by
      by_contra inact
      simp [clockFields,hg,p,B,s,j,inact] at active
    let a := portAddress w d p row j 0
    let b := portAddress w d p row j 1
    let c := portAddress w d p row j 2
    let vals := numericFields a b c k
    have q : clockFields up w h i g = vals[(g-1)%6]? := by
      simp [clockFields,hg,p,B,s,j,jSmall,a,b,c,vals,d,row,k]
    have v : vals[(g-1)%6]?.isSome := q ▸ active
    have vf : (g-1)%6 < vals.length := by
      by_contra no
      rw [List.getElem?_eq_none (by omega : vals.length ≤ (g-1)%6)] at v
      cases v
    have room (l : Fin 3) : portAddress w d p row j l < frameWidth w := by
      rw [← framePort_address w d p (dp.symm ▸ fit) r j l]
      exact Fin.isLt _
    rw [q,List.getElem?_eq_getElem vf]
    have le := numericFields_bound (room 0) (room 1) (room 2) _ (List.getElem_mem vf)
    simp only [Option.getD_some]
    omega

theorem emitTreeWidth_output (up : Bool) (t : Input) (positive : 0 < t.length) :
    (emitTreeWidth up).output t = Input.ofList (frameTreeCode up t.length (height t.length)).bits := by
  let w := t.length
  let h := height w
  have stride (i : ℕ) : fieldStride.eval t i = frameWidth w + 10*h + (3*(clauseRows w*2^h)+8) := by
    simp [fieldStride,add,mul,N,Query.eval,Arith.eval,totalWidth_eval,
      totalClocks_eval t i positive,rowCount_eval,leaves_eval,w,h]
  have small (i : ℕ) (inside : i < totalFields.eval t 0)
      (valid : 0 < (live up).eval t (addressOf t totalFields.outputDegree 0 i)) :
      (field up).eval t (addressOf t totalFields.outputDegree 0 i) < fieldStride.eval t 0 := by
    have eq := query_fields up t positive i inside
    rw [eq.1] at valid
    rw [eq.2,stride]
    exact fieldSpec_bound up w h i rfl (by simpa [w,h,totalFields_eval t 0 positive] using inside) valid
  rw [emitTreeWidth]
  have indexed (m : Transducer) : indexedOutput 0 m t 0 = m.output t := by
    simp only [indexedOutput,Transducer.output,Query.requestAddress,Nat.zero_mod,Nat.zero_mul,Nat.zero_add]
  rw [← indexed]
  rw [maskedUnaryBank_output _ _ _ _ _ _ _ (by simp) (by rw [stride]; omega) small]
  rw [← fieldSpec_bits up w h, ← totalFields_eval t 0 positive]
  apply congrArg Input.ofList
  apply List.flatMap_congr
  intro f has
  have eq := query_fields up t positive f (List.mem_range.mp has)
  cases item : fieldSpec up w h f with
  | none =>
    have absent : ¬ 0 < (live up).eval t (addressOf t totalFields.outputDegree 0 f) := by
      intro present
      have fact := eq.1.mp present
      change (fieldSpec up w h f).isSome = true at fact
      simp [item] at fact
    simp [absent]
  | some n =>
    have present : 0 < (live up).eval t (addressOf t totalFields.outputDegree 0 f) := by
      apply eq.1.mpr
      change (fieldSpec up w h f).isSome = true
      simp [item]
    have datum := eq.2
    change (field up).eval t (addressOf t totalFields.outputDegree 0 f) = (fieldSpec up w h f).getD 0 at datum
    simp [present,datum,item]

open ShorUniform

/-- Source-driven tree pass on the existing interval frame. The source
supplies only the modulus and dimensions already used by literal loading. -/
@[no_expose] def emitTreePass (up : Bool) : Transducer :=
  (emitTreeWidth up).comp (blankLength paddedModulus.lengthQuery)

theorem emitTreePass_output (up : Bool) (src : Source) :
    let w := src.paddedWidth
    (emitTreePass up).output src.tape =
      Input.ofList (encode (frameTreeProgram up w (height w) rfl)).bits := by
  let w := src.paddedWidth
  let localTape := (blankLength paddedModulus.lengthQuery).output src.tape
  have wpos : 0 < w := by unfold w Source.paddedWidth; omega
  have len : localTape.length = w := by
    have h := congrArg Input.length (paddedModulus_output src)
    change paddedModulus.lengthQuery.eval src.tape 0 = _ at h
    rw [ShorRemainderRows.wordInput_length,List.length_nil,Nat.add_zero] at h
    exact h
  change (emitTreePass up).output src.tape = _
  rw [emitTreePass,Transducer.comp_output]
  change (emitTreeWidth up).output localTape = _
  rw [emitTreeWidth_output up localTape (len.symm ▸ wpos),len,
    frameTreeCode_encode _ _ _ rfl wpos]

theorem emitTreePass_read (up : Bool) (src : Source) :
    let w := src.paddedWidth
    read ((emitTreePass up).output src.tape).toList =
      some ⟨frameWidth w,frameTreeProgram up w (height w) rfl⟩ := by
  rw [emitTreePass_output,Input.toList_ofList,read_encode_bits]

theorem emitTreePass_workspace (up : Bool) :
    ∃ C, ∀ n, (emitTreePass up).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitTreePass up).workspaceBits_le⟩

end DepthReduction.Uniform.ShorIntervalTreeClock

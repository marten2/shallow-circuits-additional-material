module

public import DepthReduction.Uniform.TerminalMergeSecondShiftPermutation
public import DepthReduction.Uniform.TerminalOrdinaryRetirementBanks

/-! # Products of two addressed retirement banks -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank CircuitCode CounterEmission Manuscript TerminalMergeBanks TerminalNamedCut TerminalNameFlatten
  TerminalOrdinaryElimination TerminalSeedSerialize TerminalSerializedChain
  ShorProductCoefficientStream ShorProductExtensionPacking ShorWideStream ShorProductCandidateTape

noncomputable section

private theorem productAddressFit (t : Input) {k d r j : ℕ}
    (room : r < (t.length+2)^k) (fit : j < (t.length+2)^d) :
    addressOf t d r j < (t.length+2)^(k+d) := by
  simpa only [addressOf,Query.requestAddress,Nat.mod_eq_of_lt room] using
    Query.requestAddress_lt (degree := k) (request := r) fit

private def recordStrideAt (m : Transducer) : Query :=
  packAddress m.lengthQuery.outputDegree (smallQuery 1) (smallQuery 0)

private def recordsLength (count : Query) (m : Transducer) : Query :=
  .arithAt .mul count (recordStrideAt m)

private def recordCoordinates (k : ℕ) (count : Query) (m : Transducer) : Query × Query :=
  let q := packedOffset k (recordsLength count m).outputDegree
  (.arithAt .div q (recordStrideAt m), .arithAt .mod q (recordStrideAt m))

private def recordRequest (k : ℕ) (count : Query) (m : Transducer) : Query :=
  packAddress count.outputDegree (packedRequest k (recordsLength count m).outputDegree)
    (recordCoordinates k count m).1

private def recordKeep (k : ℕ) (count : Query) (m : Transducer) : Query :=
  lessQuery (recordCoordinates k count m).2 (.reindex m.lengthQuery (recordRequest k count m))

private def recordBit (k : ℕ) (count : Query) (m : Transducer) : Query :=
  .reindex m.bitQuery (packAddress m.lengthQuery.outputDegree
    (recordRequest k count m) (recordCoordinates k count m).2)

/-- Concatenate the counted terms within one input-selected bank. Each
term is recomputed at its packed source address. -/
@[no_expose] def indexedVariableBank (k : ℕ) (count : Query) (m : Transducer) : Transducer :=
  indexedJoin k (indexedUnaryValue k count)
    (indexedCompact k (recordsLength count m) (recordKeep k count m) (recordBit k count m))

private theorem rangePrefix (k n : ℕ) (h : k ≤ n) :
    (List.range n).filter (fun j => decide (j < k)) = List.range k := by
  conv_lhs => rw [show n = k+(n-k) by omega,List.range_add,List.filter_append]
  rw [List.filter_eq_self.mpr (fun j hj => decide_eq_true (List.mem_range.mp hj)),List.filter_map]
  suffices (List.range (n-k)).filter ((fun j => decide (j < k)) ∘ (k+·)) = [] by simp [this]
  exact List.filter_eq_nil_iff.mpr (by simp)

private theorem compactRecords (n s : ℕ) (positive : 0 < s) (bs : ℕ → List Bool)
    (fits : ∀ j < n, (bs j).length ≤ s) :
    (((List.range (n*s)).filter (fun p => decide (p%s < (bs (p/s)).length))).map
      (fun p => (bs (p/s))[p%s]?.getD false)) = (List.range n).flatMap bs := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,List.range_add,List.filter_append,List.map_append,List.range_succ,
      List.flatMap_append,ih (fun j hj => fits j (by omega))]
    congr 1
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.filter_map,List.map_map]
    have route (j : ℕ) (hj : j < s) :
        (n*s+j)/s = n ∧ (n*s+j)%s = j := by
      rw [Nat.mul_comm,Nat.add_comm (s*n),Nat.add_mul_div_left _ _ positive,
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj,Nat.div_eq_of_lt hj,Nat.zero_add]
      exact ⟨rfl,rfl⟩
    rw [show (List.range s).filter ((fun p => decide (p%s < (bs (p/s)).length)) ∘ (n*s+·)) =
        (List.range s).filter (fun j => decide (j < (bs n).length)) by
      apply List.filter_congr
      intro j hj
      simp [route j (List.mem_range.mp hj)]]
    have room := fits n (by omega)
    rw [rangePrefix _ _ room]
    calc
      _ = (List.range (bs n).length).map (fun j => (bs n)[j]?.getD false) := by
        apply List.map_congr_left
        intro j hj
        simp [route j ((List.mem_range.mp hj).trans_le room)]
      _ = bs n := by
        apply List.ext_getElem (by simp)
        intro j h₁ h₂
        simp [List.getElem?_eq_getElem h₂]

theorem indexedVariableBank_output (k : ℕ) (count : Query) (m : Transducer) (t : Input)
    (r : ℕ) (room : r < (t.length+2)^k) :
    indexedOutput k (indexedVariableBank k count m) t r =
      Input.ofList (putNat (count.eval t r) ++ (List.range (count.eval t r)).flatMap
        (fun j => (indexedOutput (k+count.outputDegree) m t
          (addressOf t count.outputDegree r j)).toList)) := by
  let len := recordsLength count m
  let mask := recordKeep k count m
  let value := recordBit k count m
  let n := count.eval t r
  let s := (t.length+2)^m.lengthQuery.outputDegree
  let row := fun j => addressOf t count.outputDegree r j
  let bs := fun j => (indexedOutput (k+count.outputDegree) m t (row j)).toList
  let tape := indexedOutput k ⟨len,mask⟩ t r
  have posS : 0 < s := Nat.pow_pos (by omega)
  have size : len.eval t r = n*s := by
    change n*(recordStrideAt m).eval t r = _
    simp [recordStrideAt,packAddress_eval,addressOf,s]
  have lenTape : tape.length = n*s := by
    change len.eval t (r % (t.length+2)^k) = n*s
    rw [Nat.mod_eq_of_lt room,size]
  have rowFit (p : ℕ) (hp : p < n*s) : p/s < n := (Nat.div_lt_iff_lt_mul posS).mpr hp
  have requestFit (j : ℕ) (hj : j < n) : row j < (t.length+2)^(k+count.outputDegree) :=
    productAddressFit t room (hj.trans (count.eval_lt t r))
  have bytesLen (j : ℕ) (hj : j < n) : (bs j).length = m.lengthQuery.eval t (row j) := by
    simp [bs,Input.toList,indexedOutput,Nat.mod_eq_of_lt (requestFit j hj)]
  have coords (p : ℕ) (hp : p < n*s) :
      (recordRequest k count m).eval t (addressOf t len.outputDegree r p) = row (p/s) ∧
      (recordCoordinates k count m).2.eval t (addressOf t len.outputDegree r p) = p%s := by
    have cap : p < (t.length+2)^len.outputDegree := hp.trans (size ▸ len.eval_lt t r)
    obtain ⟨a,b⟩ := packedSplit_eval k len.outputDegree t r p room cap
    simp only [len] at a b
    have stride (i : ℕ) : (recordStrideAt m).eval t i = s := by
      simp [recordStrideAt,packAddress_eval,addressOf,s]
    simp only [recordRequest,packAddress_eval,recordCoordinates,Query.eval,Arith.eval,len,a,b,stride,row,and_self]
  have keep (p : ℕ) (hp : p ∈ List.range (n*s)) :
      tape.read p = decide (p%s < (bs (p/s)).length) := by
    have good := List.mem_range.mp hp
    rw [Input.read,dite_eq_left (lenTape ▸ good)]
    change (mask.eval t (Query.requestAddress k len.outputDegree t.length r p)).testBit 0 = _
    rw [show Query.requestAddress k len.outputDegree t.length r p = addressOf t len.outputDegree r p by
      simp [Query.requestAddress,addressOf,Nat.mod_eq_of_lt room]]
    have ⟨req,off⟩ := coords p good
    dsimp only [mask,recordKeep]
    rw [lessQuery_eval,off,Query.eval,req,bytesLen (p/s) (rowFit p good)]
    cases decide (p%s < m.lengthQuery.eval t (row (p/s))) <;> rfl
  have payload (p : ℕ)
      (hp : p ∈ (List.range (n*s)).filter (fun p => decide (p%s < (bs (p/s)).length))) :
      (value.eval t (addressOf t len.outputDegree r p)).testBit 0 =
        (bs (p/s))[p%s]?.getD false := by
    obtain ⟨h0,h1⟩ := List.mem_filter.mp hp
    have extent := List.mem_range.mp h0
    have rowValid := requestFit _ (rowFit p extent)
    have h : p%s < (bs (p/s)).length := of_decide_eq_true h1
    have ⟨req,off⟩ := coords p extent
    change (m.bitQuery.eval t ((packAddress m.lengthQuery.outputDegree (recordRequest k count m)
      (recordCoordinates k count m).2).eval t (addressOf t len.outputDegree r p))).testBit 0 = _
    rw [packAddress_eval,req,off,List.getElem?_eq_getElem h,Option.getD_some]
    simp only [bs,Input.toList,List.getElem_ofFn,indexedOutput,Query.requestAddress,
      Nat.mod_eq_of_lt rowValid,addressOf,Fin.val_cast]
  rw [indexedVariableBank,indexedJoin_output _ _ _ _ _ room,indexedUnaryValue_output _ _ _ _ room,
    indexedCompact_output _ _ _ _ _ _ room]
  change (Input.ofList (putNat n)).append
    (Input.ofList ((selected tape tape.length).map
      (fun p => (value.eval t (addressOf t len.outputDegree r p)).testBit 0))) = _
  rw [Input.append_ofList,selected,lenTape,List.filter_congr keep,List.map_congr_left payload,
    compactRecords n s posS bs (fun j hj => by
      rw [bytesLen j hj]
      exact (m.lengthQuery.eval_lt t _).le)]

private def lookupRecordField (k : ℕ) (bank : Transducer) (idx field : Query) : Query :=
  .reindex (.pullbackIndexed k idx.outputDegree field bank.lengthQuery bank.bitQuery)
    (packAddress idx.outputDegree (positionQuery k) idx)

private theorem lookupRecordField_eval (k : ℕ) (bank : Transducer) (idx field : Query)
    (t : Input) (r : ℕ) (room : r < (t.length+2)^k) :
    (lookupRecordField k bank idx field).eval t r =
      field.eval (indexedOutput k bank t r) (idx.eval t r) := by
  let d := idx.outputDegree
  let a := addressOf t d r (idx.eval t r)
  have fit : idx.eval t r < (t.length+2)^d := idx.eval_lt t r
  have addr : a < (t.length+2)^(k+d) := productAddressFit t room fit
  have pack : Query.requestAddress k d t.length r (idx.eval t r) = a := by
    simp [a,addressOf,Query.requestAddress,Nat.mod_eq_of_lt room]
  obtain ⟨request,offset⟩ := Query.requestAddress_decode (degree := k) (request := r) fit
  rw [pack,Nat.mod_eq_of_lt room] at request
  rw [pack] at offset
  have query : (positionQuery k).eval t r = r := by
    change r % (t.length+2)^(k+1) = r
    exact Nat.mod_eq_of_lt (room.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
  change (Query.pullbackIndexed k d field bank.lengthQuery bank.bitQuery).eval t
      ((packAddress d (positionQuery k) idx).eval t r) = _
  rw [packAddress_eval,query]
  change (Query.pullbackIndexed k d field bank.lengthQuery bank.bitQuery).eval t a = _
  rw [Query.eval,Nat.mod_eq_of_lt addr,request,offset]
  dsimp only [indexedOutput]
  rw [Nat.mod_eq_of_lt room]

/-- Read one self-delimiting term from a virtual bank at a source-derived
index, without retaining its bytes. -/
@[no_expose] def indexedVirtualTerm (k : ℕ) (bank : Transducer) (idx : Query) : Transducer :=
  indexedWindow k bank (lookupRecordField k bank idx (TerminalMergeBanks.recordStart 1 TerminalNamedCut.walkTerm))
    (lookupRecordField k bank idx (TerminalMergeBanks.recordSize 1 TerminalNamedCut.walkTerm))

theorem indexedVirtualTerm_output (k : ℕ) (bank : Transducer) (idx : Query)
    (t : Input) (r j : ℕ) (rows : List (List ℕ)) (room : r < (t.length+2)^k)
    (source : indexedOutput k bank t r = Input.ofList (putBank rows))
    (which : idx.eval t r = j) (valid : j < rows.length) :
    indexedOutput k (indexedVirtualTerm k bank idx) t r = Input.ofList (putTerm rows[j]) := by
  let pre := putNat rows.length ++ (rows.take j).flatMap putTerm
  let mid := putTerm rows[j]
  let post := (rows.drop (j+1)).flatMap putTerm
  let s := Input.ofList (putBank rows)
  have jRoom : j < (s.length+2)^1 := by
    have length : s.length = rows.length+1+(rows.flatMap putTerm).length := by
      simp [s,Input.ofList,putBank,putList,putNat]
      omega
    simp only [Nat.pow_one]
    omega
  have ⟨size,start⟩ := recordMetadata_eval putTerm TerminalNamedCut.walkTerm walkTerm_scans rows 1 j s rfl jRoom
  simp only [List.getElem?_eq_getElem valid,Option.map_some,Option.getD_some] at size
  have base : s = Input.ofList (pre ++ (mid ++ post)) := by
    have split : rows = rows.take j ++ rows[j] :: rows.drop (j+1) := by
      have h := List.take_append_drop j rows
      rw [List.drop_eq_getElem_cons valid] at h
      exact h.symm
    have body : rows.flatMap putTerm = (rows.take j).flatMap putTerm ++ (mid ++ post) := by
      conv_lhs => rw [split]
      simp only [List.flatMap_append,List.flatMap_cons,mid,post]
    simp only [s,putBank,putList,pre,body,List.append_assoc]
  rw [indexedVirtualTerm,indexedWindow_output _ _ _ _ _ _ room,
    lookupRecordField_eval _ _ _ _ _ _ room,lookupRecordField_eval _ _ _ _ _ _ room,which,source,
    size,start valid]
  change (⟨mid.length, fun j => s.read (pre.length+j.val)⟩ : Input) = Input.ofList mid
  refine Input.eq_of_read (s := ⟨mid.length, fun j => s.read (pre.length+j.val)⟩)
    (t := Input.ofList mid) rfl ?_
  intro i
  by_cases h : i < mid.length
  · rw [Input.read,dite_eq_left h]
    change s.read (pre.length+i) = (Input.ofList mid).read i
    rw [base,read_append_span pre (mid++post) _ (by omega)
      (by simp only [List.length_append]; omega),Nat.add_sub_cancel_left,read_append_left mid post i h]
  · have no : ¬ i < (Input.ofList mid).length := h
    rw [Input.read,dite_eq_right h,Input.read,dite_eq_right no]

private def bankProductCount (k : ℕ) (left right : Transducer) : Query :=
  .arithAt .mul (indexedTermCount k left) (indexedTermCount k right)

private def bankProductTerm (k : ℕ) (left right : Transducer) : Transducer :=
  let d := (bankProductCount k left right).outputDegree
  let req := packedRequest k d
  let offset := packedOffset k d
  let width := Query.reindex (indexedTermCount k right) req
  let i := Query.arithAt .div offset width
  let j := Query.arithAt .mod offset width
  let l := indexedVirtualTerm (k+d) (reindexTape (k+d) left req) i
  let r := indexedVirtualTerm (k+d) (reindexTape (k+d) right req) j
  indexedTermAppend (k+d) l r

/-- Multiply two already counted banks in occurrence order. The requests
select the original banks, while quotient and remainder pick a term
from each. An empty bank produces an empty product. -/
@[no_expose] def indexedBankProduct (k : ℕ) (left right : Transducer) : Transducer :=
  indexedVariableBank k (bankProductCount k left right) (bankProductTerm k left right)

private theorem bankHeader_eval (k : ℕ) (m : Transducer) (t : Input) (r : ℕ)
    (rows : List (List ℕ)) (output : indexedOutput k m t r = Input.ofList (putBank rows)) :
    (indexedTermCount k m).eval t r = rows.length := by
  change logicalWidthQuery.eval (indexedOutput k m t r) 0 = _
  rw [output]
  exact unaryHeader_eval rows.length (rows.flatMap putTerm)

private theorem bankProductCount_eval (k : ℕ) (left right : Transducer) (t : Input) (r : ℕ)
    (ls rs : List (List ℕ))
    (leftOut : indexedOutput k left t r = Input.ofList (putBank ls))
    (rightOut : indexedOutput k right t r = Input.ofList (putBank rs)) :
    (bankProductCount k left right).eval t r = ls.length*rs.length := by
  change (indexedTermCount k left).eval t r*(indexedTermCount k right).eval t r = _
  rw [bankHeader_eval k left t r ls leftOut,bankHeader_eval k right t r rs rightOut]

private theorem bankProductTerm_output (k : ℕ) (left right : Transducer) (t : Input) (r p : ℕ)
    (room : r < (t.length+2)^k) (ls rs : List (List ℕ)) (inside : p < ls.length*rs.length)
    (leftOut : indexedOutput k left t r = Input.ofList (putBank ls))
    (rightOut : indexedOutput k right t r = Input.ofList (putBank rs)) :
    indexedOutput (k+(bankProductCount k left right).outputDegree) (bankProductTerm k left right) t
      (addressOf t (bankProductCount k left right).outputDegree r p) =
      Input.ofList (putTerm ((ls[p/rs.length]?.getD []) ++ (rs[p%rs.length]?.getD []))) := by
  let d := (bankProductCount k left right).outputDegree
  let addr := addressOf t d r p
  let req := packedRequest k d
  let off := packedOffset k d
  let width := Query.reindex (indexedTermCount k right) req
  let i := Query.arithAt .div off width
  let j := Query.arithAt .mod off width
  have pos : 0 < rs.length := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at inside
  have iFit : p/rs.length < ls.length := (Nat.div_lt_iff_lt_mul pos).mpr inside
  have jFit : p%rs.length < rs.length := Nat.mod_lt p pos
  have pFit : p < (t.length+2)^d := inside.trans
    ((bankProductCount_eval k left right t r ls rs leftOut rightOut) ▸ (bankProductCount k left right).eval_lt t r)
  have fit : addr < (t.length+2)^(k+d) := productAddressFit t room pFit
  have ⟨request,offset⟩ := packedSplit_eval k d t r p room pFit
  have widthEq : width.eval t addr = rs.length := by
    change (indexedTermCount k right).eval t (req.eval t addr) = rs.length
    rw [request,bankHeader_eval k right t r rs rightOut]
  have iEq : i.eval t addr = p/rs.length := by
    change off.eval t addr / width.eval t addr = _
    rw [offset,widthEq]
  have jEq : j.eval t addr = p%rs.length := by
    change off.eval t addr % width.eval t addr = _
    rw [offset,widthEq]
  have l := indexedVirtualTerm_output (k+d) (reindexTape (k+d) left req) i t addr _ ls
    fit ((reindexTape_output _ _ _ _ _ _ _ fit room request).trans leftOut) iEq iFit
  have rr := indexedVirtualTerm_output (k+d) (reindexTape (k+d) right req) j t addr _ rs
    fit ((reindexTape_output _ _ _ _ _ _ _ fit room request).trans rightOut) jEq jFit
  rw [List.getElem?_eq_getElem iFit,List.getElem?_eq_getElem jFit,Option.getD_some,Option.getD_some]
  exact indexedTermAppend_output _ _ _ _ _ fit _ _ l rr

private theorem productRange (n m : ℕ) :
    List.range (n*m) =
      (List.range n).flatMap fun i => (List.range m).map (fun j => i*m+j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,← ih,Nat.succ_mul,List.range_add]

private theorem rangeLookup (xs : List (List ℕ)) :
    (List.range xs.length).map (fun j => xs[j]?.getD []) = xs := by
  apply List.ext_getElem (by simp)
  intro j hj hj'
  simp only [List.getElem_map,List.getElem_range,List.getElem?_eq_getElem hj',Option.getD_some]

theorem indexedBankProduct_output (k : ℕ) (left right : Transducer) (t : Input) (r : ℕ)
    (room : r < (t.length+2)^k) (ls rs : List (List ℕ))
    (leftOut : indexedOutput k left t r = Input.ofList (putBank ls))
    (rightOut : indexedOutput k right t r = Input.ofList (putBank rs)) :
    indexedOutput k (indexedBankProduct k left right) t r = Input.ofList (putBank (Bank.mul ls rs)) := by
  rw [indexedBankProduct,indexedVariableBank_output _ _ _ _ _ room,
    bankProductCount_eval _ _ _ _ _ _ _ leftOut rightOut]
  have cards : ∀ a : List (List ℕ), (Bank.mul a rs).length = a.length*rs.length := by
    intro a
    induction a with
    | nil => simp [Bank.mul]
    | cons hd tl ih =>
      change ((rs.map (hd ++ ·)) ++ Bank.mul tl rs).length = _
      simp [ih,Nat.succ_mul,Nat.add_comm]
  unfold putBank putList
  rw [cards ls]
  apply congrArg Input.ofList
  apply congrArg (putNat (ls.length*rs.length) ++ ·)
  unfold Bank.mul
  have bytes (p : ℕ) (inside : p ∈ List.range (ls.length*rs.length)) :
      (indexedOutput (k+(bankProductCount k left right).outputDegree) (bankProductTerm k left right) t
        (addressOf t (bankProductCount k left right).outputDegree r p)).toList =
        putTerm (ls[p/rs.length]?.getD [] ++ rs[p%rs.length]?.getD []) := by
    rw [bankProductTerm_output _ _ _ _ _ _ room ls rs (List.mem_range.mp inside) leftOut rightOut,
      Input.toList_ofList]
  rw [List.flatMap_congr bytes,productRange,List.flatMap_assoc]
  conv_rhs => rw [← rangeLookup ls]
  simp only [List.flatMap_map,List.flatMap_assoc]
  apply List.flatMap_congr
  intro i hi
  by_cases empty : rs = []
  · simp [empty]
  · have positive : 0 < rs.length := List.length_pos_iff.mpr empty
    have route (j : ℕ) (hj : j < rs.length) :
        (i*rs.length+j)/rs.length = i ∧ (i*rs.length+j)%rs.length = j := by
      rw [Nat.mul_comm,Nat.add_comm (rs.length*i),Nat.add_mul_div_left _ _ positive,
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj,Nat.div_eq_of_lt hj,Nat.zero_add]
      exact ⟨rfl,rfl⟩
    conv_rhs => rw [← rangeLookup rs]
    simp only [List.flatMap_map]
    apply List.flatMap_congr
    intro j hj
    rw [(route j (List.mem_range.mp hj)).1,(route j (List.mem_range.mp hj)).2]

end

end DepthReduction.Uniform.TerminalMergeSchedule

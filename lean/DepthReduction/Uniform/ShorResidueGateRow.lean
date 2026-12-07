module

public import DepthReduction.Uniform.ShorCountTreeGateFields
public import DepthReduction.Uniform.TerminalSeedSerializeGrid
public import DepthReduction.Uniform.ShorWideCorrectionTape
public import DepthReduction.Uniform.ShorProductReciprocalRows

/-! # Emit an ordered residue-bank clock from fixed gate-field queries -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open CircuitCode ShorCountTree TerminalSeedSerialize TerminalOrigins
open ShorWideCorrectionTape ShorProductCoefficientStream ShorProductExtensionPacking ShorProductReciprocalRows

private def mul := Query.arithAt .mul
private def div := Query.arithAt .div
private def mod := Query.arithAt .mod

private def candidates (count columns : Query) := mul count columns

private def gateRank (count columns : Query) : Query :=
  div (packedOffset 0 (candidates count columns).outputDegree) columns

private def fieldRank (count columns : Query) : Query :=
  mod (packedOffset 0 (candidates count columns).outputDegree) columns

/-- Gate count, field stride and payload are fixed arithmetic queries
on the source tape. A rectangle is scanned without storing any row. -/
@[no_expose] def emitGateRow (count columns stride : Query)
    (len : Query → Query) (value : Query → Query → Query) : Transducer :=
  let g := gateRank count columns
  let f := fieldRank count columns
  (emitUnary count).append (maskedUnaryBank 0 (candidates count columns) stride
    (lessQuery f (len g)) (value g f))

private theorem range_blocks (m n : ℕ) :
    List.range (m*n) = (List.range m).flatMap (fun i => (List.range n).map (i*n+·)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,List.range_add,ih,List.range_succ,List.flatMap_append]
    simp

private theorem block_digits (n q j : ℕ) (hj : j < n) :
    (q*n+j)/n = q ∧ (q*n+j)%n = j := by
  rw [Nat.mul_comm q n,Nat.add_comm,Nat.add_mul_div_left _ _ (by omega : 0 < n),
    Nat.div_eq_of_lt hj,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]
  exact ⟨rfl,rfl⟩

private theorem indices (count columns : Query) (t : Input) (m n g f : ℕ)
    (hc : count.eval t 0 = m) (hn : ∀ i, columns.eval t i = n)
    (hg : g < m) (hf : f < n) :
    let a := addressOf t (candidates count columns).outputDegree 0 (g*n+f)
    (gateRank count columns).eval t a = g ∧ (fieldRank count columns).eval t a = f := by
  have bound : g*n+f < m*n := calc
    _ < (g+1)*n := by rw [Nat.succ_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ hg
  have candidate : (candidates count columns).eval t 0 = m*n := by
    change count.eval t 0 * columns.eval t 0 = _
    rw [hc,hn]
  have fit : g*n+f < (t.length+2)^(candidates count columns).outputDegree :=
    bound.trans (candidate ▸ (candidates count columns).eval_lt t 0)
  have offset := (packedSplit_eval 0 (candidates count columns).outputDegree t 0 (g*n+f) (by simp) fit).2
  simp only [gateRank,fieldRank,div,mod,Query.eval,Arith.eval,hn,offset]
  exact block_digits n g f hf

private theorem prefix_bytes (xs : List ℕ) (n : ℕ) (fit : xs.length ≤ n) :
    (List.range n).flatMap (fun j => if h : j < xs.length then putNat xs[j] else []) =
      xs.flatMap putNat := by
  rw [show n = xs.length + (n-xs.length) by omega,List.range_add,List.flatMap_append]
  have init : ((List.range xs.length).flatMap
      (fun j => if h : j < xs.length then putNat xs[j] else [])) = xs.flatMap putNat := by
    rw [← List.map_coe_finRange_eq_range]
    simp only [List.flatMap_map,Function.comp_def,Fin.isLt,dite_true]
    conv_rhs => rw [← List.ofFn_getElem (xs := xs),List.ofFn_eq_map,List.flatMap_map]
  have final : ((List.range (n-xs.length)).map (xs.length+·)).flatMap
      (fun j => if h : j < xs.length then putNat xs[j] else []) = [] := by
    rw [List.flatMap_map]
    exact List.flatMap_eq_nil_iff.mpr (fun k _ => dite_eq_right (by omega))
  rw [init,final,List.append_nil]

theorem emitGateRow_output_bounded (count columns stride : Query)
    (len : Query → Query) (value : Query → Query → Query) (t : Input)
    (row : List GateCode) (n : ℕ)
    (hc : count.eval t 0 = row.length) (hn : ∀ i, columns.eval t i = n)
    (pos : 0 < stride.eval t 0)
    (room : ∀ g ∈ row, (nativeGateFields g).length ≤ n)
    (small : ∀ g ∈ row, ∀ f ∈ nativeGateFields g, f < stride.eval t 0)
    (lengths : ∀ (j : Fin row.length) (g : Query) (i : ℕ),
      g.eval t i = j.val → (len g).eval t i = (nativeGateFields row[j.val]).length)
    (fields : ∀ (j : Fin row.length) (k : Fin (nativeGateFields row[j.val]).length)
      (g f : Query) (i : ℕ), i < (t.length+2)^(Query.arithAt .mul count columns).outputDegree →
      g.eval t i = j.val → f.eval t i = k.val →
      (value g f).eval t i = (nativeGateFields row[j.val])[k.val]) :
    (emitGateRow count columns stride len value).output t = Input.ofList (putList putGate row) := by
  let total := candidates count columns
  let g := gateRank count columns
  let f := fieldRank count columns
  let addr := addressOf t total.outputDegree 0
  have candidate : total.eval t 0 = row.length*n := by
    change count.eval t 0 * columns.eval t 0 = _
    rw [hc,hn]
  have bounded (p : ℕ) (hp : p < row.length*n) :
      addr p < (t.length+2)^(Query.arithAt .mul count columns).outputDegree := by
    have cap := hp.trans (candidate ▸ total.eval_lt t 0)
    simpa [addr,addressOf,total,candidates,mul,Query.outputDegree] using cap
  have localSpec (j k : ℕ) (hj : j < row.length) (hk : k < n) :
      let a := addr (j*n+k)
      (if 0 < (lessQuery f (len g)).eval t a then putNat ((value g f).eval t a) else []) =
        if h : k < (nativeGateFields row[j]).length then putNat (nativeGateFields row[j])[k] else [] := by
    let a := addr (j*n+k)
    obtain ⟨eg,ef⟩ := indices count columns t row.length n j k hc hn hj hk
    have el := lengths ⟨j,hj⟩ g a eg
    change (ite (0 < (lessQuery f (len g)).eval t a) _ _) = _
    rw [lessQuery_eval,ef,el]
    by_cases h : k < (nativeGateFields row[j]).length
    · have valueEq : (value g f).eval t a = (nativeGateFields row[j])[k] :=
        fields ⟨j,hj⟩ ⟨k,h⟩ g f a
          (bounded _ ((show j*n+k < (j+1)*n by rw [Nat.succ_mul]; omega).trans_le
            (Nat.mul_le_mul_right _ hj))) eg ef
      simp [h,show (value g f).eval t (addr (j*n+k)) = _ from valueEq]
    · simp [h]
  have valueBound (p : ℕ) (hp : p < total.eval t 0)
      (live : 0 < (lessQuery f (len g)).eval t (addr p)) :
      (value g f).eval t (addr p) < stride.eval t 0 := by
    rw [candidate] at hp
    have nz : 0 < n := by by_contra! h; simp [show n=0 by omega] at hp
    have hj : p/n < row.length := (Nat.div_lt_iff_lt_mul nz).mpr hp
    have hk : p%n < n := Nat.mod_lt _ nz
    have split : p/n*n+p%n = p := by rw [Nat.mul_comm (p/n),Nat.add_comm]; exact Nat.mod_add_div p n
    obtain ⟨eg,ef⟩ := indices count columns t row.length n (p/n) (p%n) hc hn hj hk
    change g.eval t (addr (p/n*n+p%n)) = p/n at eg
    change f.eval t (addr (p/n*n+p%n)) = p%n at ef
    rw [split] at eg ef
    rw [lessQuery_eval,ef,lengths ⟨p/n,hj⟩ g (addr p) eg] at live
    have h : p%n < (nativeGateFields row[p/n]).length := by
      by_contra opposite
      simp [opposite] at live
    rw [fields ⟨p/n,hj⟩ ⟨p%n,h⟩ g f (addr p) (bounded _ hp) eg ef]
    exact small _ (List.getElem_mem hj) _ (List.getElem_mem h)
  have atZero : indexedOutput 0 (maskedUnaryBank 0 total stride (lessQuery f (len g)) (value g f)) t 0 =
      (maskedUnaryBank 0 total stride (lessQuery f (len g)) (value g f)).output t := by
    simp only [indexedOutput,Transducer.output,Query.requestAddress,Nat.zero_mod,Nat.zero_mul,Nat.zero_add]
  rw [emitGateRow,Transducer.append_output,emitUnary_output,hc]
  change Input.append (Input.ofList (putNat row.length)) ((maskedUnaryBank 0 total stride
    (lessQuery f (len g)) (value g f)).output t) = _
  rw [← atZero,maskedUnaryBank_output _ _ _ _ _ _ _ (by simp) pos valueBound,candidate,Input.append_ofList]
  apply congrArg Input.ofList
  unfold putList
  congr 1
  rw [range_blocks,List.flatMap_assoc]
  simp only [List.flatMap_map,Function.comp_def]
  rw [← List.map_coe_finRange_eq_range (n := row.length)]
  simp only [List.flatMap_map]
  have fixed (j : Fin row.length) :
      ((List.range n).flatMap (fun k => if 0 < (lessQuery f (len g)).eval t (addr (j.val*n+k))
        then putNat ((value g f).eval t (addr (j.val*n+k))) else [])) = putGate row[j.val] := by
    rw [← nativeGateFields_bytes,← prefix_bytes _ n (room _ (List.getElem_mem j.isLt))]
    exact List.flatMap_congr (fun k hk => localSpec j.val k j.isLt (List.mem_range.mp hk))
  rw [List.flatMap_congr (fun j _ => fixed j)]
  conv_rhs => rw [← List.ofFn_getElem (xs := row),List.ofFn_eq_map,List.flatMap_map]

/-- Compatibility form for fields with correctness at every address. -/
theorem emitGateRow_output (count columns stride : Query)
    (len : Query → Query) (value : Query → Query → Query) (t : Input)
    (row : List GateCode) (n : ℕ)
    (hc : count.eval t 0 = row.length) (hn : ∀ i, columns.eval t i = n)
    (pos : 0 < stride.eval t 0)
    (room : ∀ g ∈ row, (nativeGateFields g).length ≤ n)
    (small : ∀ g ∈ row, ∀ f ∈ nativeGateFields g, f < stride.eval t 0)
    (lengths : ∀ (j : Fin row.length) (g : Query) (i : ℕ),
      g.eval t i = j.val → (len g).eval t i = (nativeGateFields row[j.val]).length)
    (fields : ∀ (j : Fin row.length) (k : Fin (nativeGateFields row[j.val]).length)
      (g f : Query) (i : ℕ), g.eval t i = j.val → f.eval t i = k.val →
      (value g f).eval t i = (nativeGateFields row[j.val])[k.val]) :
    (emitGateRow count columns stride len value).output t = Input.ofList (putList putGate row) :=
  emitGateRow_output_bounded count columns stride len value t row n hc hn pos room small lengths
    (fun j k g f i _ => fields j k g f i)


/-- Stream a selected row. The row address is available to each lookup, and
the inner gate and field addresses refer to that row alone. -/
@[no_expose] def emitIndexedGateRow (degree : ℕ) (count columns stride : Query)
    (len : Query → Query → Query) (value : Query → Query → Query → Query) : Transducer :=
  let d := (candidates count columns).outputDegree
  let row := packedRequest degree d
  let column := .reindex columns row
  let g := div (packedOffset degree d) column
  let f := mod (packedOffset degree d) column
  indexedAppend degree (indexedUnary degree count) (maskedUnaryBank degree (candidates count columns) stride
    (lessQuery f (len row g)) (value row g f))

private theorem indexed_indices (degree : ℕ) (count columns : Query) (t : Input) (r m n g f : ℕ)
    (request : r < (t.length+2)^degree) (hc : count.eval t r = m) (hn : columns.eval t r = n)
    (hg : g < m) (hf : f < n) :
    let d := (candidates count columns).outputDegree
    let row := packedRequest degree d
    let column := Query.reindex columns row
    let a := addressOf t d r (g*n+f)
    row.eval t a = r ∧ (div (packedOffset degree d) column).eval t a = g ∧
      (mod (packedOffset degree d) column).eval t a = f := by
  have bound : g*n+f < m*n := calc
    _ < (g+1)*n := by rw [Nat.succ_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ hg
  have candidate : (candidates count columns).eval t r = m*n := by
    change count.eval t r * columns.eval t r = _
    rw [hc,hn]
  have fit : g*n+f < (t.length+2)^(candidates count columns).outputDegree :=
    bound.trans (candidate ▸ (candidates count columns).eval_lt t r)
  obtain ⟨index,offset⟩ := packedSplit_eval degree (candidates count columns).outputDegree t r (g*n+f) request fit
  simp only [div,mod,Query.eval,Arith.eval,hn,index,offset]
  exact ⟨True.intro,block_digits n g f hf⟩

theorem emitIndexedGateRow_output (degree : ℕ) (count columns stride : Query)
    (len : Query → Query → Query) (value : Query → Query → Query → Query) (t : Input)
    (r : ℕ) (request : r < (t.length+2)^degree) (row : List GateCode) (n : ℕ)
    (hc : count.eval t r = row.length) (hn : columns.eval t r = n)
    (pos : 0 < stride.eval t r)
    (room : ∀ g ∈ row, (nativeGateFields g).length ≤ n)
    (small : ∀ g ∈ row, ∀ f ∈ nativeGateFields g, f < stride.eval t r)
    (lengths : ∀ (j : Fin row.length) (rowQ g : Query) (i : ℕ),
      rowQ.eval t i = r → g.eval t i = j.val → (len rowQ g).eval t i = (nativeGateFields row[j.val]).length)
    (fields : ∀ (j : Fin row.length) (k : Fin (nativeGateFields row[j.val]).length)
      (rowQ g f : Query) (i : ℕ), i < (t.length+2)^(degree+(Query.arithAt .mul count columns).outputDegree) →
      rowQ.eval t i = r → g.eval t i = j.val → f.eval t i = k.val →
      (value rowQ g f).eval t i = (nativeGateFields row[j.val])[k.val]) :
    indexedOutput degree (emitIndexedGateRow degree count columns stride len value) t r = Input.ofList (putList putGate row) := by
  let total := candidates count columns
  let rowQ := packedRequest degree total.outputDegree
  let column := Query.reindex columns rowQ
  let g := div (packedOffset degree total.outputDegree) column
  let f := mod (packedOffset degree total.outputDegree) column
  let addr := addressOf t total.outputDegree r
  have candidate : total.eval t r = row.length*n := by
    change count.eval t r * columns.eval t r = _
    rw [hc,hn]
  have bounded (p : ℕ) (hp : p < row.length*n) :
      addr p < (t.length+2)^(degree+(Query.arithAt .mul count columns).outputDegree) := by
    have cap := hp.trans (candidate ▸ total.eval_lt t r)
    change addr p < (t.length+2)^(degree+total.outputDegree)
    simpa [addr,addressOf,Query.requestAddress,Nat.mod_eq_of_lt request] using
      (Query.requestAddress_lt (degree := degree) (request := r) cap)
  have localSpec (j k : ℕ) (hj : j < row.length) (hk : k < n) :
      let a := addr (j*n+k)
      (if 0 < (lessQuery f (len rowQ g)).eval t a then putNat ((value rowQ g f).eval t a) else []) =
        if h : k < (nativeGateFields row[j]).length then putNat (nativeGateFields row[j])[k] else [] := by
    let a := addr (j*n+k)
    obtain ⟨er,eg,ef⟩ := indexed_indices degree count columns t r row.length n j k request hc hn hj hk
    have el := lengths ⟨j,hj⟩ rowQ g a er eg
    change (ite (0 < (lessQuery f (len rowQ g)).eval t a) _ _) = _
    rw [lessQuery_eval,ef,el]
    by_cases h : k < (nativeGateFields row[j]).length
    · have valueEq : (value rowQ g f).eval t a = (nativeGateFields row[j])[k] :=
        fields ⟨j,hj⟩ ⟨k,h⟩ rowQ g f a
          (bounded _ ((show j*n+k < (j+1)*n by rw [Nat.succ_mul]; omega).trans_le
            (Nat.mul_le_mul_right _ hj))) er eg ef
      simp [h,show (value rowQ g f).eval t (addr (j*n+k)) = _ from valueEq]
    · simp [h]
  have valueBound (p : ℕ) (hp : p < total.eval t r)
      (live : 0 < (lessQuery f (len rowQ g)).eval t (addr p)) :
      (value rowQ g f).eval t (addr p) < stride.eval t r := by
    rw [candidate] at hp
    have nz : 0 < n := by by_contra! h; simp [show n=0 by omega] at hp
    have hj : p/n < row.length := (Nat.div_lt_iff_lt_mul nz).mpr hp
    have hk : p%n < n := Nat.mod_lt _ nz
    have split : p/n*n+p%n = p := by rw [Nat.mul_comm (p/n),Nat.add_comm]; exact Nat.mod_add_div p n
    obtain ⟨er,eg,ef⟩ := indexed_indices degree count columns t r row.length n (p/n) (p%n) request hc hn hj hk
    change rowQ.eval t (addr (p/n*n+p%n)) = r at er
    change g.eval t (addr (p/n*n+p%n)) = p/n at eg
    change f.eval t (addr (p/n*n+p%n)) = p%n at ef
    rw [split] at er eg ef
    rw [lessQuery_eval,ef,lengths ⟨p/n,hj⟩ rowQ g (addr p) er eg] at live
    have h : p%n < (nativeGateFields row[p/n]).length := by
      by_contra opposite
      simp [opposite] at live
    rw [fields ⟨p/n,hj⟩ ⟨p%n,h⟩ rowQ g f (addr p) (bounded _ hp) er eg ef]
    exact small _ (List.getElem_mem hj) _ (List.getElem_mem h)
  rw [emitIndexedGateRow,indexedAppend_output _ _ _ _ _ request,indexedUnary_output _ _ _ _ request,hc]
  change Input.append (Input.ofList (putNat row.length)) (indexedOutput degree (maskedUnaryBank degree total stride
    (lessQuery f (len rowQ g)) (value rowQ g f)) t r) = _
  rw [maskedUnaryBank_output _ _ _ _ _ _ _ request pos valueBound,candidate,Input.append_ofList]
  apply congrArg Input.ofList
  unfold putList
  congr 1
  rw [range_blocks,List.flatMap_assoc]
  simp only [List.flatMap_map,Function.comp_def]
  rw [← List.map_coe_finRange_eq_range (n := row.length)]
  simp only [List.flatMap_map]
  have fixed (j : Fin row.length) :
      ((List.range n).flatMap (fun k => if 0 < (lessQuery f (len rowQ g)).eval t (addr (j.val*n+k))
        then putNat ((value rowQ g f).eval t (addr (j.val*n+k))) else [])) = putGate row[j.val] := by
    rw [← nativeGateFields_bytes,← prefix_bytes _ n (room _ (List.getElem_mem j.isLt))]
    exact List.flatMap_congr (fun k hk => localSpec j.val k j.isLt (List.mem_range.mp hk))
  rw [List.flatMap_congr (fun j _ => fixed j)]
  conv_rhs => rw [← List.ofFn_getElem (xs := row),List.ofFn_eq_map,List.flatMap_map]

theorem emitGateRow_workspace (count columns stride : Query)
    (len : Query → Query) (value : Query → Query → Query) :
    ∃ C, ∀ n, (emitGateRow count columns stride len value).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitGateRow count columns stride len value).workspaceBits_le⟩

end DepthReduction.Uniform.ShorResidueSource

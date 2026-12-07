module

public import DepthReduction.Uniform.ShorResidueNodeBounds
public import DepthReduction.Uniform.ShorResidueGateRow

/-! # Exact indexed leaf clocks in the original source layout -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open Circuit CircuitCode ShorCountTree ShorUniform Exact.ShorModExp
open TerminalSeedSerialize TerminalOrigins SerializedScan ShorProductExtensionPacking

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

noncomputable section

private def add := Query.arithAt .add
private def sub := Query.arithAt .sub
private def mul := Query.arithAt .mul
private def div := Query.arithAt .div
private def mod := Query.arithAt .mod
private def k := smallQuery

/-- The only literal program is the fixed one-leaf schedule. -/
def leafCodeSpec (up : Bool) : CircuitCode :=
  encode ((if up then emittedCountUp 0 else emittedCountDown 0).map (Layer.rename (numbering 0).toEmbedding))

private def seek (idx : Query) : List Query → Query
  | [] => k 0
  | q :: qs => chooseQuery (lessQuery idx (k 1)) q (seek (sub idx (k 1)) qs)

private theorem seek_eval (idx : Query) (qs : List Query) (t : Input) (i j : ℕ)
    (hi : idx.eval t i = j) (hj : j < qs.length) :
    (seek idx qs).eval t i = qs[j].eval t i := by
  induction qs generalizing idx j with
  | nil => simp at hj
  | cons q qs ih =>
    have bit : (lessQuery idx (k 1)).eval t i ≤ 1 := by rw [lessQuery_eval]; exact Bool.toNat_le _
    cases j with
    | zero =>
      rw [seek,chooseQuery_eval _ _ _ _ _ bit,lessQuery_eval,hi,show (k 1).eval t i = 1 from smallQuery_eval ..]
      rfl
    | succ j =>
      have lt : j < qs.length := Nat.lt_of_succ_lt_succ hj
      have ep : (sub idx (k 1)).eval t i = j := by simp [sub,k,Query.eval,Arith.eval,hi]
      rw [seek,chooseQuery_eval _ _ _ _ _ bit,lessQuery_eval,hi,show (k 1).eval t i = 1 from smallQuery_eval ..,
        ite_eq_right (by simp)]
      exact ih _ j ep lt

private def clockSize (up : Bool) (tick : Query) : Query :=
  seek tick ((leafCodeSpec up).clocks.map (k ∘ List.length))

private def fieldCount (up : Bool) (tick slot : Query) : Query :=
  seek tick ((leafCodeSpec up).clocks.map (fun row => seek slot (row.map fun gate =>
    k (nativeGateFields gate).length)))

private def fieldValue (up : Bool) (tick slot field : Query) : Query :=
  seek tick ((leafCodeSpec up).clocks.map (fun row => seek slot (row.map fun gate =>
    seek field ((nativeGateFields gate).map k))))

private theorem clockSize_eval (up : Bool) (tick : Query) (t : Input) (i : ℕ)
    (r : Fin (leafCodeSpec up).clocks.length) (hr : tick.eval t i = r.val) :
    (clockSize up tick).eval t i = (leafCodeSpec up).clocks[r.val].length := by
  unfold clockSize
  rw [seek_eval _ _ _ _ _ hr (by simpa using r.isLt)]
  simp [k]

private theorem fieldCount_eval (up : Bool) (tick slot : Query) (t : Input) (i : ℕ)
    (r : Fin (leafCodeSpec up).clocks.length) (s : Fin (leafCodeSpec up).clocks[r.val].length)
    (hr : tick.eval t i = r.val) (hs : slot.eval t i = s.val) :
    (fieldCount up tick slot).eval t i = (nativeGateFields (leafCodeSpec up).clocks[r.val][s.val]).length := by
  unfold fieldCount
  rw [seek_eval _ _ _ _ _ hr (by simpa using r.isLt),List.getElem_map]
  rw [seek_eval _ _ _ _ _ hs (by simpa using s.isLt),List.getElem_map]
  exact smallQuery_eval ..

private theorem fieldValue_eval (up : Bool) (tick slot field : Query) (t : Input) (i : ℕ)
    (r : Fin (leafCodeSpec up).clocks.length) (s : Fin (leafCodeSpec up).clocks[r.val].length)
    (f : Fin (nativeGateFields (leafCodeSpec up).clocks[r.val][s.val]).length)
    (hr : tick.eval t i = r.val) (hs : slot.eval t i = s.val) (hf : field.eval t i = f.val) :
    (fieldValue up tick slot field).eval t i = (nativeGateFields (leafCodeSpec up).clocks[r.val][s.val])[f.val] := by
  unfold fieldValue
  rw [seek_eval _ _ _ _ _ hr (by simpa using r.isLt),List.getElem_map]
  rw [seek_eval _ _ _ _ _ hs (by simpa using s.isLt),List.getElem_map]
  rw [seek_eval _ _ _ _ _ hf (by simpa using f.isLt),List.getElem_map]
  exact smallQuery_eval ..

def leafBankAddress (src : Source) (site rank wire : ℕ) : ℕ :=
  siteBankAddress src site (src.exponentWidth+lookupColumns src+(subtreeBase 0 (siteHeight src) rank+wire))

private def leafWire (site rank wire : Query) : Query :=
  sourceSiteBankAddress site (add (add factorCount sourceBankColumns)
    (add (sub (sourcePaddedLeafAt rank) (k (inputIndex 0 0))) wire))

private theorem leafWire_eval (src : Source) (site rank wire : Query) (i : ℕ)
    (room : rank.eval src.tape i < size (siteHeight src)) :
    (leafWire site rank wire).eval src.tape i =
      leafBankAddress src (site.eval src.tape i) (rank.eval src.tape i) (wire.eval src.tape i) := by
  rw [leafWire,sourceSiteBankAddress_eval]
  change siteBankAddress src _ (factorCount.eval src.tape i+sourceBankColumns.eval src.tape i+
    ((sourcePaddedLeafAt rank).eval src.tape i-(k (inputIndex 0 0)).eval src.tape i+wire.eval src.tape i)) = _
  rw [factorCount_eval,sourceBankColumns_eval,sourcePaddedLeafAt_eval _ _ _ room,
    show (k (inputIndex 0 0)).eval src.tape i = inputIndex 0 0 from smallQuery_eval ..]
  have bound : rank.eval src.tape i < 2^siteHeight src := by simpa [size_pow] using room
  have b := subtreeBase_from_leaf 0 (siteHeight src) (rank.eval src.tape i) bound
  simp only [Nat.pow_zero,Nat.mul_one,Nat.zero_add] at b
  rw [← b,Nat.add_sub_cancel]
  rfl

/-- The arithmetic leaf coordinate is the original subtree placement. -/
def leafTreePort (height rank : ℕ) : Wires 0 ↪ Wires height :=
  (subtreePort 0 height rank).trans (Equiv.cast (congrArg Wires (Nat.zero_add height))).toEmbedding

theorem leafBankAddress_typed (src : Source) (site : SiteIndex src) (rank : ℕ)
    (q : Fin (physicalWidth 0)) :
    leafBankAddress src site.val rank q.val =
      (residueBankNumbering src (bankPlace src ⟨site,siteTreePorts src
        (leafTreePort (siteHeight src) rank ((numbering 0).symm q))⟩)).val := by
  rw [siteBankAddress_number]
  change leafBankAddress src site.val rank q.val = siteBankAddress src site.val
    (src.exponentWidth+lookupColumns src+
      (numbering (siteHeight src) (leafTreePort (siteHeight src) rank ((numbering 0).symm q))).val)
  have noCast := numbering_cast (0+siteHeight src) (siteHeight src) (Nat.zero_add _)
    (subtreePort 0 (siteHeight src) rank ((numbering 0).symm q))
  change (numbering (siteHeight src) (leafTreePort (siteHeight src) rank ((numbering 0).symm q))).val = _ at noCast
  rw [noCast,numbering_subtreePort,Equiv.apply_symm_apply]
  rfl

private def slots (up : Bool) (tick : Query) :=
  mul (mul sourceBankSites sourcePaddedLeaves) (clockSize up tick)
private def siteRank (up : Bool) (tick g : Query) := div (div g (clockSize up tick)) sourcePaddedLeaves
private def leafRank (up : Bool) (tick g : Query) := mod (div g (clockSize up tick)) sourcePaddedLeaves
private def localRank (up : Bool) (tick g : Query) := mod g (clockSize up tick)
private def leafColumns (up : Bool) := k (leafCodeSpec up).bits.length
private def leafStride (up : Bool) := add (add sourceResidueBankWidth (leafColumns up)) (k 1)

private def leafLen (up : Bool) (tick row g : Query) : Query :=
  let clock := Query.reindex tick row
  fieldCount up clock (localRank up clock g)

private def leafValue (up : Bool) (tick row g f : Query) : Query :=
  let clock := Query.reindex tick row
  let slot := localRank up clock g
  let tag := fieldValue up clock slot (k 0)
  let a := fieldValue up clock slot f
  placedField tag f a (leafWire (siteRank up clock g) (leafRank up clock g) a)

@[no_expose] def emitLeafLevelIndexed (degree : ℕ) (up : Bool) (tick : Query) : Transducer :=
  emitIndexedGateRow degree (slots up tick) (leafColumns up) (leafStride up)
    (leafLen up tick) (leafValue up tick)

def placedLeafRows (src : Source) (up : Bool) (r : Fin (leafCodeSpec up).clocks.length) : List GateCode :=
  let clock := (leafCodeSpec up).clocks[r.val]
  let w := clock.length
  let n := size (siteHeight src)
  (List.range (oddBankSize src.crtBound*n*w)).map (fun i =>
    (clock[i%w]?.getD (.H 0)).mapWires (leafBankAddress src (i/w/n) (i/w%n)))

private theorem leafEntry (src : Source) (up : Bool) (r : Fin (leafCodeSpec up).clocks.length)
    (i : Fin (placedLeafRows src up r).length) :
    let row := (leafCodeSpec up).clocks[r.val]
    let n := size (siteHeight src)
    ∃ g : Fin row.length, g.val = i.val%row.length ∧
      (placedLeafRows src up r)[i.val] = row[g.val].mapWires (leafBankAddress src (i.val/row.length/n) (i.val/row.length%n)) := by
  let row := (leafCodeSpec up).clocks[r.val]
  have positive : 0 < row.length := by
    by_contra! h
    have e : 0 < (placedLeafRows src up r).length := Nat.zero_lt_of_lt i.isLt
    simp [placedLeafRows,show (leafCodeSpec up).clocks[r.val].length = 0 by exact Nat.eq_zero_of_le_zero h] at e
  let g : Fin row.length := ⟨i.val%row.length,Nat.mod_lt _ positive⟩
  refine ⟨g,rfl,?_⟩
  simp only [placedLeafRows,List.getElem_map,List.getElem_range]
  rw [List.getElem?_eq_getElem g.isLt,Option.getD_some]

private theorem leafRawIsEncoded (up : Bool) (r : Fin (leafCodeSpec up).clocks.length)
    (u : Fin (leafCodeSpec up).clocks[r.val].length) :
    ∃ g : Gate (Fin (physicalWidth 0)), (leafCodeSpec up).clocks[r.val][u.val] = GateCode.encode g := by
  have membership := List.getElem_mem r.isLt
  change _ ∈ List.map (fun l : Layer (Fin (physicalWidth 0)) => l.gates.map GateCode.encode) _ at membership
  obtain ⟨layer,_,shape⟩ := List.mem_map.mp membership
  have g : (leafCodeSpec up).clocks[r.val][u.val] ∈ layer.gates.map GateCode.encode :=
    shape.symm ▸ List.getElem_mem u.isLt
  obtain ⟨gate,_,eq⟩ := List.mem_map.mp g
  exact ⟨gate,eq.symm⟩

private theorem leafFieldFit (src : Source) (up : Bool) (r : Fin (leafCodeSpec up).clocks.length) :
    ∀ gate ∈ placedLeafRows src up r, ∀ a ∈ nativeGateFields gate,
      a < residueNumberedWidth src+(leafCodeSpec up).bits.length+1 := by
  intro gate hg a ha
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hg
  obtain ⟨u,_,e⟩ := leafEntry src up r ⟨i,hi⟩
  let row := (leafCodeSpec up).clocks[r.val]
  let n := size (siteHeight src)
  let addr := leafBankAddress src (i/row.length/n) (i/row.length%n)
  change (placedLeafRows src up r)[i] = row[u.val].mapWires addr at e
  rw [e] at ha
  obtain ⟨j,hj,ret⟩ := List.getElem_of_mem ha
  rw [nodeGateFields_length_map] at hj
  rw [← ret,nodeGateFields_map _ _ _ hj]
  split
  · rename_i wire
    obtain ⟨g,eg⟩ := leafRawIsEncoded up r u
    have fit : (nativeGateFields row[u.val])[j] < physicalWidth 0 := by
      have gf := encodedNodeWire_fit g j (by
        have h : j < (nativeGateFields row[u.val]).length := hj
        rwa [eg] at h) (by rwa [← eg])
      have shape := getElem_congr (congrArg nativeGateFields eg) (i := j) (j := j) rfl hj
      rwa [shape]
    have index : i < oddBankSize src.crtBound*n*row.length := by
      simpa [placedLeafRows,row,n] using hi
    have positive : 0 < row.length := Nat.zero_lt_of_lt u.isLt
    let site : SiteIndex src := ⟨i/row.length/n,
      (Nat.div_lt_iff_lt_mul (by change 0 < size (siteHeight src); rw [size_pow]; positivity)).mpr ((Nat.div_lt_iff_lt_mul positive).mpr index)⟩
    have physical := Fin.isLt (residueBankNumbering src (bankPlace src ⟨site,
      siteTreePorts src (leafTreePort (siteHeight src) (i/row.length%n)
        ((numbering 0).symm ⟨(nativeGateFields row[u.val])[j],fit⟩))⟩))
    rw [← leafBankAddress_typed] at physical
    change addr (nativeGateFields row[u.val])[j] < _ at physical
    omega
  · have fit := nodeRawField_le (leafCodeSpec up) r u ⟨j,hj⟩
    change (nativeGateFields row[u.val])[j] < (leafCodeSpec up).bits.length at fit
    omega

theorem emitLeafLevelIndexed_output (src : Source) (degree : ℕ) (up : Bool) (tick : Query) (r0 : ℕ)
    (fit : r0 < (src.tape.length+2)^degree) (r : Fin (leafCodeSpec up).clocks.length)
    (hr : tick.eval src.tape r0 = r.val) :
    indexedOutput degree (emitLeafLevelIndexed degree up tick) src.tape r0 =
      Input.ofList (putList putGate (placedLeafRows src up r)) := by
  let c := leafCodeSpec up
  let row := c.clocks[r.val]
  let n := size (siteHeight src)
  let w := row.length
  let out := placedLeafRows src up r
  have count : (slots up tick).eval src.tape r0 = out.length := by
    change sourceBankSites.eval src.tape r0*sourcePaddedLeaves.eval src.tape r0*
      (clockSize up tick).eval src.tape r0 = _
    rw [sourceBankSites_eval,sourcePaddedLeaves_eval,clockSize_eval _ _ _ _ _ hr]
    simp [out,placedLeafRows]
  have stream : (leafStride up).eval src.tape r0 = residueNumberedWidth src+c.bits.length+1 := by
    simp [leafStride,leafColumns,add,k,Query.eval,Arith.eval,smallQuery_eval,residueNumberedWidth_eval,c]
  have axis (x g : Query) (i j : ℕ) (hx : x.eval src.tape i = r.val) (hg : g.eval src.tape i = j) :
      (siteRank up x g).eval src.tape i = j/w/n ∧
      (leafRank up x g).eval src.tape i = j/w%n ∧
      (localRank up x g).eval src.tape i = j%w := by
    have cs : (clockSize up x).eval src.tape i = w := clockSize_eval _ _ _ _ _ hx
    simp [siteRank,leafRank,localRank,div,mod,Query.eval,Arith.eval,cs,hg,sourcePaddedLeaves_eval,n]
  unfold emitLeafLevelIndexed
  apply emitIndexedGateRow_output _ _ _ _ _ _ _ _ fit out c.bits.length count
    (smallQuery_eval ..) (by rw [stream]; omega)
  · intro g hg
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hg
    obtain ⟨u,_,e⟩ := leafEntry src up r ⟨j,hj⟩
    rw [e,nodeGateFields_length_map]
    exact nodeFieldsCount_le c r u
  · intro g hg f hf
    rw [stream]
    exact leafFieldFit _ _ _ _ hg _ hf
  · intro j rowQ g i hh eg
    let x := Query.reindex tick rowQ
    have hx : x.eval src.tape i = r.val := by change tick.eval src.tape (rowQ.eval src.tape i) = _; rwa [hh]
    obtain ⟨u,hu,e⟩ := leafEntry src up r j
    rw [e,nodeGateFields_length_map]
    exact fieldCount_eval up x _ _ _ r u hx ((axis _ _ _ _ hx eg).2.2.trans hu.symm)
  · intro j f rowQ g y i _ hrow eg ef
    let x := Query.reindex tick rowQ
    have hx : x.eval src.tape i = r.val := by change tick.eval src.tape (rowQ.eval src.tape i) = _; rwa [hrow]
    obtain ⟨u,hu,e⟩ := leafEntry src up r j
    obtain ⟨es,el,eu⟩ := axis _ _ _ _ hx eg
    let raw := row[u.val]
    have len : (nativeGateFields out[j.val]).length = (nativeGateFields raw).length := by
      rw [e,nodeGateFields_length_map]
    let inner : Fin (nativeGateFields raw).length := ⟨f.val,f.isLt.trans_le len.le⟩
    let localGate := localRank up x g
    let tag := fieldValue up x localGate (k 0)
    let value := fieldValue up x localGate y
    have atGate : localGate.eval src.tape i = u.val := eu.trans hu.symm
    have et : tag.eval src.tape i = opcode raw :=
      fieldValue_eval _ _ _ _ _ _ _ _ ⟨0,by simp [nativeGateFields]⟩ hx atGate (smallQuery_eval ..)
    have ev : value.eval src.tape i = (nativeGateFields raw)[f.val]'inner.isLt :=
      fieldValue_eval _ _ _ _ _ _ _ _ inner hx atGate ef
    have er : (leafRank up x g).eval src.tape i < n := by
      rw [el]
      exact Nat.mod_lt _ (by change 0 < size (siteHeight src); rw [size_pow]; positivity)
    have port := leafWire_eval src (siteRank up x g) (leafRank up x g) value i er
    change (placedField tag y value (leafWire (siteRank up x g) (leafRank up x g) value)).eval src.tape i = _
    rw [placedField_eval,et,ef,ev,port,es,el,ev]
    have he := nodeGateFields_map raw (leafBankAddress src (j.val/w/n) (j.val/w%n)) f.val inner.isLt
    rw [← he]
    exact getElem_congr (congrArg nativeGateFields e.symm) (i := f.val) (j := f.val) rfl
      (by rw [nodeGateFields_length_map]; exact inner.isLt)

end

end DepthReduction.Uniform.ShorResidueSource

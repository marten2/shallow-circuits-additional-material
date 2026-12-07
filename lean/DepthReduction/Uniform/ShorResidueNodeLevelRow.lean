module

public import DepthReduction.Uniform.ShorResidueNodeBounds
public import DepthReduction.Uniform.ShorResidueGateRow

/-! # Emit all sites at a selected count-tree merge clock -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open Circuit CircuitCode ShorCountTree ShorCountCombine ShorUniform Exact.ShorModExp
open ShorWideCorrectionTape TerminalSeedSerialize TerminalOrigins SerializedScan

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

noncomputable section

private def add := Query.arithAt .add
private def sub := Query.arithAt .sub
private def qMul := Query.arithAt .mul
private def qDiv := Query.arithAt .div
private def qMod := Query.arithAt .mod
private def k := smallQuery

private def ancestors (d : Query) := sub sourceSiteHeight (add d (k 1))
private def subtrees (d : Query) : Query :=
  .reindex (.pullback ShorCountPrepRadix.twoPowAt sourcePaddedLeaves (blankLength sourcePaddedLeaves).bitQuery)
    (ancestors d)

private def localSlots (d tick : Query) := sourceNodeGateCount d tick

private def slots (d tick : Query) :=
  qMul (qMul sourceBankSites (subtrees d)) (localSlots d tick)

private def siteRank (d tick g : Query) := qDiv (qDiv g (localSlots d tick)) (subtrees d)
private def nodeRank (d tick g : Query) := qMod (qDiv g (localSlots d tick)) (subtrees d)
private def localGateRank (d tick g : Query) := qMod g (localSlots d tick)
private def bounds (d : Query) : Query := .reindex emitSourceCountNode.lengthQuery d
private def stride (d : Query) := add (add sourceResidueBankWidth (bounds d)) (k 1)

private def placedValue (d tick : Query) (g f : Query) : Query :=
  let all := slots d tick
  let span := qMul all (bounds d)
  sourceNodePlacedField span.outputDegree d (ancestors d) (siteRank d tick g) (nodeRank d tick g)
    tick (localGateRank d tick g) f

@[no_expose] def emitNodeLevelRow (d tick : Query) : Transducer :=
  emitGateRow (slots d tick) (bounds d) (stride d)
    (fun g => sourceNodeFieldCount d tick (localGateRank d tick g)) (placedValue d tick)

def nodeCodeSpec (d : ℕ) := encode (numberedNode (size d) (size d))

def placedNodeRows (src : Source) (d p : ℕ) (j : Fin (nodeCodeSpec d).clocks.length) : List GateCode :=
  let row := (nodeCodeSpec d).clocks[j.val]
  (List.range (oddBankSize src.crtBound*2^p*row.length)).map (fun i =>
    let site := i/row.length/2^p
    let node := i/row.length%2^p
    let g := row[i%row.length]?.getD (.H 0)
    g.mapWires (fun q => siteBankAddress src site (src.exponentWidth+lookupColumns src+
      (subtreeBase (d+1) p node+nodeOffset d q))))

private theorem addr_le (src : Source) (d p : ℕ) (j : Fin (nodeCodeSpec d).clocks.length)
    (eq : (d+1)+p = siteHeight src) :
    ∀ gate ∈ placedNodeRows src d p j, ∀ field ∈ nativeGateFields gate,
      field < residueNumberedWidth src+(nodeCodeSpec d).bits.length+1 := by
  intro gate h field hf
  obtain ⟨index,hidx,rfl⟩ := List.mem_map.mp h
  let row := (nodeCodeSpec d).clocks[j.val]
  have hi : index < oddBankSize src.crtBound*2^p*row.length := List.mem_range.mp hidx
  have pos : 0 < row.length := by by_contra! h; rw [show row.length=0 by omega,Nat.mul_zero] at hi; omega
  have gatePos : index%row.length < row.length := Nat.mod_lt _ pos
  let k : Fin row.length := ⟨index%row.length,gatePos⟩
  let site : SiteIndex src := ⟨index/row.length/2^p, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    ((Nat.div_lt_iff_lt_mul pos).mpr hi)⟩
  let addr := fun q => siteBankAddress src site.val (src.exponentWidth+lookupColumns src+
    (subtreeBase (d+1) p (index/row.length%2^p)+nodeOffset d q))
  change field ∈ nativeGateFields ((row[k.val]?.getD (.H 0)).mapWires addr) at hf
  rw [List.getElem?_eq_getElem k.isLt,Option.getD_some] at hf
  obtain ⟨u,hu,ret⟩ := List.getElem_of_mem hf
  rw [nodeGateFields_length_map] at hu
  rw [← ret,nodeGateFields_map _ _ _ hu]
  split
  · have enc : ∃ g : Gate (Fin (phaseWidth (size d) (size d))), row[k.val] = GateCode.encode g := by
      have m : row[k.val] ∈ row := List.getElem_mem k.isLt
      have rows := List.getElem_mem j.isLt
      change row ∈ (numberedNode (size d) (size d)).map (fun l => l.gates.map GateCode.encode) at rows
      obtain ⟨l,_,e⟩ := List.mem_map.mp rows
      have ready : row[k.val] ∈ l.gates.map GateCode.encode := e.symm ▸ m
      obtain ⟨g,_,eq⟩ := List.mem_map.mp ready
      exact ⟨g,eq.symm⟩
    rename_i wire
    obtain ⟨g,raw⟩ := enc
    have nf : (nativeGateFields row[k.val])[u] < phaseWidth (size d) (size d) := by
      have he := encodedNodeWire_fit g u (by simpa only [raw] using hu) (by rwa [← raw])
      have shape := getElem_congr (congrArg nativeGateFields raw) (i := u) (j := u) rfl hu
      rwa [shape]
    have q := sourceNodeAddress_lt src d p eq site (index/row.length%2^p)
      ⟨(nativeGateFields row[k.val])[u],nf⟩
    change addr (nativeGateFields row[k.val])[u] < _ at q
    omega
  · have b := nodeRawField_le (nodeCodeSpec d) j k ⟨u,hu⟩
    exact b.trans (by omega)

theorem emitNodeLevelRow_output (src : Source) (d tick : Query) (h t : ℕ)
    (dh : ∀ i, d.eval src.tape i = h) (th : ∀ i, tick.eval src.tape i = t)
    (level : h+1 ≤ siteHeight src) (request : h < (src.tape.length+2)^3)
    (r : Fin (nodeCodeSpec h).clocks.length) (ret : r.val = t) :
    let p := siteHeight src-(h+1)
    (emitNodeLevelRow d tick).output src.tape = Input.ofList (putList putGate (placedNodeRows src h p r)) := by
  let p := siteHeight src-(h+1)
  let c := nodeCodeSpec h
  let node := c.clocks[r.val]
  let rows := placedNodeRows src h p r
  let w := node.length
  have de : (h+1)+p = siteHeight src := by dsimp [p]; omega
  have small : h ≤ siteHeight src := by omega
  have ri : r.val < c.bits.length+1 := nodeClockIndex_fit c r
  have anc (i : ℕ) : (ancestors d).eval src.tape i = p := by
    simp [ancestors,add,sub,k,Query.eval,Arith.eval,smallQuery_eval,sourceSiteHeight_eval,dh,p]
  have tree (i : ℕ) : (subtrees d).eval src.tape i = 2^p := by
    let tape := (blankLength sourcePaddedLeaves).output src.tape
    have len : tape.length = 2^siteHeight src := by
      change sourcePaddedLeaves.eval src.tape 0 = _
      rw [sourcePaddedLeaves_eval,size_pow]
    change ShorCountPrepRadix.twoPowAt.eval tape ((ancestors d).eval src.tape i) = _
    rw [anc,ShorCountPrepRadix.twoPowAt_eval]
    rw [len]
    have bound : 2^p ≤ 2^siteHeight src :=
      Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    omega
  have length (i : ℕ) : (bounds d).eval src.tape i = c.bits.length := by
    have e := congrArg Input.length (emitSourceCountNode_output src h small request)
    change emitSourceCountNode.lengthQuery.eval src.tape (h%(src.tape.length+2)^3) = c.bits.length at e
    change emitSourceCountNode.lengthQuery.eval src.tape (d.eval src.tape i) = _
    rw [dh]
    simpa only [Nat.mod_eq_of_lt request] using e
  have localCount (i : ℕ) : (localSlots d tick).eval src.tape i = w :=
    sourceNodeGateCount_eval src d tick i h small request (dh i) r ((th i).trans ret.symm) ri
  have slotsEq : rows.length = oddBankSize src.crtBound*2^p*w := by simp [rows,placedNodeRows,w,node,c]
  have total : (slots d tick).eval src.tape 0 = rows.length := by
    rw [slotsEq]
    simp [slots,qMul,Query.eval,Arith.eval,sourceBankSites_eval,tree,localCount]
  have stream : (stride d).eval src.tape 0 = residueNumberedWidth src+c.bits.length+1 := by
    simp [stride,add,k,Query.eval,Arith.eval,smallQuery_eval,length,residueNumberedWidth_eval]
  let splitRank (q : ℕ) := q/w/2^p
  let splitNode (q : ℕ) := q/w%2^p
  let splitGate (q : ℕ) := q%w
  have chart (j : Fin rows.length) (g : Query) (i : ℕ) (eq : g.eval src.tape i = j.val) :
      (siteRank d tick g).eval src.tape i = splitRank j.val ∧
        (nodeRank d tick g).eval src.tape i = splitNode j.val ∧
        (localGateRank d tick g).eval src.tape i = splitGate j.val := by
    simp [siteRank,nodeRank,localGateRank,qDiv,qMod,Query.eval,Arith.eval,localCount,tree,eq,
      splitRank,splitNode,splitGate]
  have entry (j : Fin rows.length) :
      ∃ g : Fin node.length, g.val = splitGate j.val ∧
        rows[j.val] = node[g.val].mapWires (fun q =>
          siteBankAddress src (splitRank j.val) (src.exponentWidth+lookupColumns src+
            (subtreeBase (h+1) p (splitNode j.val)+nodeOffset h q))) := by
    have pos : 0 < w := by
      by_contra! hw
      have e : 0 < rows.length := Nat.zero_lt_of_lt j.isLt
      rw [slotsEq,show w=0 by omega,Nat.mul_zero] at e
      omega
    let g : Fin node.length := ⟨splitGate j.val,Nat.mod_lt _ pos⟩
    refine ⟨g,rfl,?_⟩
    change ((List.range _).map _)[j.val] = _
    simp only [List.getElem_map,List.getElem_range]
    have z : node[splitGate j.val]? = some node[g.val] := List.getElem?_eq_getElem g.isLt
    change (node[splitGate j.val]?.getD (.H 0)).mapWires _ = _
    rw [z,Option.getD_some]
  change _ = Input.ofList (putList putGate rows)
  unfold emitNodeLevelRow
  apply emitGateRow_output_bounded _ _ _ _ _ _ rows c.bits.length total length (by rw [stream]; omega)
  · intro g hg
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hg
    obtain ⟨u,_,e⟩ := entry ⟨j,hj⟩
    rw [e,nodeGateFields_length_map]
    exact nodeFieldsCount_le c r u
  · intro g hg f hf
    rw [stream]
    exact addr_le src h p r de g hg f hf
  · intro j g i eq
    obtain ⟨u,ug,e⟩ := entry j
    rw [e,nodeGateFields_length_map]
    exact sourceNodeFieldCount_eval src d tick _ i h small request (dh i) r u ((th i).trans ret.symm)
      ((chart j g i eq).2.2.trans ug.symm) ri (nodeGateIndex_fit c r u)
  · intro j f g n i iFit eq fg
    obtain ⟨u,ug,e⟩ := entry j
    obtain ⟨siteEq,rankEq,gateEq⟩ := chart j g i eq
    have leq : (nativeGateFields rows[j.val]).length = (nativeGateFields node[u.val]).length := by
      rw [e,nodeGateFields_length_map]
    have hi : f.val < (nativeGateFields node[u.val]).length := f.isLt.trans_le leq.le
    let raw : Fin (nativeGateFields node[u.val]).length := ⟨f.val,hi⟩
    have mapped := sourceNodePlacedField_eval src _ d (ancestors d) (siteRank d tick g) (nodeRank d tick g)
      tick (localGateRank d tick g) n i h (dh i) request iFit (by rw [anc,de])
      (by rw [rankEq,anc]; exact Nat.mod_lt _ (Nat.two_pow_pos _)) r u raw
      ((th i).trans ret.symm) (gateEq.trans ug.symm) fg ri (nodeGateIndex_fit c r u)
      (raw.isLt.trans_le ((nodeFieldsCount_le c r u).trans (Nat.le_succ _)))
    have rh : nativeGateFields (node[u.val].mapWires (fun q =>
        siteBankAddress src ((siteRank d tick g).eval src.tape i) (src.exponentWidth+lookupColumns src+
          (subtreeBase (h+1) ((ancestors d).eval src.tape i) ((nodeRank d tick g).eval src.tape i)+
            nodeOffset h q)))) = nativeGateFields rows[j.val] := by
      rw [e,siteEq,anc,rankEq]
    exact mapped.trans (getElem_congr rh (i := f.val) (j := f.val) rfl (by rw [nodeGateFields_length_map]; exact hi))

theorem emitNodeLevelRow_workspace (d tick : Query) :
    ∃ C, ∀ n, (emitNodeLevelRow d tick).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitNodeLevelRow d tick).workspaceBits_le⟩

private def indexedLevelLength (d tick row g : Query) : Query :=
  let rd : Query := .reindex d row
  let rt : Query := .reindex tick row
  sourceNodeFieldCount rd rt (localGateRank rd rt g)

private def indexedLevelValue (degree : ℕ) (d tick row g f : Query) : Query :=
  let rd : Query := .reindex d row
  let rt : Query := .reindex tick row
  let span := qMul (slots d tick) (bounds d)
  sourceNodePlacedField (degree + span.outputDegree) rd (ancestors rd)
    (siteRank rd rt g) (nodeRank rd rt g) rt (localGateRank rd rt g) f

/-- Emit a complete parallel merge clock selected by a bounded request on
the original tape. The request names both the child level and local tick. -/
@[no_expose] def emitNodeLevelIndexed (degree : ℕ) (d tick : Query) : Transducer :=
  emitIndexedGateRow degree (slots d tick) (bounds d) (stride d)
    (indexedLevelLength d tick) (indexedLevelValue degree d tick)

private theorem knownAncestors (src : Source) (d : Query) (i h : ℕ) (dh : d.eval src.tape i = h) :
    (ancestors d).eval src.tape i = siteHeight src-(h+1) := by
  simp [ancestors,add,sub,k,Query.eval,Arith.eval,smallQuery_eval,sourceSiteHeight_eval,dh]

private theorem knownSubtrees (src : Source) (d : Query) (i h : ℕ) (dh : d.eval src.tape i = h) :
    (subtrees d).eval src.tape i = 2^(siteHeight src-(h+1)) := by
  let tape := (blankLength sourcePaddedLeaves).output src.tape
  have len : tape.length = 2^siteHeight src := by
    change sourcePaddedLeaves.eval src.tape 0 = _
    rw [sourcePaddedLeaves_eval,size_pow]
  change ShorCountPrepRadix.twoPowAt.eval tape ((ancestors d).eval src.tape i) = _
  rw [knownAncestors _ _ _ _ dh,ShorCountPrepRadix.twoPowAt_eval]
  rw [len]
  exact (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)).trans (by omega)

theorem emitNodeLevelIndexed_output (src : Source) (degree : ℕ) (d tick : Query) (r0 h t : ℕ)
    (rfit : r0 < (src.tape.length+2)^degree) (dh : d.eval src.tape r0 = h) (th : tick.eval src.tape r0 = t)
    (level : h+1 ≤ siteHeight src) (request : h < (src.tape.length+2)^3)
    (r : Fin (nodeCodeSpec h).clocks.length) (ret : r.val = t) :
    let p := siteHeight src-(h+1)
    ShorProductExtensionPacking.indexedOutput degree (emitNodeLevelIndexed degree d tick) src.tape r0 =
      Input.ofList (putList putGate (placedNodeRows src h p r)) := by
  let p := siteHeight src-(h+1)
  let c := nodeCodeSpec h
  let node := c.clocks[r.val]
  let rows := placedNodeRows src h p r
  let w := node.length
  have de : (h+1)+p = siteHeight src := by dsimp [p]; omega
  have small : h ≤ siteHeight src := by omega
  have ri : r.val < c.bits.length+1 := nodeClockIndex_fit c r
  have length : (bounds d).eval src.tape r0 = c.bits.length := by
    have e := congrArg Input.length (emitSourceCountNode_output src h small request)
    change emitSourceCountNode.lengthQuery.eval src.tape (h%(src.tape.length+2)^3) = c.bits.length at e
    change emitSourceCountNode.lengthQuery.eval src.tape (d.eval src.tape r0) = _
    rw [dh]
    simpa only [Nat.mod_eq_of_lt request] using e
  have clockCount (x y : Query) (i : ℕ) (hx : x.eval src.tape i = h) (hy : y.eval src.tape i = t) :
      (localSlots x y).eval src.tape i = w :=
    sourceNodeGateCount_eval src x y i h small request hx r (hy.trans ret.symm) ri
  have slotsEq : rows.length = oddBankSize src.crtBound*2^p*w := by simp [rows,placedNodeRows,w,node,c]
  have total : (slots d tick).eval src.tape r0 = rows.length := by
    rw [slotsEq]
    change sourceBankSites.eval src.tape r0*(subtrees d).eval src.tape r0*
      (localSlots d tick).eval src.tape r0 = _
    rw [sourceBankSites_eval,knownSubtrees _ _ _ _ dh,clockCount _ _ _ dh th]
  have stream : (stride d).eval src.tape r0 = residueNumberedWidth src+c.bits.length+1 := by
    simp [stride,add,k,Query.eval,Arith.eval,smallQuery_eval,length,residueNumberedWidth_eval]
  let splitRank (q : ℕ) := q/w/2^p
  let splitNode (q : ℕ) := q/w%2^p
  let splitGate (q : ℕ) := q%w
  have chart (j : Fin rows.length) (x y g : Query) (i : ℕ)
      (hx : x.eval src.tape i = h) (hy : y.eval src.tape i = t) (eq : g.eval src.tape i = j.val) :
      (siteRank x y g).eval src.tape i = splitRank j.val ∧
        (nodeRank x y g).eval src.tape i = splitNode j.val ∧
        (localGateRank x y g).eval src.tape i = splitGate j.val := by
    simp [siteRank,nodeRank,localGateRank,qDiv,qMod,Query.eval,Arith.eval,clockCount _ _ _ hx hy,
      knownSubtrees _ _ _ _ hx,eq,splitRank,splitNode,splitGate,p]
  have entry (j : Fin rows.length) :
      ∃ g : Fin node.length, g.val = splitGate j.val ∧
        rows[j.val] = node[g.val].mapWires (fun q =>
          siteBankAddress src (splitRank j.val) (src.exponentWidth+lookupColumns src+
            (subtreeBase (h+1) p (splitNode j.val)+nodeOffset h q))) := by
    have pos : 0 < w := by
      by_contra! hw
      have e : 0 < rows.length := Nat.zero_lt_of_lt j.isLt
      rw [slotsEq,show w=0 by omega,Nat.mul_zero] at e
      omega
    let g : Fin node.length := ⟨splitGate j.val,Nat.mod_lt _ pos⟩
    refine ⟨g,rfl,?_⟩
    change ((List.range _).map _)[j.val] = _
    simp only [List.getElem_map,List.getElem_range]
    have z : node[splitGate j.val]? = some node[g.val] := List.getElem?_eq_getElem g.isLt
    change (node[splitGate j.val]?.getD (.H 0)).mapWires _ = _
    rw [z,Option.getD_some]
  change _ = Input.ofList (putList putGate rows)
  unfold emitNodeLevelIndexed
  apply emitIndexedGateRow_output _ _ _ _ _ _ _ _ rfit rows c.bits.length total length (by rw [stream]; omega)
  · intro g hg
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hg
    obtain ⟨u,_,e⟩ := entry ⟨j,hj⟩
    rw [e,nodeGateFields_length_map]
    exact nodeFieldsCount_le c r u
  · intro g hg f hf
    rw [stream]
    exact addr_le src h p r de g hg f hf
  · intro j row g i hrow eq
    let x := Query.reindex d row
    let y := Query.reindex tick row
    have hx : x.eval src.tape i = h := by change d.eval src.tape (row.eval src.tape i) = _; rwa [hrow]
    have hy : y.eval src.tape i = t := by change tick.eval src.tape (row.eval src.tape i) = _; rwa [hrow]
    obtain ⟨u,ug,e⟩ := entry j
    rw [e,nodeGateFields_length_map]
    exact sourceNodeFieldCount_eval src x y _ i h small request hx r u (hy.trans ret.symm)
      ((chart j x y g i hx hy eq).2.2.trans ug.symm) ri (nodeGateIndex_fit c r u)
  · intro j f row g n i iFit hrow eq fg
    let x := Query.reindex d row
    let y := Query.reindex tick row
    have hx : x.eval src.tape i = h := by change d.eval src.tape (row.eval src.tape i) = _; rwa [hrow]
    have hy : y.eval src.tape i = t := by change tick.eval src.tape (row.eval src.tape i) = _; rwa [hrow]
    have anc : (ancestors x).eval src.tape i = p := knownAncestors _ _ _ _ hx
    obtain ⟨u,ug,e⟩ := entry j
    obtain ⟨siteEq,rankEq,gateEq⟩ := chart j x y g i hx hy eq
    have leq : (nativeGateFields rows[j.val]).length = (nativeGateFields node[u.val]).length := by
      rw [e,nodeGateFields_length_map]
    have hi : f.val < (nativeGateFields node[u.val]).length := f.isLt.trans_le leq.le
    let raw : Fin (nativeGateFields node[u.val]).length := ⟨f.val,hi⟩
    have mapped := sourceNodePlacedField_eval src _ x (ancestors x) (siteRank x y g) (nodeRank x y g)
      y (localGateRank x y g) n i h hx request iFit (by rw [anc,de])
      (by rw [rankEq,anc]; exact Nat.mod_lt _ (Nat.two_pow_pos _)) r u raw
      (hy.trans ret.symm) (gateEq.trans ug.symm) fg ri (nodeGateIndex_fit c r u)
      (raw.isLt.trans_le ((nodeFieldsCount_le c r u).trans (Nat.le_succ _)))
    have rh : nativeGateFields (node[u.val].mapWires (fun q =>
      siteBankAddress src ((siteRank x y g).eval src.tape i) (src.exponentWidth+lookupColumns src+
        (subtreeBase (h+1) ((ancestors x).eval src.tape i) ((nodeRank x y g).eval src.tape i)+
          nodeOffset h q)))) = nativeGateFields rows[j.val] := by
      rw [e,siteEq,anc,rankEq]
    exact mapped.trans (getElem_congr rh (i := f.val) (j := f.val) rfl (by rw [nodeGateFields_length_map]; exact hi))

end

end DepthReduction.Uniform.ShorResidueSource

module

public import DepthReduction.Uniform.ShorOrdinaryZeroReadout
public import DepthReduction.Uniform.SerializedCircuitRoute
public import DepthReduction.Uniform.LiteralTape
public import DepthReduction.Uniform.ShorOrdinaryZeroBody
public import DepthReduction.Uniform.SerializedCircuitSerial

/-! # Emit all ordinary AND-tree clocks on the zero-readout chart

The only literal tape is the fixed eleven-clock, three-wire Toffoli.
Subtree addresses and clock/site ranks are recomputed from the source
dimension. No gate or placement table is supplied for growing arity.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorOrdinaryZeroBodyEmit

open Circuit CircuitCode ShorOrdinaryZeroReadout ShorCountingReadout ShorIntervalTreeClock
open TerminalSeedSerialize SerializedCircuitRoute ShorResidueSource ShorCountTree
open ShorProductExtensionPacking
open ShorWideCorrectionTape (blankLength emitUnary emitUnary_output)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

def clockDepth : ℕ := 11

def template : CircuitCode :=
  ⟨3, [[.H 2,.cnot 0 1],
    [.S 0,.cnot 2 1],
    [.cnot 1 0],
    [.cnot 1 2],
    [.T 0,.T 1,.T 2],
    [.S 1,.cnot 2 0],
    [.T 0,.cnot 1 2],
    [.S 2,.cnot 0 1],
    [.S 1,.cnot 2 0],
    [.T 0,.T 1,.T 2],
    [.H 2]]⟩

private def quoteTemplate : Transducer := literalTape template.bits

private theorem template_output (t : Input) :
    indexedOutput 0 quoteTemplate t 0 = Input.ofList template.bits := by
  rw [indexedOutput_zero]
  exact literalTape_output _ _

private def N := smallQuery
private def a (op : Arith) := Query.arithAt op
private def fixed (q : Query) : Query := .reindex q (N 0)
private def pred (q : Query) : Query := a .sub (fixed q) (N 1)
private def heightAt (q : Query) : Query :=
  .pullback ShorCountingSeed.probeWidthQuery (pred q) (blankLength (pred q)).bitQuery
private def powerTape (q : Query) : Query := a .mul (N 2) (a .add (fixed q) (N 1))
private def powAt (q e : Query) : Query :=
  .reindex (.pullback ShorCountPrepRadix.twoPowAt (powerTape q) (blankLength (powerTape q)).bitQuery) e
private def leavesAt (q : Query) : Query := powAt q (heightAt q)
private def widthAt (q : Query) : Query :=
  a .add (a .add (fixed q) (N 1)) (a .sub (a .mul (N 2) (leavesAt q)) (N 1))

private theorem fixed_eval (q : Query) (t : Input) (i : ℕ) :
    (fixed q).eval t i = q.eval t 0 := by simp [fixed,N,Query.eval,smallQuery_eval]

private theorem heightAt_eval (q : Query) (t : Input) (i : ℕ) :
    (heightAt q).eval t i = treeHeight (q.eval t 0) := by
  change ShorCountingSeed.probeWidthQuery.eval ((blankLength (pred q)).output t) i = _
  rw [ShorCountingSeed.probeWidthQuery_eval]
  change Nat.clog 2 ((pred q).eval t 0+1) = _
  rw [show (pred q).eval t 0 = q.eval t 0-1 by simp [pred,a,N,Query.eval,Arith.eval,fixed_eval]]
  by_cases z : q.eval t 0 = 0
  · simp [z]
  · rw [show q.eval t 0-1+1 = q.eval t 0 by omega]

private theorem powAt_eval (q e : Query) (t : Input) (i : ℕ)
    (he : e.eval t i ≤ treeHeight (q.eval t 0)) :
    (powAt q e).eval t i = 2^(e.eval t i) := by
  change ShorCountPrepRadix.twoPowAt.eval ((blankLength (powerTape q)).output t) (e.eval t i) = _
  apply ShorCountPrepRadix.twoPowAt_eval
  have b := width_le (q.eval t 0)
  rw [show ShorOrdinaryZeroReadout.width (q.eval t 0) = q.eval t 0+1+workWidth (q.eval t 0) from rfl,
    workWidth_eq] at b
  change 2^e.eval t i ≤ (powerTape q).eval t 0+2
  have power : (powerTape q).eval t 0 = 2*(q.eval t 0+1) := by
    simp [powerTape,a,N,Query.eval,Arith.eval,fixed_eval]
  rw [power]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans (by omega)

private theorem leavesAt_eval (q : Query) (t : Input) (i : ℕ) :
    (leavesAt q).eval t i = 2^treeHeight (q.eval t 0) := by
  rw [leavesAt,powAt_eval, heightAt_eval]
  rw [heightAt_eval]

private theorem widthAt_eval (q : Query) (t : Input) (i : ℕ) :
    (widthAt q).eval t i = ShorOrdinaryZeroReadout.width (q.eval t 0) := by
  simp only [widthAt,a,Query.eval,Arith.eval,N,smallQuery_eval,fixed_eval,leavesAt_eval,
    ShorOrdinaryZeroReadout.width,workWidth_eq]

/-- At each iteration, i is a physical clock index. Forward traversal
starts at the leaves, and backwards traversal starts at the root. -/
def above (up : Bool) (n i : ℕ) : ℕ :=
  if up then treeHeight n-1-i/clockDepth else i/clockDepth

def below (up : Bool) (n i : ℕ) : ℕ :=
  if up then i/clockDepth else treeHeight n-1-i/clockDepth

theorem level_shape (up : Bool) (n i : ℕ) (live : i < clockDepth*treeHeight n) :
    below up n i+1+above up n i = treeHeight n := by
  have h : i / clockDepth < treeHeight n := (Nat.div_lt_iff_lt_mul (by decide : 0 < clockDepth)).mpr
    (by rwa [Nat.mul_comm])
  cases up <;> simp only [above,below,Bool.false_eq_true,ite_true,ite_false] <;> omega

private def aboveAt (up : Bool) (q c : Query) : Query :=
  let step := a .div c (N clockDepth)
  if up then a .sub (a .sub (heightAt q) (N 1)) step else step

private theorem aboveAt_eval (up : Bool) (q c : Query) (t : Input) (i : ℕ) :
    (aboveAt up q c).eval t i = above up (q.eval t 0) (c.eval t i) := by
  cases up <;> simp [aboveAt,a,N,Query.eval,Arith.eval,above,heightAt_eval]

private def tickAt (c : Query) : Query := a .mod c (N clockDepth)

private theorem tickAt_eval (c : Query) (t : Input) (i : ℕ) :
    (tickAt c).eval t i = c.eval t i%clockDepth := by simp [tickAt,a,N,Query.eval,Arith.eval]

private def sitesAt (up : Bool) (q c : Query) : Query := powAt q (aboveAt up q c)

private theorem sitesAt_eval (up : Bool) (q c : Query) (t : Input) (i : ℕ)
    (live : c.eval t i < clockDepth*treeHeight (q.eval t 0)) :
    (sitesAt up q c).eval t i = 2^(above up (q.eval t 0) (c.eval t i)) := by
  have shape := level_shape up (q.eval t 0) (c.eval t i) live
  have hi : (aboveAt up q c).eval t i ≤ treeHeight (q.eval t 0) := by rw [aboveAt_eval]; omega
  rw [sitesAt,powAt_eval _ _ _ _ hi,aboveAt_eval]

def address (n d p site port : ℕ) : ℕ :=
  min (ShorOrdinaryZeroReadout.width n)
    (n+1+ (subtreeOffset d p site+localPort d ⟨port%3,Nat.mod_lt _ (by decide)⟩))

private def portPos (up : Bool) (q c site port : Query) : Query :=
  a .add (a .mul (N 3) (a .add (a .mul (a .add (leavesAt q) (N 2)) (sitesAt up q c)) site))
    (a .mod port (N 3))
private def portAt (up : Bool) (q c site port : Query) : Query :=
  let raw := a .add (a .add (fixed q) (N 1))
    (.reindex (.pullback subtreePortAt (leavesAt q) (blankLength (leavesAt q)).bitQuery)
      (portPos up q c site port))
  a .sub (widthAt q) (a .sub (widthAt q) raw)

private theorem portAt_eval (up : Bool) (q c site port : Query) (t : Input) (i : ℕ)
    (live : c.eval t i < clockDepth*treeHeight (q.eval t 0))
    (hs : site.eval t i < 2^above up (q.eval t 0) (c.eval t i)) :
    (portAt up q c site port).eval t i =
      address (q.eval t 0) (below up (q.eval t 0) (c.eval t i))
        (above up (q.eval t 0) (c.eval t i)) (site.eval t i) (port.eval t i) := by
  let n := q.eval t 0
  let d := below up n (c.eval t i)
  let p := above up n (c.eval t i)
  let s := site.eval t i
  let k : Fin 3 := ⟨port.eval t i%3,Nat.mod_lt _ (by decide)⟩
  let w := ShorOrdinaryZeroReadout.width n
  let tape := (blankLength (leavesAt q)).output t
  have length : tape.length = 2^(d+1+p) := by
    change (leavesAt q).eval t 0 = _
    rw [leavesAt_eval,level_shape up n (c.eval t i) live]
  have ix : (portPos up q c site port).eval t i = portPosition tape (2^p) s k := by
    simp only [portPos,a,N,Query.eval,Arith.eval,smallQuery_eval,leavesAt_eval,
      sitesAt_eval up q c t i live,portPosition,offsetPosition,length,k,s]
    rw [level_shape up n (c.eval t i) live]
  simp only [portAt,a,Query.eval,Arith.eval,N,smallQuery_eval,widthAt_eval,fixed_eval]
  change w - (w - (n+1+subtreePortAt.eval tape ((portPos up q c site port).eval t i))) =
    min w (n+1+(subtreeOffset d p s+localPort d k))
  -- The capacity guard is inactive on real subtree wires.
  rw [ix,subtreePortAt_eval tape d p s k length hs]
  omega

private def gatesAt (c : Query) : Query := gateCount 0 quoteTemplate (N 0) (tickAt c)
private def clockSizeAt (up : Bool) (q c : Query) := a .mul (sitesAt up q c) (gatesAt c)
private def siteAt (c g : Query) := a .div g (gatesAt c)
private def localAt (c g : Query) := a .mod g (gatesAt c)
private def fieldLength (c g : Query) :=
  fieldCount 0 quoteTemplate (N 0) (tickAt c) (localAt c g)
private def fieldPayload (up : Bool) (q c g f : Query) :=
  routedField 0 quoteTemplate (portAt up q c (siteAt c g)) (N 0) (tickAt c) (localAt c g) f

private def stride (q : Query) := a .add (a .add (widthAt q) (N template.bits.length)) (N 1)

@[no_expose] def clockCount (q : Query) := a .mul (N clockDepth) (heightAt q)

private theorem clockCount_eval (q : Query) (t : Input) (i : ℕ) :
    (clockCount q).eval t i = clockDepth*treeHeight (q.eval t 0) := by
  simp [clockCount,a,N,Query.eval,Arith.eval,heightAt_eval]

@[no_expose] def emitClock (up : Bool) (q : Query) : Transducer :=
  emitIndexedGateRow (clockCount q).outputDegree
    (clockSizeAt up q (positionQuery (clockCount q).outputDegree)) (N template.bits.length)
    (stride q) fieldLength (fieldPayload up q)

private theorem template_size : template.clocks.length = clockDepth := rfl
def tick (i : ℕ) : Fin template.clocks.length :=
  ⟨i%clockDepth,by rw [template_size]; exact Nat.mod_lt _ (by decide)⟩

private theorem posLength {l j n : ℕ} (h : j < (2^l)*n) : 0 < n := by
  by_contra! h'
  rw [Nat.eq_zero_of_le_zero h',Nat.mul_zero] at h
  omega

@[no_expose] def row (up : Bool) (n i : ℕ) : List GateCode :=
  let gs := template.clocks[(tick i).val]
  let d := below up n i
  let p := above up n i
  List.ofFn (fun j : Fin (2^p*gs.length) =>
    (gs[j.val%gs.length]'(Nat.mod_lt _ (posLength j.isLt))).mapWires
      (address n d p (j.val/gs.length)))

private theorem row_length (up : Bool) (n i : ℕ) :
    (row up n i).length = 2^above up n i * template.clocks[(tick i).val].length := by
  simp [row]

private theorem row_get (up : Bool) (n i j : ℕ) (hj : j < (row up n i).length) :
    (row up n i)[j] =
      let gs := template.clocks[(tick i).val]
      (gs[j%gs.length]'(Nat.mod_lt _ (posLength (by rwa [row_length] at hj)))).mapWires
        (address n (below up n i) (above up n i) (j/gs.length)) := by simp [row]

/-- The gate records are grouped in increasing site order. -/
theorem row_flat (up : Bool) (n i : ℕ) :
    row up n i = (List.range (2^above up n i)).flatMap (fun j =>
      template.clocks[(tick i).val].map (GateCode.mapWires
        (address n (below up n i) (above up n i) j))) := by
  let gs := template.clocks[(tick i).val]
  rw [row,List.ofFn_mul,List.flatten_eq_flatMap,List.ofFn_eq_map,List.flatMap_map,
    ← List.map_coe_finRange_eq_range,List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  apply List.ext_getElem (by simp)
  intro k hk hk'
  have inside : k < gs.length := by simpa [gs] using hk'
  have pos : 0 < gs.length := by omega
  have d : (j.val*gs.length+k)/gs.length = j.val := by
    rw [Nat.mul_comm j.val gs.length,Nat.mul_add_div pos,Nat.div_eq_of_lt inside,Nat.add_zero]
  have r : (j.val*gs.length+k)%gs.length = k := by
    rw [Nat.mul_comm j.val gs.length,Nat.mul_add_mod,Nat.mod_eq_of_lt inside]
  simp only [id_eq,List.getElem_ofFn,List.getElem_map,d,r,gs]

private theorem localCount (c : Query) (t : Input) (i time : ℕ) (h : c.eval t i = time) :
    (gatesAt c).eval t i = template.clocks[(tick time).val].length :=
  gateCount_eval 0 quoteTemplate (N 0) (tickAt c) t template i 0 (tick time)
    (smallQuery_eval ..) (by rw [tickAt_eval,h]; rfl) (by simp) (template_output t)

private theorem clockSize_eval (up : Bool) (q c : Query) (t : Input) (i time : ℕ)
    (h : c.eval t i = time) (live : time < clockDepth*treeHeight (q.eval t 0)) :
    (clockSizeAt up q c).eval t i = (row up (q.eval t 0) time).length := by
  change (sitesAt up q c).eval t i * (gatesAt c).eval t i = _
  rw [sitesAt_eval _ _ _ _ _ (h ▸ live),localCount _ _ _ _ h,h,row_length]

private theorem sameField {g h : GateCode} (e : g = h) (k : ℕ)
    (x : k < (nativeGateFields g).length) (y : k < (nativeGateFields h).length) :
    (nativeGateFields g)[k] = (nativeGateFields h)[k] := by
  subst h
  rfl

theorem emitClock_output (up : Bool) (q : Query) (t : Input) (i : ℕ)
    (request : i < (t.length+2)^(clockCount q).outputDegree)
    (live : i < clockDepth*treeHeight (q.eval t 0)) :
    indexedOutput (clockCount q).outputDegree (emitClock up q) t i =
      Input.ofList (putList putGate (row up (q.eval t 0) i)) := by
  let n := q.eval t 0
  let gs := template.clocks[(tick i).val]
  let full := row up n i
  have fit (g : Fin full.length) : g.val%gs.length < gs.length :=
    Nat.mod_lt _ (posLength (l := above up n i) (n := gs.length) (by simpa only [full,row_length] using g.isLt))
  have sfit (g : Fin full.length) : g.val/gs.length < 2^above up n i :=
    (Nat.div_lt_iff_lt_mul (posLength (l := above up n i) (n := gs.length) (by simpa only [full,row_length] using g.isLt))).mpr
      (by simpa only [full,row_length] using g.isLt)
  have size := clockSize_eval up q (positionQuery (clockCount q).outputDegree) t i i
    (positionQuery_eval _ _ _ request) live
  have hs : (stride q).eval t i = ShorOrdinaryZeroReadout.width n+template.bits.length+1 := by
    simp only [stride,a,N,Query.eval,Arith.eval,smallQuery_eval,widthAt_eval,n]
  unfold emitClock
  refine emitIndexedGateRow_output _ _ _ _ _ _ _ _ request full template.bits.length size
    (smallQuery_eval _ _ _) (by rw [hs]; omega) ?_ ?_ ?_ ?_
  · intro g mem
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem mem
    rw [show full[j] = _ from row_get up n i j hj,nodeGateFields_length_map]
    exact (fieldSize template (tick i) ⟨_,fit ⟨j,hj⟩⟩).le
  · intro g mem f hf
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem mem
    rw [show full[j] = _ from row_get up n i j hj] at hf
    obtain ⟨v,hv,rfl⟩ := List.getElem_of_mem hf
    have old : v < (nativeGateFields (gs[j%gs.length]'(fit ⟨j,hj⟩))).length := by
      rwa [nodeGateFields_length_map] at hv
    have h := originalField_lt template (tick i) ⟨_,fit ⟨j,hj⟩⟩ ⟨v,old⟩
    rw [hs,nodeGateFields_map _ _ _ old]
    split
    · unfold address
      exact (min_le_left _ _).trans_lt (by omega)
    · exact h.trans (by omega)
  · intro g cQ gQ k ct gt
    rw [show full[g.val] = _ from row_get up n i g.val g.isLt,nodeGateFields_length_map]
    exact fieldCount_eval 0 quoteTemplate (N 0) (tickAt cQ) (localAt cQ gQ)
      t template k 0 (tick i) ⟨_,fit g⟩ (smallQuery_eval ..) (by rw [tickAt_eval,ct]; rfl)
      (by change gQ.eval t k % (gatesAt cQ).eval t k = _; rw [gt,localCount _ _ _ _ ct])
      (by simp) (template_output t)
  · intro g f cQ gQ fQ k _ ct gt ft
    let j := f.val
    have formula := row_get up n i g.val g.isLt
    have old : j < (nativeGateFields (gs[g.val%gs.length]'(fit g))).length := by
      have hh := f.isLt
      change j < (nativeGateFields (full[g.val])).length at hh
      rwa [formula,nodeGateFields_length_map] at hh
    have raw := routedField_eval 0 quoteTemplate (portAt up q cQ (siteAt cQ gQ)) (N 0)
      (tickAt cQ) (localAt cQ gQ) fQ t template k 0 (tick i) ⟨_,fit g⟩ ⟨j,old⟩
      (smallQuery_eval ..) (by rw [tickAt_eval,ct]; rfl)
      (by change gQ.eval t k % (gatesAt cQ).eval t k = _; rw [gt,localCount _ _ _ _ ct])
      ft (by simp) (template_output t) (address n (below up n i) (above up n i) (g.val/gs.length))
      (fun p => by
        have s : (siteAt cQ gQ).eval t k = g.val/gs.length := by
          change gQ.eval t k / (gatesAt cQ).eval t k = _
          rw [gt,localCount _ _ _ _ ct]
        rw [portAt_eval up q cQ (siteAt cQ gQ) p t k (ct ▸ live) (by rw [s,ct]; exact sfit g),s,ct])
    exact raw.trans (sameField formula j f.isLt (by rw [nodeGateFields_length_map]; exact old)).symm

def code (up : Bool) (n : ℕ) : CircuitCode :=
  ⟨ShorOrdinaryZeroReadout.width n,(List.range (clockDepth*treeHeight n)).map (row up n)⟩

@[no_expose] def emitPass (up : Bool) (q : Query) : Transducer :=
  (emitUnary (widthAt q)).append (indexedRecordList (clockCount q) (emitClock up q))

theorem emitPass_output (up : Bool) (q : Query) (t : Input) :
    (emitPass up q).output t = Input.ofList (code up (q.eval t 0)).bits := by
  let n := q.eval t 0
  let d := (clockCount q).outputDegree
  rw [emitPass,Transducer.append_output,emitUnary_output,widthAt_eval,indexedRecordList_output,
    clockCount_eval,Input.append_ofList]
  simp only [code,bits,putList,List.length_map,List.length_range,List.flatMap_map]
  apply congrArg Input.ofList
  congr 2
  apply List.flatMap_congr
  intro i hi
  have live : i<clockDepth*treeHeight n := List.mem_range.mp hi
  have request := live.trans (clockCount_eval q t 0 ▸ (clockCount q).eval_lt t 0)
  rw [emitClock_output up q t i request live,Input.toList_ofList]
  rfl

theorem emitPass_workspace (up : Bool) (q : Query) :
    ∃ C, ∀ n, (emitPass up q).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitPass up q).workspaceBits_le⟩

open ShorOrdinaryZeroBody (upProgram downProgram levelClock sitePort sitePort_injective)
open ShorParityEmit (serialGen)
open SerializedCircuitSerial (serialGen_read parse_bytes)

private theorem address_site (n d p j : ℕ) (fits : d+1+p = treeHeight n) (k : Fin 3) :
    address n d p j k.val = (sitePort n d p j fits k).val := by
  have eq := ShorOrdinaryZeroBody.sitePort_val n d p j fits k
  unfold address
  have mod : (⟨k.val%3,Nat.mod_lt _ (by decide)⟩ : Fin 3) = k :=
    Fin.ext (Nat.mod_eq_of_lt k.isLt)
  rw [mod,← Nat.add_assoc,← eq,min_eq_right (sitePort n d p j fits k).isLt.le]

private theorem encode_site (n d p j k : ℕ) (fits : d+1+p = treeHeight n)
    (live : k < clockDepth) :
    let f := sitePort n d p j fits
    let e := sitePort_injective n d p j fits
    (((ShorOrdinaryZeroBody.ordinaryToffoliClocks (f 0) (f 1) (f 2)
      (e.ne (by decide)) (e.ne (by decide)) (e.ne (by decide)))[k]?).getD []).map GateCode.encode =
      (template.clocks[k]'(template_size.symm ▸ live)).map (GateCode.mapWires (address n d p j)) := by
  have zero := address_site n d p j fits (0 : Fin 3)
  have one := address_site n d p j fits (1 : Fin 3)
  have two := address_site n d p j fits (2 : Fin 3)
  change address n d p j 0 = _ at zero
  change address n d p j 1 = _ at one
  change address n d p j 2 = _ at two
  unfold clockDepth at live
  interval_cases k <;> simp [ShorOrdinaryZeroBody.ordinaryToffoliClocks, template,
    GateCode.encode,GateCode.mapWires,zero,one,two]

/-- The selected direction uses the same Toffoli clocks, with the
subtree levels applied in the opposite order. -/
def pass (up : Bool) (n : ℕ) : Program (Fin (ShorOrdinaryZeroReadout.width n)) :=
  if up then upProgram n else downProgram n

theorem pass_depth (up : Bool) (n : ℕ) : depth (pass up n) = clockDepth*treeHeight n := by
  cases up <;> simp [pass,clockDepth,ShorOrdinaryZeroBody.upProgram_depth,
    ShorOrdinaryZeroBody.downProgram_depth]

private theorem row_encode (up : Bool) (n i : ℕ) (live : i < clockDepth*treeHeight n) :
    row up n i = (gates (pass up n) i).map GateCode.encode := by
  let d := below up n i
  let p := above up n i
  let k := i%clockDepth
  have fit : d+1+p=treeHeight n := level_shape up n i live
  have small : k < clockDepth := Nat.mod_lt _ (by decide)
  have next : gates (pass up n) i = levelClock n d p k fit := by
    cases up
    · have h := ShorOrdinaryZeroBody.downProgram_clock n d p k fit small
      have eq : 11*p+k=i := Nat.div_add_mod _ _
      rw [eq] at h
      exact h
    · have h := ShorOrdinaryZeroBody.upProgram_clock n d p k fit small
      have eq : 11*d+k=i := Nat.div_add_mod _ _
      rw [eq] at h
      exact h
  rw [row_flat,next,levelClock,List.map_flatMap]
  apply List.flatMap_congr
  intro j _
  exact (encode_site n d p j k fit small).symm

theorem code_encode (up : Bool) (n : ℕ) : code up n = encode (pass up n) := by
  have dep := pass_depth up n
  unfold code encode
  congr 1
  apply List.ext_getElem (by simpa [depth] using dep.symm)
  intro i left right
  have inside : i < clockDepth*treeHeight n := by simpa using left
  have iright : i < (pass up n).length := by simpa using right
  simp only [List.getElem_map,List.getElem_range]
  rw [row_encode up n i inside]
  simp [gates,List.getElem?_eq_getElem iright]

theorem emitPass_read (up : Bool) (q : Query) (t : Input) :
    read ((emitPass up q).output t).toList = some ⟨_,pass up (q.eval t 0)⟩ := by
  rw [emitPass_output,code_encode,Input.toList_ofList,read_encode_bits]

private def lengthQuery : Query := .counter ⟨0,0,.set 0 .length⟩

private theorem lengthQuery_eval (t : Input) :
    lengthQuery.eval t 0 = t.length := by
  change t.length%(t.length+2)^1 = _
  rw [pow_one,Nat.mod_eq_of_lt (by omega)]

/-- The virtual length tape removes the fixed address-budget limit of
the local leaf-mask generator. It contributes no input bits or advice. -/
@[no_expose] def emitMask (q : Query) : Transducer :=
  (emitLeafMask lengthQuery).comp (blankLength (fixed q))

theorem emitMask_read (q : Query) (t : Input) :
    read ((emitMask q).output t).toList = some ⟨_,maskProgram (q.eval t 0)⟩ := by
  let v := (blankLength (fixed q)).output t
  have h : v.length = q.eval t 0 := fixed_eval q t 0
  have pow : 2*2^treeHeight v.length ≤ (v.length+2)^4 := by
    have width := width_le v.length
    rw [show ShorOrdinaryZeroReadout.width v.length = v.length+1+workWidth v.length from rfl,
      workWidth_eq] at width
    have dim : 4*(v.length+1) ≤ (v.length+2)^2 := by nlinarith
    have mul := Nat.pow_le_pow_right (show 0 < v.length+2 by omega) (by decide : 2≤4)
    exact (show 2*2^treeHeight v.length ≤ 4*(v.length+1) by omega).trans (dim.trans mul)
  have mask := emitLeafMask_read lengthQuery v (by rw [lengthQuery_eval]; exact pow)
  dsimp only at mask
  rw [lengthQuery_eval,h] at mask
  exact mask

/-- All seven physical stages of the ordinary zero test, on a chart
whose only varying parameter is the source-computed input width. -/
@[no_expose] def emit (q : Query) : Transducer :=
  serialGen (emitLoad q) <|
  serialGen (emitMask q) <|
  serialGen (emitPass true q) <|
  serialGen (emitRootCopy q) <|
  serialGen (emitPass false q) <|
  serialGen (emitMask q) (emitLoad q)

theorem emit_read (q : Query) (t : Input) :
    read ((emit q).output t).toList = some ⟨_,ShorOrdinaryZeroBody.program (q.eval t 0)⟩ := by
  have parsed := serialGen_read _ _ _ _ _ _ (emitLoad_read q t) <|
    serialGen_read _ _ _ _ _ _ (emitMask_read q t) <|
    serialGen_read _ _ _ _ _ _ (emitPass_read true q t) <|
    serialGen_read _ _ _ _ _ _ (emitRootCopy_read q t) <|
    serialGen_read _ _ _ _ _ _ (emitPass_read false q t) <|
    serialGen_read _ _ _ _ _ _ (emitMask_read q t) (emitLoad_read q t)
  simpa only [emit,ShorOrdinaryZeroBody.program,pass,List.append_assoc,
    Bool.false_eq_true,ite_true,ite_false] using parsed

theorem emit_workspace (q : Query) :
    ∃ C, ∀ n, (emit q).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emit q).workspaceBits_le⟩

open Exact.FanoutExpansion (IsOrdinary OrdinaryProgram)

private theorem ordinaryGate_canonical {w : ℕ} (c : GateCode) (g : Gate (Fin w))
    (h : c.decode w = some g) (ordinary : IsOrdinary g) : c = GateCode.encode g := by
  cases c with
  | H r | S r | T r =>
    simp only [GateCode.decode,GateCode.decodeWire] at h
    split at h
    · simp at h
      subst g
      rfl
    · simp at h
  | cnot r s =>
    simp only [GateCode.decode,GateCode.decodeWire] at h
    split at h
    · next valid =>
      by_cases good : s < w
      · simp only [good,dite_true] at h
        let a : Fin w := ⟨r,valid⟩
        let b : Fin w := ⟨s,good⟩
        change (if k : a ≠ b then some (Gate.cnot a b k) else none) = some g at h
        split at h
        · simp only [Option.some.injEq] at h
          subst g
          rfl
        · simp at h
      · simp [good] at h
    · simp at h
  | fanout r ts =>
    simp only [GateCode.decode] at h
    cases he : GateCode.decodeWire w r with
    | none => simp [he] at h
    | some rr =>
      rw [he] at h
      change ((ts.mapM (GateCode.decodeWire w)).bind fun vs =>
        if k : rr ∉ vs.toFinset then some (Gate.fanout rr vs.toFinset k) else none) = some g at h
      cases ht : ts.mapM (GateCode.decodeWire w) with
      | none => simp [ht] at h
      | some vs =>
        rw [ht,Option.bind_some] at h
        split at h
        · simp only [Option.some.injEq] at h
          subst g
          exact ordinary.elim
        · simp at h

private theorem mapM_canonical {A B : Type} (decode : A → Option B) (encode : B → A)
    (ok : B → Prop) (inv : ∀ a b, decode a = some b → ok b → a = encode b)
    (as : List A) (bs : List B) (h : as.mapM decode = some bs) (fine : ∀ b ∈ bs, ok b) :
    as = bs.map encode := by
  induction as generalizing bs with
  | nil => simp at h; simp [← h]
  | cons a as ih =>
    rw [List.mapM_cons] at h
    cases ha : decode a with
    | none => simp [ha] at h
    | some b =>
      cases hs : as.mapM decode with
      | none => simp [ha,hs] at h
      | some rest =>
        simp only [ha,hs] at h
        change some (b::rest) = some bs at h
        simp only [Option.some.injEq] at h
        subst bs
        rw [List.map_cons,← inv a b ha (fine b (by simp)),
          ← ih rest hs (fun v mem => fine v (List.mem_cons_of_mem _ mem))]

private theorem ordinaryClock_canonical {w : ℕ} (c : List GateCode) (l : Layer (Fin w))
    (h : decodeClock w c = some l) (ordinary : ∀ g ∈ l.gates, IsOrdinary g) :
    c = l.gates.map GateCode.encode := by
  unfold decodeClock at h
  cases mem : c.mapM (GateCode.decode w) with
  | none => simp [mem] at h
  | some gs =>
    rw [mem] at h
    change (if k : gs.Pairwise (fun g g' => Disjoint g.support g'.support) then some
      (⟨gs,k⟩ : Layer (Fin w)) else none) = some l at h
    split at h
    · simp only [Option.some.injEq] at h
      subst l
      exact mapM_canonical _ _ IsOrdinary ordinaryGate_canonical _ _ mem ordinary
    · simp at h

private theorem ordinaryBytes_canonical {w : ℕ} (p : Program (Fin w)) (t : Input)
    (h : read t.toList = some ⟨w,p⟩) (ordinary : OrdinaryProgram p) :
    t = Input.ofList (encode p).bits := by
  cases hparse : parse t.toList with
  | none => simp [CircuitCode.read,hparse] at h
  | some c =>
    cases hdecode : c.decode with
    | none => simp [CircuitCode.read,hparse,hdecode] at h
    | some v =>
      have eq : (⟨c.width,v⟩ : Σ n, Program (Fin n)) = ⟨w,p⟩ := by
        simpa [CircuitCode.read,hparse,hdecode] using h
      obtain ⟨hw,hp⟩ := Sigma.mk.inj_iff.mp eq
      subst w
      have ep : v = p := eq_of_heq hp
      subst v
      have clocks : c.clocks = p.map (fun l => l.gates.map GateCode.encode) :=
        mapM_canonical _ _ (fun l => ∀ g ∈ l.gates, IsOrdinary g)
          ordinaryClock_canonical _ _ hdecode (fun l hl g hg => ordinary l hl g hg)
      have enc : c = encode p := by
        cases c
        simp only [encode] at *
        congr 1
      rw [← Input.ofList_toList t,parse_bytes _ _ hparse]
      exact congrArg (fun c' : CircuitCode => Input.ofList c'.bits) enc

/-- The uniform output is the canonical ordinary encoding, so it can
be sent directly to the ordinary circuit compiler. -/
theorem emit_output (q : Query) (t : Input) :
    (emit q).output t = Input.ofList (encode (ShorOrdinaryZeroBody.program (q.eval t 0))).bits :=
  ordinaryBytes_canonical _ _ (emit_read q t) (ShorOrdinaryZeroBody.program_ordinary _)

end DepthReduction.Uniform.ShorOrdinaryZeroBodyEmit

module

public import DepthReduction.Uniform.ShorCountingReadoutBankChart

/-! # Emit each repeated zero-readout clock directly on the count frame -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountingReadoutBankEmit

open Circuit CircuitCode
open ShorCountingReadoutEmit (emitCount emitCount_output)
open ShorCountingReadoutBankChart
open ShorManySumRadixFlagScatter (probes)
open ShorCRTEqualityLeavesEmit (localWidth)
open ShorWideCorrectionTape (emitUnary emitUnary_output)
open TerminalSeedSerialize ShorCountTree ShorResidueSource SerializedCircuitRoute
open ShorProductCoefficientStream ShorProductExtensionPacking ShorProductReciprocalRows
open ShorIntervalTreeClock (gates rename_gates family_gates)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

private def N := smallQuery
private def a (op : Arith) := Query.arithAt op
private def one := N 1
private def side (u : Query) := a .add u one

private def clockAt (u : Query) :=
  let m := emitCount u
  Query.pullback clockCountQuery m.lengthQuery m.bitQuery

private def gateAt (u c : Query) := gateCount 0 (emitCount u) (N 0) c

private def clockRowSize (u : Query) : Query :=
  a .mul (side u) (gateAt u (positionQuery (clockAt u).outputDegree))

private def siteAt (u c rank : Query) : Query := a .div rank (gateAt u c)
private def withinSite (u c rank : Query) : Query := a .mod rank (gateAt u c)

private def routedAddress (u site j : Query) : Query :=
  a .sub (totalAt u) (a .sub (totalAt u) (portAt u site j))

private def localBytes (u : Query) : Query := Query.reindex (emitCount u).lengthQuery (N 0)

private def fieldLength (u c g : Query) : Query :=
  fieldCount 0 (emitCount u) (N 0) c (withinSite u c g)

private def fieldPayload (u c g f : Query) : Query :=
  routedField 0 (emitCount u) (routedAddress u (siteAt u c g)) (N 0) c (withinSite u c g) f

private def stride (u : Query) : Query := a .add (a .add (totalAt u) (localBytes u)) one

private def emitClock (u : Query) : Transducer :=
  emitIndexedGateRow (clockAt u).outputDegree (clockRowSize u) (localBytes u)
    (stride u) (fieldLength u) (fieldPayload u)

/-- Stream the sites in lockstep. Each emitted clock rereads the same
local clock and routes its records to the occupied site coordinates. -/
@[no_expose] def emit (u : Query) : Transducer :=
  (emitUnary (totalAt u)).append (indexedRecordList (clockAt u) (emitClock u))

theorem emit_workspace (u : Query) :
    ∃ C, ∀ n, (emit u).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emit u).workspaceBits_le⟩

def boundedAddress (u site j : ℕ) : ℕ := min (bankWidth u) (address u site j)

theorem row_nonempty {u g i : ℕ} (h : i < (u+1)*g) : 0 < g := by
  by_contra! hne
  have z : g = 0 := by omega
  simp [z] at h

/-- Clock rows indexed by site-major gate rank. -/
def bankRow (u : ℕ) (gates : List GateCode) : List GateCode :=
  List.ofFn fun i : Fin ((u+1)*gates.length) =>
    (gates[i.val%gates.length]'(Nat.mod_lt _ (row_nonempty i.isLt))).mapWires
      (boundedAddress u (i.val/gates.length))

private theorem bankRow_length (u : ℕ) (gates : List GateCode) :
    (bankRow u gates).length = (u+1)*gates.length := by simp [bankRow]

private theorem bankRow_get (u : ℕ) (gates : List GateCode) (i : ℕ) (fit : i < (bankRow u gates).length) :
    (bankRow u gates)[i] =
      (gates[i%gates.length]'(Nat.mod_lt _ (row_nonempty (by
        simpa only [bankRow_length] using fit : i < (u+1)*gates.length)))).mapWires
        (boundedAddress u (i/gates.length)) := by
  simp [bankRow]

private theorem sameField {g h : GateCode} (e : g = h) (k : ℕ)
    (x : k < (nativeGateFields g).length) (y : k < (nativeGateFields h).length) :
    (nativeGateFields g)[k] = (nativeGateFields h)[k] := by
  subst h
  rfl

private theorem routedAddress_eval (u site j : Query) (t : Input) (n i : ℕ)
    (val : ∀ i, u.eval t i = n) :
    (routedAddress u site j).eval t i = boundedAddress n (site.eval t i) (j.eval t i) := by
  simp only [routedAddress,a,Query.eval,Arith.eval,boundedAddress,totalAt_eval _ _ _ i val,
    portAt_eval _ _ _ _ _ i val]
  omega

private theorem localBytes_eval (u : Query) (t : Input) (c : CircuitCode) (i : ℕ)
    (output : (emitCount u).output t = Input.ofList c.bits) :
    (localBytes u).eval t i = c.bits.length := by
  change (emitCount u).lengthQuery.eval t ((N 0).eval t i) = _
  rw [show (N 0).eval t i = 0 from smallQuery_eval ..]
  exact congrArg Input.length output

private theorem stride_eval (u : Query) (t : Input) (n i : ℕ) (c : CircuitCode)
    (val : ∀ i, u.eval t i = n) (output : (emitCount u).output t = Input.ofList c.bits) :
    (stride u).eval t i = bankWidth n+c.bits.length+1 := by
  simp only [stride,a,Query.eval,Arith.eval,totalAt_eval _ _ _ i val,
    localBytes_eval _ _ _ i output,one,N,smallQuery_eval]

private theorem siteAt_eval (u c g : Query) (t : Input) (code : CircuitCode) (i : ℕ)
    (j : Fin code.clocks.length) (h : c.eval t i = j.val)
    (output : (emitCount u).output t = Input.ofList code.bits) :
    (siteAt u c g).eval t i = g.eval t i / code.clocks[j.val].length := by
  change g.eval t i / (gateAt u c).eval t i = _
  rw [gateAt,gateCount_eval 0 (emitCount u) (N 0) c t code i 0 j
    (smallQuery_eval ..) h (by simp) (by simpa using output)]

private theorem withinSite_eval (u c g : Query) (t : Input) (code : CircuitCode) (i : ℕ)
    (j : Fin code.clocks.length) (h : c.eval t i = j.val)
    (output : (emitCount u).output t = Input.ofList code.bits) :
    (withinSite u c g).eval t i = g.eval t i % code.clocks[j.val].length := by
  change g.eval t i % (gateAt u c).eval t i = _
  rw [gateAt,gateCount_eval 0 (emitCount u) (N 0) c t code i 0 j
    (smallQuery_eval ..) h (by simp) (by simpa using output)]

private theorem emitClock_output (u : Query) (t : Input) (n : ℕ) (c : CircuitCode)
    (val : ∀ i, u.eval t i = n) (output : (emitCount u).output t = Input.ofList c.bits)
    (j : Fin c.clocks.length) (request : j.val < (t.length+2)^(clockAt u).outputDegree) :
    indexedOutput (clockAt u).outputDegree (emitClock u) t j.val =
      Input.ofList (putList putGate (bankRow n c.clocks[j.val])) := by
  let row := c.clocks[j.val]
  let full := bankRow n row
  have source : indexedOutput 0 (emitCount u) t 0 = Input.ofList c.bits := by simpa using output
  have count : (clockRowSize u).eval t j.val = full.length := by
    change (side u).eval t j.val *
      (gateAt u (positionQuery (clockAt u).outputDegree)).eval t j.val = _
    rw [bankRow_length]
    have h := gateCount_eval 0 (emitCount u) (N 0) (positionQuery (clockAt u).outputDegree)
      t c j.val 0 j (smallQuery_eval ..) (positionQuery_eval _ _ _ request) (by simp) source
    rw [show (side u).eval t j.val = n+1 by simp [side,a,Query.eval,Arith.eval,val,one,N,smallQuery_eval],
      gateAt,h]
  have idx (g : Fin full.length) : g.val%row.length < row.length :=
    Nat.mod_lt _ (row_nonempty (by simpa only [full,bankRow_length] using g.isLt : g.val < (n+1)*row.length))
  unfold emitClock
  refine emitIndexedGateRow_output _ _ _ _ _ _ _ _ request full c.bits.length count
    (localBytes_eval _ _ _ _ output) (by rw [stride_eval _ _ _ _ _ val output]; omega) ?_ ?_ ?_ ?_
  · intro g mem
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
    let l : Fin full.length := ⟨i,hi⟩
    rw [bankRow_get,nodeGateFields_length_map]
    exact (fieldSize c j ⟨i%row.length,idx l⟩).le
  · intro g mem f hf
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
    let l : Fin full.length := ⟨i,hi⟩
    rw [bankRow_get] at hf
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hf
    have old : k < (nativeGateFields (row[i%row.length]'(idx l))).length := by
      rwa [nodeGateFields_length_map] at hk
    have bound := originalField_lt c j ⟨i%row.length,idx l⟩ ⟨k,old⟩
    rw [stride_eval _ _ _ _ _ val output,nodeGateFields_map _ _ _ old]
    split
    · have h := min_le_left (bankWidth n)
        (address n (i/row.length) (nativeGateFields (row[i%row.length]'(idx l)))[k])
      exact h.trans_lt (by omega)
    · exact bound.trans (by omega)
  · intro g cQ gQ i cj gj
    rw [bankRow_get,nodeGateFields_length_map]
    exact fieldCount_eval 0 (emitCount u) (N 0) cQ (withinSite u cQ gQ)
      t c i 0 j ⟨g.val%row.length,idx g⟩ (smallQuery_eval ..) cj
      (by rw [withinSite_eval _ _ _ _ _ _ _ cj output,gj]) (by simp) source
  · intro g f cQ gQ fQ i _ cj gj fj
    let k : ℕ := f.val
    have old : k < (nativeGateFields (row[g.val%row.length]'(idx g))).length := by
      have h : k < (nativeGateFields full[g.val]).length := f.isLt
      rwa [bankRow_get,nodeGateFields_length_map] at h
    have raw := routedField_eval 0 (emitCount u) (routedAddress u (siteAt u cQ gQ)) (N 0)
      cQ (withinSite u cQ gQ) fQ t c i 0 j ⟨g.val%row.length,idx g⟩ ⟨k,old⟩
      (smallQuery_eval ..) cj (by rw [withinSite_eval _ _ _ _ _ _ _ cj output,gj]) fj
      (by simp) source (boundedAddress n (g.val/row.length))
      (fun p => by rw [routedAddress_eval _ _ _ _ _ _ val,siteAt_eval _ _ _ _ _ _ _ cj output,gj])
    exact raw.trans (sameField (bankRow_get _ _ _ g.isLt) k f.isLt
      (by rw [nodeGateFields_length_map]; exact old)).symm

def bankCode (n : ℕ) (c : CircuitCode) : CircuitCode :=
  ⟨bankWidth n,c.clocks.map (bankRow n)⟩

private theorem emit_code (u : Query) (t : Input) (n : ℕ) (c : CircuitCode)
    (val : ∀ i, u.eval t i = n) (output : (emitCount u).output t = Input.ofList c.bits) :
    (emit u).output t = Input.ofList (bankCode n c).bits := by
  have clockSize : (clockAt u).eval t 0 = c.clocks.length := by
    change clockCountQuery.eval ((emitCount u).output t) 0 = _
    rw [output,clockCountQuery_eval]
  rw [emit,Transducer.append_output,emitUnary_output,totalAt_eval _ _ _ _ val,
    indexedRecordList_output,clockSize,Input.append_ofList]
  simp only [bankCode,bits,putList,List.length_map,List.flatMap_map]
  apply congrArg Input.ofList
  congr 2
  change (List.range c.clocks.length).flatMap _ =
    c.clocks.flatMap (fun gs => putList putGate (bankRow n gs))
  rw [← List.map_coe_finRange_eq_range,List.flatMap_map]
  conv_rhs => rw [← List.ofFn_getElem (xs := c.clocks),List.ofFn_eq_map,List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  have small := j.isLt.trans (clockSize ▸ (clockAt u).eval_lt t 0)
  rw [emitClock_output _ _ _ _ val output j small,Input.toList_ofList]

theorem emit_output (u : Query) (t : Input) (n : ℕ) (val : ∀ i, u.eval t i = n)
    (large : 8 ≤ n) :
    (emit u).output t =
      Input.ofList (bankCode n (encode (ShorCountingReadoutEmit.program (probes n)))).bits :=
  emit_code u t n _ val (emitCount_output u t n (val 0) large)

private theorem bankRow_flat (u : ℕ) (gs : List GateCode) :
    bankRow u gs = (List.finRange (u+1)).flatMap (fun j =>
      gs.map (GateCode.mapWires (boundedAddress u j.val))) := by
  rw [bankRow,List.ofFn_mul,List.flatten_eq_flatMap,List.ofFn_eq_map,List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  apply List.ext_getElem (by simp)
  intro k kc kd
  have inside : k < gs.length := by simpa using kd
  have pos : 0 < gs.length := by omega
  have d : (j.val*gs.length+k)/gs.length = j.val := by
    rw [Nat.mul_comm j.val,Nat.mul_add_div pos,Nat.div_eq_of_lt inside,Nat.add_zero]
  have r : (j.val*gs.length+k)%gs.length = k := by
    rw [Nat.mul_comm j.val,Nat.mul_add_mod,Nat.mod_eq_of_lt inside]
  simp only [id_eq,List.getElem_ofFn,List.getElem_map,d,r]

private theorem boundedAddress_site (u : ℕ) (s : ShorManySumRadixFlagReadout.Tests u) (j : SiteWire u) :
    boundedAddress u s.val j.val = (siteEmbedding u s j).val := by
  rw [boundedAddress,← siteEmbedding_address,min_eq_right (siteEmbedding u s j).isLt.le]

private theorem numberedGates (u i : ℕ) :
    gates (numberedProgram u) i = (List.finRange (u+1)).flatMap (fun s =>
      (gates (ShorCountingReadoutEmit.program (probes u)) i).map
        (Gate.rename (siteEmbedding u s))) := by
  rw [numberedProgram,rename_gates]
  unfold ShorCountingReadoutEmit.bank ShorManySumRadixFlagReadout.program ShorManySumRadixFlagBank.program
  rw [family_gates,List.map_flatMap]
  apply List.flatMap_congr
  intro s _
  rw [ShorCountingReadoutEmit.siteProgram,rename_gates]
  simp only [List.map_map,Function.comp_def,Manuscript.Pair.gate_rename_rename]
  rfl

private theorem numberedLength (u : ℕ) :
    (numberedProgram u).length = (ShorCountingReadoutEmit.program (probes u)).length := by
  let p := ShorCountingReadoutEmit.siteProgram (probes u)
  let is := List.finRange (u+1)
  have d : ∀ (ls : List (Fin (u+1))), depth (FamilyPreparation.runTogether
      (fun _ => Exact.SmallArithmetic.Logical (probes u) ⊕ ShorCountingReadoutEmit.Work (probes u))
      (fun _ => p) ls) = if ls = [] then 0 else depth p := by
    intro ls
    induction ls with
    | nil => rfl
    | cons j js ih =>
      rw [FamilyPreparation.runTogether,parallel_depth,ih]
      cases js <;> simp
  have live : is ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [is] at this
  unfold numberedProgram ShorCountingReadoutEmit.bank ShorManySumRadixFlagReadout.program
    ShorManySumRadixFlagBank.program FamilyPreparation.program
  simp only [List.length_map]
  rw [show (parallel _ []).length = max (depth (FamilyPreparation.runTogether _ (fun _ => p) is)) 0
    from parallel_depth _ _, max_zero, d is,ite_eq_right live]
  simp only [p,ShorCountingReadoutEmit.siteProgram,depth,List.length_map]

private theorem bankDecodeRow (u : ℕ) (i : ℕ)
    (live : i < (ShorCountingReadoutEmit.program (probes u)).length) :
    decodeClock (bankWidth u)
      (bankRow u ((ShorCountingReadoutEmit.program (probes u))[i].gates.map GateCode.encode)) =
      some ((numberedProgram u)[i]'(by rw [numberedLength]; exact live)) := by
  let p := ShorCountingReadoutEmit.program (probes u)
  have hpLive : i < p.length := live
  have hqLive : i < (numberedProgram u).length := by rw [numberedLength]; exact live
  have hp : gates p i = p[i].gates := by
    simp only [gates,List.getElem?_eq_getElem hpLive,Option.getD_some]
  have hq : gates (numberedProgram u) i =
      ((numberedProgram u)[i]'(by rw [numberedLength]; exact live)).gates := by
    simp only [gates,List.getElem?_eq_getElem (show i<(numberedProgram u).length by
      rw [numberedLength]; exact live),Option.getD_some]
  rw [decodeClock,bankRow_flat]
  have rows : (((List.finRange (u+1)).flatMap fun s =>
    (p[i].gates.map GateCode.encode).map (GateCode.mapWires (boundedAddress u s.val))).mapM
    (GateCode.decode (bankWidth u))) = some (gates (numberedProgram u) i) := by
    rw [numberedGates,show ShorCountingReadoutEmit.program _ = p from rfl,hp]
    generalize List.finRange (u+1) = ls
    induction ls with
    | nil => rfl
    | cons s ls ih =>
      have rowLocal :
          (((p[i].gates.map GateCode.encode).map (GateCode.mapWires (boundedAddress u s.val))).mapM
            (GateCode.decode (bankWidth u))) = some (p[i].gates.map (Gate.rename (siteEmbedding u s))) := by
        generalize p[i].gates = gs
        induction gs with
        | nil => rfl
        | cons g gs ih =>
          simp only [List.map_cons,List.mapM_cons,
            GateCode.decode_mapWires_encode _ _ (boundedAddress_site u s) g,ih]
          rfl
      rw [List.flatMap_cons,List.flatMap_cons,List.mapM_append,rowLocal,ih]
      rfl
  rw [rows,hq]
  change (if h : _ then _ else _) = _
  rw [dite_eq_left (numberedProgram u)[i].disjoint]

theorem bankCode_decode (u : ℕ) :
    (bankCode u (encode (ShorCountingReadoutEmit.program (probes u)))).decode =
      some (numberedProgram u) := by
  let p := ShorCountingReadoutEmit.program (probes u)
  let q := numberedProgram u
  change ((p.map fun l => l.gates.map GateCode.encode).map (bankRow u)).mapM
    (decodeClock (bankWidth u)) = some q
  rw [← show List.ofFn (fun j : Fin p.length => p[j.val]) = p from List.ofFn_getElem,
    List.ofFn_eq_map,List.map_map,List.map_map,List.mapM_map]
  have all : (List.finRange p.length).mapM
      (fun j => decodeClock (bankWidth u) (bankRow u (p[j.val].gates.map GateCode.encode))) =
      some ((List.finRange p.length).map (fun j => q[j.val]'(by rw [numberedLength]; exact j.isLt))) := by
    generalize List.finRange p.length = ls
    induction ls with
    | nil => rfl
    | cons j ls ih => rw [List.mapM_cons,List.map_cons,bankDecodeRow u _ j.isLt,ih]; rfl
  change (List.finRange p.length).mapM
    (fun j => decodeClock (bankWidth u) (bankRow u (p[j.val].gates.map GateCode.encode))) = some q
  rw [all,← List.ofFn_eq_map]
  congr 1
  apply List.ext_getElem (by simpa using (numberedLength u).symm)
  intro k h₁ h₂
  simp

/-- The guarded arity range matches the growing single-site emitter.
No circuit or placement table is supplied on the input. -/
theorem emit_read (u : Query) (t : Input) (n : ℕ) (val : ∀ i, u.eval t i = n)
    (large : 8 ≤ n) :
    read ((emit u).output t).toList = some ⟨bankWidth n,numberedProgram n⟩ := by
  rw [emit_output u t n val large,Input.toList_ofList,read_bits,bankCode_decode]
  rfl

end DepthReduction.Uniform.ShorCountingReadoutBankEmit

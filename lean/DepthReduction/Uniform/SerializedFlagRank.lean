module

public import DepthReduction.Uniform.SerializedFlag

/-! # Canonical flag-site ranks from encoded ordinary circuits

Within a clock, number T sites by ascending wire index. The global
number first counts T sites in earlier clocks. Both counts are made by
the fixed tape scanner, without using a choice of equivalence on the
manuscript's flag wire types.
-/

@[expose] public section

namespace DepthReduction.Uniform.SerializedScan

open CircuitCode

def rankClock : Expr 12 := clockIndex.place scanPorts

def rankWire : Expr 12 := slotIndex.place scanPorts

def precedesTWire (wire : ℕ) (g : GateCode) : Bool :=
  (g.tWire.map fun q => decide (q < wire)).getD false

def rowTRank (gs : List GateCode) (wire : ℕ) : ℕ :=
  (gs.filter (precedesTWire wire)).length

def countRankGate : Code 12 := .seq scanGate (.branch isClifford .skip
  (.branch (.arith .less (.reg 2) rankWire) (bump 10) .skip))

theorem countRankGate_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 12 → Fin cap) (g : GateCode) (front suffix : List Bool)
    (tape : input = Input.ofList (front ++ putGate g ++ suffix))
    (fits : input.length < cap) (start : (s 0).val = front.length)
    (room : (s 10).val+1 < cap) (wire : ℕ)
    (key : ∀ u : Fin 12 → Fin cap, (rankWire.eval (by omega : 0 < cap) input pos u).val = wire) :
    let t := countRankGate.run (by omega : 0 < cap) input pos s
    (t 0).val = front.length + (putGate g).length ∧
      (t 10).val = (s 10).val + (precedesTWire wire g).toNat ∧
      ∀ j : Fin 12, 5 ≤ j.val → j ≠ 10 → t j = s j := by
  have hp : 0 < cap := by omega
  let u := scanGate.run hp input pos s
  obtain ⟨cur,tag,port,frame⟩ := scanGate_correct input pos hcap s g front suffix tape fits start
  have flag := isClifford_eval input pos hcap u g tag
  have cmp : ((Expr.arith .less (.reg 2) rankWire).eval hp input pos u).val =
      if primary g < wire then 1 else 0 := by
    change (Arith.eval .less (u 2).val (rankWire.eval hp input pos u).val) % cap = _
    have uq : (u 2).val = primary g := port
    rw [uq,key u]
    simp only [Arith.eval]
    split <;> simp [Nat.mod_eq_of_lt (show 1 < cap by omega)]
  have run : countRankGate.run hp input pos s =
      if precedesTWire wire g then (bump 10).run hp input pos u else u := by
    change (if (isClifford.eval hp input pos u).val = 0 then
        (if ((Expr.arith .less (.reg 2) rankWire).eval hp input pos u).val = 0 then
          u else (bump 10).run hp input pos u) else u) = _
    rw [flag,cmp]
    cases g with
    | H _ | S _ | cnot _ _ | fanout _ _ => simp [precedesTWire,GateCode.tWire]
    | T i => by_cases hi : i < wire <;> simp [precedesTWire,GateCode.tWire,primary,hi]
  have cnt : (u 10).val = (s 10).val := congrArg Fin.val (frame 10 (by decide))
  rw [run]
  cases hit : precedesTWire wire g with
  | false => exact ⟨cur,by simpa using cnt,fun j hj _ => frame j hj⟩
  | true =>
    simp only [ite_true,bump,Code.run,Expr.eval,Arith.eval,Nat.mod_eq_of_lt (show 1 < cap by omega)]
    have incr : (u 10).val+1 < cap := by rwa [cnt]
    simp only [Nat.mod_eq_of_lt incr, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 12) ≠ 10)]
    refine ⟨cur, by simp [cnt],?_⟩
    intro j hj hn
    exact (Function.update_of_ne hn _ _).trans (frame j hj)

theorem countRankGates_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 12 → Fin cap) (gs : List GateCode) (front suffix : List Bool)
    (tape : input = Input.ofList (front ++ gs.flatMap putGate ++ suffix))
    (fits : input.length < cap) (start : (s 0).val = front.length)
    (room : (s 10).val + gs.length < cap) (wire : ℕ)
    (key : ∀ u : Fin 12 → Fin cap, (rankWire.eval (by omega : 0 < cap) input pos u).val = wire) :
    let t := (countRankGate.run (by omega : 0 < cap) input pos)^[gs.length] s
    (t 0).val = front.length + (gs.flatMap putGate).length ∧
      (t 10).val = (s 10).val + rowTRank gs wire ∧
      ∀ j : Fin 12, 5 ≤ j.val → j ≠ 10 → t j = s j := by
  induction gs generalizing s front with
  | nil => exact ⟨by simpa using start, by simp [rowTRank], fun _ _ _ => rfl⟩
  | cons g gs ih =>
    let u := countRankGate.run (by omega : 0 < cap) input pos s
    have gateTape : input = Input.ofList (front ++ putGate g ++ (gs.flatMap putGate ++ suffix)) := by
      simpa only [List.flatMap_cons,List.append_assoc] using tape
    obtain ⟨p1,n1,f1⟩ := countRankGate_correct input pos hcap s g front _
      gateTape fits start (by simp only [List.length_cons] at room; omega) wire key
    have tail : input = Input.ofList ((front ++ putGate g) ++ gs.flatMap putGate ++ suffix) := by
      simpa only [List.flatMap_cons,List.append_assoc] using tape
    have n1' : (u 10).val = (s 10).val + (precedesTWire wire g).toNat := n1
    have fit : (u 10).val+gs.length < cap := by
      have h : (precedesTWire wire g).toNat ≤ 1 := by cases precedesTWire wire g <;> decide
      simp only [List.length_cons] at room
      omega
    obtain ⟨p2,n2,f2⟩ := ih u (front ++ putGate g) tail
      (by simpa only [List.length_append] using p1) fit key
    simp only [List.length_cons,Function.iterate_succ_apply,List.flatMap_cons,List.length_append]
    refine ⟨by simpa only [List.length_append,Nat.add_assoc] using p2,?_,fun j hj hn =>
      (f2 j hj hn).trans (f1 j hj hn)⟩
    rw [n2,n1']
    cases hit : precedesTWire wire g <;> simp [rowTRank,hit]
    omega

def countRankRow : Code 12 :=
  .seq (unary 0 6) (.seq (.set 10 (.const 0)) (.repeat (.reg 6) countRankGate))

theorem countRankRow_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 12 → Fin cap) (gs : List GateCode) (front suffix : List Bool)
    (tape : input = Input.ofList (front ++ putList putGate gs ++ suffix))
    (fits : input.length < cap) (start : (s 0).val = front.length) (room : gs.length < cap) (wire : ℕ)
    (key : ∀ u : Fin 12 → Fin cap, (rankWire.eval (by omega : 0 < cap) input pos u).val = wire) :
    let t := countRankRow.run (by omega : 0 < cap) input pos s
    (t 0).val = front.length + (putList putGate gs).length ∧ (t 10).val = rowTRank gs wire ∧
      t 9 = s 9 := by
  have hp : 0 < cap := by omega
  let u := (unary 0 6).run hp input pos s
  let v := Function.update u 10 ⟨0, hp⟩
  have head : input = Input.ofList (front ++ putNat gs.length ++ (gs.flatMap putGate ++ suffix)) := by
    simpa only [putList,List.append_assoc] using tape
  obtain ⟨uc,un,uf⟩ := unary_correct input pos (by omega : 1 < cap) s 0 6 (by decide)
    front (gs.flatMap putGate ++ suffix) gs.length head fits start
  have tail : input = Input.ofList ((front ++ putNat gs.length) ++ gs.flatMap putGate ++ suffix) := by
    simpa only [putList,List.append_assoc] using tape
  have vc : (v 0).val = (front ++ putNat gs.length).length := by
    simpa only [v,Function.update_of_ne (by decide : (0 : Fin 12) ≠ 10),List.length_append] using uc
  have vr : (v 10).val + gs.length < cap := by simp [v,room]
  have vn : (v 6).val = gs.length := by
    simpa only [v,Function.update_of_ne (by decide : (6 : Fin 12) ≠ 10)] using un
  obtain ⟨cur,rank,frame⟩ := countRankGates_correct input pos hcap v gs (front ++ putNat gs.length)
    suffix tail fits vc vr wire key
  have run : countRankRow.run hp input pos s =
      (countRankGate.run hp input pos)^[gs.length] v := by
    change (countRankGate.run hp input pos)^[(v 6).val] v = _
    rw [vn]
  rw [run]
  exact ⟨by simpa only [putList,List.length_append,Nat.add_assoc] using cur,
    by simpa [v] using rank, (frame 9 (by decide) (by decide)).trans
      ((Function.update_of_ne (by decide : (9 : Fin 12) ≠ 10) _ _).trans
        (uf 9 (by decide) (by decide)))⟩

private theorem rankPayload_length (rows : List (List GateCode)) :
    (rows.map List.length).sum ≤ (rows.flatMap (putList putGate)).length := by
  induction rows with
  | nil => rfl
  | cons l rows ih =>
    have h : l.length ≤ (putList putGate l).length := by simp [putList,putNat]
    simpa only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append] using
      Nat.add_le_add h ih

/-- Keep the number of earlier T sites in register 9 and the
number of earlier wires with a T in the selected row in register 10. -/
def scanFlagRank : Code 12 := .seq (unary 0 7) (.seq (unary 0 5)
  (.seq (.repeat rankClock accumulateFlagRow) countRankRow))

/-- The argument packs a clock and original wire index. Global ranks
include all T sites in preceding clocks. -/
def flagRankQuery (global : Bool) : Query := .counter
  ⟨11,2,.seq scanFlagRank (.set 0 (if global then .arith .add (.reg 9) (.reg 10) else .reg 10))⟩

theorem flagRankQuery_eval_of_shape (c : CircuitCode) (before after : List (List GateCode))
    (gs : List GateCode) (shape : c.clocks = before ++ gs :: after)
    (wire : ℕ) (wireBound : wire ≤ c.bits.length) (global : Bool) :
    (flagRankQuery global).eval (Input.ofList c.bits) (gatePosition c before.length wire) =
      (if global then rowsTTotal before else 0) + rowTRank gs wire := by
  let input := Input.ofList c.bits
  let pos := gatePosition c before.length wire
  let cap := (input.length+2)^3
  have hc : 4 < cap := by
    have h : 2^3 ≤ cap := Nat.pow_le_pow_left (by omega) _
    omega
  have hp : 0 < cap := by omega
  have fits : input.length+1 < cap := by
    have h : input.length+2 ≤ cap := by
      dsimp [cap]
      simpa using Nat.pow_le_pow_right (by omega : 0 < input.length+2) (by decide : 1 ≤ (3 : ℕ))
    omega
  have payload : c.clocks.flatMap (putList putGate) =
      before.flatMap (putList putGate) ++ putList putGate gs ++ after.flatMap (putList putGate) := by
    rw [shape,List.flatMap_append,List.flatMap_cons,List.append_assoc]
  have len : input.length = c.width + c.clocks.length + 2 +
      (c.clocks.flatMap (putList putGate)).length := by
    simp [input,Input.ofList,bits,putList,putNat]
    omega
  have rowLt : before.length < input.length+1 := by
    have h : before.length ≤ c.clocks.length := by rw [shape]; simp
    omega
  have wireLt : wire < input.length+1 := by
    change wire < c.bits.length+1
    omega
  have ibound : pos < cap := calc
    pos < before.length*(input.length+1)+(input.length+1) := Nat.add_lt_add_left wireLt _
    _ = (before.length+1)*(input.length+1) := by rw [Nat.add_mul,Nat.one_mul]
    _ ≤ (input.length+2)^2 := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    _ ≤ cap := Nat.pow_le_pow_right (by omega) (by decide)
  have indices (s : Fin 12 → Fin cap) :
      (rankClock.eval hp input pos s).val = before.length ∧
      (rankWire.eval hp input pos s).val = wire := by
    simpa only [pos,gatePosition,input,Input.ofList,rankClock,rankWire,Expr.eval_place] using
      packedIndices input _ _ hp (s ∘ scanPorts) fits wireLt ibound
  have size : (before.map List.length).sum + gs.length ≤ input.length := by
    have h := rankPayload_length before
    have l : gs.length ≤ (putList putGate gs).length := by simp [putList,putNat]
    rw [payload,List.length_append,List.length_append] at len
    omega
  let s : Fin 12 → Fin cap := fun _ => ⟨0,hp⟩
  let a := (unary 0 7).run hp input pos s
  let b := (unary 0 5).run hp input pos a
  have head : input = Input.ofList ([] ++ putNat c.width ++ putList (putList putGate) c.clocks) := rfl
  obtain ⟨ac,_,af⟩ := unary_correct input pos (by omega : 1 < cap) s 0 7 (by decide)
    [] (putList (putList putGate) c.clocks) c.width head (by omega) rfl
  have next : input = Input.ofList (putNat c.width ++ putNat c.clocks.length ++
      c.clocks.flatMap (putList putGate)) := by simp [input,bits,putList,List.append_assoc]
  obtain ⟨bc,_,bf⟩ := unary_correct input pos (by omega : 1 < cap) a 0 5 (by decide)
    (putNat c.width) (c.clocks.flatMap (putList putGate)) c.clocks.length next (by omega)
    (by simpa only [List.length_nil,Nat.zero_add] using ac)
  have zero : (b 9).val = 0 := congrArg Fin.val
    ((bf 9 (by decide) (by decide)).trans (af 9 (by decide) (by decide)))
  let front := putNat c.width ++ putNat c.clocks.length
  let suffix := after.flatMap (putList putGate)
  let prev := before.flatMap (putList putGate)
  have tape : input = Input.ofList (front ++ prev ++ (putList putGate gs ++ suffix)) := by
    simpa only [front,prev,suffix,payload,List.append_assoc] using next
  let d := (accumulateFlagRow.run hp input pos)^[before.length] b
  obtain ⟨dc,dT,_,_⟩ := accumulateFlagRows_correct input pos hc b before front
    (putList putGate gs ++ suffix) tape (by omega) (by simpa only [front,List.length_append] using bc)
    (by rw [zero]; omega)
  have dc' : (d 0).val = (front ++ prev).length := by simpa only [List.length_append,prev] using dc
  let u := countRankRow.run hp input pos d
  obtain ⟨_,uR,uT⟩ := countRankRow_correct input pos hc d gs (front ++ prev) suffix
    (by simpa only [List.append_assoc] using tape) (by omega) dc' (by omega) wire
    (fun v => (indices v).2)
  have rank : (u 10).val = rowTRank gs wire := uR
  have total : (u 9).val = rowsTTotal before := calc
    (u 9).val = (d 9).val := congrArg Fin.val uT
    _ = _ := by simpa only [zero,Nat.zero_add] using dT
  have room : rowsTTotal before + rowTRank gs wire < cap := by
    have h := rowsTTotal_le_gateCount before
    have l : rowTRank gs wire ≤ gs.length := List.length_filter_le ..
    omega
  let result : Expr 12 := if global then .arith .add (.reg 9) (.reg 10) else .reg 10
  have eval : (result.eval hp input pos u).val =
      (if global then rowsTTotal before else 0) + rowTRank gs wire := by
    cases global <;> simp [result,Expr.eval,Arith.eval,rank,total,Nat.mod_eq_of_lt room]
  change ((Code.set 0 result).run hp input pos (countRankRow.run hp input pos
    ((accumulateFlagRow.run hp input pos)^[(rankClock.eval hp input pos b).val] b)) 0).val = _
  rw [(indices b).1]
  simpa only [Code.run,Function.update_self] using eval

theorem flagRankQuery_eval (c : CircuitCode) (clock : Fin c.clocks.length) (wire : ℕ)
    (wireBound : wire ≤ c.bits.length) (global : Bool) :
    (flagRankQuery global).eval (Input.ofList c.bits) (gatePosition c clock.val wire) =
      (if global then rowsTTotal (c.clocks.take clock.val) else 0) +
        rowTRank c.clocks[clock.val] wire := by
  have shape := List.take_append_drop clock.val c.clocks
  rw [List.drop_eq_getElem_cons clock.isLt] at shape
  have h := flagRankQuery_eval_of_shape c (c.clocks.take clock.val) (c.clocks.drop (clock.val+1))
    c.clocks[clock.val] shape.symm wire wireBound global
  simpa only [List.length_take,Nat.min_eq_left clock.isLt.le] using h

open Circuit Manuscript

theorem decode_tWire {w : ℕ} {g : GateCode} {a : Gate (Fin w)}
    (h : g.decode w = some a) : g.tWire = (FlagEncoding.tWire a).map Fin.val := by
  cases g with
  | H i | S i =>
    simp only [GateCode.decode, Option.map_eq_some_iff] at h
    obtain ⟨q, _, rfl⟩ := h
    rfl
  | T i =>
    simp only [GateCode.decode, Option.map_eq_some_iff] at h
    obtain ⟨q, hq, rfl⟩ := h
    simp only [GateCode.tWire, FlagEncoding.tWire, Option.map_some, Option.some.injEq]
    unfold GateCode.decodeWire at hq
    split at hq
    · cases hq
      rfl
    · contradiction
  | cnot c t =>
    cases hc : GateCode.decodeWire w c <;> simp [GateCode.decode, hc] at h
    case some q =>
      cases ht : GateCode.decodeWire w t <;> simp [ht] at h
      case some u =>
        obtain ⟨_, rfl⟩ := h
        rfl
  | fanout c ts =>
    cases hc : GateCode.decodeWire w c <;> simp [GateCode.decode, hc] at h
    case some q =>
      cases ht : ts.mapM (GateCode.decodeWire w) <;> simp [ht] at h
      case some us =>
        obtain ⟨_, rfl⟩ := h
        rfl

/-- The selected native rank counts T wires strictly earlier in numeric order,
irrespective of the gate list's order. -/
def layerTRank {w : ℕ} (l : Layer (Fin w)) (wire : ℕ) : ℕ :=
  ((FlagEncoding.ts l).filter fun q => decide (q.val < wire)).length

private theorem decoded_rank {w : ℕ} (wire : ℕ) (gs : List GateCode)
    (as : List (Gate (Fin w))) (h : gs.mapM (GateCode.decode w) = some as) :
    rowTRank gs wire = ((as.filterMap FlagEncoding.tWire).filter fun q => decide (q.val < wire)).length := by
  induction gs generalizing as with
  | nil =>
    simp at h
    subst as
    rfl
  | cons g gs ih =>
    cases hg : g.decode w with
    | none => simp [hg] at h
    | some a =>
      cases ht : gs.mapM (GateCode.decode w) with
      | none => simp [hg,ht] at h
      | some rest =>
        simp [hg,ht] at h
        subst as
        unfold rowTRank at ih ⊢
        rw [List.filter_cons, List.filterMap_cons, precedesTWire, decode_tWire hg]
        have tail := ih rest ht
        cases key : FlagEncoding.tWire a with
        | none => simpa using tail
        | some q => by_cases lt : q.val < wire <;> simp [lt,tail]

theorem decoded_rowTRank {w : ℕ} {gs : List GateCode} {l : Layer (Fin w)}
    (h : decodeClock w gs = some l) (wire : ℕ) :
    rowTRank gs wire = layerTRank l wire := by
  cases hm : gs.mapM (GateCode.decode w) with
  | none => simp [decodeClock,hm] at h
  | some as =>
    simp [decodeClock,hm] at h
    obtain ⟨_, rfl⟩ := h
    exact decoded_rank wire gs as hm

private theorem mapped_ranks {w : ℕ} (raw : List (List GateCode)) (p : Program (Fin w))
    (ok : raw.mapM (decodeClock w) = some p) (wire : ℕ) :
    raw.map (rowTRank · wire) = p.map (layerTRank · wire) := by
  induction raw generalizing p with
  | nil =>
    simp at ok
    subst p
    rfl
  | cons row raw ih =>
    cases h : decodeClock w row with
    | none => simp [h] at ok
    | some l =>
      cases tail : raw.mapM (decodeClock w) with
      | none => simp [h,tail] at ok
      | some rest =>
        simp [h,tail] at ok
        subst p
        simp [decoded_rowTRank h wire,ih rest tail]

theorem flagRankQuery_decoded {c : CircuitCode} {p : Program (Fin c.width)}
    (ok : c.decode = some p) (clock : Fin p.length) (wire : Fin c.width) (global : Bool) :
    (flagRankQuery global).eval (Input.ofList c.bits) (gatePosition c clock.val wire.val) =
      (if global then ((p.take clock.val).map fun l => (FlagEncoding.ts l).length).sum else 0) +
        layerTRank p[clock.val] wire.val := by
  have counts := decoded_rowTCounts ok
  have length : c.clocks.length = p.length := by
    simpa only [List.length_map] using congrArg List.length counts
  have j : clock.val < c.clocks.length := by rw [length]; exact clock.isLt
  have wireBound : wire.val ≤ c.bits.length := by
    have h : c.width ≤ c.bits.length := by simp [bits, putNat]
    exact wire.isLt.le.trans h
  have counts' := congrArg (fun ls : List ℕ => (ls.take clock.val).sum) counts
  simp only [← List.map_take] at counts'
  have ranks := congrArg (fun ls : List ℕ => ls[clock.val]?) (mapped_ranks c.clocks p ok wire.val)
  simp only [List.getElem?_map,List.getElem?_eq_getElem j,List.getElem?_eq_getElem clock.isLt,
    Option.map_some,Option.some.injEq] at ranks
  rw [flagRankQuery_eval c ⟨clock.val,j⟩ wire.val wireBound global]
  simp only [rowsTTotal,counts',ranks]

/-- Accepted raw tapes can contain noncanonical fanout lists. The rank
depends only on the decoded native T sites. -/
theorem flagRankQuery_accepted {bs : List Bool} {src : NumberedProgram}
    (ok : CircuitCode.read bs = some src) (clock : Fin src.2.length) (wire : Fin src.1) (global : Bool) :
    (flagRankQuery global).eval (Input.ofList bs) (clock.val*(bs.length+1)+wire.val) =
      (if global then ((src.2.take clock.val).map fun l => (FlagEncoding.ts l).length).sum else 0) +
        layerTRank src.2[clock.val] wire.val := by
  cases hp : parse bs with
  | none => simp [CircuitCode.read,hp] at ok
  | some c =>
    cases hd : c.decode with
    | none => simp [CircuitCode.read,hp,hd] at ok
    | some p =>
      have e : ⟨c.width,p⟩ = src := by simpa [CircuitCode.read,hp,hd] using ok
      subst src
      rw [parse_consumes hp]
      exact flagRankQuery_decoded hd clock wire global

private theorem wire_mem_ts {w : ℕ} (q : Fin w) (gates : List (Gate (Fin w))) :
    q ∈ gates.filterMap FlagEncoding.tWire ↔ Gate.T q ∈ gates := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨g,hg,ht⟩
    cases g <;> simp [FlagEncoding.tWire] at ht
    simpa only [ht] using hg
  · intro h
    exact ⟨.T q,h,rfl⟩

private theorem wires_nodup {w : ℕ} (gates : List (Gate (Fin w)))
    (dis : gates.Pairwise fun a b => Disjoint a.support b.support) :
    (gates.filterMap FlagEncoding.tWire).Nodup := by
  induction gates with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp dis
    rw [List.filterMap_cons]
    cases g with
    | H _ | S _ | cnot _ _ _ | fanout _ _ _ => exact ih tail
    | T q =>
      refine List.nodup_cons.mpr ⟨?_,ih tail⟩
      intro h
      have impossible := head (.T q) ((wire_mem_ts q gs).mp h)
      have supp : q ∈ (Gate.T q).support := by simp [Gate.support]
      exact (Finset.disjoint_left.mp impossible) supp supp

theorem layerTRank_card {w : ℕ} (l : Layer (Fin w)) (wire : ℕ) :
    layerTRank l wire = ((FlagEncoding.ts l).toFinset.filter fun q => q.val < wire).card := by
  have h : ((FlagEncoding.ts l).filter fun q => decide (q.val < wire)).toFinset =
      (FlagEncoding.ts l).toFinset.filter (fun q => q.val < wire) := by
    ext q
    simp
  rw [← h]
  exact (List.toFinset_card_of_nodup ((wires_nodup l.gates l.disjoint).filter _)).symm

/-- On occupied T wires the local rank fits in a clock's slot range. -/
theorem layerTRank_lt {w : ℕ} (l : Layer (Fin w)) (q : Fin w)
    (h : Gate.T q ∈ l.gates) :
    layerTRank l q.val < (FlagEncoding.ts l).length := by
  rw [layerTRank_card]
  have card := List.toFinset_card_of_nodup (wires_nodup l.gates l.disjoint)
  change (FlagEncoding.ts l).toFinset.card = (FlagEncoding.ts l).length at card
  rw [← card]
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset _ _,?_⟩
  intro eq
  have mem : q ∈ (FlagEncoding.ts l).toFinset :=
    List.mem_toFinset.mpr ((wire_mem_ts q l.gates).mpr h)
  have bad := Finset.mem_filter.mp (eq.symm ▸ mem)
  exact (Nat.lt_irrefl q.val) bad.2

/-- The order of occupied T wires agrees with the order of the slots
emitted by the fixed scanner. -/
theorem layerTRank_strict {w : ℕ} (l : Layer (Fin w)) (a b : Fin w)
    (ha : Gate.T a ∈ l.gates) (hab : a < b) : layerTRank l a.val < layerTRank l b.val := by
  rw [layerTRank_card,layerTRank_card]
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro q hq
    obtain ⟨hs,hlt⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hs,hlt.trans hab⟩
  · intro eq
    have mem : a ∈ (FlagEncoding.ts l).toFinset :=
      List.mem_toFinset.mpr ((wire_mem_ts a l.gates).mpr ha)
    have upper : a ∈ (FlagEncoding.ts l).toFinset.filter (fun q => q.val < b.val) :=
      Finset.mem_filter.mpr ⟨mem,hab⟩
    have bad := Finset.mem_filter.mp (eq.symm ▸ upper)
    exact (Nat.lt_irrefl a.val) bad.2

end DepthReduction.Uniform.SerializedScan

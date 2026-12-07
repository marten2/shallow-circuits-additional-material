module

public import DepthReduction.Uniform.NativePhysicalTransferRows
public import DepthReduction.Uniform.NativeTransferScan

/-! # Exact indexed rows of a serialized native gate

These queries return the row length and one chosen coordinate. The extra
fanout targets are read one at a time in the source field order. -/

@[expose] public section

namespace DepthReduction.Uniform.NativeTransferGate

open Circuit Seed CircuitCode SerializedScan TerminalSeedSerialize TerminalSeedTransfer
  NativePhysicalTransferRows NativeTransferScan SerializedNativeGateRows

/-- The extra wire fields which are targets, rather than the primary wire. -/
def targets : GateCode → List ℕ
  | .cnot _ target => [target]
  | .fanout _ ts => ts
  | _ => []

def supports (g : GateCode) (q : ℕ) : Prop := q = primary g ∨ q ∈ targets g
instance (g : GateCode) (q : ℕ) : Decidable (supports g q) := inferInstanceAs (Decidable (_ ∨ _))

private theorem target_encode_mem {n : ℕ} (ts : Finset (Fin n)) (q : Fin n) :
    q.val ∈ ((List.finRange n).filter (· ∈ ts)).map Fin.val ↔ q ∈ ts := by
  simp [List.mem_map,Fin.val_inj]

theorem supports_encode {n : ℕ} (g : Gate (Fin n)) (q : Fin n) :
    supports (GateCode.encode g) q.val ↔ q ∈ g.support := by
  cases g <;> simp [supports,GateCode.encode,primary,targets,Gate.support,Fin.val_inj,target_encode_mem]

@[no_expose] def ifEq (a b yes no : Query) : Query := chooseQuery (eqQuery a b) yes no

theorem ifEq_eval (t : Input) (r : ℕ) (a b yes no : Query) :
    (ifEq a b yes no).eval t r = if a.eval t r = b.eval t r then yes.eval t r else no.eval t r := by
  unfold ifEq
  rw [chooseQuery_eval _ _ _ _ _ (by rw [eqQuery_eval]; exact Bool.toNat_le _),eqQuery_eval]
  by_cases h : a.eval t r = b.eval t r <;> simp [h]

/-- Test wire membership in the serialized targets of a gate. -/
@[no_expose] def targetAt (degree : ℕ) (clock slot wire : Query) : Query :=
  let op := gateAt 1 clock slot
  ifEq op (smallQuery 4) (fanoutTargets degree clock slot wire)
    (ifEq op (smallQuery 3) (eqQuery wire (extraFieldQuery clock slot (smallQuery 0))) (smallQuery 0))

theorem targetAt_eval (degree : ℕ) (c : CircuitCode) (j : Fin c.clocks.length)
    (k : Fin c.clocks[j.val].length) (clock slot wire : Query) (r w : ℕ)
    (ok : r < (c.bits.length+2)^degree)
    (hj : clock.eval (Input.ofList c.bits) r = j.val)
    (hk : slot.eval (Input.ofList c.bits) r = k.val)
    (hw : wire.eval (Input.ofList c.bits) r = w) :
    (targetAt degree clock slot wire).eval (Input.ofList c.bits) r =
      (decide (w ∈ targets c.clocks[j.val][k.val])).toNat := by
  let t := Input.ofList c.bits
  let g := c.clocks[j.val][k.val]
  have op : (gateAt 1 clock slot).eval t r = opcode g := (gateAt_eval c j k clock slot r hj hk).1
  change (targetAt degree clock slot wire).eval t r = (decide (w ∈ targets g)).toNat
  rw [targetAt,ifEq_eval,op,smallQuery_eval]
  cases split : g with
  | H q | S q | T q => simp [split,opcode,ifEq_eval,op,smallQuery_eval,targets]
  | cnot q z =>
    have shape : c.clocks[j.val][k.val] = .cnot q z := split
    have inside : 0 < (extraFields c.clocks[j.val][k.val]).length := by simp [shape,extraFields]
    have e := extraFieldQuery_eval j k ⟨0,inside⟩ clock slot (smallQuery 0) r hj hk (smallQuery_eval ..)
    have read : (extraFieldQuery clock slot (smallQuery 0)).eval t r = z := by
      simpa only [shape,extraFields,List.getElem_cons_zero] using e
    change wire.eval t r = w at hw
    simp [split,opcode,ifEq_eval,op,smallQuery_eval,eqQuery_eval,hw,read,targets]
  | fanout q xs =>
    have found := fanoutTargets_eval degree c j k clock slot wire r q w xs ok split hj hk hw
    change (fanoutTargets degree clock slot wire).eval t r = _ at found
    by_cases h : w ∈ xs <;> simp [split,opcode,targets,h] at found ⊢ <;> exact found

/-- The support predicate for all five native gate constructors. -/
@[no_expose] def supportAt (degree : ℕ) (clock slot wire : Query) : Query :=
  ifEq wire (gateAt 2 clock slot) (smallQuery 1) (targetAt degree clock slot wire)

theorem supportAt_eval (degree : ℕ) (c : CircuitCode) (j : Fin c.clocks.length)
    (k : Fin c.clocks[j.val].length) (clock slot wire : Query) (r w : ℕ)
    (ok : r < (c.bits.length+2)^degree)
    (hj : clock.eval (Input.ofList c.bits) r = j.val)
    (hk : slot.eval (Input.ofList c.bits) r = k.val)
    (hw : wire.eval (Input.ofList c.bits) r = w) :
    (supportAt degree clock slot wire).eval (Input.ofList c.bits) r =
      (decide (supports c.clocks[j.val][k.val] w)).toNat := by
  rw [supportAt,ifEq_eval,hw,(gateAt_eval c j k _ _ _ hj hk).2,smallQuery_eval,
    targetAt_eval degree c j k clock slot wire r w ok hj hk hw]
  by_cases h : w = primary c.clocks[j.val][k.val] <;> simp [supports,h]

/-- Count and rank the support occurrence using only raw serialized gates. -/
@[no_expose] def supportingGateTest (d : ℕ) (clock wire req slot : Query) : Query :=
  supportAt d (.reindex clock req) slot (.reindex wire req)

@[no_expose] def existsSupportingGate (degree : ℕ) (clock wire : Query) : Query :=
  let count := gateCountAt clock
  scanAny degree count (supportingGateTest (degree+count.outputDegree) clock wire)

@[no_expose] def firstSupportingGate (degree : ℕ) (clock wire : Query) : Query :=
  let count := gateCountAt clock
  scanFirst degree count (supportingGateTest (degree+count.outputDegree) clock wire)

private theorem supportingGateTest_eval (degree : ℕ) (c : CircuitCode) (j : Fin c.clocks.length)
    (clock wire : Query) (r w : ℕ)
    (hj : clock.eval (Input.ofList c.bits) r = j.val) (hw : wire.eval (Input.ofList c.bits) r = w)
    (i : ℕ) (hi : i < c.clocks[j.val].length) (req slot : Query) (s : ℕ)
    (ok : s < (c.bits.length+2)^(degree+(gateCountAt clock).outputDegree))
    (rq : req.eval (Input.ofList c.bits) s = r) (sl : slot.eval (Input.ofList c.bits) s = i) :
    (supportingGateTest (degree+(gateCountAt clock).outputDegree) clock wire req slot).eval
      (Input.ofList c.bits) s = (decide (supports c.clocks[j.val][i] w)).toNat := by
  refine supportAt_eval _ c j ⟨i,hi⟩ _ _ _ _ _ ok ?_ sl ?_
  · change clock.eval _ (req.eval _ s) = j.val
    rwa [rq]
  · change wire.eval _ (req.eval _ s) = w
    rwa [rq]

theorem existsSupportingGate_eval (degree : ℕ) (c : CircuitCode) (j : Fin c.clocks.length)
    (clock wire : Query) (r w : ℕ) (ok : r < (c.bits.length+2)^degree)
    (hj : clock.eval (Input.ofList c.bits) r = j.val) (hw : wire.eval (Input.ofList c.bits) r = w) :
    (existsSupportingGate degree clock wire).eval (Input.ofList c.bits) r =
      (decide (∃ g ∈ c.clocks[j.val], supports g w)).toNat := by
  let P (i : ℕ) : Prop := ∃ h : i < c.clocks[j.val].length, supports c.clocks[j.val][i] w
  let : DecidablePred P := fun i => decidable_of_iff
    (if h : i < c.clocks[j.val].length then supports c.clocks[j.val][i] w else False)
    (by by_cases hi : i < c.clocks[j.val].length <;> simp [P,hi])
  have probe (i : ℕ) (hi : i < c.clocks[j.val].length) (req slot : Query) (s : ℕ)
      (fits : s < (c.bits.length+2)^(degree+(gateCountAt clock).outputDegree))
      (rq : req.eval (Input.ofList c.bits) s = r) (sl : slot.eval (Input.ofList c.bits) s = i) :
      (supportingGateTest (degree+(gateCountAt clock).outputDegree) clock wire req slot).eval
        (Input.ofList c.bits) s = (decide (P i)).toNat := by
    rw [supportingGateTest_eval degree c j clock wire r w hj hw i hi req slot s fits rq sl]
    simp [P,hi]
  rw [existsSupportingGate,scanAny_eval _ _ _ _ _ _ ok (gateCountAt_eval c j clock r hj) P probe]
  have bridge : (∃ i < c.clocks[j.val].length, P i) ↔ ∃ g ∈ c.clocks[j.val], supports g w := by
    constructor
    · rintro ⟨i,hi,h,support⟩
      exact ⟨c.clocks[j.val][i],List.getElem_mem _,support⟩
    · rintro ⟨g,gm,gs⟩
      obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp gm
      exact ⟨i,hi,hi,eq ▸ gs⟩
  simp [bridge]

theorem firstSupportingGate_eval (degree : ℕ) (c : CircuitCode) (j : Fin c.clocks.length)
    (clock wire : Query) (r w : ℕ) (ok : r < (c.bits.length+2)^degree)
    (hj : clock.eval (Input.ofList c.bits) r = j.val) (hw : wire.eval (Input.ofList c.bits) r = w)
    (k : Fin c.clocks[j.val].length) (hit : supports c.clocks[j.val][k.val] w)
    (first : ∀ i < k.val, ∀ h : i < c.clocks[j.val].length, ¬ supports c.clocks[j.val][i] w) :
    (firstSupportingGate degree clock wire).eval (Input.ofList c.bits) r = k.val := by
  let P (i : ℕ) : Prop := ∃ h : i < c.clocks[j.val].length, supports c.clocks[j.val][i] w
  let : DecidablePred P := fun i => decidable_of_iff
    (if h : i < c.clocks[j.val].length then supports c.clocks[j.val][i] w else False)
    (by by_cases hi : i < c.clocks[j.val].length <;> simp [P,hi])
  refine scanFirst_eval _ _ _ _ _ _ ok (gateCountAt_eval c j clock r hj) P ?_ k ⟨k.isLt,hit⟩ ?_
  · intro i hi req slot s fits rq sl
    rw [supportingGateTest_eval degree c j clock wire r w hj hw i hi req slot s fits rq sl]
    simp [P,hi]
  · rintro i hi ⟨h,hs⟩
    exact first i hi h hs

end DepthReduction.Uniform.NativeTransferGate

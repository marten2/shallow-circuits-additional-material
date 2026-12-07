module

public import DepthReduction.Uniform.ShorCRTTruthSiteAction
public import DepthReduction.Uniform.SerializedCircuitRoute

/-! # Exact gate counts for a lockstep bank clock of CRT truth selectors -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTTruthBankEmit

open Circuit CircuitCode ShorUniform ShorRawCRTArm
open ShorManySum (sourceArms rectangle)
open SerializedCircuitRoute ShorCountTree TerminalSeedSerialize
open ShorProductCoefficientStream ShorProductExtensionPacking ShorProductReciprocalRows
open ShorResidueSource (sourceBankSites sourceBankSites_eval)
open NativeTransferScan (scanCount scanCount_eval)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000

noncomputable section

private def N := smallQuery
private def add := Query.arithAt .add
private def mul := Query.arithAt .mul
private def div := Query.arithAt .div
private def mod := Query.arithAt .mod

abbrev ticks (src : Source) := 40*ShorCountingReadout.height (addressWidth src)+65

/-- All sites, including sites with empty parity mask clocks, agree on
the enclosing clock count. -/
theorem code_depth (wide : Bool) (src : Source) (s : Fin (sourceArms src)) :
    (ShorCRTTruthSiteEmit.code wide src s).clocks.length = ticks src := by
  let c := ShorCRTTruthSiteEmit.code wide src s
  have cmp : (encode (ShorCRTEqualityComparisonEmit.comparisonProgram (addressWidth src))).clocks.length =
      20*ShorCountingReadout.height (addressWidth src)+29 := by
    change ((_ : Program (Fin _)).map _).length = _
    rw [List.length_map]
    exact ShorCRTEqualityComparisonEmit.comparisonProgram_depth _
  have fan : (encode (ShorCRTTruthSiteEmit.fanoutProgram (addressWidth src) (digits wide src))).clocks.length = 1 := rfl
  have parity : (ShorCRTTruthReadoutEmit.code wide src s).clocks.length = 5 := rfl
  simp only [ShorCRTTruthSiteEmit.code,List.length_append,List.length_map,cmp,fan,parity]
  unfold ticks
  omega

noncomputable def localRow (wide : Bool) (src : Source) (s : Fin (sourceArms src)) (time : ℕ) :
    List GateCode := ((ShorCRTTruthSiteEmit.code wide src s).clocks[time]?).getD []

noncomputable def unplacedRow (wide : Bool) (src : Source) (time : ℕ) : List GateCode :=
  (List.finRange (sourceArms src)).flatMap fun s => localRow wide src s time

@[no_expose] def clockCount : Query := add (mul (N 40) ShorCRTEqualityTreeEmit.sourceHeight) (N 65)

theorem clockCount_eval (src : Source) (i : ℕ) : clockCount.eval src.tape i = ticks src := by
  simp [clockCount,add,mul,N,Query.eval,Arith.eval,ShorCRTEqualityTreeEmit.sourceHeight_eval]

def K := clockCount.outputDegree
@[no_expose] def radix (wide : Bool) : Query := packAddress (ShorCRTTruthSiteEmit.emit wide).lengthQuery.outputDegree (N 1) (N 0)
def radixNat (wide : Bool) (src : Source) : ℕ :=
  (src.tape.length+2)^(ShorCRTTruthSiteEmit.emit wide).lengthQuery.outputDegree

theorem radix_eval (wide : Bool) (src : Source) (i : ℕ) : (radix wide).eval src.tape i = radixNat wide src := by
  rw [radix,packAddress_eval]
  simp [N,radixNat,addressOf]

theorem code_bits_bound (wide : Bool) (src : Source) (s : Fin (sourceArms src)) :
    (ShorCRTTruthSiteEmit.code wide src s).bits.length < radixNat wide src := by
  have e := congrArg Input.length (ShorCRTTruthSiteEmit.emit_output wide src s)
  change (ShorCRTTruthSiteEmit.emit wide).lengthQuery.eval src.tape (s.val%(src.tape.length+2)^1) = _ at e
  rw [Nat.mod_eq_of_lt (ShorCRTTruthSiteEmit.rank_fit src s)] at e
  change _ = (ShorCRTTruthSiteEmit.code wide src s).bits.length at e
  rw [← e]
  exact (ShorCRTTruthSiteEmit.emit wide).lengthQuery.eval_lt _ _

@[no_expose] def gateBox (wide : Bool) : Query := mul sourceBankSites (radix wide)
@[no_expose] def fieldBox (wide : Bool) : Query := mul (gateBox wide) (radix wide)

@[no_expose] def selectors (wide : Bool) (time : Query) (g : Query) : Query :=
  lessQuery (mod g (radix wide))
    (gateCount 1 (ShorCRTTruthSiteEmit.emit wide) (div g (radix wide)) time)

@[no_expose] def emittedGateCount (wide : Bool) : Query := scanCount K (gateBox wide) (selectors wide)

def siteClock (wide : Bool) (src : Source) (s : Fin (sourceArms src))
    (time : Fin (ticks src)) : Fin (ShorCRTTruthSiteEmit.code wide src s).clocks.length :=
  time.cast (code_depth wide src s).symm

theorem localRow_eq (wide : Bool) (src : Source) (s : Fin (sourceArms src)) (time : Fin (ticks src)) :
    localRow wide src s time.val = (ShorCRTTruthSiteEmit.code wide src s).clocks[(siteClock wide src s time).val] := by
  rw [localRow,List.getElem?_eq_getElem (by rw [code_depth]; exact time.isLt)]
  rfl

theorem gateBox_eval (wide : Bool) (src : Source) (i : ℕ) :
    (gateBox wide).eval src.tape i = sourceArms src*radixNat wide src := by
  simp only [gateBox,mul,Query.eval,Arith.eval,sourceBankSites_eval,radix_eval]

theorem fieldBox_eval (wide : Bool) (src : Source) (i : ℕ) :
    (fieldBox wide).eval src.tape i = sourceArms src*radixNat wide src*radixNat wide src := by
  change (gateBox wide).eval src.tape i*(radix wide).eval src.tape i = _
  rw [gateBox_eval,radix_eval]

theorem pair_digits (B s g : ℕ) (h : g<B) : (s*B+g)/B = s ∧ (s*B+g)%B = g := by
  have pos : 0<B := by omega
  rw [Nat.mul_comm s B,Nat.mul_add_div pos,Nat.div_eq_of_lt h,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt h]
  exact ⟨rfl,rfl⟩

theorem gateBox_index (wide : Bool) (src : Source) (p : ℕ)
    (hp : p < sourceArms src*radixNat wide src) : p/radixNat wide src < sourceArms src :=
  (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))).mpr hp

def gatePresent (wide : Bool) (src : Source) (time : ℕ) (i : ℕ) : Prop :=
  let B := radixNat wide src
  if h : i/B < sourceArms src then
    i%B < (localRow wide src ⟨i/B,h⟩ time).length
  else False

@[no_expose] instance decGatePresent (wide : Bool) (src : Source) (time : ℕ) :
    DecidablePred (gatePresent wide src time) := Classical.decPred _

theorem selectors_eval (wide : Bool) (src : Source) (time : Fin (ticks src))
    (tq p : Query) (i z : ℕ) (ht : tq.eval src.tape i = time.val)
    (hz : p.eval src.tape i = z) (fit : z < sourceArms src*radixNat wide src) :
    (selectors wide tq p).eval src.tape i = (decide (gatePresent wide src time.val z)).toNat := by
  let B := radixNat wide src
  let s : Fin (sourceArms src) := ⟨z/B,gateBox_index wide src z fit⟩
  let c := ShorCRTTruthSiteEmit.code wide src s
  have he : (div p (radix wide)).eval src.tape i = s.val := by
    change p.eval src.tape i/(radix wide).eval src.tape i = _
    rw [hz,radix_eval]
  have ge := gateCount_eval 1 (ShorCRTTruthSiteEmit.emit wide) (div p (radix wide)) tq
    src.tape c i s.val (siteClock wide src s time) he ht (ShorCRTTruthSiteEmit.rank_fit src s)
    (ShorCRTTruthSiteEmit.emit_output wide src s)
  rw [selectors,lessQuery_eval,ge]
  change (decide (p.eval src.tape i % (radix wide).eval src.tape i < _)).toNat = _
  rw [hz,radix_eval,← localRow_eq]
  have hit : gatePresent wide src time.val z ↔ z%B<(localRow wide src s time.val).length := by
    change (if h : z/B<sourceArms src then
      z%B<(localRow wide src ⟨z/B,h⟩ time.val).length else False) ↔ _
    rw [dite_eq_left (gateBox_index wide src z fit)]
  by_cases h : z%B<(localRow wide src s time.val).length
  · rw [decide_eq_true h,decide_eq_true (hit.mpr h)]
  · rw [decide_eq_false h,decide_eq_false (fun h' => h (hit.mp h'))]

private theorem filter_flatMap {α : Type*} (p : α → Bool) (xs : List α) :
    xs.filter p = xs.flatMap (fun x => if p x then [x] else []) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h,ih]

theorem clip {α : Type*} (n m : ℕ) (le : n≤m) (f : ℕ → List α) :
    (List.range m).flatMap (fun j => if j<n then f j else []) = (List.range n).flatMap f := by
  conv_lhs => rw [show m=n+(m-n) by omega,List.range_add,List.flatMap_append,List.flatMap_map]
  have init : (List.range n).flatMap (fun j => if j<n then f j else []) = (List.range n).flatMap f := by
    apply List.flatMap_congr
    intro j h
    simp [List.mem_range.mp h]
  have last : (List.range (m-n)).flatMap (fun j => if n+j<n then f (n+j) else []) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro j _
    simp
  rw [init,last,List.append_nil]

theorem roughGateBound (wide : Bool) (src : Source) (s : Fin (sourceArms src))
    (time : Fin (ticks src)) : (localRow wide src s time.val).length < radixNat wide src := by
  rw [localRow_eq]
  exact (gateSize _ (siteClock wide src s time)).trans (code_bits_bound wide src s)

private theorem filterCount_eq (wide : Bool) (src : Source) (time : Fin (ticks src)) :
    ((Finset.range (sourceArms src*radixNat wide src)).filter (gatePresent wide src time.val)).card =
      (unplacedRow wide src time.val).length := by
  let B := radixNat wide src
  let S := sourceArms src
  let p := gatePresent wide src time.val
  let g := fun i => decide (p i)
  let ls := (List.range (S*B)).filter g
  have h : ls.toFinset = (Finset.range (S*B)).filter p := by
    ext x
    simp [ls,g]
  rw [← h,List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  show ls.length = _
  rw [show ls = (List.range (S*B)).flatMap (fun i => if g i then [i] else []) from filter_flatMap g _,
    rectangle]
  have block (s : Fin S) :
      (List.range B).flatMap (fun j => if g (s.val*B+j) then [s.val*B+j] else []) =
        (List.range (localRow wide src s time.val).length).map (s.val*B+·) := by
    have e : (List.range B).flatMap (fun j => if g (s.val*B+j) then [s.val*B+j] else []) =
        (List.range B).flatMap (fun j => if j<(localRow wide src s time.val).length then [s.val*B+j] else []) := by
      apply List.flatMap_congr
      intro j hj
      obtain ⟨sd,jd⟩ := pair_digits B s.val j (List.mem_range.mp hj)
      have hit : p (s.val*B+j) ↔ j<(localRow wide src s time.val).length := by
        change (if h : (s.val*B+j)/B < sourceArms src then
          (s.val*B+j)%B < (localRow wide src ⟨(s.val*B+j)/B,h⟩ time.val).length
          else False) ↔ _
        rw [sd,jd,dite_eq_left s.isLt]
      by_cases good : j<(localRow wide src s time.val).length
      · have bit : g (s.val*B+j) = true := decide_eq_true (hit.mpr good)
        rw [bit,ite_eq_left good]
        rfl
      · have bit : g (s.val*B+j) = false := decide_eq_false (fun h => good (hit.mp h))
        rw [bit,ite_eq_right good]
        rfl
    rw [e,clip _ _ (roughGateBound wide src s time).le]
    have aux (xs : List ℕ) : xs.flatMap (fun j => [s.val*B+j]) = xs.map (s.val*B+·) := by
      induction xs <;> simp [*]
    exact aux _
  rw [← List.map_coe_finRange_eq_range (n:=S)]
  simp only [List.flatMap_map,block,unplacedRow,List.length_flatMap,List.length_map,List.length_range]
  rfl

theorem emittedGateCount_eval (wide : Bool) (src : Source) (time : Fin (ticks src))
    (fit : time.val < (src.tape.length+2)^K) :
    (emittedGateCount wide).eval src.tape time.val = (unplacedRow wide src time.val).length := by
  rw [emittedGateCount,scanCount_eval K _ _ src.tape time.val _ fit (gateBox_eval wide src time.val)
    (gatePresent wide src time.val)]
  · exact filterCount_eq wide src time
  · intro j hj b x s _ eb ex
    exact selectors_eval wide src time b x s j eb ex hj


end
end DepthReduction.Uniform.ShorCRTTruthBankEmit

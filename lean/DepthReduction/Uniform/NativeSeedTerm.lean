module

public import DepthReduction.Uniform.NativeSeedIncoming
public import DepthReduction.Uniform.TerminalSeedSerializeDispatch

/-! # One dynamically indexed native seed record

Only the six frame subslots and nine phase subslots are fixed templates.
The transfer coordinate itself is a query into the genuine source clock. -/

@[expose] public section

namespace DepthReduction.Uniform.NativeSeedTerm

open Circuit Seed CircuitCode Bank SerializedSeedNames TerminalSeedSerialize NativeSeedIncoming

@[no_expose] def frameAt (degree : ℕ) (clock wire ordinal template : Query) (a : Axis) : TermQuery :=
  termDispatch template (List.ofFn fun k : Fin 6 => nativeIncomingTerm degree clock wire ordinal a k)

@[no_expose] def phaseAt (clock wire template : Query) (a : Axis) : TermQuery :=
  termDispatch template (List.ofFn fun k : Fin 9 =>
    phaseTermQuery sourceWidthQuery clock wire (blockRotationQuery clock wire) a k)

@[no_expose] def nativeTermAt (degree : ℕ) (clock wire slot : Query) (a : Axis) : TermQuery :=
  let left := Query.arithAt .div slot (smallQuery 9)
  let right := Query.arithAt .mod slot (smallQuery 9)
  let tail := Query.arithAt .sub left (smallQuery 1)
  let ordinal := Query.arithAt .div tail (smallQuery 6)
  let template := Query.arithAt .mod tail (smallQuery 6)
  let src := TermQuery.single (frameNameQuery sourceWidthQuery clock (coordFieldQuery sourceWidthQuery wire a false))
  let lhs := TermQuery.select (eqQuery left (smallQuery 0)) src (frameAt degree clock wire ordinal template a)
  lhs.product (phaseAt clock wire right a)

private theorem leftSlot_arity {n : ℕ} (p : Program (Fin n)) (j : ℕ) (i : Coord n) (r : ℕ) :
    ((leftSlot (ordinaryBlock p j) j i (ordinaryPrevious p j) r).getD []).length ≤ 2 := by
  unfold leftSlot
  split
  · simp
  · cases ((ordinaryBlock p j).transfer i)[(r-1)/6]? with
    | none => simp
    | some c =>
      cases h : (ordinaryPrevious p j c)[(r-1)%6]? with
      | none => simp [h]
      | some xs =>
        have mem := List.mem_of_getElem? h
        by_cases z : j = 0
        · simp [ordinaryPrevious, z] at h
        · have b := Seed.frame_degree (ordinaryBlock p (j-1)) (j-1) c xs
          simp only [ordinaryPrevious, z, ite_false] at mem
          simpa [h] using b mem

open SerializedSeedPhase in
private theorem phaseSlot_arity {n : ℕ} (l : Seed.Layer n) (j : ℕ) (q : Fin n) (a : Axis) (r : ℕ) :
    ((Seed.phase l j (q,a))[r]?.getD []).length ≤ 2 := by
  cases h : (Seed.phase l j (q,a))[r]? with
  | none => simp
  | some xs =>
    have mem := List.mem_of_getElem? h
    rw [Seed.phase, List.mem_append] at mem
    obtain ha | ha := mem
    · simp [lit] at ha
      simp [ha]
    · split at ha
      · exact Seed.switch_degree j q xs ha
      · simp at ha

private theorem boundedDispatch_matches {α : Type} {K : ℕ} (f : Fin K → TermQuery)
    (idx : Query) (i : Fin K) (t : Input) (r : ℕ) (w : α → ℕ) (spec : Option (List α))
    (found : idx.eval t r = i.val) (matchAt : (f i).Matches t r w spec) :
    (termDispatch idx (List.ofFn f)).Matches t r w spec := by
  have at_i : (List.ofFn f)[i.val]? = some (f i) := by
    rw [List.getElem?_eq_getElem (by simp),List.getElem_ofFn]
  apply termDispatch_matches t r w idx i.val found _ spec
  · intro y hy
    rw [at_i,Option.some.injEq] at hy
    simpa [← hy] using matchAt
  · simp

theorem nativeTermAt_matches {n : ℕ} (p : Program (Fin n)) (degree j : ℕ) (q : Fin n) (a : Axis)
    (clock wire slot : Query) (r s : ℕ) (ok : r < ((encode p).bits.length+2)^degree)
    (cj : clock.eval (Input.ofList (encode p).bits) r = j)
    (wq : wire.eval (Input.ofList (encode p).bits) r = q.val)
    (ss : slot.eval (Input.ofList (encode p).bits) r = s) :
    (nativeTermAt degree clock wire slot a).Matches (Input.ofList (encode p).bits) r wireName
      (termSlot (ordinaryBlock p j) j (q,a) (ordinaryPrevious p j) s) := by
  let t := Input.ofList (encode p).bits
  let left := Query.arithAt .div slot (smallQuery 9)
  let right := Query.arithAt .mod slot (smallQuery 9)
  let tail := Query.arithAt .sub left (smallQuery 1)
  let ordinal := Query.arithAt .div tail (smallQuery 6)
  let template := Query.arithAt .mod tail (smallQuery 6)
  let src := TermQuery.single (frameNameQuery sourceWidthQuery clock (coordFieldQuery sourceWidthQuery wire a false))
  let k : Fin 6 := ⟨(s/9-1)%6,by omega⟩
  let z : Fin 9 := ⟨s%9,by omega⟩
  have width : sourceWidthQuery.eval t r = n := by
    simpa [t,encode] using (sourceHeader_eval (encode p) r).1
  change slot.eval t r = s at ss
  have lv : left.eval t r = s/9 := by simp [left,Query.eval,Arith.eval,ss,smallQuery_eval]
  have rv : right.eval t r = z.val := by simp [right,z,Query.eval,Arith.eval,ss,smallQuery_eval]
  have tv : tail.eval t r = s/9-1 := by
    change left.eval t r - (smallQuery 1).eval t r = _
    rw [lv,smallQuery_eval]
  have ov : ordinal.eval t r = (s/9-1)/6 := by
    change tail.eval t r / (smallQuery 6).eval t r = _
    rw [tv,smallQuery_eval]
  have kv : template.eval t r = k.val := by
    change tail.eval t r % (smallQuery 6).eval t r = _
    rw [tv,smallQuery_eval]
  have rot := blockRotationQuery_eval p j q clock wire r cj wq
  have phase := phaseTermQuery_matches (ordinaryBlock p j) j q a z sourceWidthQuery clock wire
    (blockRotationQuery clock wire) t r width cj wq rot
  have rightMatch : (phaseAt clock wire right a).Matches t r wireName ((Seed.phase (ordinaryBlock p j) j (q,a))[s%9]?) :=
    boundedDispatch_matches _ _ z _ _ _ _ rv phase
  have frame := nativeIncomingTerm_matches p j q a degree clock wire ordinal r ((s/9-1)/6) ok ov cj wq k
  have frameMatch : (frameAt degree clock wire ordinal template a).Matches t r wireName
      (((ordinaryBlock p j).transfer (q,a))[(s/9-1)/6]?.bind
        (fun i => (ordinaryPrevious p j i)[(s/9-1)%6]?)) :=
    boundedDispatch_matches _ _ k _ _ _ _ kv frame
  have sourceMatch : src.Matches t r wireName (some [.source j (q,a)]) := by
    apply TermQuery.single_matches
    rw [frameNameQuery_eval,coordFieldQuery_eval,width,
      show clock.eval t r = j from cj,show wire.eval t r = q.val from wq]
    simp [wireName,SerializedSeedNames.coordCode]
  have select : (eqQuery left (smallQuery 0)).eval t r = (decide (s/9 = 0)).toNat := by
    rw [eqQuery_eval,lv,smallQuery_eval]
  have leftMatch := TermQuery.select_matches t r wireName _ (decide (s/9 = 0)) select _ _ _ _ sourceMatch frameMatch
  have leftExact : (TermQuery.select (eqQuery left (smallQuery 0)) src
      (frameAt degree clock wire ordinal template a)).Matches t r wireName
      (leftSlot (ordinaryBlock p j) j (q,a) (ordinaryPrevious p j) (s/9)) := by
    by_cases zero : s/9 = 0 <;> simpa [leftSlot,zero] using leftMatch
  exact TermQuery.product_matches t r wireName _ _ _ _ leftExact rightMatch
    (leftSlot_arity p j (q,a) (s/9)) (phaseSlot_arity _ j q a (s%9))

end DepthReduction.Uniform.NativeSeedTerm

module

public import DepthReduction.Uniform.TerminalMergeSecondNativeCoverage
public import DepthReduction.Uniform.TerminalMergeSecondCrossCoverage
public import DepthReduction.Uniform.ShorWideStream

/-! # Complete second-stage factor descriptor stream

The six lanes encode the same factors as the manuscript's dependent support
list, in an explicit source order. Arithmetic descriptor names are independent
of that list's ordinal.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeBanks TerminalMergeReceiver
  TerminalSeedSerialize ShorProductCoefficientStream ShorProductExtensionPacking ShorWideStream CircuitCode

abbrev FactorLane := NativeFactorKind ⊕ CrossFactorKind

def factorLanes : List FactorLane :=
  [.inl .beta,.inl .erase,.inl .alpha,.inr .pair,.inr (.edge false),.inr (.edge true)]

noncomputable def factorLane {P : PairData} : Lit P → FactorLane
  | .beta1 _ => .inl .beta
  | .erase _ => .inl .erase
  | .alpha2 _ => .inl .alpha
  | .pair .. => .inr .pair
  | .edge a T u v _ => .inr (.edge (decide (v ≠ (P.catK1 a T).B u)))

noncomputable def factorsInLane (P : PairData) (m : P.T2) (S : CatalystSplitting.Subsets (P.k2 m))
    (bound : ℕ) : FactorLane → List (Lit P)
  | .inl kind => nativeFactors kind P m S
  | .inr kind => crossFactors kind P m S bound

noncomputable def orderedFactors (P : PairData) (m : P.T2) (S : CatalystSplitting.Subsets (P.k2 m)) (bound : ℕ) :
    List (Lit P) :=
  factorLanes.flatMap (factorsInLane P m S bound)

theorem mem_factorsInLane_iff (c : ActiveChain) (J : Fin (nPairs c))
    (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m)) (bound : ℕ)
    (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound) (f : Lit (pairData c J)) (lane : FactorLane) :
    f ∈ factorsInLane (pairData c J) m S bound lane ↔ f ∈ (pairData c J).hPrime m S ∧ factorLane f = lane := by
  cases lane with
  | inl k =>
    rw [factorsInLane,mem_nativeFactors_iff]
    cases k <;> cases f <;> simp [factorTag,NativeFactorKind.tag,factorLane]
  | inr k =>
    rw [factorsInLane,mem_crossFactors_iff k c J m S bound leftArity]
    cases f <;> simp [crossFactorLane,factorLane]

theorem orderedFactors_perm (c : ActiveChain) (J : Fin (nPairs c))
    (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m)) (bound : ℕ)
    (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound) :
    (orderedFactors (pairData c J) m S bound).Perm ((pairData c J).hPrime m S) := by
  have nodup : (orderedFactors (pairData c J) m S bound).Nodup := by
    unfold orderedFactors
    refine List.nodup_flatMap.mpr ⟨?_,(show factorLanes.Nodup by decide).imp ?_⟩
    · intro lane _
      cases lane
      · apply nativeFactors_nodup
      · apply crossFactors_nodup
    · intro a b ne f ha hb
      have sameA := (mem_factorsInLane_iff c J m S bound leftArity f a).mp ha |>.2
      have sameB := (mem_factorsInLane_iff c J m S bound leftArity f b).mp hb |>.2
      exact ne (sameA.symm.trans sameB)
  apply (List.perm_ext_iff_of_nodup nodup (hPrime_nodup _ m S)).mpr
  intro f
  rw [orderedFactors,List.mem_flatMap]
  constructor
  · rintro ⟨lane,_,hl⟩
    exact (mem_factorsInLane_iff c J m S bound leftArity f lane).mp hl |>.1
  · intro hf
    have all : factorLane f ∈ factorLanes := by
      cases f <;> simp [factorLane,factorLanes]
      exact Classical.em _
    exact ⟨factorLane f,all,(mem_factorsInLane_iff c J m S bound leftArity f _).mpr ⟨hf,rfl⟩⟩

@[no_expose] def factorLaneStream (degree bound : ℕ) (pair mono subset : Query) : FactorLane → Transducer
  | .inl kind => nativeFactorStream degree bound kind pair mono subset
  | .inr kind => crossFactorStream degree bound kind pair mono subset

@[no_expose] def factorLanesStream (degree bound : ℕ) (pair mono subset : Query) : List FactorLane → Transducer
  | [] => ⟨smallQuery 0,smallQuery 0⟩
  | lane::rest => indexedJoin degree (factorLaneStream degree bound pair mono subset lane)
      (factorLanesStream degree bound pair mono subset rest)

@[no_expose] def rightFactorStream (degree bound : ℕ) (pair mono subset : Query) : Transducer :=
  factorLanesStream degree bound pair mono subset factorLanes

theorem rightFactorStream_output (degree bound : ℕ) (pair mono subset : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m₀ : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m₀))
    (t : Input) (r : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (room : r < (t.length+2)^degree) (arity : (pairData c J).k2 m₀ ≤ bound)
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = m₀.val.val) (sVal : subset.eval t r = subsetName S) :
    let wire := fun w : ActiveY c J => name w.val.val
    indexedOutput degree (rightFactorStream degree bound pair mono subset) t r =
      Input.ofList ((orderedFactors (pairData c J) m₀ S bound).flatMap (putNat ∘ factorName wire)) := by
  let P := pairData c J
  let wire : P.Y → ℕ := fun w => name (show ActiveY c J from w).val.val
  have laneOutput (lane : FactorLane) :
      indexedOutput degree (factorLaneStream degree bound pair mono subset lane) t r =
        Input.ofList ((factorsInLane P m₀ S bound lane).flatMap (putNat ∘ factorName wire)) := by
    cases lane with
    | inl k =>
      exact nativeFactorStream_output degree bound k pair mono subset c name inj cuts table hd hro
        J m₀ S t r raw room arity jVal mVal sVal
    | inr k =>
      exact crossFactorStream_output degree bound k pair mono subset c name inj cuts table hd hro
        J m₀ S t r raw room arity jVal mVal sVal
  have sequence (lanes : List FactorLane) :
      indexedOutput degree (factorLanesStream degree bound pair mono subset lanes) t r =
        Input.ofList ((lanes.flatMap (factorsInLane P m₀ S bound)).flatMap (putNat ∘ factorName wire)) := by
    induction lanes with
    | nil =>
      have empty : (indexedOutput degree (factorLanesStream degree bound pair mono subset []) t r).length = 0 := by
        simp [indexedOutput,factorLanesStream,smallQuery_eval]
      apply Input.eq_of_read empty
      intro q
      simp [Input.read,empty,Input.ofList]
    | cons lane lanes ih =>
      rw [factorLanesStream,indexedJoin_output _ _ _ _ _ room,laneOutput,ih]
      simp
  exact sequence factorLanes

end DepthReduction.Uniform.TerminalMergeSchedule

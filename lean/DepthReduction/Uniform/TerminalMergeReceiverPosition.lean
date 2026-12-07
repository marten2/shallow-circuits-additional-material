module

public import DepthReduction.Uniform.TerminalMergeReceiverNames
public import DepthReduction.Uniform.TerminalMergeReceiverFilter

/-! # The destination-specific positions of the merge pass

Raw occurrence records preserve the symbolic bank order. The canonical
receiver number is its last-occurrence rank for one owner. Its position
is the head for rank zero, followed by that owner's numbered copies. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Manuscript Manuscript.Merge TerminalNameRank TerminalSeedSerialize
open ShorProductCoefficientStream ShorProductExtensionPacking

noncomputable def ownerKey {c : ActiveChain} (old : c.Register → ℕ) (w : Merge.PairRes c) : ℕ :=
  pairName old w + 1

/-- Every symbolic occurrence has one row. The spare owner zero records
all other constructors without dropping or reordering any input slots. -/
noncomputable def symbolicEvent {c : ActiveChain} (old : c.Register → ℕ) : Merge.Sym c → Event
  | .recv w d => (ownerKey old w, receiverName old d)
  | _ => (0,0)

noncomputable def symbolicEvents {c : ActiveChain} (old : c.Register → ℕ)
    (banks : List (Poly (Merge.Sym c))) : List Event :=
  banks.flatten.flatten.map (symbolicEvent old)

theorem destinations_symbolicEvents {c : ActiveChain} (old : c.Register → ℕ)
    (inj : Function.Injective old) (banks : List (Poly (Merge.Sym c))) (w : Merge.PairRes c) :
    destinations (symbolicEvents old banks) (ownerKey old w) =
      ((banks.flatten.flatten.filterMap (Merge.recvOf c w)).map (receiverName old)) := by
  unfold symbolicEvents destinations
  rw [List.filterMap_map, List.map_filterMap]
  apply List.filterMap_congr
  intro s _
  cases s <;> simp [symbolicEvent, ownerKey, Merge.recvOf, (pairName_injective old inj).eq_iff]

theorem destinations_mergeReceivers {c : ActiveChain} (old : c.Register → ℕ)
    (inj : Function.Injective old) (w : Merge.PairRes c) :
    (destinations (symbolicEvents old (Merge.symBanks c)) (ownerKey old w)).dedup =
      (Merge.receivers c w).map (receiverName old) := by
  rw [destinations_symbolicEvents old inj, List.dedup_map_of_injective (receiverName_injective old inj)]
  rfl

@[no_expose] def receiverCountQuery (degree : ℕ) : Query :=
  let entries := ownerDestinationSerializer degree
  .pullbackAt degree nameCountQuery entries.lengthQuery entries.bitQuery

@[no_expose] def receiverRankQuery (degree : ℕ) : Query :=
  let entries := ownerDestinationSerializer degree
  .pullbackIndexed degree 1 nameRankQuery entries.lengthQuery entries.bitQuery

theorem receiverCountQuery_eval (degree : ℕ) (events : List Event) (owner : ℕ)
    (bound : owner < ((eventTape events).length+2)^degree) :
    (receiverCountQuery degree).eval (eventTape events) owner =
      (destinations events owner).dedup.length := by
  change nameCountQuery.eval (indexedOutput degree (ownerDestinationSerializer degree)
    (eventTape events) owner) 0 = _
  rw [ownerDestinationSerializer_output degree events owner bound, nameCountQuery_eval]

private theorem destinations_length (events : List Event) (owner : ℕ) :
    (destinations events owner).length ≤ events.length := by
  unfold destinations
  exact List.length_filterMap_le ..

theorem receiverRankQuery_eval (degree : ℕ) (events : List Event) (owner : ℕ)
    (bound : owner < ((eventTape events).length+2)^degree) (i : Fin (destinations events owner).length) :
    (receiverRankQuery degree).eval (eventTape events) (addressOf (eventTape events) 1 owner i.val) =
      (destinations events owner).dedup.idxOf (destinations events owner)[i.val] := by
  let t := eventTape events
  let j := addressOf t 1 owner i.val
  have size : i.val < (t.length+2)^1 := by
    have fits := i.isLt.trans_le ((destinations_length events owner).trans (eventTape_size events))
    change i.val < t.length at fits
    simp only [pow_one]
    omega
  have packed : j < (t.length+2)^(degree+1) := by
    have h := @Query.requestAddress_lt degree 1 t.length owner i.val size
    change (owner%(t.length+2)^degree)*(t.length+2)^1+i.val < _ at h
    rw [Nat.mod_eq_of_lt bound] at h
    exact h
  have idx := Query.requestAddress_decode (degree := degree) (request := owner) size
  have eq : Query.requestAddress degree 1 t.length owner i.val = j := by
    rw [Query.requestAddress, Nat.mod_eq_of_lt bound]
    rfl
  rw [eq, Nat.mod_eq_of_lt bound] at idx
  change (receiverRankQuery degree).eval t j = _
  rw [receiverRankQuery, Query.eval, Nat.mod_eq_of_lt packed, idx.1, idx.2]
  let tr := ownerDestinationSerializer degree
  have bt : owner < (t.length+2)^degree := bound
  have out : indexedOutput degree tr t owner = ⟨tr.lengthQuery.eval t owner,
      fun j => (tr.bitQuery.eval t (Query.requestAddress degree tr.lengthQuery.outputDegree t.length owner
        j.val)).testBit 0⟩ := by
    unfold indexedOutput
    rw [Nat.mod_eq_of_lt bt]
  rw [← out, ownerDestinationSerializer_output degree events owner bound, nameRankQuery_eval]
  rfl

def copyName (owner distinct rank : ℕ) : ℕ :=
  if 0 < rank ∧ rank-1 < distinct-1 then Nat.pair 2 (Nat.pair owner (rank-1)) else Nat.pair 1 owner

@[no_expose] def copyNameQuery (owner distinct rank : Query) : Query :=
  let copy := Query.arithAt .sub rank (smallQuery 1)
  let haveCopy := .arithAt .mul (lessQuery (smallQuery 0) rank)
    (lessQuery copy (.arithAt .sub distinct (smallQuery 1)))
  chooseQuery haveCopy (pairQuery (smallQuery 2) (pairQuery owner copy))
    (pairQuery (smallQuery 1) owner)

theorem copyNameQuery_eval (owner distinct rank : Query) (t : Input) (pos : ℕ) :
    (copyNameQuery owner distinct rank).eval t pos =
      copyName (owner.eval t pos) (distinct.eval t pos) (rank.eval t pos) := by
  let copy := Query.arithAt .sub rank (smallQuery 1)
  let haveCopy := Query.arithAt .mul (lessQuery (smallQuery 0) rank)
    (lessQuery copy (.arithAt .sub distinct (smallQuery 1)))
  have active : haveCopy.eval t pos =
      (decide (0 < rank.eval t pos ∧ rank.eval t pos - 1 < distinct.eval t pos - 1)).toNat := by
    change (lessQuery (smallQuery 0) rank).eval t pos *
      (lessQuery copy (.arithAt .sub distinct (smallQuery 1))).eval t pos = _
    simp only [lessQuery_eval, copy, Query.eval, Arith.eval, smallQuery_eval, Bool.decide_and]
    cases decide (0 < rank.eval t pos) <;>
      cases decide (rank.eval t pos-1 < distinct.eval t pos-1) <;> decide
  change (chooseQuery haveCopy (pairQuery (smallQuery 2) (pairQuery owner copy))
    (pairQuery (smallQuery 1) owner)).eval t pos = _
  rw [chooseQuery_eval _ _ _ _ _ (by rw [active]; exact Bool.toNat_le _), active]
  by_cases h : 0 < rank.eval t pos ∧ rank.eval t pos-1 < distinct.eval t pos-1 <;>
    simp [h, pairQuery_eval, copy, Query.eval, Arith.eval, copyName]

theorem copyPos_name {c : ActiveChain} (old : c.Register → ℕ) (w : Merge.PairRes c)
    (d : Merge.Receiver c) :
    positionName old (Merge.copyPos w d) =
      some (copyName (pairName old w) (Merge.receivers c w).length ((Merge.receivers c w).idxOf d)) := by
  unfold Merge.copyPos copyName
  split <;> simp [positionName, Merge.copyAt, Merge.headPos, *]

theorem copyWires_names {c : ActiveChain} (old : c.Register → ℕ) (w : Merge.PairRes c) :
    (Merge.copyWires w).filterMap (positionName old) =
      Nat.pair 1 (pairName old w) ::
        (List.range ((Merge.receivers c w).length-1)).map
          (fun k => Nat.pair 2 (Nat.pair (pairName old w) k)) := by
  unfold Merge.copyWires
  simp only [List.filterMap_cons, positionName, Merge.headPos,
    List.filterMap_map, Function.comp_def, Merge.copyAt, List.filterMap_eq_map']
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.finRange]

noncomputable def encodePosPoly {c : ActiveChain} (old : c.Register → ℕ) (p : Poly (Merge.Pos c)) :
    Poly ℕ :=
  p.map (List.filterMap (positionName old))

theorem toPos_name_chart {c : ActiveChain} (old : c.Register → ℕ) (s : Merge.Sym c) :
    encodePosPoly old (Merge.toPos c s) =
      match s with
      | .old a => lit (Nat.pair 0 (old a))
      | .wire w => lit (Nat.pair 1 (pairName old w))
      | .all w => (Nat.pair 1 (pairName old w) ::
          (List.range ((Merge.receivers c w).length-1)).map
            (fun k => Nat.pair 2 (Nat.pair (pairName old w) k))).map (fun v => [v])
      | .recv w d => lit (copyName (pairName old w) (Merge.receivers c w).length
          ((Merge.receivers c w).idxOf d))
      | .ret x => lit (Nat.pair 3 (retName old x)) := by
  cases s with
  | old a => rfl
  | wire w => rfl
  | ret x => rfl
  | recv w d => simp [encodePosPoly, Merge.toPos, lit, copyPos_name]
  | all w =>
    change encodePosPoly old (Merge.toPos c (.all w)) =
      (Nat.pair 1 (pairName old w) :: (List.range ((Merge.receivers c w).length-1)).map
        (fun k => Nat.pair 2 (Nat.pair (pairName old w) k))).map (fun v => [v])
    rw [← copyWires_names old w]
    unfold encodePosPoly Merge.toPos Manuscript.parityPoly
    change ((Merge.copyWires w).map (fun p => [p])).map (List.filterMap (positionName old)) = _
    have supplied (p : Merge.Pos c) (mem : p ∈ Merge.copyWires w) : ∃ n, positionName old p = some n := by
      unfold Merge.copyWires at mem
      rcases List.mem_cons.mp mem with head | copy
      · subst p
        exact ⟨_, rfl⟩
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp copy
        exact ⟨_, rfl⟩
    generalize Merge.copyWires w = ps at supplied ⊢
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      obtain ⟨n, hn⟩ := supplied p (by simp)
      have tail := ih (fun p hp => supplied p (List.mem_cons_of_mem _ hp))
      simp [hn, tail]


theorem idxOf_map_injective {A B : Type} [DecidableEq A] [DecidableEq B] (f : A → B)
    (inj : Function.Injective f) (xs : List A) (a : A) :
    (xs.map f).idxOf (f a) = xs.idxOf a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases eq : x = a
    · subst x
      simp
    · rw [List.map_cons, List.idxOf_cons_ne _ (inj.ne eq), List.idxOf_cons_ne _ eq, ih]

/-- This query uses a request containing the owner key followed by the
occurrence number within that owner's unfiltered-by-destination stream. -/
@[no_expose] def receiverCopyQuery (degree : ℕ) : Query :=
  let key := packedRequest degree 1
  copyNameQuery (.arithAt .sub key (smallQuery 1))
    (.reindex (receiverCountQuery degree) key) (receiverRankQuery degree)

theorem receiverCopyQuery_eval (degree : ℕ) (es : List Event) (owner : ℕ)
    (bound : owner < ((eventTape es).length + 2)^degree)
    (i : Fin (destinations es owner).length) :
    (receiverCopyQuery degree).eval (eventTape es) (addressOf (eventTape es) 1 owner i.val) =
      copyName (owner - 1) (destinations es owner).dedup.length
        ((destinations es owner).dedup.idxOf (destinations es owner)[i.val]) := by
  let t := eventTape es
  let p := addressOf t 1 owner i.val
  have fit : i.val < (t.length + 2)^1 := by
    have hlen : (destinations es owner).length ≤ es.length := List.length_filterMap_le ..
    have hi := i.isLt.trans_le (hlen.trans (eventTape_size es))
    change i.val < t.length at hi
    simp only [pow_one]
    omega
  have address : (packedRequest degree 1).eval t p = owner :=
    (packedSplit_eval degree 1 t owner i.val bound fit).1
  change (receiverCopyQuery degree).eval t p = _
  rw [receiverCopyQuery, copyNameQuery_eval]
  change copyName ((packedRequest degree 1).eval t p - (smallQuery 1).eval t p)
    ((receiverCountQuery degree).eval t ((packedRequest degree 1).eval t p))
    ((receiverRankQuery degree).eval t p) = _
  rw [address, smallQuery_eval, receiverCountQuery_eval degree es owner bound,
    receiverRankQuery_eval degree es owner bound i]

/-- Let the same raw occurrence layout drive both the count and the
last-occurrence rank. The computed numeric name is the actual position
of this receiver in `Merge.toPos`. -/
theorem receiverCopyQuery_position {c : ActiveChain} (old : c.Register → ℕ)
    (inj : Function.Injective old) (w : Merge.PairRes c) (d : Merge.Receiver c)
    (degree : ℕ)
    (bound : ownerKey old w < ((eventTape (symbolicEvents old (Merge.symBanks c))).length+2)^degree)
    (i : Fin (destinations (symbolicEvents old (Merge.symBanks c)) (ownerKey old w)).length)
    (reads : (destinations (symbolicEvents old (Merge.symBanks c)) (ownerKey old w))[i.val] =
      receiverName old d) :
    positionName old (Merge.copyPos w d) =
      some ((receiverCopyQuery degree).eval (eventTape (symbolicEvents old (Merge.symBanks c)))
        (addressOf (eventTape (symbolicEvents old (Merge.symBanks c))) 1 (ownerKey old w) i.val)) := by
  rw [receiverCopyQuery_eval degree _ _ bound i, reads, destinations_mergeReceivers old inj,
    List.length_map, idxOf_map_injective (receiverName old) (receiverName_injective old inj),
    copyPos_name]
  simp [ownerKey]

theorem receiverCopyQuery_workspace (degree : ℕ) :
    ∃ C : ℕ, ∀ size, (receiverCopyQuery degree).workspaceBits size ≤ C*Nat.clog 2 (size+2) :=
  ⟨_, (receiverCopyQuery degree).workspaceBits_le⟩

end DepthReduction.Uniform.TerminalMergeReceiver

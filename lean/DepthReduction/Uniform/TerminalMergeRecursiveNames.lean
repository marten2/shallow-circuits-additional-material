module

public import DepthReduction.Uniform.TerminalMergeTransportTerminal
public import DepthReduction.Uniform.TerminalMergeRelayed
public import DepthReduction.Uniform.TerminalNamedBankEmitPipeline

/-! # Names of the next merge frame

The operand banks use the arithmetic merge names. The total name map
has one extra tag for private scratch, which cannot occur in those banks.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Manuscript Manuscript.Merge TerminalNameFlatten TerminalMergeRecords
  TerminalNamedBankEmit TerminalInput

noncomputable section

set_option backward.isDefEq.respectTransparency false

def positionCode {c : ActiveChain} (old : c.Register → ℕ) : Merge.Pos c → ℕ
  | .inl a => Nat.pair 0 (old a)
  | .inr (.inl w) => Nat.pair 1 (pairName old w)
  | .inr (.inr (.inl ⟨w,k⟩)) => Nat.pair 2 (Nat.pair (pairName old w) k.val)
  | .inr (.inr (.inr (.inl x))) => Nat.pair 3 (retName old x)
  | .inr (.inr (.inr (.inr w))) => Nat.pair 4 ((Fintype.equivFin (Merge.PassScratch c)) w).val

theorem positionCode_named {c : ActiveChain} (old : c.Register → ℕ)
    {w : Merge.Pos c} {a : ℕ} (named : positionName old w = some a) :
    positionCode old w = a := by
  rcases w with p | p | p | p | p <;> simp [positionName, positionCode] at named ⊢ <;> exact named

theorem positionCode_injective {c : ActiveChain} (old : c.Register → ℕ)
    (inj : Function.Injective old) : Function.Injective (positionCode old) := by
  intro p q eq
  rcases p with a | w | ⟨w,k⟩ | r | x <;> rcases q with a' | w' | ⟨w',k'⟩ | r' | x' <;>
    simp [positionCode, (pairName_injective old inj).eq_iff,
      (retName_injective old inj).eq_iff, inj.eq_iff] at eq ⊢
  · exact eq
  · exact eq
  · obtain ⟨rfl, hn⟩ := eq
    exact ⟨rfl, heq_of_eq (Fin.ext hn)⟩
  · exact eq
  · exact (Fintype.equivFin _).injective (Fin.ext eq)

private theorem slot_named {c : ActiveChain} (old : c.Register → ℕ) (w : Merge.PairRes c)
    (i : FamilySlot w) : ∃ name, positionName old (slotPosition w i) = some name := by
  cases i <;> exact ⟨_, rfl⟩

private theorem toPos_named {c : ActiveChain} (old : c.Register → ℕ) (s : Merge.Sym c) :
    Reads (Merge.toPos c s) (fun w => ∃ n, positionName old w = some n) := by
  cases s with
  | old a => exact reads_lit ⟨_, rfl⟩
  | wire w => exact reads_lit (slot_named old w none)
  | all w =>
      apply reads_parityPoly
      intro p hp
      rcases List.mem_cons.mp hp with rfl | ht
      · exact slot_named old w none
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp ht
        exact slot_named old w (some k)
  | recv w d =>
      apply reads_lit
      have hp := Merge.copyPos_mem w d
      rcases List.mem_cons.mp hp with he | ht
      · rw [he]
        exact slot_named old w none
      · obtain ⟨k, _, he⟩ := List.mem_map.mp ht
        rw [← he]
        exact slot_named old w (some k)
  | ret t => exact reads_lit ⟨_, rfl⟩

private theorem receiverRelabel_named {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) (old : c.Register → ℕ)
    {p : Merge.Pos c} (hp : ∃ n, positionName old p = some n) :
    ∃ n, positionName old (receiverRelabel h p) = some n := by
  rcases p with a | w | ⟨w,k⟩ | r | x
  · exact hp
  · change ∃ n, positionName old (receiverRelabel h (slotPosition w none)) = some n
    rw [receiverRelabel_slotPosition]
    exact slot_named old w _
  · change ∃ n, positionName old (receiverRelabel h (slotPosition w (some k))) = some n
    rw [receiverRelabel_slotPosition]
    exact slot_named old w _
  · exact hp
  · rcases hp with ⟨n, hn⟩
    contradiction

theorem transportedBank_all_named {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) (old : c.Register → ℕ)
    {p : Poly (Merge.Pos c)} (hp : p ∈ (transportedChain bs h).banks) :
    Reads p (fun w => ∃ n, positionName old w = some n) := by
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  have original : Reads (subst (Merge.toPos c) q) (fun w => ∃ n, positionName old w = some n) :=
    reads_subst (Q := fun _ => True) (fun _ _ _ _ => trivial) (fun s _ => toPos_named old s)
  intro t ht w hw
  obtain ⟨term, termIn, rfl⟩ := List.mem_map.mp ht
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
  exact receiverRelabel_named h old (original term termIn a ha)

theorem encodePosPoly_eq_named {c : ActiveChain} (old : c.Register → ℕ)
    (p : Poly (Merge.Pos c)) (hp : Reads p (fun w => ∃ n, positionName old w = some n)) :
    encodePosPoly old p = p.map (List.map (positionCode old)) := by
  unfold encodePosPoly
  apply List.map_congr_left
  intro t ht
  have eq (xs : List (Merge.Pos c)) (all : ∀ w ∈ xs, ∃ n, positionName old w = some n) :
      xs.filterMap (positionName old) = xs.map (positionCode old) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
        obtain ⟨name, ha⟩ := all a (by simp)
        have rest : ∀ w ∈ xs, ∃ n, positionName old w = some n :=
          fun w hw => all w (List.mem_cons_of_mem _ hw)
        simp only [List.filterMap_cons, ha, List.map_cons, positionCode_named old ha]
        exact congrArg (List.cons name) (ih rest)
  exact eq t (hp _ ht)

/-- The name stream expected by the recursive frame is exactly the
transported position-name stream. No preparation scratch tag is emitted. -/
theorem transportedBanks_encoded {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) (old : c.Register → ℕ) :
    encodedBanks (transportedChain bs h) (positionCode old) =
      (transportedBanks bs h).map (encodePosPoly old) := by
  unfold encodedBanks
  apply List.map_congr_left
  intro p hp
  exact (encodePosPoly_eq_named old p (transportedBank_all_named h old hp)).symm

open Manuscript.Pair.PairData

/-- Cut membership for the arithmetic position names of a completed merge.
Tag zero is an old logical wire, tag one is a pair wire, tag two is a
numbered copy and tag three is a retired writer. -/
def numericMergeCut (boundary name : ℕ) : Bool :=
  let (tag, key) := Nat.unpair name
  match tag with
  | 1 =>
      let (pair, wire) := Nat.unpair key
      decide (boundary = pair + 1) && decide (3 ≤ (Nat.unpair wire).1)
  | 2 => decide (boundary = (Nat.unpair (Nat.unpair key).1).1 + 1)
  | 3 => decide (boundary = (Nat.unpair key).1 + 2)
  | _ => false

private theorem pairWireName_readSet {P : Manuscript.Pair.PairData} (code : P.Y → ℕ)
    (w : PairWire P) :
    decide (3 ≤ (Nat.unpair (pairWireName code w)).1) = w.readSet := by
  cases w <;> simp [pairWireName, PairWire.readSet]

/-- Numeric name fields alone determine the cut on every named position. -/
theorem numericMergeCut_exact {c : ActiveChain} (old : c.Register → ℕ)
    (boundary : ℕ) {w : Merge.Pos c} {name : ℕ} (hw : positionName old w = some name) :
    numericMergeCut boundary name = Merge.mergeCut c boundary w := by
  rcases w with a | p | ⟨p,k⟩ | x | scratch
  · simp only [positionName, Option.some.injEq] at hw
    subst name
    simp [numericMergeCut, Merge.mergeCut]
  · simp only [positionName, Option.some.injEq] at hw
    subst name
    simp [numericMergeCut, Merge.mergeCut, pairName, pairWireName_readSet]
  · simp only [positionName, Option.some.injEq] at hw
    subst name
    simp [numericMergeCut, Merge.mergeCut, pairName]
  · simp only [positionName, Option.some.injEq] at hw
    subst name
    simp [numericMergeCut, Merge.mergeCut, retName]
  · contradiction

/-- Generate precisely the active outgoing cut rows in occurrence order.
The terminal parser permits repetitions in a row. -/
def numericMergeCuts (banks : NamedBanks) : List (List ℕ) :=
  (List.range banks.length).map fun b => (flatNames banks).filter (numericMergeCut (b+1))

theorem numericMergeCuts_length (banks : NamedBanks) :
    (numericMergeCuts banks).length = banks.length := by
  simp [numericMergeCuts]

theorem numericMergeCuts_known (banks : NamedBanks) :
    (numericMergeCuts banks).flatten ⊆ flatNames banks := by
  intro a ha
  obtain ⟨r, hr, ha⟩ := List.mem_flatten.mp ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
  exact (List.mem_filter.mp ha).1

theorem numericMergeCuts_at {c : ActiveChain} (old : c.Register → ℕ)
    (banks : NamedBanks) (b : Fin banks.length) {w : Merge.Pos c} {name : ℕ}
    (hw : positionName old w = some name) :
    name ∈ (numericMergeCuts banks)[b.val]'(by simp [numericMergeCuts]) ↔
      name ∈ flatNames banks ∧ Merge.mergeCut c (b.val+1) w = true := by
  simp only [numericMergeCuts, List.getElem_map, List.getElem_range, List.mem_filter,
    numericMergeCut_exact old _ hw]


theorem flatNames_encodedBanks (d : ActiveChain) (name : d.Name → ℕ) :
    flatNames (encodedBanks d name) = (d.banks.flatMap List.flatten).map name := by
  simp only [flatNames, encodedBanks, List.flatMap_map, List.map_flatMap,
    List.map_flatten]

theorem transportedPosition_named {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) (old : c.Register → ℕ)
    {w : Merge.Pos c} (hw : w ∈ (transportedChain bs h).banks.flatMap List.flatten) :
    positionName old w = some (positionCode old w) := by
  obtain ⟨p, hp, hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨t, ht, hw⟩ := List.mem_flatten.mp hw
  obtain ⟨n, hn⟩ := transportedBank_all_named h old hp t ht w hw
  rw [positionCode_named old hn, hn]

/-- The outgoing cuts computed from numeric positions agree entry for
entry with the actual transported cut predicate. -/
theorem transported_numericMergeCuts {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) (old : c.Register → ℕ) :
    numericMergeCuts (encodedBanks (transportedChain bs h) (positionCode old)) =
      (List.range (transportedChain bs h).banks.length).map fun i =>
        (((transportedChain bs h).banks.flatMap List.flatten).filter
          ((transportedChain bs h).cut (i+1))).map (positionCode old) := by
  let d := transportedChain bs h
  have size : (encodedBanks d (positionCode old)).length = d.banks.length := List.length_map ..
  unfold numericMergeCuts
  rw [size, flatNames_encodedBanks]
  apply List.map_congr_left
  intro i _
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro w hw
  exact numericMergeCut_exact old (i+1) (transportedPosition_named h old hw)

/-- A recursive merge adds the empty incoming boundary before the
outgoing rows. This is the exact cut table for its source probes. -/
theorem transported_recursiveCuts {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) (old : c.Register → ℕ) :
    [] :: numericMergeCuts (encodedBanks (transportedChain bs h) (positionCode old)) =
      encodedCuts (transportedChain bs h) (positionCode old) := by
  rw [transported_numericMergeCuts, encodedCuts, List.range_succ_eq_map, List.map_cons,
    List.map_map]
  congr 1
  have zero (w : (transportedChain bs h).Name) : (transportedChain bs h).cut 0 w = false := by
    cases ht : (transportedChain bs h).cut 0 w
    · rfl
    · exact False.elim (by have bound := (transportedChain_IsHD h).inRange w 0 ht; omega)
  simp [zero]

/-- The following merge's bounded source query reads the real routing
record of the transported chain, including the exact side-ownership bits.
Its input is the bank stream and the computed recursive cut table. -/
theorem recursivePairRecord {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) (old : c.Register → ℕ)
    (inj : Function.Injective old) (j : Fin (nPairs (transportedChain bs h)))
    (w : (transportedChain bs h).Register) :
    let d := transportedChain bs h
    let banks := (transportedBanks bs h).map (encodePosPoly old)
    let input := mergeTape ([] :: numericMergeCuts banks) banks
    pairRecordQuery.eval input (mergePosition input j.val (positionCode old w.val)) =
      encodePairRecord (Merge.inPair d j.val w.val) (isTwoSided d j.val w.val)
        (ownedBy d j.val w.val) (routeTag (route d j.val w.val)) := by
  dsimp only
  rw [← transportedBanks_encoded h old, transported_recursiveCuts h old]
  exact pairRecord_encoded _ _ (positionCode_injective old inj) _
    (encodedCuts_valid _ _ (positionCode_injective old inj) (transportedChain_IsHD h)) j w

end

end DepthReduction.Uniform.TerminalMergeReceiver

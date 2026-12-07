module

public import DepthReduction.Exact.LocalParallel
public import DepthReduction.Manuscript.ClassicalReadout
public import DepthReduction.Manuscript.Vasconcelos
public import DepthReduction.Scatter

/-! # One exact wide comparison merge

A fanout layer copies the child equality bits. Each child clause then
uses its own equality copies and its original less-than bit. The clause
OR writes the parent less-than bit and the comparison scratch is erased.
-/

@[expose] public section

namespace DepthReduction.Exact.VasconcelosWideMerge

open Circuit Manuscript Manuscript.Classical

noncomputable section

abbrev Logic (b : ℕ) := (Fin b × Bool) ⊕ Bool
abbrev Work (b : ℕ) := (Fin b × Fin b) ⊕ Fin b
abbrev Wire (b : ℕ) := Logic b ⊕ Work b

def mergeValue (b : ℕ) (x : Fin b × Bool → Bool) : Bool → Bool
  | true => decide (∀ j, x (j,true) = true)
  | false => decide (∃ s, x (s,false) = true ∧ ∀ j, s < j → x (j,true) = true)

private def eqWire (i : Fin b) : Wire b := .inl (.inl (i,true))
private def ltWire (i : Fin b) : Wire b := .inl (.inl (i,false))
private def copyWire (j i : Fin b) : Wire b := .inr (.inl (j,i))
private def clauseWire (i : Fin b) : Wire b := .inr (.inr i)
private def parentWire (o : Bool) : Wire b := .inl (.inr o)

private def copySource : Work b → Option (Logic b)
  | .inl (j,_) => some (.inl (j,true))
  | .inr _ => none

private def copyLayer (b : ℕ) : CLayer (Wire b) :=
  CLayer.ofNative (Scatter.layer copySource)

private def copyMove (x : Wire b → Bool) : Wire b → Bool :=
  Scatter.copyWord copySource x

private theorem copy_act (ψ : Ket (Wire b)) (x : Wire b → Bool) :
    csweep (copyLayer b).gates ψ x = ψ (copyMove x) := by
  have h := congrFun (crun_ofNative [Scatter.layer (copySource (b := b))] ψ) x
  exact h.trans (Scatter.layer_act copySource ψ x)

private theorem copy_allowed (b : ℕ) (g : CGate (Wire b)) (hg : g ∈ (copyLayer b).gates) :
    WideAllowed b (b+1) g := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hq
  change ((Scatter.targets copySource a).card : ℝ) ≤ b
  simp only [Scatter.targets,Finset.card_map]
  have test (c : Work b) (h : copySource c = some a) :
      ∃ j i, c = .inl (j,i) ∧ a = .inl (j,true) := by
    cases c with
    | inl p => exact ⟨p.1,p.2,rfl,(Option.some.inj h).symm⟩
    | inr i => cases h
  have bd : ((Finset.univ : Finset (Work b)).filter (fun c => copySource c = some a)).card ≤ b := by
    let S := (Finset.univ : Finset (Work b)).filter (fun c => copySource c = some a)
    let idx (c : Work b) : Fin b ⊕ Unit :=
      Sum.elim (fun p => .inl p.2) (fun _ => .inr ()) c
    let T : Finset (Fin b ⊕ Unit) := (Finset.univ : Finset (Fin b)).map Function.Embedding.inl
    have image : Set.MapsTo idx (S : Set (Work b)) (T : Set (Fin b ⊕ Unit)) := by
      intro c hc
      obtain ⟨j,i,rfl,_⟩ := test c (Finset.mem_filter.mp hc).2
      exact Finset.mem_map.mpr ⟨i,by simp,rfl⟩
    have inj : Set.InjOn idx (S : Set (Work b)) := by
      intro c hc d hd h
      obtain ⟨j,i,rfl,rfl⟩ := test c (Finset.mem_filter.mp hc).2
      obtain ⟨j',i',rfl,e⟩ := test d (Finset.mem_filter.mp hd).2
      have ej := congrArg Prod.fst (Sum.inl.inj e)
      have ei := Sum.inl.inj h
      exact congrArg Sum.inl (Prod.ext ej ei)
    exact (Finset.card_le_card_of_injOn idx image inj).trans_eq (by simp [T])
  exact_mod_cast bd

private theorem copy_count (b : ℕ) : (copyLayer b).gates.length = 2*b+2 := by
  change ((Finset.univ.toList.map (Scatter.gate (copySource (b := b)))).map CGate.native).length = _
  simp
  omega

/-! A bank of disjoint controlled-X gates. Each index owns the one
target associated with it; its control set contains no owned target. -/

section Bank

variable {I W : Type} [DecidableEq I] [DecidableEq W]
variable (out : I → W) (owner : W → Option I) (controls : I → Finset W)
variable (own : ∀ w i, owner w = some i ↔ w = out i)
variable (safe : ∀ i w, w ∈ controls i → owner w = none)

private def checkedGate (i : I) : CGate W :=
  .mcx (controls i) (out i) (by
    intro hm
    have t := safe i (out i) hm
    rw [(own _ _).mpr rfl] at t
    cases t)

private def wordBank (xs : List I) (x : W → Bool) : W → Bool := fun w =>
  match owner w with
  | none => x w
  | some i => xor (x w) (if i ∈ xs then decide (∀ j ∈ controls i, x j = true) else false)

include own safe in
private theorem sweep_bank (xs : List I) (distinct : xs.Nodup) (ψ : Ket W) (x : W → Bool) :
    csweep (xs.map (checkedGate out owner controls own safe)) ψ x =
      ψ (wordBank owner controls xs x) := by
  induction xs generalizing ψ x with
  | nil =>
    apply congrArg ψ
    funext w
    cases h : owner w <;> simp [wordBank,h]
  | cons i xs ih =>
    rw [List.map_cons]
    change csweep (xs.map _) ((checkedGate out owner controls own safe i).act ψ) x = _
    rw [ih distinct.of_cons]
    apply congrArg ψ
    let v := wordBank owner controls xs x
    have test :
        (∀ j ∈ controls i, v j = true) ↔ ∀ j ∈ controls i, x j = true := by
      have same (j) (hj : j ∈ controls i) : v j = x j := by
        simp [v,wordBank,safe i j hj]
      exact ⟨fun h j hj => by rw [←same j hj]; exact h j hj,
        fun h j hj => by rw [same j hj]; exact h j hj⟩
    funext w
    change Function.update v (out i)
        (xor (v (out i)) (decide (∀ j ∈ controls i, v j = true))) w =
      wordBank owner controls (i::xs) x w
    by_cases hw : w = out i
    · subst w
      have mi : i ∉ xs := (List.nodup_cons.mp distinct).1
      have hh := (own (out i) i).mpr rfl
      rw [Function.update_self, Bool.decide_congr test]
      simp [v,wordBank,hh,mi]
    · rw [Function.update_of_ne hw]
      cases ow : owner w with
      | none => simp [v,wordBank,ow]
      | some j =>
        have hji : j ≠ i := by
          rintro rfl
          exact hw ((own _ _).mp ow)
        simp [v,wordBank,ow,hji]

private def bankLayer (xs : List I) (distinct : xs.Nodup)
    (classOf : W → Option I)
    (contained : ∀ i w, w ∈ (checkedGate out owner controls own safe i).support →
      classOf w = some i) : CLayer W :=
  ⟨xs.map (checkedGate out owner controls own safe), by
    apply List.Pairwise.map _ _ distinct
    intro i j hij
    exact Finset.disjoint_left.mpr fun w hi hj => hij (Option.some.inj
      ((contained i w hi).symm.trans (contained j w hj)))⟩

end Bank

private def copyColumn (i : Fin b) : Fin b ↪ Wire b :=
  ⟨fun j => copyWire j i, fun _ _ h => congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj h))⟩

private def clauseControls (i : Fin b) : Finset (Wire b) :=
  insert (ltWire i) ((Finset.univ.filter (i < ·)).map (copyColumn i))

private def clauseOwner : Wire b → Option (Fin b)
  | .inr (.inr j) => some j
  | _ => none

private theorem clause_owner (w : Wire b) (i : Fin b) :
    clauseOwner w = some i ↔ w = clauseWire i := by
  rcases w with w | (p|j) <;> simp [clauseOwner,clauseWire]

private theorem clause_safe (i : Fin b) (w : Wire b) (h : w ∈ clauseControls i) :
    clauseOwner w = none := by
  rcases Finset.mem_insert.mp h with rfl | h
  · rfl
  · obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
    rfl

private def clauseClass : Wire b → Option (Fin b)
  | .inl (.inl (i,false)) => some i
  | .inr (.inl (_,i)) | .inr (.inr i) => some i
  | _ => none

private theorem clause_contained (i : Fin b) (w : Wire b)
    (h : w ∈ (checkedGate clauseWire clauseOwner clauseControls clause_owner clause_safe i).support) :
    clauseClass w = some i := by
  change w ∈ insert (clauseWire i) (clauseControls i) at h
  rcases Finset.mem_insert.mp h with rfl | h
  · rfl
  · rcases Finset.mem_insert.mp h with rfl | h
    · rfl
    · obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
      rfl

private def clauseLayer (b : ℕ) : CLayer (Wire b) :=
  bankLayer clauseWire clauseOwner clauseControls clause_owner clause_safe
    (List.finRange b) (List.nodup_finRange _) clauseClass clause_contained

private def clauseTest (x : Wire b → Bool) (i : Fin b) : Bool :=
  decide (x (ltWire i) = true ∧ ∀ j, i < j → x (copyWire j i) = true)

private def clauseMove (x : Wire b → Bool) : Wire b → Bool
  | .inr (.inr i) => xor (x (clauseWire i)) (clauseTest x i)
  | w => x w

private theorem clause_test (x : Wire b → Bool) (i : Fin b) :
    (∀ j ∈ clauseControls i, x j = true) ↔
      x (ltWire i) = true ∧ ∀ j, i < j → x (copyWire j i) = true := by
  constructor
  · intro h
    refine ⟨h _ (Finset.mem_insert_self _ _), fun j hj => h _ ?_⟩
    exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j,by simp [hj],rfl⟩)
  · rintro ⟨hL,hC⟩ w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hL
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hw
      exact hC j (Finset.mem_filter.mp hj).2

private theorem clause_act (ψ : Ket (Wire b)) (x : Wire b → Bool) :
    csweep (clauseLayer b).gates ψ x = ψ (clauseMove x) := by
  change csweep ((List.finRange b).map
    (checkedGate clauseWire clauseOwner clauseControls clause_owner clause_safe)) ψ x = _
  rw [sweep_bank _ _ _ _ _ _ (List.nodup_finRange _)]
  congr 1
  funext w
  rcases w with w | (p|i)
  · rfl
  · rfl
  · simp only [wordBank,clauseOwner,clauseMove,List.mem_finRange,ite_true]
    exact congrArg (xor (x (clauseWire i))) (decide_eq_decide.mpr (clause_test x i))

private theorem clause_allowed (b : ℕ) (g : CGate (Wire b)) (hg : g ∈ (clauseLayer b).gates) :
    WideAllowed b (b+1) g := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
  change (((clauseControls i).card+1 : ℕ) : ℝ) ≤ b+1
  have sub : Finset.univ.filter (i < ·) ⊆ (Finset.univ : Finset (Fin b)).erase i := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨ne_of_gt (Finset.mem_filter.mp hj).2,Finset.mem_univ _⟩
  have h := Finset.card_le_card sub
  have hi : i.val < b := i.isLt
  rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin] at h
  have c := Finset.card_insert_le (ltWire i) ((Finset.univ.filter (i < ·)).map (copyColumn i))
  rw [Finset.card_map] at c
  have bound : (clauseControls i).card ≤ b := by unfold clauseControls; omega
  exact_mod_cast Nat.add_le_add_right bound 1

private theorem clause_count (b : ℕ) : (clauseLayer b).gates.length = b := by
  change ((List.finRange b).map _).length = _
  simp

private def negWire : Fin b ⊕ Unit → Wire b
  | .inl i => clauseWire i
  | .inr _ => parentWire false

private def negOwner : Wire b → Option (Fin b ⊕ Unit)
  | .inr (.inr i) => some (.inl i)
  | .inl (.inr false) => some (.inr ())
  | _ => none

private theorem neg_owner (w : Wire b) (i : Fin b ⊕ Unit) :
    negOwner w = some i ↔ w = negWire i := by
  rcases i with i | ⟨⟩ <;> rcases w with (w|o) | (p|j) <;>
    try cases o <;> simp [negOwner,negWire,clauseWire,parentWire]
  all_goals simp [negOwner,negWire,clauseWire,parentWire]

private theorem neg_safe (_i : Fin b ⊕ Unit) (w : Wire b) (h : w ∈ (∅ : Finset (Wire b))) :
    negOwner w = none := by simp at h

private theorem neg_contained (i : Fin b ⊕ Unit) (w : Wire b)
    (h : w ∈ (checkedGate negWire negOwner (fun _ => ∅) neg_owner neg_safe i).support) :
    negOwner w = some i := by
  change w ∈ insert (negWire i) ∅ at h
  exact (neg_owner _ _).mpr (by simpa using h)

private def negIndices (b : ℕ) (includeOutput : Bool) : List (Fin b ⊕ Unit) :=
  let js := (List.finRange b).map Sum.inl
  if includeOutput then .inr () :: js else js

private theorem negIndices_distinct (b : ℕ) (includeOutput : Bool) :
    (negIndices b includeOutput).Nodup := by
  have h : ((List.finRange b).map (Sum.inl : Fin b → Fin b ⊕ Unit)).Nodup :=
    (List.nodup_finRange _).map Sum.inl_injective
  cases includeOutput <;> simp [negIndices,h]

private def negLayer (b : ℕ) (includeOutput : Bool) : CLayer (Wire b) :=
  bankLayer negWire negOwner (fun _ => ∅) neg_owner neg_safe
    (negIndices b includeOutput) (negIndices_distinct b includeOutput) negOwner neg_contained

private def negMove (includeOutput : Bool) (x : Wire b → Bool) : Wire b → Bool
  | .inr (.inr i) => !x (clauseWire i)
  | .inl (.inr false) => xor (x (parentWire false)) includeOutput
  | w => x w

private theorem neg_act (includeOutput : Bool) (ψ : Ket (Wire b)) (x : Wire b → Bool) :
    csweep (negLayer b includeOutput).gates ψ x = ψ (negMove includeOutput x) := by
  change csweep ((negIndices b includeOutput).map
    (checkedGate negWire negOwner (fun _ => ∅) neg_owner neg_safe)) ψ x = _
  rw [sweep_bank _ _ _ _ _ _ (negIndices_distinct _ _)]
  congr 1
  funext w
  rcases w with (p|o)|(c|i)
  · rfl
  · cases o <;> cases includeOutput <;> simp [wordBank,negOwner,negMove,negIndices,parentWire]
  · rfl
  · cases includeOutput <;> simp [wordBank,negOwner,negMove,negIndices,clauseWire]

private theorem neg_allowed (b : ℕ) (includeOutput : Bool) (g : CGate (Wire b))
    (hg : g ∈ (negLayer b includeOutput).gates) : WideAllowed b (b+1) g := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hg
  change (((∅ : Finset (Wire b)).card+1 : ℕ) : ℝ) ≤ b+1
  simp

private theorem neg_count (b : ℕ) (includeOutput : Bool) :
    (negLayer b includeOutput).gates.length = b+includeOutput.toNat := by
  change ((negIndices b includeOutput).map _).length = _
  cases includeOutput <;> simp [negIndices]

private def needWire (o : Bool) (i : Fin b) : Wire b :=
  if o then eqWire i else clauseWire i

private theorem need_inj (o : Bool) : Function.Injective (needWire (b := b) o) := by
  intro i j h
  cases o
  · exact Sum.inr.inj (Sum.inr.inj h)
  · exact congrArg Prod.fst (Sum.inl.inj (Sum.inl.inj h))

private def outputControls (o : Bool) : Finset (Wire b) :=
  Finset.univ.map ⟨needWire o,need_inj o⟩

private def outputGate (o : Bool) : CGate (Wire b) :=
  .mcx (outputControls o) (parentWire o) (by
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp h
    cases o <;> cases hi)

private def outputLayer (b : ℕ) (o : Bool) : CLayer (Wire b) :=
  ⟨[outputGate o],by simp⟩

private def outputMove (o : Bool) (x : Wire b → Bool) : Wire b → Bool :=
  Function.update x (parentWire o) (xor (x (parentWire o)) (decide (∀ i, x (needWire o i) = true)))

private theorem output_act (o : Bool) (ψ : Ket (Wire b)) (x : Wire b → Bool) :
    csweep (outputLayer b o).gates ψ x = ψ (outputMove o x) := by
  change (outputGate (b := b) o).act ψ x = _
  simp only [outputGate,CGate.act]
  have test : (∀ j ∈ outputControls o, x j = true) ↔ ∀ i, x (needWire o i) = true := by
    simp [outputControls]
  apply congrArg ψ
  apply congrArg (Function.update x (parentWire o))
  exact congrArg (xor (x (parentWire o))) (decide_eq_decide.mpr test)

private theorem output_allowed (b : ℕ) (o : Bool) (g : CGate (Wire b))
    (hg : g ∈ (outputLayer b o).gates) : WideAllowed b (b+1) g := by
  obtain rfl := List.mem_singleton.mp hg
  change (((outputControls o).card+1 : ℕ) : ℝ) ≤ b+1
  simp [outputControls]

/-- The actual copy, clause, OR, uncompute and parent equality clocks. -/
@[no_expose] def program (b : ℕ) : CProgram (Wire b) :=
  [copyLayer b, clauseLayer b, negLayer b true, outputLayer b false, negLayer b false,
    clauseLayer b, copyLayer b, outputLayer b true]

theorem program_cost (b : ℕ) :
    cdepth (program b) = 8 ∧ LocalParallel.cgateCount (program b) = 8*b+7 ∧
      Fintype.card (Work b) = b*b+b ∧
      (∀ l ∈ program b, ∀ g ∈ l.gates, WideAllowed b (b+1) g) := by
  refine ⟨rfl, ?_, by simp, ?_⟩
  · simp only [program, LocalParallel.cgateCount, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, copy_count, clause_count, neg_count, outputLayer, List.length_singleton]
    change (2*b+2)+(b+(b+1+(1+(b+0+(b+(2*b+2)+(1+0)))))) = _
    omega
  · intro l hl g hg
    simp only [program,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact copy_allowed b g hg
    · exact clause_allowed b g hg
    · exact neg_allowed b true g hg
    · exact output_allowed b false g hg
    · exact neg_allowed b false g hg
    · exact clause_allowed b g hg
    · exact copy_allowed b g hg
    · exact output_allowed b true g hg

private def flagToggle (o d : Bool) (x : Wire b → Bool) : Wire b → Bool :=
  Function.update x (parentWire o) (xor (x (parentWire o)) d)

private def clausesAny (x : Wire b → Bool) : Bool :=
  decide (∃ i, x (clauseWire i) = true)

private theorem negated_all (x : Wire b → Bool) :
    decide (∀ i, (!x (clauseWire i)) = true) = !clausesAny x := by
  rw [clausesAny, ←decide_not]
  apply Bool.decide_congr
  simp [not_exists]

private theorem or_moves (x : Wire b → Bool) :
    negMove true (outputMove false (negMove false x)) = flagToggle false (clausesAny x) x := by
  have test : decide (∀ i, negMove false x (needWire false i) = true) =
      !clausesAny x := negated_all x
  funext w
  rcases w with (p|o)|(c|i)
  · simp [negMove, outputMove, flagToggle, parentWire, Function.update_of_ne]
  · cases o
    · change xor (outputMove false (negMove false x) (parentWire false)) true =
        flagToggle false (clausesAny x) x (parentWire false)
      rw [outputMove, Function.update_self, test, flagToggle, Function.update_self]
      change xor (xor (xor (x (parentWire false)) false) (!clausesAny x)) true =
        xor (x (parentWire false)) (clausesAny x)
      cases x (parentWire false) <;> cases clausesAny x <;> rfl
    · simp [negMove, outputMove, flagToggle, parentWire, Function.update_of_ne]
  · simp [negMove, outputMove, flagToggle, parentWire, Function.update_of_ne]
  · simp [negMove, outputMove, flagToggle, parentWire, clauseWire, Function.update_of_ne]

private theorem copy_twice (x : Wire b → Bool) : copyMove (copyMove x) = x :=
  Scatter.copy_twice copySource x

private theorem clause_twice (x : Wire b → Bool) : clauseMove (clauseMove x) = x := by
  have same (i : Fin b) : clauseTest (clauseMove x) i = clauseTest x i := rfl
  funext w
  rcases w with (p|o)|(q|i)
  · rfl
  · rfl
  · rfl
  · change xor (xor (x (clauseWire i)) (clauseTest x i)) (clauseTest (clauseMove x) i) = x (clauseWire i)
    rw [same]
    cases x (clauseWire i) <;> cases clauseTest x i <;> rfl

private theorem copy_flag (d : Bool) (x : Wire b → Bool) :
    copyMove (flagToggle false d x) = flagToggle false d (copyMove x) := by
  funext w
  rcases w with w | (p|i)
  · change flagToggle false d x (.inl w) = _
    rfl
  · obtain ⟨j,i⟩ := p
    simp [copyMove, Scatter.copyWord, copySource, flagToggle, parentWire, Function.update_of_ne]
  · simp [copyMove, Scatter.copyWord, copySource, flagToggle, parentWire, Function.update_of_ne]

private theorem clause_flag (d : Bool) (x : Wire b → Bool) :
    clauseMove (flagToggle false d x) = flagToggle false d (clauseMove x) := by
  have same (i : Fin b) : clauseTest (flagToggle false d x) i = clauseTest x i := by
    unfold clauseTest
    apply Bool.decide_congr
    simp [flagToggle, ltWire, parentWire, copyWire, Function.update_of_ne]
  funext w
  rcases w with (p|o)|(q|i)
  · rfl
  · rfl
  · rfl
  · change xor (flagToggle false d x (clauseWire i)) (clauseTest (flagToggle false d x) i) = _
    rw [same]
    simp [flagToggle,clauseWire,parentWire,Function.update_of_ne,clauseMove]

private def runMove (x : Wire b → Bool) : Wire b → Bool :=
  let y := outputMove true x
  flagToggle false (clausesAny (clauseMove (copyMove y))) y

private theorem run_word (ψ : Ket (Wire b)) (x : Wire b → Bool) :
    crun (program b) ψ x = ψ (runMove x) := by
  change csweep (outputLayer b true).gates
    (csweep (copyLayer b).gates (csweep (clauseLayer b).gates
      (csweep (negLayer b false).gates (csweep (outputLayer b false).gates
        (csweep (negLayer b true).gates (csweep (clauseLayer b).gates
          (csweep (copyLayer b).gates ψ))))))) x = _
  rw [output_act,copy_act,clause_act,neg_act,output_act,neg_act,clause_act,copy_act,or_moves,
    clause_flag,clause_twice,copy_flag,copy_twice]
  rfl

private theorem work_unchanged (x : Wire b → Bool) (w : Work b) :
    runMove x (.inr w) = x (.inr w) := by
  simp [runMove, flagToggle, outputMove, parentWire, Function.update_of_ne]

private theorem logical_word (x : Wire b → Bool) (zero : ∀ w, x (.inr w) = false) :
    runMove x ∘ Sum.inl = xorWrite (mergeValue b) (x ∘ Sum.inl) := by
  have clauses (i : Fin b) :
      clauseMove (copyMove (outputMove true x)) (clauseWire i) =
        decide (x (ltWire i) = true ∧ ∀ j, i < j → x (eqWire j) = true) := by
    let v := copyMove (outputMove true x)
    have zc : v (clauseWire i) = false := by
      change xor (outputMove true x (clauseWire i)) false = false
      rw [Bool.xor_false,outputMove,Function.update_of_ne (by simp [clauseWire,parentWire])]
      exact zero _
    have less : v (ltWire i) = x (ltWire i) := by
      change outputMove true x (ltWire i) = x (ltWire i)
      rw [outputMove,Function.update_of_ne (by simp [ltWire,parentWire])]
    have copied (j : Fin b) : v (copyWire j i) = x (eqWire j) := by
      change xor (outputMove true x (copyWire j i)) (outputMove true x (eqWire j)) = _
      rw [outputMove,Function.update_of_ne (by simp [copyWire,parentWire]),
        Function.update_of_ne (by simp [eqWire,parentWire])]
      have zz : x (copyWire j i) = false := zero _
      rw [zz,Bool.false_xor]
    change xor (v (clauseWire i)) (clauseTest v i) = _
    rw [zc,Bool.false_xor]
    unfold clauseTest
    apply Bool.decide_congr
    rw [less]
    simp only [copied]
  have any :
      clausesAny (clauseMove (copyMove (outputMove true x))) = mergeValue b (x ∘ Sum.inl ∘ Sum.inl) false := by
    have a (i : Fin b) :
        clauseMove (copyMove (outputMove true x)) (clauseWire i) = true ↔
          x (ltWire i) = true ∧ ∀ j, i < j → x (eqWire j) = true := by
      rw [clauses,decide_eq_true_eq]
    apply Bool.decide_congr
    simp only [a]
    rfl
  have eq :
      decide (∀ i, x (needWire true i) = true) = mergeValue b (x ∘ Sum.inl ∘ Sum.inl) true := rfl
  funext w
  rcases w with p | o
  · simp [runMove, flagToggle, outputMove, parentWire, xorWrite, Function.update_of_ne]
  · cases o
    · change flagToggle false _ (outputMove true x) (parentWire false) = _
      rw [any]
      simp [flagToggle, outputMove, parentWire, xorWrite, Function.update_of_ne]
      rfl
    · change flagToggle false (clausesAny (clauseMove (copyMove (outputMove true x))))
        (outputMove true x) (parentWire true) = _
      simp [flagToggle, outputMove, parentWire, xorWrite, eq, Function.update_of_ne]
      rfl

/-- The merge works on all joint logical kets, including entangled and
arbitrary output-target inputs. The entire copy and clause bank is reset. -/
theorem program_clean (b : ℕ) (ψ : Ket (Logic b)) :
    crun (program b) (cleanInput ψ) = cleanInput (ψ ∘ xorWrite (mergeValue b)) := by
  funext x
  rw [run_word]
  by_cases h : ∀ w : Work b, x (.inr w) = false
  · have good : ∀ w : Work b, runMove x (.inr w) = false := fun w => (work_unchanged x w).trans (h w)
    simp only [cleanInput, good, h, Function.comp_apply, logical_word x h]
  · have bad : ¬ ∀ w : Work b, runMove x (.inr w) = false := by
      intro hg
      exact h fun w => (work_unchanged x w).symm.trans (hg w)
    simp only [cleanInput, bad, h, ite_false]

/-- Local physical wide merge with its gate alphabet and exact clean action. -/
theorem merge_clean (b : ℕ) :
    ∃ p : CProgram (Logic b ⊕ Work b),
      cdepth p = 8 ∧ LocalParallel.cgateCount p = 8*b+7 ∧
      Fintype.card (Work b) = b*b+b ∧
      (∀ l ∈ p, ∀ g ∈ l.gates, WideAllowed b (b+1) g) ∧
      ∀ ψ, crun p (cleanInput ψ) = cleanInput (ψ ∘ xorWrite (mergeValue b)) := by
  obtain ⟨d,g,w,a⟩ := program_cost b
  exact ⟨program b,d,g,w,a,program_clean b⟩

end
end DepthReduction.Exact.VasconcelosWideMerge

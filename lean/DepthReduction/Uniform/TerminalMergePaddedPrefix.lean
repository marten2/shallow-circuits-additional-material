module

public import DepthReduction.Uniform.TerminalMergePaddedPreparationWidth

/-! # Accumulating disjoint preparation blocks on the original input

The counter walks operand ordinals. Each scalar is computed by a fresh
run of the same observer and is discarded after addition.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open MergeViewDriver Circuit CircuitCode

noncomputable section

set_option backward.isDefEq.respectTransparency false

inductive WidthScan (slots cap j : ℕ) where
  | active (round : Fin (j+1)) (total : Fin ((j+2)*cap))
      (s : MergeViewDriver.State slots cap (2*j+2))
  | done (total : Fin ((j+2)*cap))

def WidthScan.start {slots cap j : ℕ} (enough : 2 ≤ cap) (count : ℕ) : WidthScan slots cap j :=
  let z : Fin ((j+2)*cap) := ⟨0,Nat.mul_pos (by omega) (by omega)⟩
  if count = 0 then .done z else
    .active ⟨0,by omega⟩ z (.enter (compilerGraphTarget j) .length (.empty _))

def WidthScan.next {slots cap j : ℕ} (plans : Fin (j+1) → Plan slots cap (2*j+2))
    (enough : 2 ≤ cap) (root : Input) (padding : Fin cap) (count : ℕ) :
    WidthScan slots cap j → Option (WidthScan slots cap j)
  | .done _ => none
  | .active i total s =>
    match step (plans i) enough root (fun _ => padding) s with
    | some t => some (.active i total t)
    | none =>
      match s with
      | ⟨_,.answered a,.empty _⟩ =>
        let nextTotal : Fin ((j+2)*cap) := ⟨(total.val+a.val)%((j+2)*cap),
          Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))⟩
        if advance : i.val+1 < count ∧ i.val+1 < j+1 then
          some (.active ⟨i.val+1,advance.2⟩ nextTotal (.enter (compilerGraphTarget j) .length (.empty _)))
        else some (.done nextTotal)
      | _ => none

inductive WidthScan.Runs {slots cap j : ℕ} (next : WidthScan slots cap j → Option (WidthScan slots cap j)) :
    WidthScan slots cap j → WidthScan slots cap j → Prop where
  | refl (s) : Runs next s s
  | more {a b c} : next a = some b → Runs next b c → Runs next a c

private theorem liftRead {slots cap j : ℕ} (plans : Fin (j+1) → Plan slots cap (2*j+2))
    (enough : 2 ≤ cap) (root : Input) (padding : Fin cap) (count : ℕ) (i : Fin (j+1)) (acc : Fin ((j+2)*cap))
    {a b : MergeViewDriver.State slots cap (2*j+2)} {last : WidthScan slots cap j}
    (read : Runs (step (plans i) enough root (fun _ => padding)) a b)
    (tail : WidthScan.Runs (WidthScan.next plans enough root padding count) (.active i acc b) last) :
    WidthScan.Runs (WidthScan.next plans enough root padding count) (.active i acc a) last := by
  induction read with
  | refl => exact tail
  | more h _ ih => exact .more (by simp only [WidthScan.next,h]) (ih tail)

theorem widthScan_exact {slots cap j : ℕ} (plans : Fin (j+1) → Plan slots cap (2*j+2))
    (enough : 2 ≤ cap) (root : Input) (padding : Fin cap) (count : ℕ) (fit : count ≤ j+1)
    (w : ℕ → ℕ)
    (read : ∀ i : Fin (j+1), ∃ value : Fin cap, value.val = w i.val ∧
      Runs (step (plans i) enough root (fun _ => padding))
        (.enter (compilerGraphTarget j) .length (.empty _))
        ⟨compilerGraphTarget j,.answered value,.empty _⟩) :
    ∃ value : Fin ((j+2)*cap), value.val = ∑ i ∈ Finset.range count, w i ∧
      WidthScan.Runs (WidthScan.next plans enough root padding count)
        (WidthScan.start enough count) (.done value) := by
  let sum := fun r => ∑ i ∈ Finset.range r, w i
  have bound (r : ℕ) (hr : r ≤ count) : sum r < (j+2)*cap := by
    have le : sum r ≤ ∑ _ ∈ Finset.range r, cap := Finset.sum_le_sum fun i hi => by
      obtain ⟨v,e,_⟩ := read ⟨i,(Finset.mem_range.mp hi).trans_le (hr.trans fit)⟩
      exact e ▸ v.isLt.le
    simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at le
    exact le.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  let result : Fin ((j+2)*cap) := ⟨sum count,bound count le_rfl⟩
  refine ⟨result,rfl,?_⟩
  by_cases zero : count = 0
  · subst count
    apply WidthScan.Runs.refl
  have tail : ∀ fuel (i : Fin (j+1)) (hi : i.val < count), count-(i.val+1)=fuel →
      ∀ acc : Fin ((j+2)*cap), acc.val = sum i.val →
      WidthScan.Runs (WidthScan.next plans enough root padding count)
        (.active i acc (.enter (compilerGraphTarget j) .length (.empty _))) (.done result) := by
    intro fuel
    induction fuel with
    | zero =>
      intro i hi endAt acc prior
      have last : i.val+1 = count := by omega
      obtain ⟨v,e,run⟩ := read i
      apply liftRead plans enough root padding count i acc run
      have nextVal : acc.val+v.val = sum count := by
        rw [← last]; exact (by simp [sum,Finset.sum_range_succ,prior,e])
      apply WidthScan.Runs.more (b := .done result) _ (.refl _)
      simp only [WidthScan.next,step,show ¬(i.val+1 < count ∧ i.val+1 < j+1) by omega,dite_false]
      congr 2
      apply Fin.ext
      change (acc.val+v.val)%((j+2)*cap) = sum count
      rw [nextVal,Nat.mod_eq_of_lt (bound count le_rfl)]
    | succ fuel ih =>
      intro i hi rem acc prior
      obtain ⟨v,e,run⟩ := read i
      have advance : i.val+1 < count ∧ i.val+1 < j+1 := by omega
      let k : Fin (j+1) := ⟨i.val+1,advance.2⟩
      let newAcc : Fin ((j+2)*cap) := ⟨sum k.val,bound k.val advance.1.le⟩
      have eq : acc.val+v.val = sum k.val := by simp [k,sum,Finset.sum_range_succ,prior,e]
      apply liftRead plans enough root padding count i acc run
      apply WidthScan.Runs.more _ (ih k advance.1 (by dsimp [k]; omega) newAcc rfl)
      simp only [WidthScan.next,step,dite_eq_left advance]
      congr 2
      apply Fin.ext
      change (acc.val+v.val)%((j+2)*cap) = sum k.val
      rw [eq,Nat.mod_eq_of_lt (bound _ advance.1.le)]
  rw [WidthScan.start,ite_eq_right zero]
  exact tail _ ⟨0,by omega⟩ (show 0 < count by omega) rfl _ (by simp [sum])

/-- Two ordinal words hold the limit and current round. An extra tag
and one bounded accumulator suffice in addition to the observer. -/
def widthScanBits (q : Query) (C E N j : ℕ) :=
  let cap := paddedTableCapacity (paddedObserverCode q C E) (paddedViewBound C E N)
  paddedObserverBits q C E N j + 2*Nat.clog 2 (j+2) + 1 + Nat.clog 2 ((j+2)*cap)

theorem widthScanBits_le (q : Query) (C E N j : ℕ) :
    widthScanBits q C E N j ≤ 3*paddedObserverBits q C E N j := by
  let cap := paddedTableCapacity (paddedObserverCode q C E) (paddedViewBound C E N)
  have joined : Nat.clog 2 ((j+2)*cap) ≤ Nat.clog 2 (j+2)+Nat.clog 2 cap := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) _) (Nat.le_pow_clog (by decide : 1 < 2) _)
  have ord : Nat.clog 2 (j+2) ≤ Nat.clog 2 (2*j+3) := Nat.clog_mono_right _ (by omega)
  change paddedObserverBits q C E N j + 2*Nat.clog 2 (j+2) + 1 + Nat.clog 2 ((j+2)*cap) ≤ _
  unfold paddedObserverBits
  dsimp only
  dsimp only [cap] at joined ⊢
  omega

/-- Prefix widths of the decoded physical preparation family. The
runtime limit can be zero or the whole family. Each counter query starts
from the ordinary input; all local code is independent of the limit. -/
theorem ordinaryPaddedPreparationPrefix (K : ℕ) (field : PreparationWidthField) :
    ∃ C E B : ℕ, ∀ {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
      (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let root := Input.ofList (encode p).bits
      let j := ordinaryMergeRoundCount.eval root 0
      ∀ count, count ≤ j+1 →
        let code := paddedObserverCode field.query C E
        let size := paddedViewBound C E root.length
        let cap := paddedTableCapacity code size
        let plans := fun i : Fin (j+1) => paddedObserverPlan field.query C E j i.val size (by omega)
        let enough := paddedTableEnough code size
        let pad : Fin cap := ⟨paddingSize C E root.length,
          ((show paddingSize C E root.length ≤ 3*paddingSize C E root.length+1 by omega).trans
            (le_max_right ..)).trans_lt (paddedTableSize_lt code size)⟩
        (∃ total : Fin ((j+2)*cap), total.val = ∑ i, field.width (ordinaryPreparationSet p ord count i) ∧
          WidthScan.Runs (WidthScan.next plans enough root pad count)
            (WidthScan.start enough count) (.done total)) ∧
        widthScanBits field.query C E root.length j ≤ B*(j+1)*Nat.clog 2 (root.length+2) := by
  obtain ⟨C,E,B,h⟩ := ordinaryPaddedPreparationWidth K field
  refine ⟨C,E,3*B,?_⟩
  intro n p ord shallow root j count fit code size cap plans enough pad
  let w := fun r => field.query.eval (operandTapeAt root r) 0
  have observed (i : Fin (j+1)) := h p ord shallow i (by change i.val ≤ j; omega)
  have sizeBound := (observed ⟨0,by omega⟩).2
  obtain ⟨total,computed,run⟩ := widthScan_exact plans enough root pad count fit w (by
    intro i
    obtain ⟨v,e,trace⟩ := (observed i).1
    exact ⟨v,e.trans (field.eval_operand p ord i).symm,trace⟩)
  refine ⟨⟨total,?_,run⟩,?_⟩
  · rw [computed,← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => field.eval_operand p ord i
  · calc
      _ ≤ 3 * paddedObserverBits field.query C E root.length j := widthScanBits_le ..
      _ ≤ 3*(B*(j+1)*Nat.clog 2 (root.length+2)) := Nat.mul_le_mul_left 3 sizeBound
      _ = _ := by ring

/-- Substitute the values of the runtime prefix scans and the one
exterior-old observation into the actual SWAP endpoint formulas. -/
theorem ordinaryTransfer_observed_endpoints {n k : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (i : Fin k)
    (r : Fin ((ordinaryPreparationSet p ord k i).freshWidth)) :
    let root := Input.ofList (encode p).bits
    let ops := ordinaryPreparationSet p ord k
    let v := (ops i).extracted.fresh.symm r
    let widthTotal := fun (field : PreparationWidthField) (count : ℕ) =>
      ∑ u, field.width (ordinaryPreparationSet p ord count u)
    let old := PreparationWidthField.exteriorOld.query.eval (operandTapeAt root i.val) 0
    (batchTransferLayout ops n (.inl (.inl ⟨i,v⟩))).val = n + widthTotal .declared i.val + old + r.val ∧
    (batchTransferLayout ops n (.inl (.inr ⟨i,v⟩))).val = n + widthTotal .declared k + widthTotal .fresh i.val + r.val := by
  intro root ops v widthTotal old
  have rank : ((ops i).extracted.fresh v).val = r.val :=
    congrArg Fin.val ((ops i).extracted.fresh.apply_symm_apply r)
  constructor
  · rw [batchTransferLayout_source,rank,show old = (ops i).localOldWidth from
      PreparationWidthField.exteriorOld.eval_operand p ord i]
    rfl
  · rw [batchTransferLayout_destination,rank]
    rfl

end

end DepthReduction.Uniform.TerminalMergeReceiver

module

public import DepthReduction.Uniform.TerminalMergeFactorAllocation

/-! # Exact active fresh wire ranks in the factor chart -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Paper.Composition TerminalInput TerminalMergeRecords
  TerminalNameFlatten TerminalNamedCut TerminalSourceNamedFrame TerminalCompose CircuitCode
  TerminalNameRank TerminalSeedSerialize ShorProductCoefficientStream

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

private theorem filter_dedup_eq {A : Type} [DecidableEq A] (f : A → Bool) (xs : List A) :
    (xs.filter f).dedup = xs.dedup.filter f := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
    by_cases h : f x = true <;> by_cases hx : x ∈ t <;> simp [List.mem_filter,h,hx,ih]

theorem factorFreshNames_codes {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) (old : c.Register → ℕ)
    (inj : Function.Injective old) :
    ((flatNames (factorEncodedBanks h old)).filter (hasMergeTag true 0)).dedup =
      (activeFreshNames h).map (fun w => factorPositionCode old (.inr w)) := by
  rw [factorEncodedBanks,flatNames_encodedBanks,filter_dedup_eq,
    List.dedup_map_of_injective (factorPositionCode_injective old inj)]
  change ((activeNames (transportedChain bs h)).map (factorPositionCode old)).filter
      (hasMergeTag true 0) = _
  unfold activeFreshNames
  generalize activeNames (transportedChain bs h) = ws
  induction ws with
  | nil => rfl
  | cons a t ih =>
    rcases a with a | w | ⟨w,j⟩ | b | x <;>
      simp [factorPositionCode,freshPart,hasMergeTag,ih]

/-- Read the physical wire for an occurrence of a fresh name on the
filtered bank stream. The rank is independent of which occurrence is selected. -/
@[no_expose] def mergeFactorFreshPositionQuery (banks : Transducer) (oldWidth : Query) : Query :=
  .arithAt .add (.reindex oldWidth (smallQuery 0))
    (queryThrough nameRankQuery (mergeTagNames true 0 banks))

theorem mergeFactorFreshPositionQuery_read (banks : Transducer) (oldWidth : Query)
    (t : Input) (i : ℕ) :
    (mergeFactorFreshPositionQuery banks oldWidth).eval t i =
      oldWidth.eval t 0 + nameRankQuery.eval ((mergeTagNames true 0 banks).output t) i := by
  change oldWidth.eval t ((smallQuery 0).eval t i) +
    nameRankQuery.eval ((mergeTagNames true 0 banks).output t) i = _
  rw [smallQuery_eval]

theorem mergeFactorFreshPositionQuery_eval (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks s.chain)) (old : s.chain.Register → ℕ)
    (inj : Function.Injective old) (banks : Transducer) (oldWidth : Query) (t : Input)
    (bankExact : banks.output t = nestedNameTape (factorEncodedBanks h old))
    (oldWidthExact : oldWidth.eval t 0 = (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (w : Merge.Res s.chain) (live : Sum.inr w ∈ (Merge.mergeChain s.chain).wires)
    (i : Fin ((flatNames (factorEncodedBanks h old)).filter (hasMergeTag true 0)).length)
    (code : ((flatNames (factorEncodedBanks h old)).filter (hasMergeTag true 0)).get i =
      factorPositionCode old (.inr (resourceRelabel h w))) :
    (mergeFactorFreshPositionQuery banks oldWidth).eval t i.val =
      (mergeFreshAmbient s h (.inr w)).val := by
  let names := (flatNames (factorEncodedBanks h old)).filter (hasMergeTag true 0)
  simp only [mergeFreshAmbient,Equiv.trans_apply]
  change oldWidth.eval t ((smallQuery 0).eval t i.val) +
    nameRankQuery.eval ((mergeTagNames true 0 banks).output t) i.val =
    ((activeNames s.chain).length + Fintype.card s.spectators.Wire) + (freshMergeNumbering h w).val
  rw [smallQuery_eval,oldWidthExact,mergeTagNames_output _ _ _ _ _ bankExact,
    nameRankQuery_eval names i,code,factorFreshNames_codes h old inj,
    freshMergeNumbering_active h w live]
  have inject : Function.Injective fun (w : Merge.Res s.chain) => factorPositionCode old (.inr w) :=
    (factorPositionCode_injective old inj).comp Sum.inr_injective
  rw [idxOf_map_injective _ inject]


end

end DepthReduction.Uniform.TerminalMergeReceiver

module

public import DepthReduction.Uniform.TerminalMergeCollectedSuccessor
public import DepthReduction.Uniform.TerminalMergePaddedLocalOutput

/-! # Collected origins across the actual emitted merge rounds -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Circuit.TerminalChain Manuscript Merge Manuscript.Pair Paper.Composition
  TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten
  TerminalOrdinaryElimination TerminalNameRank
open MergeViewDriver

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] Merge.decRes

section Prefix

variable {b k : ℕ} {w : Query} (ops : Fin k → PreparationOperand b w) (live : ℕ)
variable (SeedExtra : Type) (Copies : ℕ → Type)

/-- Every round gets a distinct copy tag. A wire at round i can refer
only to copy registers already allocated in rounds before i. -/
abbrev RoundOriginExtra (i : ℕ) := SeedExtra ⊕ (Σ j : Fin i, Copies j.val)

def roundCopyPrefix {m n : ℕ} (le : m ≤ n) :
    (Σ j : Fin m, Copies j.val) ↪ (Σ j : Fin n, Copies j.val) where
  toFun r := ⟨Fin.castLE le r.1,r.2⟩
  inj' := by
    rintro ⟨a,x⟩ ⟨c,y⟩ eq
    have same : a = c := Fin.ext (congrArg (fun r : Σ j : Fin n, Copies j.val => r.1.val) eq)
    subst c
    exact Sigma.ext rfl (Sigma.mk.inj_iff.mp eq).2

def roundOriginExtraPrefix {m n : ℕ} (le : m ≤ n) :
    RoundOriginExtra SeedExtra Copies m ↪ RoundOriginExtra SeedExtra Copies n :=
  (Function.Embedding.refl _).sumMap (roundCopyPrefix Copies le)

def earlierResourcePrefix (i j : Fin k) (le : i.val ≤ j.val) : EarlierResource ops i ↪ EarlierResource ops j where
  toFun r := ⟨Fin.castLE le r.1,r.2⟩
  inj' := by
    rintro ⟨a,x⟩ ⟨c,y⟩ eq
    have same : a = c := Fin.ext (congrArg (fun r : EarlierResource ops j => r.1.val) eq)
    subst c
    exact Sigma.ext rfl (Sigma.mk.inj_iff.mp eq).2

def roundPreviousPrefix (i j : Fin k) (le : i.val ≤ j.val) :
    PreviousSites ops live i (Extra := RoundOriginExtra SeedExtra Copies i.val) ↪
      PreviousSites ops live j (Extra := RoundOriginExtra SeedExtra Copies j.val) :=
  (Function.Embedding.refl _).sumMap
    ((earlierResourcePrefix ops i j le).sumMap (roundOriginExtraPrefix SeedExtra Copies le))

def nextPermanentOrigin (i j : Fin k) (next : i.val < j.val) (r : (ops i).resource) :
    PreviousSites ops live j (Extra := RoundOriginExtra SeedExtra Copies j.val) :=
  .inr (.inl ⟨⟨i.val,next⟩,r⟩)

def nextCopyOrigin (i j : Fin k) (next : i.val < j.val) (r : Copies i.val) :
    PreviousSites ops live j (Extra := RoundOriginExtra SeedExtra Copies j.val) :=
  .inr (.inr (.inr ⟨⟨i.val,next⟩,r⟩))

theorem roundPreviousPrefix_not_permanent (i j : Fin k) (next : i.val < j.val)
    (x : PreviousSites ops live i (Extra := RoundOriginExtra SeedExtra Copies i.val)) (r : (ops i).resource) :
    roundPreviousPrefix ops live SeedExtra Copies i j next.le x ≠
      nextPermanentOrigin ops live SeedExtra Copies i j next r := by
  rintro eq
  rcases x with x | (⟨ℓ,q⟩|x)
  · cases eq
  · have same := Sum.inl.inj (Sum.inr.inj eq)
    exact ℓ.isLt.ne (congrArg (fun r : EarlierResource ops j => r.1.val) same)
  · cases eq

theorem roundPreviousPrefix_not_copy (i j : Fin k) (next : i.val < j.val)
    (x : PreviousSites ops live i (Extra := RoundOriginExtra SeedExtra Copies i.val)) (r : Copies i.val) :
    roundPreviousPrefix ops live SeedExtra Copies i j next.le x ≠
      nextCopyOrigin ops live SeedExtra Copies i j next r := by
  rintro eq
  rcases x with x | (x | (x | ⟨ℓ,q⟩))
  · cases eq
  · cases eq
  · cases eq
  · have same := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj eq))
    exact ℓ.isLt.ne (congrArg (fun r : Σ j' : Fin j.val, Copies j'.val => r.1.val) same)

/-- Transport the previous prefix and make the current resource and
copy slots available. The ordinal tags prove the two new intervals
are disjoint from all previously available coordinates. -/
def nextRoundPreviousSites (i j : Fin k) (next : i.val < j.val)
    (old : (ops i).state.old.Wire ↪
      PreviousSites ops live i (Extra := RoundOriginExtra SeedExtra Copies i.val)) :
    ((ops i).state.old.Wire ⊕ ((ops i).resource ⊕ Copies i.val)) ↪
      PreviousSites ops live j (Extra := RoundOriginExtra SeedExtra Copies j.val) := by
  let previous := old.trans (roundPreviousPrefix ops live SeedExtra Copies i j next.le)
  let resource := nextPermanentOrigin ops live SeedExtra Copies i j next
  let copy := nextCopyOrigin ops live SeedExtra Copies i j next
  refine ⟨Sum.elim previous (Sum.elim resource copy),?_⟩
  rintro (a | (r|c)) (a' | (r'|c')) eq
  · exact congrArg Sum.inl (previous.injective eq)
  · exact (roundPreviousPrefix_not_permanent ops live SeedExtra Copies i j next (old a) r' eq).elim
  · exact (roundPreviousPrefix_not_copy ops live SeedExtra Copies i j next (old a) c' eq).elim
  · exact (roundPreviousPrefix_not_permanent ops live SeedExtra Copies i j next (old a') r eq.symm).elim
  · have same : resource r = resource r' := eq
    rw [heq_iff_eq.mp (Sigma.mk.inj_iff.mp (Sum.inl.inj (Sum.inr.inj same))).2]
  · change resource r = copy c' at eq
    cases eq
  · exact (roundPreviousPrefix_not_copy ops live SeedExtra Copies i j next (old a') c eq.symm).elim
  · change copy c = resource r' at eq
    cases eq
  · have same : copy c = copy c' := eq
    rw [heq_iff_eq.mp (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj same)))).2]

theorem nextRoundPreviousSites_copy (i j : Fin k) (next : i.val < j.val)
    (old : (ops i).state.old.Wire ↪
      PreviousSites ops live i (Extra := RoundOriginExtra SeedExtra Copies i.val)) (r : Copies i.val) :
    nextRoundPreviousSites ops live SeedExtra Copies i j next old (.inr (.inr r)) =
      nextCopyOrigin ops live SeedExtra Copies i j next r := rfl

theorem nextRoundPreviousSites_resource (i j : Fin k) (next : i.val < j.val)
    (old : (ops i).state.old.Wire ↪
      PreviousSites ops live i (Extra := RoundOriginExtra SeedExtra Copies i.val)) (r : (ops i).resource) :
    nextRoundPreviousSites ops live SeedExtra Copies i j next old (.inr (.inl r)) =
      nextPermanentOrigin ops live SeedExtra Copies i j next r := rfl

end Prefix

section Ordinary

variable {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)

abbrev ordinaryRoundOriginOperand (i : ℕ) :=
  compactPreparationOperand (compactMergeRun (ordinaryCompactSeed p ord) i)

structure OrdinaryRoundOriginStep (i : ℕ) where
  banks : List (Poly (Merge.Sym (ordinaryRoundOriginOperand p ord i).state.chain))
  permutation : List.Forall₂ List.Perm banks (symBanks (ordinaryRoundOriginOperand p ord i).state.chain)
  symbolic : let a := ordinaryRoundOriginOperand p ord i
    (rawMergedBanks 12).output a.tape =
      nestedNameTape (banks.map (List.map (List.map (factorSymbolicName (fun w : a.state.chain.Register => a.name w.val)))))
  sameChain : (ordinaryRoundOriginOperand p ord (i+1)).state.chain =
    Elim.elimChain (factorChildChain (factorExpandedBanks permutation))

/-- Choice is confined to the typed semantic witness. The emitted
symbolic bank and every numerical copy count use fixed source code. -/
def ordinaryRoundOriginStep (i : ℕ) : OrdinaryRoundOriginStep p ord i := by
  apply Classical.choice
  obtain ⟨bs,h,symbolic,state⟩ := compactMergeRun_succ_source (ordinaryCompactSeed p ord) i
  exact ⟨⟨bs,h,symbolic,congrArg RoundState.chain state⟩⟩

abbrev ordinaryOriginCopies (i : ℕ) :=
  Fin ((eliminationCopyCount (rawFirstMergeSuccessor 12)).eval
    (operandTapeAt (Input.ofList (encode p).bits) i) 0)

abbrev ordinaryCollectedOriginExtra (k : ℕ) :=
  RoundOriginExtra (ordinarySeedExtra p) (ordinaryOriginCopies p) k

theorem ordinaryOriginCopies_eq (i : ℕ) :
    let step := ordinaryRoundOriginStep p ord i
    let d := factorChildChain (factorExpandedBanks step.permutation)
    (eliminationCopyCount (rawFirstMergeSuccessor 12)).eval (operandTapeAt (Input.ofList (encode p).bits) i) 0 =
      Fintype.card (Elim.roCopies d) := by
  intro step d
  let a := ordinaryRoundOriginOperand p ord i
  let old := fun w : a.state.chain.Register => a.name w.val
  let oldInj : Function.Injective old := a.injectiveName.comp Subtype.val_injective
  let src := factorPositionCode old
  have tape : operandTapeAt (Input.ofList (encode p).bits) i = a.tape := ordinaryCompactRoundEmitter_output p ord i
  obtain ⟨post,_,_,_,_⟩ :=
    rawFirstMergeSuccessor_output 12 a.state a.name a.injectiveName a.cuts step.permutation step.symbolic
  rw [tape]
  exact eliminationCopyCount_eval (rawFirstMergeSuccessor 12) a.tape d src
    (factorPositionCode_injective old oldInj)
    (factorChildChain_IsHD step.permutation _ (factorExpandedBanks_perm step.permutation)) post

/-- The typed coordinates of round i+1, on its actual parent's three
origin sectors. The final sector uses the source-derived copy width. -/
def ordinarySuccessorOriginEmbedding (i : ℕ) :
    let a := ordinaryRoundOriginOperand p ord i
    (ordinaryRoundOriginOperand p ord (i+1)).state.old.Wire ↪
      (a.state.old.Wire ⊕ (a.resource ⊕ ordinaryOriginCopies p i)) := by
  intro a
  let b := ordinaryRoundOriginOperand p ord (i+1)
  let step := ordinaryRoundOriginStep p ord i
  let h := step.permutation
  let rows := factorExpandedBanks h
  let old := fun w : a.state.chain.Register => a.name w.val
  let oldInj : Function.Injective old := a.injectiveName.comp Subtype.val_injective
  let copies := eliminationPostCopyNumbering (factorChildChain rows) (factorPositionCode old)
    (factorPositionCode_injective old oldInj)
  let active : b.state.old.Wire ≃ b.state.chain.Register := Equiv.sumEmpty _ PEmpty
  let chart : b.state.chain.Register ≃ (Elim.elimChain (factorChildChain rows)).Register :=
    Equiv.cast (congrArg ActiveChain.Register step.sameChain)
  let entry : b.state.old.Wire ↪ (Elim.elimEmitter.advance (factorChildState a.state rows)).old.Wire :=
    (active.trans chart).toEmbedding.trans Function.Embedding.inl
  let origin := successorOldOrigins a.state h rows (factorExpandedBanks_perm h) old oldInj copies
  let copy := copies.trans (finCongr (ordinaryOriginCopies_eq p ord i).symm)
  exact (entry.trans origin.toEmbedding).trans
    ((Function.Embedding.refl _).sumMap ((Function.Embedding.refl _).sumMap copy.toEmbedding))

abbrev ordinaryOriginChildChain (i : ℕ) :=
  Elim.elimChain (factorChildChain (factorExpandedBanks (ordinaryRoundOriginStep p ord i).permutation))

def ordinaryOriginChildWire (i : ℕ) (r : (ordinaryOriginChildChain p ord i).Register) :
    (ordinaryRoundOriginOperand p ord (i+1)).state.old.Wire :=
  let e := Equiv.cast (congrArg ActiveChain.Register (ordinaryRoundOriginStep p ord i).sameChain)
  .inl (e.symm r)

def ordinarySuccessorOriginRecord (i : ℕ)
    (origin : let a := ordinaryRoundOriginOperand p ord i
      a.state.old.Wire ⊕ (a.resource ⊕ ordinaryOriginCopies p i)) : ℕ :=
  let a := ordinaryRoundOriginOperand p ord i
  let step := ordinaryRoundOriginStep p ord i
  let h := step.permutation
  let rows := factorExpandedBanks h
  let old := fun w : a.state.chain.Register => a.name w.val
  let oldInj : Function.Injective old := a.injectiveName.comp Subtype.val_injective
  match origin with
  | .inl w => Nat.pair 0 ((retainedLayout a.state.chain a.state.spectators (Fintype.equivFin _)) w).val
  | .inr (.inl r) => Nat.pair 1 (extractionFreshNumbering h rows (factorExpandedBanks_perm h) old oldInj r).val
  | .inr (.inr r) => Nat.pair 2 r.val

theorem ordinarySuccessorOriginRecord_eq (i : ℕ) (r : (ordinaryOriginChildChain p ord i).Register) :
    let a := ordinaryRoundOriginOperand p ord i
    let step := ordinaryRoundOriginStep p ord i
    let h := step.permutation
    let rows := factorExpandedBanks h
    let order := factorExpandedBanks_perm h
    let old := fun w : a.state.chain.Register => a.name w.val
    let oldInj : Function.Injective old := a.injectiveName.comp Subtype.val_injective
    let copies := eliminationPostCopyNumbering (factorChildChain rows) (factorPositionCode old)
      (factorPositionCode_injective old oldInj)
    ordinarySuccessorOriginRecord p ord i (ordinarySuccessorOriginEmbedding p ord i (ordinaryOriginChildWire p ord i r)) =
      successorOriginRecord a.state h rows order old oldInj copies
        (successorOldOrigins a.state h rows order old oldInj copies (.inl r)) := by
  intro a step h rows order old oldInj copies
  let b := ordinaryRoundOriginOperand p ord (i+1)
  let e : b.state.chain.Register ≃ (ordinaryOriginChildChain p ord i).Register :=
    Equiv.cast (congrArg ActiveChain.Register step.sameChain)
  let o := successorOldOrigins a.state h rows order old oldInj copies
  let cp := copies.trans (finCongr (ordinaryOriginCopies_eq p ord i).symm)
  change ordinarySuccessorOriginRecord p ord i
      (((Function.Embedding.refl _).sumMap ((Function.Embedding.refl _).sumMap cp.toEmbedding))
        (o (.inl (e (e.symm r))))) = successorOriginRecord a.state h rows order old oldInj copies (o (.inl r))
  rw [Equiv.apply_symm_apply]
  cases o (.inl r) with
  | inl a => rfl
  | inr rest => cases rest <;> rfl

def ordinaryRoundOriginRecords (i : ℕ) : List ℕ :=
  let c := ordinaryOriginChildChain p ord i
  (List.finRange (activeNames c).length).map fun rank =>
    let r := (activeDepthLayout c).symm rank
    ordinarySuccessorOriginRecord p ord i (ordinarySuccessorOriginEmbedding p ord i (ordinaryOriginChildWire p ord i r))

theorem ordinaryRoundOriginRecords_output (i : ℕ) :
    (successorOriginTape 12 exteriorOldCount).output (operandTapeAt (Input.ofList (encode p).bits) i) =
      nameTape (ordinaryRoundOriginRecords p ord i) := by
  let a := ordinaryRoundOriginOperand p ord i
  let step := ordinaryRoundOriginStep p ord i
  have tape : operandTapeAt (Input.ofList (encode p).bits) i = a.tape := ordinaryCompactRoundEmitter_output p ord i
  rw [tape,successorOriginTape_output 12 exteriorOldCount a step.permutation step.symbolic]
  apply congrArg nameTape
  apply List.map_congr_left
  intro rank _
  exact (ordinarySuccessorOriginRecord_eq p ord i ((activeDepthLayout (ordinaryOriginChildChain p ord i)).symm rank)).symm

/-- Read the numerical origin records with fixed code and a runtime
parent index. The records describe the very same local embeddings
used by the typed collected frame. -/
theorem ordinaryPaddedRoundOrigins_stream (K : ℕ) :
    ∃ C E : ℕ, ∀ {n : ℕ} (p : Program (Fin n))
      (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let root := Input.ofList (encode p).bits
      let j := ordinaryMergeRoundCount.eval root 0
      ∀ i : Fin (j+1),
        Padded.Writes (paddedLocalOutputTick (successorOriginTape 12 exteriorOldCount) C E j root i)
          (some (Padded.initial (compilerGraphTarget j))) (nameTape (ordinaryRoundOriginRecords p ord i.val)).toList := by
  obtain ⟨C,E,h⟩ := ordinaryPaddedLocalOutput_stream K
  refine ⟨C,E,?_⟩
  intro n p ord shallow root j i
  have emitted := h p ord shallow i (successorOriginTape 12 exteriorOldCount)
  rw [ordinaryRoundOriginRecords_output p ord i.val] at emitted
  exact emitted

@[no_expose] def ordinaryRoundOriginPrefix (k : ℕ) : (i : ℕ) → (hi : i < k) →
    (ordinaryRoundOriginOperand p ord i).state.old.Wire ↪
      PreviousSites (ordinaryPreparationSet p ord k) n ⟨i,hi⟩
        (Extra := RoundOriginExtra (ordinarySeedExtra p) (ordinaryOriginCopies p) i)
  | 0, hi =>
    (ordinarySeedOrigins p ord hi).trans ((Function.Embedding.refl _).sumMap
      ((Function.Embedding.refl _).sumMap Function.Embedding.inl))
  | i+1, hi =>
    (ordinarySuccessorOriginEmbedding p ord i).trans
      (nextRoundPreviousSites (ordinaryPreparationSet p ord k) n (ordinarySeedExtra p) (ordinaryOriginCopies p)
        ⟨i,by omega⟩ ⟨i+1,hi⟩ (Nat.lt_succ_self _)
        (ordinaryRoundOriginPrefix k i (by omega)))

theorem ordinaryRoundOriginPrefix_zero_apply (k : ℕ) (hi : 0 < k)
    (w : (ordinaryRoundOriginOperand p ord 0).state.old.Wire) :
    ordinaryRoundOriginPrefix p ord k 0 hi w =
      ((Function.Embedding.refl _).sumMap ((Function.Embedding.refl _).sumMap
        (Function.Embedding.inl : ordinarySeedExtra p ↪ RoundOriginExtra (ordinarySeedExtra p) (ordinaryOriginCopies p) 0)))
        (ordinarySeedOrigins p ord hi w) := by
  rw [ordinaryRoundOriginPrefix.eq_1]
  rfl

theorem ordinaryRoundOriginPrefix_succ_apply (k i : ℕ) (hi : i+1 < k)
    (w : (ordinaryRoundOriginOperand p ord (i+1)).state.old.Wire) :
    ordinaryRoundOriginPrefix p ord k (i+1) hi w =
      nextRoundPreviousSites (ordinaryPreparationSet p ord k) n (ordinarySeedExtra p) (ordinaryOriginCopies p)
        ⟨i,by omega⟩ ⟨i+1,hi⟩ (Nat.lt_succ_self _)
        (ordinaryRoundOriginPrefix p ord k i (by omega)) (ordinarySuccessorOriginEmbedding p ord i w) := by
  rw [ordinaryRoundOriginPrefix.eq_2]
  rfl

/-- Every round placement starts with the actual seed layout. Each
successor follows the emitted merge and elimination charts, retaining
earlier placements in the same common ambient chart. -/
def ordinaryCollectedRoundOrigins (k : ℕ) (i : Fin k) :
    ((ordinaryPreparationSet p ord k) i).state.old.Wire ↪
      PreviousSites (ordinaryPreparationSet p ord k) n i (Extra := ordinaryCollectedOriginExtra p k) :=
  (ordinaryRoundOriginPrefix p ord k i.val i.isLt).trans
    ((Function.Embedding.refl _).sumMap ((Function.Embedding.refl _).sumMap
      (roundOriginExtraPrefix (ordinarySeedExtra p) (ordinaryOriginCopies p) i.isLt.le)))

/-- Decode the checked local entry directly from the ordinary source at
any selected round and attach the computed typed origin placement. -/
theorem ordinaryPaddedComputedRoundEntry (K : ℕ) :
    ∃ C E : ℕ, ∀ {n : ℕ} (p : Program (Fin n))
      (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let root := Input.ofList (encode p).bits
      let j := ordinaryMergeRoundCount.eval root 0
      ∀ k (hk : k ≤ j+1) (i : Fin k),
        let ops := ordinaryPreparationSet p ord k
        let a := ops i
        let old := ordinaryCollectedRoundOrigins p ord k i
        let emitter := rawPhysicalExteriorCode false 12 exteriorOldCount
        ∃ (bytes : List Bool) (out : Program (Fin (CanonicalMergeOldWidth a.state))),
          Padded.Writes (paddedLocalOutputTick emitter C E j root (Fin.castLE hk i))
            (some (Padded.initial (compilerGraphTarget j))) bytes ∧
          read bytes = some ⟨CanonicalMergeOldWidth a.state,out⟩ ∧
          let placed := out.map (Layer.rename (collectedRoundPlacement ops n i old))
          CliffordProgram placed ∧ ∀ ξ, run placed ξ = run (collectedEntryProgram ops n i old) ξ := by
  obtain ⟨C,E,h⟩ := ordinaryPaddedLocalOutput_stream K
  refine ⟨C,E,?_⟩
  intro n p ord shallow root j k hk i ops a old emitter
  obtain ⟨out,parsed,cliff,action⟩ := collectedEntry_read ops n i old
  refine ⟨(emitter.output (operandTapeAt root i.val)).toList,out,h p ord shallow (Fin.castLE hk i) emitter,?_,cliff,action⟩
  have tape : operandTapeAt root i.val = a.tape := ordinaryCompactRoundEmitter_output p ord i.val
  rw [tape]
  exact parsed

end Ordinary

end

end DepthReduction.Uniform.TerminalMergeReceiver

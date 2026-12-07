module

public import DepthReduction.Uniform.TerminalMergeCollectedOrigins
public import DepthReduction.Uniform.TerminalMergeSuccessorOrigins

/-! # The first compact successor on the collected Clifford chart -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Circuit.TerminalChain Manuscript Merge Manuscript.Pair Paper.Composition
  TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten
  TerminalOrdinaryElimination TerminalNameRank

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] Merge.decRes

section Embed

variable {b k : ℕ} {w : Query} (ops : Fin k → PreparationOperand b w) (live : ℕ) (two : 1 < k)
variable {Extra Copies : Type}

def seedPreviousChart :
    PreviousSites ops live (⟨0,by omega⟩ : Fin k) (Extra := Extra) ≃ Fin live ⊕ Extra :=
  letI : IsEmpty (EarlierResource ops (⟨0,by omega⟩ : Fin k)) := ⟨fun r => r.1.elim0⟩
  Equiv.sumCongr (Equiv.refl _) ((Equiv.sumComm _ _).trans (Equiv.sumEmpty _ _))

def keepSeedOrigin :
    (Fin live ⊕ Extra) ↪ PreviousSites ops live (⟨1,two⟩ : Fin k) (Extra := Extra ⊕ Copies) :=
  (Function.Embedding.refl _).sumMap (Function.Embedding.inl.trans Function.Embedding.inr)

def firstPermanentOrigin (r : (ops (⟨0,by omega⟩ : Fin k)).resource) :
    PreviousSites ops live (⟨1,two⟩ : Fin k) (Extra := Extra ⊕ Copies) :=
  .inr (.inl ⟨⟨0,by change 0 < 1; decide⟩,r⟩)

/-- In the first successor, old sites retain the seed chart, parent
resources use the first permanent block, and new copies extend Extra. -/
def firstSuccessorPreviousSites
    (seed : (ops (⟨0,by omega⟩ : Fin k)).state.old.Wire ↪
      PreviousSites ops live (⟨0,by omega⟩ : Fin k) (Extra := Extra)) :
    ((ops (⟨0,by omega⟩ : Fin k)).state.old.Wire ⊕
      ((ops (⟨0,by omega⟩ : Fin k)).resource ⊕ Copies)) ↪
        PreviousSites ops live (⟨1,two⟩ : Fin k) (Extra := Extra ⊕ Copies) := by
  let previous := seed.trans ((seedPreviousChart ops live two).toEmbedding.trans
    (keepSeedOrigin ops live two (Copies := Copies)))
  let resource := firstPermanentOrigin ops live two (Extra := Extra) (Copies := Copies)
  let copy := fun c : Copies => (Sum.inr (.inr (.inr c)) :
    PreviousSites ops live (⟨1,two⟩ : Fin k) (Extra := Extra ⊕ Copies))
  have originApart (a : (ops (⟨0,by omega⟩ : Fin k)).state.old.Wire)
      (r : (ops (⟨0,by omega⟩ : Fin k)).resource) : previous a ≠ resource r := by
    change keepSeedOrigin ops live two (Copies := Copies) (seedPreviousChart ops live two (seed a)) ≠ resource r
    cases seedPreviousChart ops live two (seed a) <;> simp [keepSeedOrigin,resource,firstPermanentOrigin]
  have copyApart (a : (ops (⟨0,by omega⟩ : Fin k)).state.old.Wire) (c : Copies) :
      previous a ≠ copy c := by
    change keepSeedOrigin ops live two (Copies := Copies) (seedPreviousChart ops live two (seed a)) ≠ copy c
    cases seedPreviousChart ops live two (seed a) <;> simp [keepSeedOrigin,copy]
  refine ⟨Sum.elim previous (Sum.elim resource copy),?_⟩
  rintro (a | (r|c)) (a' | (r'|c')) eq
  · exact congrArg Sum.inl (previous.injective eq)
  · exact (originApart a r' eq).elim
  · exact (copyApart a c' eq).elim
  · exact (originApart a' r eq.symm).elim
  · have eqR : resource r = resource r' := eq
    change Sum.inr (Sum.inl (⟨⟨0,by change 0 < 1; decide⟩,r⟩ : EarlierResource ops ⟨1,two⟩)) =
      Sum.inr (Sum.inl ⟨⟨0,by change 0 < 1; decide⟩,r'⟩) at eqR
    have same := Sum.inl.inj (Sum.inr.inj eqR)
    rw [heq_iff_eq.mp (Sigma.mk.inj_iff.mp same).2]
  · change resource r = copy c' at eq
    simp [resource,firstPermanentOrigin,copy] at eq
  · exact (copyApart a' c eq.symm).elim
  · change copy c = resource r' at eq
    simp [resource,firstPermanentOrigin,copy] at eq
  · have same : copy c = copy c' := eq
    rw [show c = c' from Sum.inr.inj (Sum.inr.inj (Sum.inr.inj same))]

theorem firstSuccessorPreviousSites_copy
    (seed : (ops (⟨0,by omega⟩ : Fin k)).state.old.Wire ↪
      PreviousSites ops live (⟨0,by omega⟩ : Fin k) (Extra := Extra)) (r : Copies) :
    firstSuccessorPreviousSites ops live two seed (.inr (.inr r)) = .inr (.inr (.inr r)) := rfl

end Embed

section Ordinary

variable {n k : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
  (two : 1 < k)

local notation "ops" => ordinaryPreparationSet p ord k
local notation "i₀" => (⟨0,by omega⟩ : Fin k)
local notation "i₁" => (Fin.mk 1 two : Fin k)

def firstSuccessorCollectedOrigins
    {bs : List (Poly (Merge.Sym (ops i₀).state.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks (ops i₀).state.chain))
    (same : (ops i₁).state.chain = Elim.elimChain (factorChildChain (factorExpandedBanks h))) :
    let rows := factorExpandedBanks h
    let copies := Elim.roCopies (factorChildChain rows)
    (ops i₁).state.old.Wire ↪ PreviousSites ops n i₁ (Extra := ordinarySeedExtra p ⊕ copies) := by
  intro rows copies
  let a := ops i₀
  let old := fun w : a.state.chain.Register => a.name w.val
  let oldInj : Function.Injective old := a.injectiveName.comp Subtype.val_injective
  let copyChart := eliminationPostCopyNumbering (factorChildChain rows) (factorPositionCode old)
    (factorPositionCode_injective old oldInj)
  let chart : (ops i₁).state.chain.Register ≃ (Elim.elimChain (factorChildChain rows)).Register :=
    Equiv.cast (congrArg ActiveChain.Register same)
  let active : (ops i₁).state.old.Wire ≃ (ops i₁).state.chain.Register := Equiv.sumEmpty _ PEmpty
  exact (((active.trans chart).toEmbedding.trans Function.Embedding.inl).trans
    (successorOldOrigins a.state h rows (factorExpandedBanks_perm h) old oldInj copyChart).toEmbedding).trans
      (firstSuccessorPreviousSites ops n two (ordinarySeedOrigins p ord (by omega)))

/-- The first successor's actual entry is decoded from the original
source and placed on the collected chart with fresh elimination copies. -/
theorem ordinaryFirstSuccessorCollectedEntry_read :
    ∃ (bs : List (Poly (Merge.Sym (ops i₀).state.chain))) (h : List.Forall₂ List.Perm bs (symBanks (ops i₀).state.chain))
        (same : (ops i₁).state.chain = Elim.elimChain (factorChildChain (factorExpandedBanks h))),
      let a := ops i₀
      let old := firstSuccessorCollectedOrigins p ord two h same
      let N := CanonicalMergeOldWidth (ops i₁).state
      let rows := factorExpandedBanks h
      let order := factorExpandedBanks_perm h
      let parent := fun w : a.state.chain.Register => a.name w.val
      let parentInj : Function.Injective parent := a.injectiveName.comp Subtype.val_injective
      let d := factorChildChain rows
      let c := Elim.elimChain d
      let copies := eliminationPostCopyNumbering d (factorPositionCode parent)
        (factorPositionCode_injective parent parentInj)
      let root := Input.ofList (encode p).bits
      (rawMergedBanks 12).output a.tape =
        nestedNameTape (bs.map (List.map (List.map (factorSymbolicName parent)))) ∧
      ordinaryFirstSuccessorOrigins.output root =
        nameTape ((List.finRange (activeNames c).length).map fun i =>
          successorOriginRecord a.state h rows order parent parentInj copies
            (successorOldOrigins a.state h rows order parent parentInj copies (.inl ((activeDepthLayout c).symm i)))) ∧
      ∃ input : Program (Fin N),
        read (((rawPhysicalExteriorCode false 12 exteriorOldCount).comp
          (compactRoundEmitter ordinaryBodyOperand 1)).output root).toList =
            some ⟨N,input⟩ ∧
        let placed := input.map (Layer.rename (collectedRoundPlacement ops n i₁ old))
        CliffordProgram placed ∧ ∀ ξ, run placed ξ = run (collectedEntryProgram ops n i₁ old) ξ := by
  obtain ⟨bs,h,same,symbolic,origins⟩ := ordinaryFirstSuccessorOrigins_output p ord two
  let old := firstSuccessorCollectedOrigins p ord two h same
  obtain ⟨input,hread,cliff,act⟩ := collectedEntry_read ops n i₁ old
  refine ⟨bs,h,same,symbolic,origins,input,?_,cliff,act⟩
  rw [Transducer.comp_output,ordinaryCompactRoundEmitter_output p ord 1]
  exact hread

end Ordinary

end

end DepthReduction.Uniform.TerminalMergeReceiver

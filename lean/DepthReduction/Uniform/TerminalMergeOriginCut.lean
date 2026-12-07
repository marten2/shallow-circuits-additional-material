module

public import DepthReduction.Uniform.TerminalMergeCollectedRoundOrigins
public import DepthReduction.Manuscript.MergePassAuxT

/-! # Live successor origins and the support of a physical entry -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair Paper.Composition
open TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] Merge.decRes

/-- An active successor is either a still-cut resource from the preceding
merge or a new elimination copy. Parent old sites have no cut in the
child, even when they are retained as physical spectators. -/
theorem successorOldOrigins_live (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (copies : Elim.roCopies (factorChildChain rows) ≃ Fin (Fintype.card (Elim.roCopies (factorChildChain rows))))
    (r : (Elim.elimChain (factorChildChain rows)).Register) :
    let dest := successorOldOrigins s h rows order old inj copies (.inl r)
    (∃ q : Res s.chain, dest = .inr (.inl q) ∧ ∃ b, mergeCut s.chain b (.inr q) = true) ∨
      ∃ q : Elim.roCopies (factorChildChain rows), dest = .inr (.inr q) := by
  intro dest
  rcases r with ⟨r|q,live⟩
  · obtain ⟨b,cut⟩ := Elim.elim_noReadOnly (c := factorChildChain rows) ⟨.inl r,live⟩
    change mergeCut s.chain b r.val = true at cut
    let pos := (receiverRelabel h).symm r.val
    have hc : mergeCut s.chain b pos = true := by
      have e := receiverRelabel_cut h b pos
      rw [Equiv.apply_symm_apply] at e
      exact e.symm.trans cut
    cases hp : pos with
    | inl a =>
      rw [hp,mergeCut_old] at hc
      contradiction
    | inr q =>
      refine Or.inl ⟨q,?_,b,hp ▸ hc⟩
      apply (successorOriginChart s h rows order old inj copies).injective
      apply Fin.ext
      change ((successorOriginChart s h rows order old inj copies)
        (successorOldOrigins s h rows order old inj copies (.inl ⟨.inl r,live⟩))).val = _
      rw [successorOldOrigins_chart,factorSuccessor_active_old,factorMiddleLayout_active]
      change (extractionAmbient s h rows order old inj (wl pos)).val = _
      rw [hp]
      rfl
  · exact Or.inr ⟨q,successorOldOrigins_copy s h rows order old inj copies q⟩

/-- The active successor record can be resolved in a single parent lookup
on compact ordinary inputs. The general record encoding still supports
a tag-zero inherited spectator or old site. -/
theorem ordinarySuccessorOrigin_live {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (i : ℕ)
    (w : (ordinaryRoundOriginOperand p ord (i+1)).state.old.Wire) :
    let dest := ordinarySuccessorOriginEmbedding p ord i w
    (∃ r : (ordinaryRoundOriginOperand p ord i).resource,
      dest = .inr (.inl r) ∧ ∃ b, mergeCut (ordinaryRoundOriginOperand p ord i).state.chain b (.inr r) = true) ∨
      ∃ r : ordinaryOriginCopies p i, dest = .inr (.inr r) := by
  intro dest
  rcases w with r | dead
  · let a := ordinaryRoundOriginOperand p ord i
    let step := ordinaryRoundOriginStep p ord i
    let h := step.permutation
    let rows := factorExpandedBanks h
    let order := factorExpandedBanks_perm h
    let old := fun w : a.state.chain.Register => a.name w.val
    let oldInj : Function.Injective old := a.injectiveName.comp Subtype.val_injective
    let copies := eliminationPostCopyNumbering (factorChildChain rows) (factorPositionCode old)
      (factorPositionCode_injective old oldInj)
    let e := Equiv.cast (congrArg ActiveChain.Register step.sameChain)
    let cp := copies.trans (finCongr (ordinaryOriginCopies_eq p ord i).symm)
    let origin := successorOldOrigins a.state h rows order old oldInj copies
    change
      (∃ q : a.resource,
        ((Function.Embedding.refl _).sumMap ((Function.Embedding.refl _).sumMap cp.toEmbedding))
          (origin (.inl (e r))) = .inr (.inl q) ∧ ∃ b, mergeCut a.state.chain b (.inr q) = true) ∨
      ∃ q : ordinaryOriginCopies p i,
        ((Function.Embedding.refl _).sumMap ((Function.Embedding.refl _).sumMap cp.toEmbedding))
          (origin (.inl (e r))) = .inr (.inr q)
    rcases successorOldOrigins_live a.state h rows order old oldInj copies (e r) with
      ⟨q,eq,cut⟩ | ⟨q,eq⟩
    · exact Or.inl ⟨q,by rw [show origin (.inl (e r)) = _ from eq]; rfl,cut⟩
    · exact Or.inr ⟨cp q,by rw [show origin (.inl (e r)) = _ from eq]; rfl⟩
  · exact PEmpty.elim dead

/-- The first field of every actual active successor record is 1 or 2. -/
theorem ordinaryRoundOriginRecords_active_tag {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (i : ℕ) (value : ℕ)
    (mem : value ∈ ordinaryRoundOriginRecords p ord i) : value.unpair.1 = 1 ∨ value.unpair.1 = 2 := by
  unfold ordinaryRoundOriginRecords at mem
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp mem
  let w := ordinaryOriginChildWire p ord i ((activeDepthLayout (ordinaryOriginChildChain p ord i)).symm r)
  change (ordinarySuccessorOriginRecord p ord i (ordinarySuccessorOriginEmbedding p ord i w)).unpair.1 = 1 ∨ _
  rcases ordinarySuccessorOrigin_live p ord i w with ⟨q,qeq,_⟩ | ⟨q,qeq⟩
  · left
    rw [qeq]
    simp [ordinarySuccessorOriginRecord]
  · right
    change (ordinarySuccessorOriginRecord p ord i (ordinarySuccessorOriginEmbedding p ord i w)).unpair.1 = 2
    rw [qeq]
    simp [ordinarySuccessorOriginRecord]

/-- The measured Bell positions, including fresh work and ports, are
the only wires touched by the Bell part of the entry. -/
theorem bellMeasure_touches {W : Type} [DecidableEq W] (a b : W) (ne : a ≠ b) {w : W}
    (used : Relay.Touches (Teleport.bellMeasure a b ne) w) : w = a ∨ w = b := by
  obtain ⟨l,hl,g,hg,hw⟩ := used
  simp only [Teleport.bellMeasure,List.mem_cons,List.mem_nil_iff,or_false] at hl
  rcases hl with rfl | rfl
  · obtain rfl := List.mem_singleton.mp hg
    simpa [Gate.support] using hw
  · obtain rfl := List.mem_singleton.mp hg
    exact Or.inl (by simpa [Gate.support] using hw)

/-- Every permanent resource touched by the entry lacks a cut in the
child. Thus it is unavailable as an active inherited resource of the
next entry. -/
theorem enterProg_resource_uncut (c : ActiveChain) (V : Type) [Fintype V] [DecidableEq V]
    (r : Res c) (used : Relay.Touches (enterProg c V) (.inr r)) (b : ℕ) :
    mergeCut c b (.inr r) = false := by
  rw [enterProg,Relay.touches_append] at used
  rcases used with routing | bell
  · have hh := touches_boundary routing
    change cInHadamard c (.inr r) = true at hh
    rcases r with ⟨J,⟨q,hq⟩⟩ | extra
    · cases q <;> simp_all [cInHadamard,mergeCut,PairData.PairWire.readSet]
    · simp [cInHadamard] at hh
  · obtain ⟨l,hm,g,hg,hg'⟩ := bell
    obtain ⟨J,_,hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨a,_,hm⟩ := List.mem_flatMap.mp hm
    have sites := bellMeasure_touches _ _ _ ⟨l,hm,g,hg,hg'⟩
    rcases sites with eq | eq
    · rcases dataPosN_cases J.val J.isLt a with ⟨y,hy⟩ | ⟨q,hq⟩
      · change (.inr r : Wl c V) = wl (symHead (dataPosN c J J.isLt a)) at eq
        rw [hy] at eq
        cases eq
      · change (.inr r : Wl c V) = wl (symHead (dataPosN c J J.isLt a)) at eq
        rw [hq] at eq
        obtain ⟨k,y,rfl,_⟩ := dataPosN_wire_val hq
        have same : r = _ := Sum.inr.inj eq
        rw [same]
        simp [mergeCut,PairData.PairWire.readSet]
    · change (.inr r : Wl c V) = .inr (.inl ⟨J,⟨PairData.PairWire.port a,rfl⟩⟩) at eq
      rw [Sum.inr.inj eq]
      simp [mergeCut,PairData.PairWire.readSet]

end

end DepthReduction.Uniform.TerminalMergeReceiver

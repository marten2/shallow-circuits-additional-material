module

public import DepthReduction.Uniform.TerminalMergeCollectedOverlap
public import DepthReduction.Uniform.TerminalMergeLocalExit

/-! # Placement and adjacent-round support of selected exits -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData
  Paper.Composition TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes Classical.propDecidable

variable {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
variable (k : ℕ)

local notation "ops" => ordinaryPreparationSet p ord k
local notation "ambient" => OrdinaryEntryAmbient p ord k
local notation "frame" => fun i : Fin k => collectedRoundFrame ops n i (ordinaryCollectedRoundOrigins p ord k i)
local notation "owner" => ordinaryEntryRound p ord k

private theorem resource_owner (i : Fin k) (r : (ops i).resource) :
    owner (ordinaryEntryResource p ord k i r) =
      if ∃ b, mergeCut (ops i).state.chain b (.inr r) = true then i.val+1 else i.val := by
  simp [ordinaryEntryRound,ordinaryEntryResource]

theorem collectedExit_old_owner (i : Fin k) (x : (ops i).state.old.Wire) :
    owner (frame i (.inl x)) = i.val := by
  rcases i with ⟨_ | j,hk⟩
  · obtain ⟨_,h⟩ := ordinaryEntryOld_seed p ord k hk x
    exact congrArg owner h
  · rcases ordinaryEntryOld_successor p ord k j hk x with ⟨r,h,cut⟩ | ⟨s,h⟩
    · exact (congrArg owner h).trans ((resource_owner p ord k ⟨j,by omega⟩ r).trans (ite_eq_left cut))
    · exact congrArg owner h

private theorem parent_read_of_origin (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (copies : Elim.roCopies (factorChildChain rows) ≃ Fin (Fintype.card (Elim.roCopies (factorChildChain rows))))
    (w : (Elim.elimChain (factorChildChain rows)).Register) (q : Res s.chain)
    (src : successorOldOrigins s h rows order old inj copies (.inl w) = .inr (.inl q)) :
    Sum.inr q ∈ (mergeChain s.chain).wires := by
  rcases w with ⟨r|v,live⟩
  · have eq := congrArg (fun x => (successorOriginChart s h rows order old inj copies x).val) src
    rw [successorOldOrigins_chart,factorSuccessor_active_old,factorMiddleLayout_active] at eq
    let pos := (receiverRelabel h).symm r.val
    have same : pos = Sum.inr q := wl_injective (V := s.spectators.Wire)
      ((extractionAmbient s h rows order old inj).injective (Fin.ext eq))
    have mem := ((factorMiddleRegister h rows order).symm r).property
    change pos ∈ (mergeChain s.chain).wires at mem
    rwa [same] at mem
  · rw [successorOldOrigins_copy] at src
    cases src

private theorem nextOld_read_of_origin (i : ℕ)
    (x : (ordinaryRoundOriginOperand p ord (i+1)).state.old.Wire)
    (q : (ordinaryRoundOriginOperand p ord i).resource)
    (src : ordinarySuccessorOriginEmbedding p ord i x = .inr (.inl q)) :
    Sum.inr q ∈ (mergeChain (ordinaryRoundOriginOperand p ord i).state.chain).wires := by
  rcases x with r | dead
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
    let chart := (Function.Embedding.refl a.state.old.Wire).sumMap ((Function.Embedding.refl a.resource).sumMap cp.toEmbedding)
    apply parent_read_of_origin a.state h rows order old oldInj copies (e r) q
    apply chart.injective
    exact src
  · exact PEmpty.elim dead

private theorem next_frame_read {i : ℕ} (hk : i+1 < k) (r : (ordinaryRoundOriginOperand p ord i).resource)
    (w : (ordinaryRoundOriginOperand p ord (i+1)).state.old.Wire ⊕ (ordinaryRoundOriginOperand p ord (i+1)).resource)
    (eq : frame ⟨i+1,hk⟩ w = ordinaryEntryResource p ord k ⟨i,by omega⟩ r) :
    (∃ b, mergeCut (ordinaryRoundOriginOperand p ord i).state.chain b (.inr r) = true) ∧
      Sum.inr r ∈ (mergeChain (ordinaryRoundOriginOperand p ord i).state.chain).wires := by
  rcases w with x | s
  · rcases ordinarySuccessorOrigin_live p ord i x with ⟨q,h,cut⟩ | ⟨s,h⟩
    · have placed : frame ⟨i+1,hk⟩ (.inl x) = ordinaryEntryResource p ord k ⟨i,by omega⟩ q := by
        change collectedPreviousChart ops n ⟨i+1,hk⟩
          (((Function.Embedding.refl _).sumMap ((Function.Embedding.refl _).sumMap
            (roundOriginExtraPrefix (ordinarySeedExtra p) (ordinaryOriginCopies p) (by omega))))
            (ordinaryRoundOriginPrefix p ord k (i+1) hk x)) = _
        rw [ordinaryRoundOriginPrefix_succ_apply,h]
        rfl
      have hh := (frame ⟨i,by omega⟩).injective (show frame ⟨i,by omega⟩ (.inr q) = frame ⟨i,by omega⟩ (.inr r) from placed.symm.trans eq)
      obtain rfl := Sum.inr.inj hh
      exact ⟨cut,nextOld_read_of_origin p ord i x q h⟩
    · have placed : frame ⟨i+1,hk⟩ (.inl x) = (.inr (.inr ⟨⟨i,by omega⟩,s⟩) : ambient) := by
        change collectedPreviousChart ops n ⟨i+1,hk⟩
          (((Function.Embedding.refl _).sumMap ((Function.Embedding.refl _).sumMap
            (roundOriginExtraPrefix (ordinarySeedExtra p) (ordinaryOriginCopies p) (by omega))))
            (ordinaryRoundOriginPrefix p ord k (i+1) hk x)) = _
        rw [ordinaryRoundOriginPrefix_succ_apply,h]
        rfl
      cases placed.symm.trans eq
  · have hh := Sum.inr.inj (Sum.inl.inj ((collectedResourceLayout ops n).injective (Sum.inl.inj eq)))
    have idx := congrArg (fun z : StagedResource ops => z.1.val) hh
    change i+1 = i at idx
    omega

/-- This covers arbitrary gates on a local exit's full chart, including the selected receiver. -/
theorem collectedExit_touches_owner (i : Fin k) (q : Program (Wl (ops i).state.chain (ops i).state.spectators.Wire))
    {v : ambient} (used : Relay.Touches (q.map (Layer.rename (A := Wl (ops i).state.chain (ops i).state.spectators.Wire) (frame i))) v) :
    owner v = i.val ∨ owner v = i.val+1 := by
  obtain ⟨w,_,rfl⟩ := Relay.touches_rename _ _ used
  rcases w with x | r
  · exact Or.inl (collectedExit_old_owner p ord k i x)
  · change owner (ordinaryEntryResource p ord k i r) = i.val ∨ owner (ordinaryEntryResource p ord k i r) = i.val+1
    rw [resource_owner]
    split <;> simp

/-- An exit can meet an exit two or more rounds away on no coordinate. -/
theorem collectedExits_gap_disjoint (i j : Fin k) (gap : i.val+1 < j.val)
    (q : Program (Wl (ops i).state.chain (ops i).state.spectators.Wire))
    (q' : Program (Wl (ops j).state.chain (ops j).state.spectators.Wire))
    {v : ambient} (a : Relay.Touches (q.map (Layer.rename (A := Wl (ops i).state.chain (ops i).state.spectators.Wire) (frame i))) v)
    (b : Relay.Touches (q'.map (Layer.rename (A := Wl (ops j).state.chain (ops j).state.spectators.Wire) (frame j))) v) : False := by
  have ha := collectedExit_touches_owner p ord k i q a
  have hb := collectedExit_touches_owner p ord k j q' b
  omega

private theorem outSwaps_uncut (c : ActiveChain) (V : Type) [Fintype V] [DecidableEq V]
    (r : Res c) (touch : Relay.Touches (outSwaps c V) (.inr r)) (b : ℕ) :
    mergeCut c b (.inr r) = false := by
  obtain ⟨l,hl,g,hg,hw⟩ := touch
  obtain ⟨x,_,hl⟩ := List.mem_flatMap.mp hl
  cases h : outRes c x with
  | none => simp [h] at hl
  | some d =>
    simp only [h,Option.elim_some,swapProg,serial,List.map_cons,List.map_nil,List.mem_cons,
      List.not_mem_nil,or_false] at hl
    have eq : r = d := by
      rcases hl with rfl | rfl | rfl <;> simp only [List.mem_singleton] at hg <;> subst g <;>
        simpa [Gate.support] using hw
    obtain ⟨⟨j,y⟩,_,hr⟩ := outRes_spec h
    rw [eq,hr]
    simp [mergeCut,PairWire.readSet]

private theorem retiring_uncut (c : ActiveChain) (r : Res c)
    (ret : retiringW2 c (.inr r) = true) (b : ℕ) : mergeCut c b (.inr r) = false := by
  rcases r with ⟨j,⟨w,hw⟩⟩ | extra
  · cases w <;> first | solve | simp [retiringW2] at ret | simp [mergeCut,PairWire.readSet]
  · rcases extra with _ | (_ | _) <;> simp [retiringW2] at ret

/-- Routing and output swaps avoid every cut resource read in a child bank.
The routing Hadamard may still touch an unread cut resource. -/
theorem exitPre_cut_not_read (c : ActiveChain) (V : Type) [Fintype V] [DecidableEq V]
    (r : Res c) (used : Relay.Touches (preProg c V) (.inr r)) {b : ℕ}
    (cut : mergeCut c b (.inr r) = true) : Sum.inr r ∉ (mergeChain c).wires := by
  rcases (Relay.touches_append ..).mp used with ⟨l,hl,g,hg,hw⟩ | swap
  · obtain rfl := List.mem_singleton.mp hl
    obtain ⟨q,hq,rfl⟩ := mem_boundary_gates hg
    simp only [Gate.support, Finset.mem_singleton] at hw
    subst q
    change outHadamard c r = true at hq
    simp only [outHadamard,Bool.or_eq_true,Bool.and_eq_true] at hq
    rcases hq with ⟨_,inactive⟩ | ret
    · simpa using inactive
    · rw [retiring_uncut c r ret b] at cut
      contradiction
  · rw [outSwaps_uncut c V r swap b] at cut
    contradiction

/-- Every physical output swap has its own round as owner, including its old endpoint. -/
theorem collectedExit_swap_owner (i : Fin k) {v : ambient}
    (used : Relay.Touches ((outSwaps (ops i).state.chain (ops i).state.spectators.Wire).map
      (Layer.rename (A := Wl (ops i).state.chain (ops i).state.spectators.Wire) (frame i))) v) : owner v = i.val := by
  obtain ⟨w,localTouch,rfl⟩ := Relay.touches_rename _ _ used
  rcases w with x | r
  · exact collectedExit_old_owner p ord k i x
  · change owner (ordinaryEntryResource p ord k i r) = _
    rw [resource_owner,ite_eq_right]
    rintro ⟨b,hb⟩
    rw [outSwaps_uncut _ (ops i).state.spectators.Wire r localTouch b] at hb
    contradiction

/-- If two consecutive placed exits collide, the earlier exit touches a
fresh wire that is both read and cut in the merged chain. -/
theorem collectedExit_adjacent_collision (i : ℕ) (hk : i+1 < k)
    (q : Program (Wl (ops ⟨i,by omega⟩).state.chain (ops ⟨i,by omega⟩).state.spectators.Wire))
    (q' : Program (Wl (ops ⟨i+1,hk⟩).state.chain (ops ⟨i+1,hk⟩).state.spectators.Wire))
    {v : ambient}
    (a : Relay.Touches (q.map (Layer.rename (A := Wl _ _) (frame ⟨i,by omega⟩))) v)
    (b : Relay.Touches (q'.map (Layer.rename (A := Wl _ _) (frame ⟨i+1,hk⟩))) v) :
    ∃ r : (ops ⟨i,by omega⟩).resource, Relay.Touches q (.inr r) ∧
      (∃ t, mergeCut (ops ⟨i,by omega⟩).state.chain t (.inr r) = true) ∧
      Sum.inr r ∈ (mergeChain (ops ⟨i,by omega⟩).state.chain).wires := by
  have later := collectedExit_touches_owner p ord k ⟨i+1,hk⟩ q' b
  obtain ⟨w,localTouch,rfl⟩ := Relay.touches_rename _ _ a
  rcases w with x | r
  · have old := collectedExit_old_owner p ord k ⟨i,by omega⟩ x
    change owner (frame ⟨i,by omega⟩ (.inl x)) = i+1 ∨ owner (frame ⟨i,by omega⟩ (.inl x)) = i+1+1 at later
    change owner (frame ⟨i,by omega⟩ (.inl x)) = i at old
    omega
  · obtain ⟨u,_,eq⟩ := Relay.touches_rename _ _ b
    exact ⟨r,localTouch,next_frame_read p ord k hk r u eq⟩


private theorem interactions_resource {A R : Type} [DecidableEq A] [DecidableEq R]
    (axes : List (ExtractionClifford.Axis A R)) {r : R}
    (used : Relay.Touches (ExtractionClifford.interactions axes) (.inr r)) :
    ∃ u ∈ axes, u.port = r := by
  obtain ⟨l,hl,g,hg,hw⟩ := used
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hl
  obtain rfl := List.mem_singleton.mp hg
  obtain ⟨u,hu,hf⟩ := List.mem_flatMap.mp hf
  refine ⟨u,hu,?_⟩
  cases flag : u.x
  · simp [ExtractionClifford.Axis.gates,flag] at hf
    rcases hf with rfl | rfl | rfl <;> simp [Gate.support] at hw
    exact hw.symm
  · simp [ExtractionClifford.Axis.gates,flag] at hf
    subst g
    exact (by simpa [Gate.support] using hw : r = u.port).symm

local instance (s : RoundState) : DecidableEq (mergeEmitter.fresh s).Wire :=
  Merge.decRes s.chain

/-- Every local collision at a cut/read resource comes from an actual
selected frame port. The pre-routing boundary and output swaps are excluded. -/
theorem selectedExit_cut_read_port (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (r : Res s.chain)
    (used : Relay.Touches (selectedReceiverGadget s h).leave (.inr r))
    {b : ℕ} (cut : mergeCut s.chain b (.inr r) = true)
    (read : Sum.inr r ∈ (mergeChain s.chain).wires) :
    ∃ u ∈ mergeAxes s.chain s.spectators.Wire, (resourceRelabel h).symm u.port = r := by
  rcases (Relay.touches_append ..).mp used with pre | corr
  · exact (exitPre_cut_not_read s.chain s.spectators.Wire r pre cut read).elim
  · let axes := (mergeAxes s.chain s.spectators.Wire).map (selectPort (resourceRelabel h).symm)
    obtain ⟨u,hu,eq⟩ := interactions_resource axes.reverse corr
    rw [List.mem_reverse] at hu
    change u ∈ (mergeAxes s.chain s.spectators.Wire).map (selectPort (resourceRelabel h).symm) at hu
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
    exact ⟨a,ha,eq⟩


/-- Necessary overlap condition for the selected receiver exit, specialized to
its actual emitted factor-bank witness and the successor's actual chart. -/
theorem ordinarySelectedExit_adjacent_port (i : ℕ) (hk : i+1 < k)
    (q' : Program (Wl (ops ⟨i+1,hk⟩).state.chain (ops ⟨i+1,hk⟩).state.spectators.Wire))
    {v : ambient} :
    let a := ordinaryRoundOriginOperand p ord i
    let h := (ordinaryRoundOriginStep p ord i).permutation
    let localExit : Program (Wl a.state.chain a.state.spectators.Wire) := (selectedReceiverGadget a.state h).leave
    Relay.Touches (localExit.map (Layer.rename (A := Wl _ _) (frame ⟨i,by omega⟩))) v →
      Relay.Touches (q'.map (Layer.rename (A := Wl _ _) (frame ⟨i+1,hk⟩))) v →
      ∃ u ∈ mergeAxes a.state.chain a.state.spectators.Wire,
        let r := (resourceRelabel h).symm u.port
        (∃ b, mergeCut a.state.chain b (.inr r) = true) ∧ Sum.inr r ∈ (mergeChain a.state.chain).wires := by
  intro a h localExit l r
  obtain ⟨port,member,⟨b,cut⟩,read⟩ := collectedExit_adjacent_collision p ord k i hk localExit q' l r
  obtain ⟨u,mem,hu⟩ := selectedExit_cut_read_port a.state h port member cut read
  exact ⟨u,mem,by rw [hu]; exact ⟨⟨b,cut⟩,read⟩⟩


end
end DepthReduction.Uniform.TerminalMergeReceiver

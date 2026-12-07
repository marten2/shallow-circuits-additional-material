module

public import DepthReduction.Uniform.TerminalMergeCollectedCleanup
public import DepthReduction.Uniform.TerminalMergeTransportTerminal

/-! # The relay and first elimination on the actual collected seed chart

The seed tape can reorder monomial occurrences. It cannot change a
clock action or its physical Hadamard support. The relay and first
elimination therefore compose on the ordered, source-selected chart.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit Circuit.TerminalChain Bank Manuscript Paper.Composition TerminalSourceOrdinaryFrame
  TerminalOrdinaryElimination HadamardFusion Exact.ParallelKetFamilies

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)

abbrev OrdinarySeedOrderedState := ordinarySeedRetainedState p
abbrev OrdinarySeedRelayState : RoundState := ⟨relayChain (ofOrdinary p), Relay.spectators (ofOrdinary p)⟩

/-- The order-sensitive active name type and the fixed relay spectators. -/
def ordinaryRelayOrderLayout : (OrdinarySeedRelayState p).old.Wire ≃ (OrdinarySeedOrderedState p).old.Wire :=
  (orderedRelayRegisterEquiv p ord).symm.sumCongr (Equiv.refl _)

private theorem orderedSeed_restrict
    (a : {q // q ∈ (orderedRelayChain p).banks}) (b : {q // q ∈ (relayChain (ofOrdinary p)).banks})
    (perm : a.val.Perm b.val) :
    ((orderedRelayChain p).restrictBank a).Perm
      (Manuscript.rename (orderedRelayRegisterEquiv p ord).symm ((relayChain (ofOrdinary p)).restrictBank b)) := by
  apply (List.map_perm_map_iff (List.map_injective_iff.mpr Subtype.val_injective)).mp
  rw [restrictBank_erase]
  rw [Manuscript.rename,List.map_map]
  have erase : (List.map Subtype.val) ∘ (List.map (orderedRelayRegisterEquiv p ord).symm) =
      (List.map Subtype.val : List (relayChain (ofOrdinary p)).Register → List (Seed.Wire n)) := by
    funext row
    rw [Function.comp_apply,List.map_map]
    rfl
  rwa [erase,restrictBank_erase]

private theorem H_names {W : Type} [DecidableEq W] (ls : List W) :
    HadamardFusion.wires (ls.map Gate.H) = ls := by
  induction ls with
  | nil => rfl
  | cons x xs ih => simp [HadamardFusion.wires]

private theorem orderedSeed_boundary (clock : ℕ) (u : Poly (orderedRelayChain p).Register)
    (v : Poly (relayChain (ofOrdinary p)).Register) (ψ : Ket ((OrdinarySeedOrderedState p).old.Wire)) :
    let r := Relay.spectators (ofOrdinary p)
    let e := ordinaryRelayOrderLayout p ord
    let a := retain r (⟨u,boundary (fun x => (orderedRelayChain p).cut clock x.val)⟩)
    let b := retain r (⟨v,boundary (fun x => (relayChain (ofOrdinary p)).cut clock x.val)⟩)
    run [a.boundary] ψ = run [(renameStep e b).boundary] ψ := by
  intro r e a b
  let eq := (orderedRelayRegisterEquiv p ord).symm
  let ls := (Finset.univ.filter (fun x : (orderedRelayChain p).Register => (orderedRelayChain p).cut clock x.val)).toList
  let rs := (Finset.univ.filter (fun x : (relayChain (ofOrdinary p)).Register =>
    (relayChain (ofOrdinary p)).cut clock x.val)).toList
  have la : a.boundary.gates = (ls.map Sum.inl).map Gate.H := by
    change (ls.map Gate.H).map (Gate.rename Function.Embedding.inl) ++ [] = _
    simp only [List.append_nil,List.map_map,Function.comp_def]
    rfl
  have lb : (renameStep e b).boundary.gates = (rs.map (Sum.inl ∘ eq)).map Gate.H := by
    change (((rs.map Gate.H).map (Gate.rename Function.Embedding.inl)) ++ []).map
      (Gate.rename e.toEmbedding) = _
    simp only [List.append_nil,List.map_map,Function.comp_def]
    rfl
  apply hadamard_layer_eq
  · rw [HadamardFusion.Pure,la]
    intro g hg
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hg
    exact ⟨w,rfl⟩
  · rw [HadamardFusion.Pure,lb]
    intro g hg
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hg
    exact ⟨w,rfl⟩
  · rw [la,lb,H_names,H_names]
    ext w
    simp only [List.mem_toFinset,List.mem_map,ls,rs,Finset.mem_toList,Finset.mem_filter,
      Finset.mem_univ,true_and,Function.comp_apply]
    constructor
    · rintro ⟨q,h,rfl⟩
      exact ⟨eq.symm q,h,congrArg Sum.inl (eq.apply_symm_apply q)⟩
    · rintro ⟨q,h,rfl⟩
      exact ⟨eq q,h,rfl⟩

private theorem orderedSeed_step (clock : ℕ) (a : {q // q ∈ (orderedRelayChain p).banks})
    (b : {q // q ∈ (relayChain (ofOrdinary p)).banks}) (perm : a.val.Perm b.val)
    (ψ : Ket ((OrdinarySeedOrderedState p).old.Wire)) :
    let r := Relay.spectators (ofOrdinary p)
    let e := ordinaryRelayOrderLayout p ord
    let x := retain r (⟨(orderedRelayChain p).restrictBank a,boundary (fun w => (orderedRelayChain p).cut clock w.val)⟩)
    let y := retain r (⟨(relayChain (ofOrdinary p)).restrictBank b,
      boundary (fun w => (relayChain (ofOrdinary p)).cut clock w.val)⟩)
    action x ψ = action (renameStep e y) ψ := by
  intro r e x y
  have bank : x.bank.Perm (renameStep e y).bank := by
    have same := (orderedSeed_restrict p ord a b perm).map (List.map (Sum.inl (β := r.Wire)))
    have right : (renameStep e y).bank = ((relayChain (ofOrdinary p)).restrictBank b).map
        (List.map (fun q => (Sum.inl ((orderedRelayRegisterEquiv p ord).symm q) :
          (OrdinarySeedOrderedState p).old.Wire))) := by
      simp only [y,retain,renameStep,List.map_map,Function.comp_def]
      rfl
    rw [right]
    simpa only [x,retain,Manuscript.rename,List.map_map,Function.comp_def] using same
  have phase : NativeBank.action x.bank ψ = NativeBank.action (renameStep e y).bank ψ := by
    funext w
    simp only [NativeBank.action,eval_eq_of_perm bank]
  rw [action,action,phase]
  exact orderedSeed_boundary p ord clock _ _ _

private theorem orderedSeed_execute_congr {W : Type} [DecidableEq W] (a b : List (Step W))
    (len : a.length = b.length)
    (step : ∀ (i : ℕ) {x y : Step W}, a[i]? = some x → b[i]? = some y → ∀ ψ, action x ψ = action y ψ) (ψ : Ket W) :
    execute a ψ = execute b ψ := by
  induction a generalizing b ψ with
  | nil => cases b <;> simp_all
  | cons x rest ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      change execute rest (action x ψ) = execute ys (action y ψ)
      rw [step 0 rfl rfl ψ]
      exact ih ys (by simpa using len) (fun i _ _ hx hy => step (i+1) hx hy) _

/-- The actual ordered relay banks implement the same coherent map, on
arbitrary kets including entanglement with the relay spectators. -/
theorem ordinaryOrderedRelay_action (ψ : Ket ((OrdinarySeedRelayState p).old.Wire)) :
    (OrdinarySeedOrderedState p).model.op (relabel (ordinaryRelayOrderLayout p ord) ψ) =
      relabel (ordinaryRelayOrderLayout p ord) ((OrdinarySeedRelayState p).model.op ψ) := by
  let r := Relay.spectators (ofOrdinary p)
  let a := orderedRelayChain p
  let b := relayChain (ofOrdinary p)
  let e := ordinaryRelayOrderLayout p ord
  have rel : List.Forall₂ List.Perm a.banks b.banks := tapeRelayBanks_perm p ord
  change execute (a.steps.map (retain r)) (relabel e ψ) = relabel e (execute (b.steps.map (retain r)) ψ)
  rw [← rename_execute]
  apply orderedSeed_execute_congr
  · simp only [List.length_map,ActiveChain.steps_length]
    exact (List.forall₂_iff_get.mp rel).1
  · intro i x y hx hy φ
    have ai : i < a.banks.length := by simpa only [List.length_map,ActiveChain.steps_length] using
      (List.getElem?_eq_some_iff.mp hx).1
    have bi : i < b.banks.length := (List.forall₂_iff_get.mp rel).1 ▸ ai
    have same := (List.forall₂_iff_get.mp rel).2 i ai bi
    have aa := retained_step_at a r i (List.getElem?_eq_getElem ai)
    have bb := retained_step_at b r i (List.getElem?_eq_getElem bi)
    rw [hx,Option.some.injEq] at aa
    rw [List.getElem?_map,bb,Option.map_some,Option.some.injEq] at hy
    rw [aa,← hy]
    exact orderedSeed_step p ord (i+1) _ _ same φ

/-- The relayed seed pass on the bank order actually emitted by the
ordinary source converter. -/
def ordinaryOrderedRelayPass : Paper.Composition.Pass (srcActive (ofOrdinary p)) (OrdinarySeedOrderedState p).model where
  resource := (relayPass (ofOrdinary p)).resource
  layout := (Relay.layout (ofOrdinary p)).trans (ordinaryRelayOrderLayout p ord)
  prep := Relay.prep (ofOrdinary p)
  before := (Relay.before (ofOrdinary p)).map (Layer.rename (ordinaryRelayOrderLayout p ord).toEmbedding)
  after := (Relay.after (ofOrdinary p)).map (Layer.rename (ordinaryRelayOrderLayout p ord).toEmbedding)
  transcript := (relayPass (ofOrdinary p)).transcript
  correct := by
    intro ψ
    let e := ordinaryRelayOrderLayout p ord
    let old := relayPass (ofOrdinary p)
    change run (old.after.map (Layer.rename e.toEmbedding))
      ((OrdinarySeedOrderedState p).model.op (run (old.before.map (Layer.rename e.toEmbedding))
      (relabel (old.layout.trans e) (tensor ψ (run old.prep (NativeBank.basis fun _ => false)))))) = _
    rw [show ∀ ξ, relabel (old.layout.trans e) ξ = relabel e (relabel old.layout ξ) from fun _ => rfl,
      rename_run,ordinaryOrderedRelay_action,rename_run]
    exact congrArg (relabel e) (old.correct ψ)

/-- Compose the first elimination with the seed on the actual occurrence
order. The extra copies are introduced in their zero state. -/
def ordinaryCollectedSeedPass : Paper.Composition.Pass (srcActive (ofOrdinary p))
    (Elim.elimEmitter.advance (OrdinarySeedOrderedState p)).model :=
  (ordinaryOrderedRelayPass p ord).append
    (Elim.elimPass (OrdinarySeedOrderedState p) (orderedRelay_isHD p ord))

/-- Retain copy and relay-wire numbering when moving between the terminal
active-plus-spectator order and the physical seed chart. -/
theorem ordinaryCollectedSeedPass_layout :
    (ordinaryCollectedSeedPass p ord).layout.trans
      (Elim.elimEmitter.layout (OrdinarySeedOrderedState p)) = ordinarySeedPhysicalLayout p ord := by
  unfold ordinaryCollectedSeedPass Paper.Composition.Pass.append combinedLayout
  change (_ : Fin n ⊕ ordinarySeedExtra p ≃ Elim.NW (OrdinarySeedOrderedState p)) = _
  ext q
  simp only [Equiv.trans_apply]
  change Elim.elimEmitter.layout (OrdinarySeedOrderedState p)
    ((Elim.elimEmitter.layout (OrdinarySeedOrderedState p)).symm _) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- The initial source really is the original ordinary operation after
running the two seed exteriors around the selected eliminated operator.
The resource transcript is independent of the arbitrary logical input. -/
theorem ordinaryCollectedSeedPass_action (ψ : Ket (Fin n)) :
    let u := ordinaryCollectedSeedPass p ord
    let x := relabel u.layout (tensor ψ (run u.prep (NativeBank.basis fun _ => false)))
    run u.after ((Elim.elimEmitter.advance (OrdinarySeedOrderedState p)).model.op (run u.before x)) =
      relabel u.layout (tensor (run p ψ) u.transcript) := by
  intro u x
  exact (u.correct ψ).trans (by
    change relabel u.layout (tensor ((ofOrdinary p).run ψ) u.transcript) = _
    rw [ofOrdinary_run])


/-- The state prepared by the seed pass is the same relay resource used
by the collected preparation. First-elimination copies start at zero. -/
theorem ordinaryCollectedSeedPass_prepared :
    let u := ordinaryCollectedSeedPass p ord
    run u.prep (NativeBank.basis fun _ => false) =
      tensor (run (Relay.prep (ofOrdinary p)) (NativeBank.basis fun _ => false))
        (NativeBank.basis fun _ : OrdinarySeedCopies p => false) := by
  intro u
  change run (parallel (Relay.prep (ofOrdinary p)) ([] : Program (OrdinarySeedCopies p)))
    (NativeBank.basis (fun _ : OrdinaryRelayResource p ⊕ OrdinarySeedCopies p => false)) = _
  rw [← tensor_zero_basis (X := OrdinaryRelayResource p) (Y := OrdinarySeedCopies p),parallel_run,run_nil]

/-- The two seed boundaries are placed on the layout that the original
source wire-origin chart actually uses. -/
def ordinaryCollectedSeedEnter : Program (Elim.NW (OrdinarySeedOrderedState p)) :=
  (ordinaryCollectedSeedPass p ord).before.map
    (Layer.rename (Elim.elimEmitter.layout (OrdinarySeedOrderedState p)).toEmbedding)

def ordinaryCollectedSeedLeave : Program (Elim.NW (OrdinarySeedOrderedState p)) :=
  (ordinaryCollectedSeedPass p ord).after.map
    (Layer.rename (Elim.elimEmitter.layout (OrdinarySeedOrderedState p)).toEmbedding)

theorem ordinaryCollectedSeedEnter_depth : depth (ordinaryCollectedSeedEnter p ord) ≤ 8 := by
  have d := Relay.before_depth (ofOrdinary p)
  change depth (Relay.before (ofOrdinary p)) ≤ 7 at d
  let e := (ordinaryRelayOrderLayout p ord).toEmbedding
  change depth (((parallel ((Relay.before (ofOrdinary p)).map (Layer.rename e))
    ([] : Program (OrdinarySeedCopies p))).map _ ++ [_]).map _) ≤ 8
  simp only [depth,List.length_map,List.length_append,List.length_singleton]
  change depth (parallel ((Relay.before (ofOrdinary p)).map (Layer.rename e))
    ([] : Program (OrdinarySeedCopies p))) + 1 ≤ 8
  rw [parallel_depth]
  simp only [depth,List.length_map,List.length_nil,Nat.max_zero] at d ⊢
  omega

theorem ordinaryCollectedSeedLeave_depth : depth (ordinaryCollectedSeedLeave p ord) ≤ 9 := by
  have d := Relay.after_depth (ofOrdinary p)
  change depth (Relay.after (ofOrdinary p)) ≤ 7 at d
  let e := (ordinaryRelayOrderLayout p ord).toEmbedding
  change depth (([_,_] ++ (parallel ((Relay.after (ofOrdinary p)).map (Layer.rename e))
    ([] : Program (OrdinarySeedCopies p))).map _).map _) ≤ 9
  simp only [depth,List.length_map,List.length_append,List.length_cons,List.length_nil]
  change 2 + depth (parallel ((Relay.after (ofOrdinary p)).map (Layer.rename e))
    ([] : Program (OrdinarySeedCopies p))) ≤ 9
  rw [parallel_depth]
  simp only [depth,List.length_map,List.length_nil,Nat.max_zero] at d ⊢
  omega

/-- Seed exteriors and the actual eliminated bank operator agree on the
same physical chart and the preparation ket from the collected batch. -/
theorem ordinaryCollectedSeedPhysical_action (ψ : Ket (Fin n)) :
    let layout := ordinarySeedPhysicalLayout p ord
    let init := tensor (run (Relay.prep (ofOrdinary p)) (NativeBank.basis fun _ => false))
      (NativeBank.basis fun _ : OrdinarySeedCopies p => false)
    let s := OrdinarySeedOrderedState p
    run (ordinaryCollectedSeedLeave p ord) (execute (Elim.elimEmitter.namedSteps s)
      (run (ordinaryCollectedSeedEnter p ord) (relabel layout (tensor ψ init)))) =
      relabel layout (tensor (run p ψ) (ordinaryCollectedSeedPass p ord).transcript) := by
  intro layout init s
  let u := ordinaryCollectedSeedPass p ord
  let e := Elim.elimEmitter.layout s
  have place (φ : Ket (Fin n ⊕ ordinarySeedExtra p)) : relabel layout φ = relabel e (relabel u.layout φ) := by
    change relabel (ordinarySeedPhysicalLayout p ord) φ = _
    rw [← ordinaryCollectedSeedPass_layout p ord]
    rfl
  have src : init = run u.prep (NativeBank.basis fun _ => false) :=
    (ordinaryCollectedSeedPass_prepared p ord).symm
  rw [place,place,src,ordinaryCollectedSeedEnter,rename_run,Emitter.namedSteps,rename_execute,
    ordinaryCollectedSeedLeave,rename_run]
  exact congrArg (relabel e) (ordinaryCollectedSeedPass_action p ord ψ)


/-- Put the full seed resource and data register onto the collected
ambient wires. Other preparation work stays outside the seed frame. -/
def ordinaryCollectedSeedSites (k : ℕ) : Fin n ⊕ ordinarySeedExtra p ↪ OrdinaryEntryAmbient p ord k where
  toFun := Sum.elim (fun v => ordinaryCollectedInitLayout p ord k (.inl v)) (fun v => .inr (.inl v))
  inj' := by
    rintro (q|q) (r|r) h
    · exact congrArg Sum.inl (Sum.inl.inj ((ordinaryCollectedInitLayout p ord k).injective h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj h))

def ordinaryCollectedSeedFrame (k : ℕ) : Elim.NW (OrdinarySeedOrderedState p) ↪ OrdinaryEntryAmbient p ord k :=
  (ordinarySeedPhysicalLayout p ord).symm.toEmbedding.trans (ordinaryCollectedSeedSites p ord k)

/-- A seed literal occupies exactly the previously checked seed-origin
coordinate on the ongoing compiler's ambient layout. -/
theorem ordinaryCollectedSeedFrame_name (k : ℕ) (v : Elim.EName (orderedRelayChain p)) :
    ordinaryCollectedSeedFrame p ord k (Elim.iota (OrdinarySeedOrderedState p) v) =
      .inr (.inl (ordinarySeedNameEmbedding p ord v)) := by
  unfold ordinaryCollectedSeedFrame
  rw [← ordinarySeedPhysicalLayout_name p ord v,Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding,Equiv.symm_apply_apply]
  rfl

/-- The selected first round reads the original seed frame at each of
its active origins. No second placement of the seed resource is needed. -/
theorem ordinaryCollectedSeedFrame_first {k : ℕ} (positive : 0 < k)
    (v : (Elim.elimChain (orderedRelayChain p)).Register) :
    let ops := ordinaryPreparationSet p ord k
    let i : Fin k := ⟨0,positive⟩
    let old := (ordinarySeedOldChart p ord positive).symm (.inl v)
    collectedRoundFrame ops n i (ordinaryCollectedRoundOrigins p ord k i) (.inl old) =
      ordinaryCollectedSeedFrame p ord k (Elim.iota (OrdinarySeedOrderedState p) v.val) := by
  intro ops i old
  rw [ordinaryCollectedSeedFrame_name]
  change collectedPreviousChart ops n i
    (((Function.Embedding.refl _).sumMap ((Function.Embedding.refl _).sumMap
      (roundOriginExtraPrefix (ordinarySeedExtra p) (ordinaryOriginCopies p) (by omega))))
      (ordinaryRoundOriginPrefix p ord k 0 positive old)) = _
  rw [ordinaryRoundOriginPrefix_zero_apply,ordinarySeedOrigins_active]
  rfl

/-- These seed boundaries can be placed around the collected body
without changing the relay or elimination depth bounds. -/
def ordinaryCollectedSeedEntrance (k : ℕ) : Program (OrdinaryEntryAmbient p ord k) :=
  (ordinaryCollectedSeedEnter p ord).map (Layer.rename (ordinaryCollectedSeedFrame p ord k))

def ordinaryCollectedSeedExit (k : ℕ) : Program (OrdinaryEntryAmbient p ord k) :=
  (ordinaryCollectedSeedLeave p ord).map (Layer.rename (ordinaryCollectedSeedFrame p ord k))

theorem ordinaryCollectedSeedEntrance_depth (k : ℕ) : depth (ordinaryCollectedSeedEntrance p ord k) ≤ 8 := by
  change ((ordinaryCollectedSeedEnter p ord).map _).length ≤ 8
  rw [List.length_map]
  exact ordinaryCollectedSeedEnter_depth p ord

theorem ordinaryCollectedSeedExit_depth (k : ℕ) : depth (ordinaryCollectedSeedExit p ord k) ≤ 9 := by
  change ((ordinaryCollectedSeedLeave p ord).map _).length ≤ 9
  rw [List.length_map]
  exact ordinaryCollectedSeedLeave_depth p ord

end

end DepthReduction.Uniform.TerminalMergeReceiver

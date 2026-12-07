module

public import DepthReduction.Uniform.TerminalMergeReceiverTransport
public import DepthReduction.Uniform.TerminalRetainedChain
public import DepthReduction.Uniform.TerminalIndexedChain
public import DepthReduction.Manuscript.MergePass

/-! # Execute an ordered merge result

The canonical merge pass may assign a different order to each receiver
family. The emitted bank order is executed on its own active layout.
Relabeling its active wires and keeping all spectators identifies the
result with the terminal part of the actual manuscript pass.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain Manuscript Paper.Composition
  HadamardFusion

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
  (h : List.Forall₂ List.Perm bs (Merge.symBanks c))

theorem transported_wires (w : Merge.Pos c) :
    receiverRelabel h w ∈ (transportedChain bs h).wires ↔
      w ∈ (Merge.mergeChain c).wires := by
  have hp := flatten_perm_of_bankPerm (transportedBanks_perm h)
  have numbered (qs : List (Poly (Merge.Pos c))) :
      (qs.map (rename (receiverRelabel h))).flatten.flatten =
        qs.flatten.flatten.map (receiverRelabel h) := by
    induction qs with
    | nil => rfl
    | cons q qs ih =>
        simp only [List.map_cons, List.flatten_cons, List.flatten_append, List.map_append,
          ih, rename, List.map_flatten]
  change receiverRelabel h w ∈ ((transportedBanks bs h).flatMap List.flatten).toFinset ↔
    w ∈ ((Merge.mergeBanks c).flatMap List.flatten).toFinset
  rw [List.mem_toFinset, List.mem_toFinset]
  have join (qs : List (Poly (Merge.Pos c))) : qs.flatMap List.flatten = qs.flatten.flatten := by
    induction qs with
    | nil => rfl
    | cons q qs ih => simp only [List.flatMap_cons, List.flatten_cons, List.flatten_append, ih]
  rw [join, join]
  rw [hp.mem_iff, numbered]
  exact List.mem_map_of_injective (receiverRelabel h).injective

/-- The permutation restricted to the actual active support. -/
def transportedRegisterEquiv :
    (Merge.mergeChain c).Register ≃ (transportedChain bs h).Register :=
  Equiv.subtypeEquiv (receiverRelabel h) fun w => (transported_wires h w).symm

theorem transportedRegisterEquiv_val (w : (Merge.mergeChain c).Register) :
    (transportedRegisterEquiv h w).val = receiverRelabel h w.val := rfl

theorem restrictBank_erase (d : ActiveChain) (p : {q // q ∈ d.banks}) :
    (d.restrictBank p).map (List.map Subtype.val) = p.val := by
  simp only [ActiveChain.restrictBank,List.map_map,Function.comp_def,List.attach_map_subtype_val]

theorem transported_restrict_perm (p : {q // q ∈ (transportedChain bs h).banks})
    (q : {q // q ∈ (Merge.mergeChain c).banks})
    (hp : p.val.Perm (rename (receiverRelabel h) q.val)) :
    ((transportedChain bs h).restrictBank p).Perm
      (rename (transportedRegisterEquiv h) ((Merge.mergeChain c).restrictBank q)) := by
  apply (List.map_perm_map_iff (List.map_injective_iff.mpr Subtype.val_injective)).mp
  rw [restrictBank_erase]
  change p.val.Perm (((Merge.mergeChain c).restrictBank q).map
    (List.map (transportedRegisterEquiv h)) |>.map (List.map Subtype.val))
  rw [List.map_map]
  have renameErase : (List.map Subtype.val) ∘ (List.map (transportedRegisterEquiv h)) =
      (List.map (receiverRelabel h)) ∘ List.map Subtype.val := by
    funext t
    simp only [Function.comp_apply, List.map_map, Function.comp_def, transportedRegisterEquiv_val]
  rw [renameErase]
  rw [← List.map_map, restrictBank_erase]
  exact hp

/-- The selected Hadamards only depend on the set of cut wires. -/
theorem hadamard_layer_eq {W : Type} [DecidableEq W] (a b : Layer W)
    (ha : Pure a) (hb : Pure b) (same : (wires a.gates).toFinset = (wires b.gates).toFinset)
    (ψ : Ket W) : run [a] ψ = run [b] ψ := by
  have empty : Pure (idle : Layer W) := by simp [HadamardFusion.Pure, idle]
  have eq : fuse a idle = fuse b idle := by rw [fuse, fuse, same]
  have hrs := congrArg (fun l => run [l] ψ) eq
  rw [fuse_run _ _ ha empty, fuse_run _ _ hb empty] at hrs
  simpa [run_singleton, idle, sweep_nil] using hrs

private theorem hadamardNames {W : Type} [DecidableEq W] (ls : List W) :
    wires (ls.map Gate.H) = ls := by
  induction ls with
  | nil => rfl
  | cons x xs ih => simp [wires]

theorem retained_boundary_transport
    (v : Register) (b : ℕ) (p : Poly (transportedChain bs h).Register)
    (q : Poly (Merge.mergeChain c).Register)
    (ψ : Ket ((transportedChain bs h).Register ⊕ v.Wire)) :
    let e := Equiv.sumCongr (transportedRegisterEquiv h) (Equiv.refl v.Wire)
    let next := retain v (⟨p, boundary (fun x => (transportedChain bs h).cut b x.val)⟩)
    let prev := retain v (⟨q, boundary (fun x => Merge.mergeCut c b x.val)⟩)
    run [next.boundary] ψ = run [(renameStep e prev).boundary] ψ := by
  classical
  let e := transportedRegisterEquiv h
  let newWires := (Finset.univ.filter (fun x : (transportedChain bs h).Register =>
    (transportedChain bs h).cut b x.val)).toList
  let oldWires := (Finset.univ.filter (fun x : (Merge.mergeChain c).Register =>
    Merge.mergeCut c b x.val)).toList
  let next := retain v (⟨p, boundary (fun x => (transportedChain bs h).cut b x.val)⟩)
  let prev := renameStep (Equiv.sumCongr e (Equiv.refl v.Wire)) (retain v
    (⟨q, boundary (fun x => Merge.mergeCut c b x.val)⟩))
  change run [next.boundary] ψ = run [prev.boundary] ψ
  have hn : next.boundary.gates = (newWires.map Sum.inl).map Gate.H := by
    change (newWires.map Gate.H).map (Gate.rename Function.Embedding.inl) ++ [] = _
    simp only [List.append_nil, List.map_map, Function.comp_def]
    rfl
  have ho : prev.boundary.gates = (oldWires.map (Sum.inl ∘ e)).map Gate.H := by
    change (((oldWires.map Gate.H).map (Gate.rename Function.Embedding.inl)) ++ []).map
      (Gate.rename (Equiv.sumCongr e (Equiv.refl v.Wire)).toEmbedding) = _
    simp only [List.append_nil, List.map_map, Function.comp_def]
    rfl
  apply hadamard_layer_eq
  · rw [HadamardFusion.Pure, hn]
    intro g hg
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg
    exact ⟨w, rfl⟩
  · rw [HadamardFusion.Pure, ho]
    intro g hg
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg
    exact ⟨w, rfl⟩
  · rw [hn, ho, hadamardNames, hadamardNames]
    ext a
    simp only [List.mem_toFinset, List.mem_map, newWires, oldWires, Finset.mem_toList,
      Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨u, hu, rfl⟩
      let w := e.symm u
      have eq : e w = u := e.apply_symm_apply u
      refine ⟨w, ?_, congrArg Sum.inl eq⟩
      rw [← eq] at hu
      change Merge.mergeCut c b (e w).val = true at hu
      change Merge.mergeCut c b (transportedRegisterEquiv h w).val = true at hu
      rw [transportedRegisterEquiv_val, receiverRelabel_cut h] at hu
      exact hu
    · rintro ⟨w, hw, rfl⟩
      refine ⟨e w, ?_, rfl⟩
      change Merge.mergeCut c b (e w).val = true
      change Merge.mergeCut c b (transportedRegisterEquiv h w).val = true
      rw [transportedRegisterEquiv_val, receiverRelabel_cut h]
      exact hw

theorem retained_step_at (d : ActiveChain) (v : Register) (i : ℕ) {p : Poly d.Name}
    (hp : d.banks[i]? = some p) :
    (d.steps.map (retain v))[i]? =
      some (retain v ⟨d.restrictBank ⟨p, List.mem_of_getElem? hp⟩,
        boundary (fun w => d.cut (i + 1) w.val)⟩) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hp
  have fits : i < (d.steps.map (retain v)).length := by
    simpa only [List.length_map, ActiveChain.steps_length] using hi
  rw [List.getElem?_eq_getElem fits]
  simp only [List.getElem_map, ActiveChain.steps, List.getElem_zipIdx, List.getElem_attach,
    Nat.zero_add]
  have eq :
      (⟨d.banks[i], List.getElem_mem hi⟩ : {p // p ∈ d.banks}) =
      ⟨p, List.mem_of_getElem? hp⟩ := Subtype.ext he
  rw [eq]

private theorem execute_equivalent_clocks {W : Type} [DecidableEq W] (as bs : List (Step W))
    (len : as.length = bs.length)
    (eq : ∀ (i : ℕ) {a b}, as[i]? = some a → bs[i]? = some b → ∀ ψ, action a ψ = action b ψ)
    (ψ : Ket W) : execute as ψ = execute bs ψ := by
  induction as generalizing bs ψ with
  | nil => cases bs <;> simp_all
  | cons a as ih =>
      cases bs with
      | nil => simp at len
      | cons b bs =>
          change execute as (action a ψ) = execute bs (action b ψ)
          rw [eq 0 rfl rfl ψ]
          exact ih bs (by simpa using len) (fun i _ _ ha hb => eq (i+1) ha hb) _

theorem retained_step_transport (v : Register) (b : ℕ)
    (p : {q // q ∈ (transportedChain bs h).banks})
    (q : {q // q ∈ (Merge.mergeChain c).banks})
    (hp : p.val.Perm (rename (receiverRelabel h) q.val))
    (ψ : Ket ((transportedChain bs h).Register ⊕ v.Wire)) :
    let e := Equiv.sumCongr (transportedRegisterEquiv h) (Equiv.refl v.Wire)
    let next := retain v (⟨(transportedChain bs h).restrictBank p,
      boundary (fun x => (transportedChain bs h).cut b x.val)⟩)
    let prev := retain v (⟨(Merge.mergeChain c).restrictBank q,
      boundary (fun x => Merge.mergeCut c b x.val)⟩)
    action next ψ = action (renameStep e prev) ψ := by
  let e := Equiv.sumCongr (transportedRegisterEquiv h) (Equiv.refl v.Wire)
  let next := retain v (⟨(transportedChain bs h).restrictBank p,
      boundary (fun x => (transportedChain bs h).cut b x.val)⟩)
  let prev := retain v (⟨(Merge.mergeChain c).restrictBank q,
      boundary (fun x => Merge.mergeCut c b x.val)⟩)
  change action next ψ = action (renameStep e prev) ψ
  have perm : next.bank.Perm (renameStep e prev).bank := by
    have base := (transported_restrict_perm h p q hp).map (List.map (Sum.inl (β := v.Wire)))
    simpa only [next, prev, retain, renameStep, e, rename, List.map_map, Function.comp_def,
      Equiv.sumCongr_apply, Sum.map_inl] using base
  have phase : NativeBank.action next.bank ψ = NativeBank.action (renameStep e prev).bank ψ := by
    funext x
    simp only [NativeBank.action, eval_eq_of_perm perm]
  rw [action, action, phase]
  exact retained_boundary_transport h v b _ _ _

/-- On the transported active register and all the original spectators,
the emitted merge banks implement exactly the actual merged operator. -/
theorem transported_execute (v : Register)
    (ψ : Ket ((Merge.mergeChain c).Register ⊕ v.Wire)) :
    let e := Equiv.sumCongr (transportedRegisterEquiv h) (Equiv.refl v.Wire)
    execute ((transportedChain bs h).steps.map (retain v)) (relabel e ψ) =
      relabel e (execute ((Merge.mergeChain c).steps.map (retain v)) ψ) := by
  let e := Equiv.sumCongr (transportedRegisterEquiv h) (Equiv.refl v.Wire)
  change execute ((transportedChain bs h).steps.map (retain v)) (relabel e ψ) = _
  rw [← rename_execute e]
  apply execute_equivalent_clocks
  · simp only [List.length_map, ActiveChain.steps_length]
    exact transportedBanks_length h
  · intro i a b ha hb φ
    have hi : i < (transportedChain bs h).banks.length := by
      simpa only [List.length_map, ActiveChain.steps_length] using
        (List.getElem?_eq_some_iff.mp ha).1
    let p := (transportedChain bs h).banks[i]
    have hp : (transportedBanks bs h)[i]? = some p := List.getElem?_eq_getElem hi
    obtain ⟨q, hq, perm⟩ := transportedBanks_at h hp
    have aa := retained_step_at (transportedChain bs h) v i hp
    rw [ha, Option.some.injEq] at aa
    have bb := retained_step_at (Merge.mergeChain c) v i
      (show (Merge.mergeChain c).banks[i]? = some q from hq)
    rw [List.getElem?_map, bb, Option.map_some, Option.some.injEq] at hb
    rw [aa, ← hb]
    exact retained_step_transport h v (i+1) _ _ perm φ

section Terminal

open TerminalCompose TerminalInput TerminalRetainedChain
  TerminalSerializedChain

variable (v : Register) {m : ℕ} (spectators : v.Wire ≃ Fin m)

abbrev transportedTerminalSteps :
    List (Step (Fin ((activeNames (transportedChain bs h)).length + m))) :=
  orderedRetainedSteps (transportedChain bs h) v spectators

/-- The decoder uses the actual emitted bank order to determine compact
wire numbers, including the spectator interface. -/
def transportedTerminalLayout :
    (((Merge.mergeChain c).Register ⊕ v.Wire) ⊕ Aux (transportedTerminalSteps h v spectators)) ≃
      Fin ((activeNames (transportedChain bs h)).length + m +
        privateWidth (transportedTerminalSteps h v spectators)) :=
  let e := (Equiv.sumCongr (transportedRegisterEquiv h) (Equiv.refl v.Wire)).trans
    (retainedLayout (transportedChain bs h) v spectators)
  (Equiv.sumCongr e (Equiv.refl _)).trans (chainLayout _)

def transportedTerminalProgram :
    Program (((Merge.mergeChain c).Register ⊕ v.Wire) ⊕ Aux (transportedTerminalSteps h v spectators)) :=
  (terminalChainProgram (transportedTerminalSteps h v spectators)).map
      (Layer.rename (transportedTerminalLayout h v spectators).symm.toEmbedding)

private theorem relabel_trans {A B C : Type} (e : A ≃ B) (f : B ≃ C) (ψ : Ket A) :
    relabel (e.trans f) ψ = relabel f (relabel e ψ) := by
  funext x
  rfl

private theorem clean_relabel {A B R : Type} [Fintype R] (e : A ≃ B) (ψ : Ket A) :
    relabel (Equiv.sumCongr e (Equiv.refl R)) (cleanInput ψ) = cleanInput (relabel e ψ) := by
  funext x
  rfl

/-- The decoded rank-ordered terminal realization is clean for every
input on the merged data and spectator register. -/
theorem transportedTerminalProgram_clean (ψ : Ket ((Merge.mergeChain c).Register ⊕ v.Wire)) :
    run (transportedTerminalProgram h v spectators) (cleanInput ψ) =
      cleanInput (execute ((Merge.mergeChain c).steps.map (retain v)) ψ) := by
  let ss := transportedTerminalSteps h v spectators
  let C := transportedChain bs h
  let e := Equiv.sumCongr (transportedRegisterEquiv h) (Equiv.refl v.Wire)
  let r := retainedLayout C v spectators
  let L := transportedTerminalLayout h v spectators
  have input (φ : Ket ((Merge.mergeChain c).Register ⊕ v.Wire)) :
      relabel L (cleanInput φ) = relabel (chainLayout ss) (cleanInput (relabel r (relabel e φ))) := by
    change relabel ((Equiv.sumCongr (e.trans r) (Equiv.refl _)).trans (chainLayout ss)) _ = _
    rw [relabel_trans, clean_relabel, relabel_trans]
  have physical := terminalChainProgram_clean ss (relabel r (relabel e ψ))
  rw [orderedRetainedSteps_execute, retainedSteps_execute, transported_execute h v ψ] at physical
  change run (terminalChainProgram ss) _ = _ at physical
  rw [← input, ← input] at physical
  unfold transportedTerminalProgram
  have eq := rename_run L.symm (terminalChainProgram ss) (relabel L (cleanInput ψ))
  rw [physical] at eq
  have cancel (ξ : Ket (((Merge.mergeChain c).Register ⊕ v.Wire) ⊕ Aux ss)) :
      relabel L.symm (relabel L ξ) = ξ := by
    funext x
    simp [relabel, Function.comp_def]
  rw [cancel, cancel] at eq
  exact eq

theorem transportedChain_bounded (len : (Merge.mergeChain c).banks.length ≤ 4) :
    (transportedChain bs h).Bounded := by
  constructor
  · change (transportedBanks bs h).length ≤ 4
    rw [transportedBanks_length h]
    exact len
  · intro p hp
    exact degree_mono (transportedChain_degree h p hp) (by decide)

theorem transportedTerminalProgram_depth (len : (Merge.mergeChain c).banks.length ≤ 4) :
    depth (transportedTerminalProgram h v spectators) ≤ 4 * bankDepthBound := by
  unfold transportedTerminalProgram
  simp only [depth, List.length_map]
  have eq := congrArg (fun code : CircuitCode => code.clocks.length)
    (terminalChainCode_encode (transportedTerminalSteps h v spectators))
  have same : depth (terminalChainProgram (transportedTerminalSteps h v spectators)) =
      (terminalChainCode (transportedTerminalSteps h v spectators)).clocks.length := by
    simpa only [CircuitCode.encode, List.length_map, depth] using eq
  rw [← show depth (terminalChainProgram (transportedTerminalSteps h v spectators)) =
    (terminalChainProgram (transportedTerminalSteps h v spectators)).length from rfl, same]
  exact orderedRetainedSteps_depth _ v spectators (transportedChain_bounded h len)

/-- Arbitrarily many retained steps may be parsed. The separate four-bank
hypothesis is used only for the constant manuscript terminal depth. -/
theorem transportedTerminalParser_read :
    let ss := transportedTerminalSteps h v spectators
    CircuitCode.read (indexedChainSerializer.output
      (retainedChainTape (transportedChain bs h) v spectators)).toList =
        some ⟨(activeNames (transportedChain bs h)).length + m + privateWidth ss,
          terminalChainProgram ss⟩ := by
  rw [retainedChainTape_exact]
  apply indexedChainSerializer_read
  intro st hst
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hst
  intro t ht
  change t ∈ (((transportedChain bs h).restrictBank p.1).map (List.map Sum.inl)).map
    (List.map (retainedLayout (transportedChain bs h) v spectators)) at ht
  rw [List.map_map] at ht
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
  have deg := (transportedChain bs h).restrict_degree p.1 10
    (transportedChain_degree h p.1.val p.1.property) a ha
  simp only [Function.comp_apply, List.length_map]
  omega

end Terminal

section Merge

open TerminalRetainedChain

variable (s : RoundState) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
  {banks : List (Poly (Merge.Sym s.chain))}
  (order : List.Forall₂ List.Perm banks (Merge.symBanks s.chain)) {n : ℕ}
  (spectators : (Merge.mergeEmitter.advance s).spectators.Wire ≃ Fin n)

abbrev mergeTerminalWork : Register :=
  ⟨Aux (transportedTerminalSteps order (Merge.mergeEmitter.advance s).spectators spectators),
    inferInstance, inferInstance⟩

/-- The physical merge exteriors, surrounding the parsed terminal circuit
on its compact rank layout. They leave the terminal workspace untouched. -/
def mergeTerminalCore :
    Program ((Merge.mergeEmitter.advance s).old.Wire ⊕ (mergeTerminalWork s order spectators).Wire) :=
  let p := Merge.mergePass s hd hro
  let empty : Program (mergeTerminalWork s order spectators).Wire := []
  let mid : Program ((Merge.mergeEmitter.advance s).old.Wire ⊕
      (mergeTerminalWork s order spectators).Wire) :=
    transportedTerminalProgram order (Merge.mergeEmitter.advance s).spectators spectators
  parallel p.before empty ++ mid ++ parallel p.after empty

theorem mergeTerminalCore_clean (ψ : Ket (Merge.mergeEmitter.advance s).old.Wire) :
    run (mergeTerminalCore s hd hro order spectators) (cleanInput ψ) =
      cleanInput ((Merge.mergePass s hd hro).core.op ψ) := by
  unfold mergeTerminalCore
  rw [run_append, run_append, logical_action, transportedTerminalProgram_clean, logical_action]
  rfl

/-- Compose one actual manuscript merge pass with the checked, reordered
terminal parser output. This uses precisely the resource and transcript
of that pass, with additional clean terminal workspace. -/
def mergeThenTerminal :
    Paper.Composition.Pass s.model
      (physical ((Merge.mergeEmitter.advance s).old.sum (mergeTerminalWork s order spectators))
        (mergeTerminalCore s hd hro order spectators)) :=
  let p := Merge.mergePass s hd hro
  p.preparation.append <|
    Paper.Composition.terminal p.core (mergeTerminalWork s order spectators)
      (mergeTerminalCore s hd hro order spectators) (mergeTerminalCore_clean s hd hro order spectators)

theorem mergeThenTerminal_transcript :
    (mergeThenTerminal s hd hro order spectators).transcript =
      tensor (Merge.mergePass s hd hro).transcript (NativeBank.basis fun _ => false) := rfl

/-- The preparation, exteriors and parsed terminal middle have the exact
one-pass action on arbitrary initial data and retained spectator states. -/
theorem mergeThenTerminal_exact (ψ : Ket s.old.Wire) :
    let p := mergeThenTerminal s hd hro order spectators
    run (p.program (mergeTerminalCore s hd hro order spectators)) (cleanInput ψ) =
      tensor (s.model.op ψ) p.transcript :=
  (mergeThenTerminal s hd hro order spectators).program_exact _ (fun _ => rfl) ψ

end Merge

end

end DepthReduction.Uniform.TerminalMergeReceiver

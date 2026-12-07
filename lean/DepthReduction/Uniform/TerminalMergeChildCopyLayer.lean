module

public import DepthReduction.Uniform.TerminalMergeChildCopyRows
public import DepthReduction.Uniform.TerminalMergeSuccessorAction

/-! # Decode the child elimination fanouts on the successor chart -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Circuit.TerminalChain Manuscript Paper.Composition TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalNamedCut TerminalSerializedChain
  TerminalOrdinaryElimination TerminalMergeChildElimination ShorProductCoefficientStream ShorProductExtensionPacking

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000

abbrev eliminationPostLimit (c : ActiveChain) (name : c.Name → ℕ) :=
  (mergeTape (encodedCuts (Elim.elimChain c) (eliminatedName name)) (rewrittenBanks c name)).length+1

/-- Controls in the actual bank order used by the emitted scan. -/
def eliminationOwners (c : ActiveChain) (name : c.Name → ℕ) : List ℕ := by
  classical
  let lim := eliminationPostLimit c name
  exact (List.range lim).filter (fun k => decide (eliminationTargets c name lim k ≠ []))

theorem eliminationOwners_mem (c : ActiveChain) (name : c.Name → ℕ) (k : ℕ) :
    k ∈ eliminationOwners c name ↔ k < eliminationPostLimit c name ∧
      eliminationTargets c name (eliminationPostLimit c name) k ≠ [] := by
  classical
  simp [eliminationOwners]

theorem eliminationTargets_mem (c : ActiveChain) (name : c.Name → ℕ) (src key : ℕ) :
    key ∈ eliminationTargets c name (eliminationPostLimit c name) src ↔
      ∃ x : Elim.roCopies c, eliminationCopyKey name x = key ∧ name x.val.1.val = src := by
  constructor
  · intro hm
    obtain ⟨hit,owner⟩ := List.mem_filter.mp hm
    obtain ⟨_,x,eq⟩ := (eliminationCopyRoster_mem name _ _).mp hit
    exact ⟨x,eq,by simpa only [← eq,eliminationCopyOwner_key,beq_iff_eq] using owner⟩
  · rintro ⟨x,rfl,own⟩
    apply List.mem_filter.mpr
    exact ⟨(eliminationCopyRoster_mem name _ _).mpr ⟨eliminationCopyCover c name x,x,rfl⟩,
      by simp [own]⟩

private theorem ownerExists (c : ActiveChain) (name : c.Name → ℕ)
    (i : {k // k ∈ eliminationOwners c name}) : ∃ w : c.Register, name w.val = i.val := by
  obtain ⟨key,hit⟩ := List.exists_mem_of_ne_nil _ ((eliminationOwners_mem c name i.val).mp i.property).2
  obtain ⟨x,_,eq⟩ := (eliminationTargets_mem c name i.val key).mp hit
  exact ⟨x.val.1,eq⟩

private def typedEliminationOwner (c : ActiveChain) (name : c.Name → ℕ)
    (i : {k // k ∈ eliminationOwners c name}) : c.Register := (ownerExists c name i).choose

private theorem typedEliminationOwner_name (c : ActiveChain) (name : c.Name → ℕ)
    (i : {k // k ∈ eliminationOwners c name}) : name (typedEliminationOwner c name i).val = i.val :=
  (ownerExists c name i).choose_spec

private theorem typedEliminationOwner_injective (c : ActiveChain) (name : c.Name → ℕ) :
    Function.Injective (typedEliminationOwner c name) := by
  intro a b eq
  apply Subtype.ext
  simpa only [typedEliminationOwner_name] using congrArg (fun w : c.Register => name w.val) eq

private theorem ownerInRoster (c : ActiveChain) (name : c.Name → ℕ) (x : Elim.roCopies c) :
    name x.val.1.val ∈ eliminationOwners c name := by
  apply (eliminationOwners_mem c name _).mpr
  refine ⟨?_,?_⟩
  · apply Nat.lt_of_le_of_lt ?_ (eliminationCopyCover c name x)
    unfold eliminationCopyKey eliminatedName
    exact (Nat.left_le_pair ..).trans (Nat.right_le_pair ..)
  · intro empty
    have hit := (eliminationTargets_mem c name _ _).mpr ⟨x,rfl,rfl⟩
    rw [empty] at hit
    exact List.not_mem_nil hit

private def eliminationControlWires (a : RoundState) (name : a.chain.Name → ℕ) : List a.old.Wire :=
  (eliminationOwners a.chain name).attach.map (fun i => .inl (typedEliminationOwner a.chain name i))

private theorem eliminationControlWires_nodup (a : RoundState) (name : a.chain.Name → ℕ) :
    (eliminationControlWires a name).Nodup := by
  apply List.Nodup.map (Sum.inl_injective.comp (typedEliminationOwner_injective a.chain name))
  exact (List.Nodup.filter _ List.nodup_range).attach

private theorem eliminationControlWires_uses (a : RoundState) (name : a.chain.Name → ℕ)
    (inj : Function.Injective name) (x : Elim.roCopies a.chain) :
    (.inl x.val.1 : a.old.Wire) ∈ eliminationControlWires a name := by
  let i : {k // k ∈ eliminationOwners a.chain name} := ⟨name x.val.1.val,ownerInRoster _ _ x⟩
  apply List.mem_map.mpr
  refine ⟨i,List.mem_attach _ _,?_⟩
  apply congrArg Sum.inl
  exact Subtype.ext (inj (typedEliminationOwner_name _ _ i))

@[no_expose] def localEliminationFanout (a : RoundState) (name : a.chain.Name → ℕ) : Layer (Elim.NW a) :=
  ⟨(eliminationControlWires a name).map (Scatter.gate (Elim.src a)),by
    apply List.Pairwise.map _ _ (eliminationControlWires_nodup a name)
    intro u v ne
    apply Finset.disjoint_left.mpr
    intro j inU inV
    exact ne (Option.some.inj (((Scatter.covers _ _ _).mp inU).symm.trans ((Scatter.covers _ _ _).mp inV)))⟩

/-- The selected-control row has exactly the action of the reference scatter
on the full local register, including arbitrary dirty workspace. -/
theorem localEliminationFanout_action (a : RoundState) (name : a.chain.Name → ℕ)
    (inj : Function.Injective name) (ψ : Ket (Elim.NW a)) :
    run [localEliminationFanout a name] ψ = run [Elim.fanL a] ψ := by
  funext v
  have toggleEq : Scatter.toggle (Elim.src a) (eliminationControlWires a name) v =
      Scatter.copyWord (Elim.src a) v := by
    funext w
    cases w with
    | inl w => rfl
    | inr w =>
      simp only [Scatter.toggle,Scatter.copyWord,Sum.elim_inr,Elim.src,Option.filter_some]
      split
      · rfl
      · next absent =>
        simp only [decide_eq_true_eq] at absent
        exact (absent (eliminationControlWires_uses a name inj w)).elim
  rw [run_singleton,run_singleton,Elim.fanL,Scatter.layer_act]
  change sweep ((eliminationControlWires a name).map (Scatter.gate (Elim.src a))) ψ v = _
  rw [Scatter.sweep_copies _ _ (eliminationControlWires_nodup a name),toggleEq]

/-- Placed version acts on the exact common successor layout. -/
@[no_expose] def placedEliminationFanout {a : RoundState} {n : ℕ} (e : a.old.Wire ≃ Fin n)
    (name : a.chain.Name → ℕ) (inj : Function.Injective name) :
    Layer (Fin (n+Fintype.card (Elim.roCopies a.chain))) :=
  (localEliminationFanout a name).rename (successorFrame e (eliminationPostCopyNumbering a.chain name inj)).toEmbedding

theorem placedEliminationFanout_action {a : RoundState} {n : ℕ} (e : a.old.Wire ≃ Fin n)
    (name : a.chain.Name → ℕ) (inj : Function.Injective name)
    (ψ : Ket (Fin (n+Fintype.card (Elim.roCopies a.chain)))) :
    run [placedEliminationFanout e name inj] ψ = run (successorEnter e (eliminationPostCopyNumbering a.chain name inj)) ψ := by
  let E := successorFrame e (eliminationPostCopyNumbering a.chain name inj)
  let φ := relabel E.symm ψ
  have insert : ψ = relabel E φ := (Kernels.relabel_relabel_symm E ψ).symm
  rw [insert]
  change run ([localEliminationFanout a name].map (Layer.rename E.toEmbedding)) (relabel E φ) =
    run ([Elim.fanL a].map (Layer.rename E.toEmbedding)) (relabel E φ)
  rw [rename_run,rename_run,localEliminationFanout_action a name inj]

private theorem typedCopyExists (c : ActiveChain) (name : c.Name → ℕ) (u : ℕ)
    (q : {x // x ∈ eliminationTargets c name (eliminationPostLimit c name) u}) :
    ∃ x : Elim.roCopies c, eliminationCopyKey name x = q.val ∧ name x.val.1.val = u :=
  (eliminationTargets_mem c name u q.val).mp q.property

private def typedEliminationCopy (c : ActiveChain) (name : c.Name → ℕ) (u : ℕ)
    (q : {x // x ∈ eliminationTargets c name (eliminationPostLimit c name) u}) : Elim.roCopies c :=
  (typedCopyExists c name u q).choose

private theorem typedEliminationCopy_key (c : ActiveChain) (name : c.Name → ℕ) (u : ℕ)
    (q : {x // x ∈ eliminationTargets c name (eliminationPostLimit c name) u}) :
    eliminationCopyKey name (typedEliminationCopy c name u q) = q.val := (typedCopyExists c name u q).choose_spec.1

private theorem typedEliminationCopy_owner (c : ActiveChain) (name : c.Name → ℕ) (u : ℕ)
    (q : {x // x ∈ eliminationTargets c name (eliminationPostLimit c name) u}) :
    name (typedEliminationCopy c name u q).val.1.val = u := (typedCopyExists c name u q).choose_spec.2

private def typedEliminationTargets (a : RoundState) (name : a.chain.Name → ℕ)
    (i : {k // k ∈ eliminationOwners a.chain name}) : List (Elim.NW a) :=
  (eliminationTargets a.chain name (eliminationPostLimit a.chain name) i.val).attach.map
    (fun q => .inr (typedEliminationCopy a.chain name i.val q))

private theorem typedEliminationTargets_exact (a : RoundState) (name : a.chain.Name → ℕ)
    (inj : Function.Injective name) (i : {k // k ∈ eliminationOwners a.chain name}) :
    (typedEliminationTargets a name i).toFinset = Scatter.targets (Elim.src a)
      (.inl (typedEliminationOwner a.chain name i)) := by
  classical
  ext w
  simp only [typedEliminationTargets,List.mem_toFinset,List.mem_map,List.mem_attach,true_and,
    Scatter.targets,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,Function.Embedding.inr_apply,
    Elim.src,Option.some.injEq]
  constructor
  · rintro ⟨q,rfl⟩
    refine ⟨_,?_,rfl⟩
    apply congrArg Sum.inl
    exact Subtype.ext (inj ((typedEliminationCopy_owner a.chain name i.val q).trans
      (typedEliminationOwner_name a.chain name i).symm))
  · rintro ⟨x,h,rfl⟩
    have own : name x.val.1.val = i.val := by
      rw [Sum.inl.inj h,typedEliminationOwner_name a.chain name i]
    let q : {key // key ∈ eliminationTargets a.chain name (eliminationPostLimit a.chain name) i.val} :=
      ⟨eliminationCopyKey name x,(eliminationTargets_mem a.chain name i.val _).mpr ⟨x,rfl,own⟩⟩
    refine ⟨q,congrArg Sum.inr ?_⟩
    have eq : eliminatedName name (.inr (typedEliminationCopy a.chain name i.val q)) = eliminatedName name (.inr x) :=
      typedEliminationCopy_key a.chain name i.val q
    exact Sum.inr.inj (eliminatedName_injective name inj eq)

private theorem decodeWire_map_values {n : ℕ} (xs : List (Fin n)) :
    (xs.map Fin.val).mapM (GateCode.decodeWire n) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.mapM_cons,GateCode.decodeWire_val,ih]; rfl

private theorem decodeFanout_placed {A : Type} [DecidableEq A] {n : ℕ} (E : A ↪ Fin n)
    (src : A) (ts : List A) (sep : src ∉ ts.toFinset) :
    GateCode.decode n (.fanout (E src).val (ts.map (fun x => (E x).val))) =
      some ((Gate.fanout src ts.toFinset sep).rename E) := by
  classical
  have mapped : (ts.map (fun x => (E x).val)).mapM (GateCode.decodeWire n) = some (ts.map E) := by
    simpa only [List.map_map,Function.comp_def] using decodeWire_map_values (ts.map E)
  have disjoint : E src ∉ (ts.map E).toFinset := by
    intro hit
    obtain ⟨x,yes,e⟩ := List.mem_map.mp (List.mem_toFinset.mp hit)
    exact sep (List.mem_toFinset.mpr ((E.injective e) ▸ yes))
  simp only [GateCode.decode,GateCode.decodeWire_val,mapped]
  change (if h : E src ∉ (ts.map E).toFinset then some (Gate.fanout (E src) (ts.map E).toFinset h) else none) = _
  rw [dite_eq_left disjoint]
  have same : (ts.map E).toFinset = ts.toFinset.map E := by
    ext x; simp [List.mem_toFinset]
  unfold Gate.rename
  congr

private theorem eliminationFanoutCodes_on_owners (c : ActiveChain) (name : c.Name → ℕ) (n : ℕ)
    (position : ℕ → ℕ) :
    eliminationFanoutCodes c name (eliminationPostLimit c name) n position =
      (eliminationOwners c name).map (fun i => GateCode.fanout (position i)
        ((eliminationTargets c name (eliminationPostLimit c name) i).map
          (fun x => n+(eliminationCopyRoster c name (eliminationPostLimit c name)).idxOf x))) := by
  classical
  let lim := eliminationPostLimit c name
  let targets := eliminationTargets c name lim
  let gate (i : ℕ) := GateCode.fanout (position i)
    ((targets i).map (fun x => n+(eliminationCopyRoster c name lim).idxOf x))
  change (List.range lim).flatMap (fun i => if targets i = [] then [] else [gate i]) =
    ((List.range lim).filter (fun i => decide (targets i ≠ []))).map gate
  induction List.range lim with
  | nil => rfl
  | cons i is ih =>
    by_cases empty : targets i = [] <;> simp [empty,ih]

private theorem typedEliminationTargets_addresses {a : RoundState} {n : ℕ} (e : a.old.Wire ≃ Fin n)
    (name : a.chain.Name → ℕ) (inj : Function.Injective name)
    (i : {k // k ∈ eliminationOwners a.chain name}) :
    let E := successorFrame e (eliminationPostCopyNumbering a.chain name inj)
    (typedEliminationTargets a name i).map (fun q => (E q).val) =
      (eliminationTargets a.chain name (eliminationPostLimit a.chain name) i.val).map
        (fun key => n+(eliminationCopyRoster a.chain name (eliminationPostLimit a.chain name)).idxOf key) := by
  intro E
  rw [typedEliminationTargets,List.map_map]
  have read (q : {x // x ∈ eliminationTargets a.chain name (eliminationPostLimit a.chain name) i.val}) :
      (E (.inr (typedEliminationCopy a.chain name i.val q))).val =
        n+(eliminationCopyRoster a.chain name (eliminationPostLimit a.chain name)).idxOf q.val := by
    change n+(eliminationPostCopyNumbering a.chain name inj (typedEliminationCopy a.chain name i.val q)).val = _
    rw [eliminationPostCopyNumbering_val,typedEliminationCopy_key]
  simp only [Function.comp_def,read]
  exact List.attach_map_val (l := eliminationTargets a.chain name (eliminationPostLimit a.chain name) i.val)
    (f := fun key => n+(eliminationCopyRoster a.chain name (eliminationPostLimit a.chain name)).idxOf key)

/-- Decode the exact grouped fanout gate list. The only required query
property is the old physical coordinate for each selected source name. -/
theorem eliminationFanoutCodes_decodes {a : RoundState} {n : ℕ} (e : a.old.Wire ≃ Fin n)
    (name : a.chain.Name → ℕ) (inj : Function.Injective name)
    (position : ℕ → ℕ) (positionExact : ∀ w : a.chain.Register, position (name w.val) = (e (.inl w)).val) :
    decodeClock (n+Fintype.card (Elim.roCopies a.chain))
      (eliminationFanoutCodes a.chain name (eliminationPostLimit a.chain name) n position) =
      some (placedEliminationFanout e name inj) := by
  classical
  let lim := eliminationPostLimit a.chain name
  let E := successorFrame e (eliminationPostCopyNumbering a.chain name inj)
  let U := {i // i ∈ eliminationOwners a.chain name}
  let old (i : U) : a.old.Wire := .inl (typedEliminationOwner a.chain name i)
  let encoded (i : ℕ) := GateCode.fanout (position i)
    ((eliminationTargets a.chain name lim i).map (fun x => n+(eliminationCopyRoster a.chain name lim).idxOf x))
  let physical (i : U) := (Scatter.gate (Elim.src a) (old i)).rename E.toEmbedding
  have decode (i : U) : GateCode.decode _ (encoded i.val) = some (physical i) := by
    have atCtrl : position i.val = (E (.inl (old i))).val := by
      change position i.val = (e (.inl (typedEliminationOwner a.chain name i))).val
      rw [← positionExact,typedEliminationOwner_name a.chain name i]
    rw [show encoded i.val = .fanout (E (.inl (old i))).val
      ((typedEliminationTargets a name i).map (fun q => (E q).val)) by
        unfold encoded; rw [atCtrl,typedEliminationTargets_addresses e name inj i]]
    have noRoot : .inl (old i) ∉ (typedEliminationTargets a name i).toFinset := by
      rw [typedEliminationTargets_exact a name inj i]
      simp [Scatter.targets]
    have decoded := decodeFanout_placed E.toEmbedding (.inl (old i)) (typedEliminationTargets a name i) noRoot
    change GateCode.decode _ (.fanout (E.toEmbedding (.inl (old i))).val
      ((typedEliminationTargets a name i).map (fun q => (E.toEmbedding q).val))) = _
    rw [decoded]
    apply congrArg (some ∘ Gate.rename E.toEmbedding)
    unfold Scatter.gate
    congr
    exact typedEliminationTargets_exact a name inj i
  rw [eliminationFanoutCodes_on_owners]
  change decodeClock _ ((eliminationOwners a.chain name).map encoded) = _
  rw [← List.attach_map_val (l := eliminationOwners a.chain name) (f := encoded)]
  have row (ls : List U) : (ls.map (fun i => encoded i.val)).mapM (GateCode.decode _) = some (ls.map physical) := by
    induction ls with
    | nil => rfl
    | cons i is ih => simp only [List.map_cons,List.mapM_cons,decode,ih]; rfl
  rw [decodeClock,row]
  have placed : (placedEliminationFanout e name inj).gates = ((eliminationOwners a.chain name).attach.map physical) := by
    simp only [placedEliminationFanout,localEliminationFanout,eliminationControlWires,Layer.rename,List.map_map]
    rfl
  rw [← placed]
  change (if h : (placedEliminationFanout e name inj).gates.Pairwise (fun g q => Disjoint g.support q.support) then
    some (Layer.mk _ h) else none) = _
  rw [dite_eq_left (placedEliminationFanout e name inj).disjoint]

/-- The suffix wire order is the order of its physical addresses. -/
def eliminationHadamardLayer (n k : ℕ) : Layer (Fin (n+k)) :=
  ⟨(List.finRange k).map (fun i => Gate.H (finSumFinEquiv (.inr i))),by
    apply List.Pairwise.map _ _ (List.nodup_finRange k)
    intro u v distinct
    apply Finset.disjoint_singleton.mpr
    exact (finSumFinEquiv.injective.comp Sum.inr_injective).ne distinct⟩

private theorem eliminationRankList (c : ActiveChain) (name : c.Name → ℕ) :
    let keys := eliminationCopyRoster c name (eliminationPostLimit c name)
    keys.map keys.idxOf = List.range keys.length := by
  intro keys
  have listMap : (List.finRange keys.length).map keys.get = keys := by
    rw [← List.ofFn_eq_map,List.ofFn_get]
  have getRank (i : Fin keys.length) : keys.idxOf (keys.get i) = i.val := by
    exact (eliminationCopyRoster_nodup c name (eliminationPostLimit c name)).idxOf_getElem i.val i.isLt
  calc
    keys.map keys.idxOf = ((List.finRange keys.length).map keys.get).map keys.idxOf :=
      congrArg (fun xs => xs.map keys.idxOf) listMap.symm
    _ = _ := by
      rw [List.map_map]
      simpa only [Function.comp_def,getRank] using List.map_coe_finRange_eq_range (n := keys.length)

/-- The emitted Hadamard row decodes on the same appended copy interval. -/
theorem eliminationHadamardCodes_decodes (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (n : ℕ) :
    let k := Fintype.card (Elim.roCopies c)
    let keys := eliminationCopyRoster c name (eliminationPostLimit c name)
    decodeClock (n+k) (keys.map (fun q => GateCode.H (n+keys.idxOf q))) = some (eliminationHadamardLayer n k) := by
  intro k keys
  have card : keys.length = k := eliminationCopyRoster_card c name inj _ (eliminationCopyCover c name)
  have eq : keys.map (fun q => GateCode.H (n+keys.idxOf q)) = (eliminationHadamardLayer n k).gates.map GateCode.encode := by
    calc
      _ = ((List.range keys.length).map (fun j => GateCode.H (n+j))) := by
        rw [← eliminationRankList c name,List.map_map]
        rfl
      _ = _ := by
        rw [card,← List.map_coe_finRange_eq_range]
        simp only [eliminationHadamardLayer,List.map_map,Function.comp_def,GateCode.encode]
        rfl
  rw [eq,decodeClock_encode]

/-- All appended copies receive a Hadamard. Thus the sorted physical row is
the manuscript copy Hadamard layer on every ambient ket. -/
theorem eliminationHadamardLayer_action {a : RoundState} {n : ℕ} (e : a.old.Wire ≃ Fin n)
    (name : a.chain.Name → ℕ) (inj : Function.Injective name)
    (ψ : Ket (Fin (n+Fintype.card (Elim.roCopies a.chain)))) :
    let E := successorFrame e (eliminationPostCopyNumbering a.chain name inj)
    run [eliminationHadamardLayer n (Fintype.card (Elim.roCopies a.chain))] ψ =
      run [(Elim.hCopiesN a).rename E.toEmbedding] ψ := by
  intro E
  let k := Fintype.card (Elim.roCopies a.chain)
  let ports : List (Fin (n+k)) := (List.finRange k).map (fun i => finSumFinEquiv (.inr i))
  let old := (Elim.hCopiesN a).rename E.toEmbedding
  let originalPorts := ((Finset.univ.filter (fun w : Elim.NW a => w.isRight)).toList).map E
  let cut (i : Fin (n+k)) := (finSumFinEquiv.symm i : Fin n ⊕ Fin k).isRight
  have rhsData : old.gates = originalPorts.map Gate.H := by
    unfold old Elim.hCopiesN boundary Layer.rename originalPorts
    simp only [List.map_map,Function.comp_def,Gate.rename]
    rfl
  have portsNodup : ports.Nodup := (List.nodup_finRange _).map (finSumFinEquiv.injective.comp Sum.inr_injective)
  have originalNodup : originalPorts.Nodup := (Finset.nodup_toList _).map E.injective
  have original (i : Fin (n+k)) : i ∈ originalPorts ↔ cut i = true := by
    unfold originalPorts cut
    simp only [List.mem_map,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨w,wh,rfl⟩
      rcases w with w | w
      · cases wh
      · change (finSumFinEquiv.symm (finSumFinEquiv (.inr
          (eliminationPostCopyNumbering a.chain name inj w)))).isRight = true
        rw [Equiv.symm_apply_apply]
        rfl
    · intro yes
      obtain ⟨w,rfl⟩ := E.surjective i
      refine ⟨w,?_,rfl⟩
      change (finSumFinEquiv.symm (finSumFinEquiv (Sum.map e
        (eliminationPostCopyNumbering a.chain name inj) w))).isRight = true at yes
      rw [Equiv.symm_apply_apply] at yes
      cases w <;> exact yes
  have occupy (i : Fin (n+k)) : i ∈ ports ↔ cut i = true := by
    unfold ports cut
    simp only [List.mem_map,List.mem_finRange,true_and]
    constructor
    · rintro ⟨q,rfl⟩
      rw [Equiv.symm_apply_apply]
      rfl
    · intro located
      rcases show ∃ w, finSumFinEquiv.symm i = .inr w by
        rcases h : (finSumFinEquiv.symm i : Fin n ⊕ Fin k) with w | w
        · rw [h] at located; cases located
        · exact ⟨w,rfl⟩ with ⟨w,h⟩
      exact ⟨w,(congrArg finSumFinEquiv h).symm.trans (Equiv.apply_symm_apply _ _)⟩
  have lhsData : (eliminationHadamardLayer n k).gates = ports.map Gate.H := by
    simp only [eliminationHadamardLayer,ports,List.map_map,Function.comp_def]
  exact (Elim.run_hadamard_list _ ports lhsData portsNodup cut occupy ψ).trans
    (Elim.run_hadamard_list _ originalPorts rhsData originalNodup cut original ψ).symm

end

end DepthReduction.Uniform.TerminalMergeReceiver

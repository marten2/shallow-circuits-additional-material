module

public import DepthReduction.Uniform.TerminalMergeExteriorDecode
public import DepthReduction.Uniform.TerminalMergeExteriorBellOrder
public import DepthReduction.Uniform.TerminalMergeExteriorOutAction
public import DepthReduction.Manuscript.MergePassAuxF

/-! # Exact multiplicity of the source-selected output swap sites -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge TerminalInput Paper.Composition HadamardFusion

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The selected output sites enumerate concrete old register wires.
The input rectangle is scanned in source pair order. -/
def exteriorSwapKey {c : ActiveChain} (j : Fin (nPairs c * (activeNames c).length)) :
    Option c.Register :=
  let v := finProdFinEquiv.symm j
  let a := (activeDepthLayout c).symm v.2
  (outAt c v.1 a).map Subtype.val

private theorem exteriorSwapKey_site {c : ActiveChain}
    (j : Fin (nPairs c * (activeNames c).length)) (a : c.Register) (selected : exteriorSwapKey j = some a) :
    let v := finProdFinEquiv.symm j
    ∃ b : ActiveY c v.1, outAt c v.1 ((activeDepthLayout c).symm v.2) = some b ∧ b.val = a := by
  exact Option.map_eq_some_iff.mp selected

private theorem exteriorSwapKey_rank {c : ActiveChain}
    (j : Fin (nPairs c * (activeNames c).length)) (a : c.Register) (selected : exteriorSwapKey j = some a) :
    (activeDepthLayout c).symm (finProdFinEquiv.symm j).2 = a := by
  obtain ⟨b,site,reg⟩ := exteriorSwapKey_site j a selected
  exact (outAt_spec site).symm.trans reg

private theorem exteriorSwapKey_injective {c : ActiveChain} (hd : IsHD c)
    {j k : Fin (nPairs c * (activeNames c).length)} {a : c.Register}
    (hj : exteriorSwapKey j = some a) (hk : exteriorSwapKey k = some a) : j = k := by
  let E : Fin (nPairs c) × Fin (activeNames c).length ≃ Fin (nPairs c * (activeNames c).length) := finProdFinEquiv
  let J := (E.symm j).1
  let K := (E.symm k).1
  obtain ⟨x,pickJ,regJ⟩ := exteriorSwapKey_site j a hj
  obtain ⟨y,pickK,regK⟩ := exteriorSwapKey_site k a hk
  have rankJ : (activeDepthLayout c).symm (E.symm j).2 = a := exteriorSwapKey_rank j a hj
  have rankK : (activeDepthLayout c).symm (E.symm k).2 = a := exteriorSwapKey_rank k a hk
  rw [rankJ] at pickJ
  rw [rankK] at pickK
  have Jmem : inPair c J.val a.val = true := by simpa only [regJ] using x.property
  have Kmem : inPair c K.val a.val = true := by simpa only [regK] using y.property
  have pairs : J = K := by
    rcases lt_trichotomy J.val K.val with lt | eq | gt
    · have impossible := outAt_last hd pickJ lt
      rw [Kmem] at impossible
      contradiction
    · exact Fin.ext eq
    · have impossible := outAt_last hd pickK gt
      rw [Jmem] at impossible
      contradiction
  exact E.symm.injective (Prod.ext pairs ((activeDepthLayout c).symm.injective (rankJ.trans rankK.symm)))

/-- Each outgoing physical swap occurs exactly once. This compares the
actual rectangle keys with the original old-register owner list. -/
theorem exteriorSwapKeys_perm (c : ActiveChain) (hd : IsHD c) :
    ((List.finRange (nPairs c * (activeNames c).length)).filterMap exteriorSwapKey).Perm
      ((Finset.univ : Finset c.Register).toList.filter (fun a => (outRes c a).isSome)) := by
  classical
  apply List.perm_of_nodup_nodup_toFinset_eq
  · exact List.Nodup.filterMap (fun j k a hj hk => exteriorSwapKey_injective hd hj hk) (List.nodup_finRange _)
  · exact (Finset.nodup_toList _).filter _
  · ext a
    simp only [List.mem_toFinset,List.mem_filterMap,List.mem_finRange,true_and,List.mem_filter,
      Finset.mem_toList,Finset.mem_univ]
    constructor
    · rintro ⟨j,key⟩
      let q := finProdFinEquiv.symm j
      obtain ⟨b,hit,reg⟩ := exteriorSwapKey_site j a key
      rw [exteriorSwapKey_rank j a key] at hit
      have inside : inPair c q.1.val a.val = true := by simpa only [reg] using b.property
      have owner := outOwner_eq hd inside (outAt_last hd hit (Nat.lt_succ_self _))
      rw [outRes_of_owner owner]
      rfl
    · intro yes
      cases owner : outRes c a with
      | none => rw [owner] at yes; contradiction
      | some r =>
        obtain ⟨⟨J,b⟩,hit,_⟩ := outRes_spec owner
        let q := activeDepthLayout c a
        refine ⟨finProdFinEquiv (J,q),?_⟩
        unfold exteriorSwapKey
        rw [Equiv.symm_apply_apply]
        change (outAt c J ((activeDepthLayout c).symm (activeDepthLayout c a))).map Subtype.val = _
        rw [Equiv.symm_apply_apply,hit,Option.map_some,outAt_spec hit]


attribute [local instance] Merge.decRes

private def namedOutputSwap (c : ActiveChain) (V : Type) [DecidableEq V] (a : c.Register) : Program (Wl c V) :=
  (outRes c a).elim [] (fun r => swapProg (.inl (.inl a)) (.inr r) (by simp))

private theorem swapGateSupp {W : Type} [DecidableEq W] (a b : W) (neq : a ≠ b)
    {l : Layer W} (hl : l ∈ swapProg a b neq) {g : Gate W} (hg : g ∈ l.gates) {x : W}
    (hx : x ∈ g.support) : x = a ∨ x = b := by
  simp only [swapProg,Circuit.serial,List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hl
  rcases hl with rfl | rfl | rfl <;> simp only [List.mem_singleton] at hg <;> subst g
  · simpa [Gate.support] using hx
  · exact Or.symm (by simpa [Gate.support] using hx)
  · simpa [Gate.support] using hx

private theorem namedOutputSwap_comm (c : ActiveChain) (V : Type) [DecidableEq V]
    (a b : c.Register) (ψ : Ket (Wl c V)) :
    run (namedOutputSwap c V a ++ namedOutputSwap c V b) ψ =
      run (namedOutputSwap c V b ++ namedOutputSwap c V a) ψ := by
  by_cases same : a = b
  · rw [same]
  unfold namedOutputSwap
  cases ha : outRes c a with
  | none => simp
  | some r =>
    cases hb : outRes c b with
    | none => simp
    | some t =>
      apply run_comm_of_disjoint
      intro l hl m hm g hg u hu
      apply Finset.disjoint_left.mpr
      intro w first second
      rcases swapGateSupp _ _ _ hl hg first with eq | eq <;>
        rcases swapGateSupp _ _ _ hm hu second with eq' | eq'
      · exact same (Sum.inl.inj (Sum.inl.inj (eq.symm.trans eq')))
      · have impossible := eq.symm.trans eq'
        contradiction
      · have impossible := eq.symm.trans eq'
        contradiction
      · have : r = t := Sum.inr.inj (eq.symm.trans eq')
        exact same (outRes_injective ha (this.symm ▸ hb))

set_option maxHeartbeats 650000 in
private theorem exteriorSwapSiteProgram_chart (s : RoundState) (hd : IsHD s.chain)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (name : s.chain.Register → ℕ) (inj : Function.Injective name)
    (j : Fin (nPairs s.chain * (activeNames s.chain).length)) :
    let e : Wl s.chain s.spectators.Wire ≃ _ := cutHeadAmbient s h rows order name inj
    exteriorSiteProgram true s h rows name inj j =
      ((exteriorSwapKey j).elim [] (namedOutputSwap s.chain s.spectators.Wire)).map (Layer.rename e.toEmbedding) := by
  let c := s.chain
  let e : Wl c s.spectators.Wire ≃ _ := cutHeadAmbient s h rows order name inj
  let v : Fin (nPairs c) × Fin (activeNames c).length := finProdFinEquiv.symm j
  let a := (activeDepthLayout c).symm v.2
  let p := ((exteriorSwapKey j).elim [] (namedOutputSwap c s.spectators.Wire)).map (Layer.rename e.toEmbedding)
  have shape := exteriorSiteProgram_encode true s h rows name inj j
  suffices exact : (encode p).clocks = exteriorSiteClocks true s h rows name inj j by
    let N := (activeNames c).length + Fintype.card s.spectators.Wire + Fintype.card (Res c)
    let readClocks (clocks : List (List GateCode)) : Option (Program (Fin N)) := decode ⟨N,clocks⟩
    have decoded := congrArg readClocks (shape.trans exact.symm)
    change decode (encode (exteriorSiteProgram true s h rows name inj j)) = decode (encode p) at decoded
    simpa only [decode_encode,Option.some.injEq] using decoded
  change (encode (((outAt c v.1 a).map Subtype.val).elim [] (namedOutputSwap c s.spectators.Wire) |>.map
    (Layer.rename e.toEmbedding))).clocks = (outAt c v.1 a).elim [] _
  cases selected : outAt c v.1 a with
  | none => rfl
  | some b =>
    have val := outAt_spec selected
    have inside : inPair c v.1.val a.val = true := by simpa only [val] using b.property
    have owner := outOwner_eq hd inside (outAt_last hd selected (Nat.lt_succ_self _))
    have picked : (⟨a,inside⟩ : ActiveY c v.1) = b := Subtype.ext val.symm
    rw [picked] at owner
    have res := outRes_of_owner owner
    rw [Option.map_some,Option.elim_some,val,namedOutputSwap,res]
    dsimp only [Option.elim_some]
    let r := endpointRes c v.1 b true
    let chart := endpointAmbient s h rows name inj
    have same : e (.inr r) = chart (.inr r) := cutHeadAmbient_endpoint s h rows order name inj v.1 b true
    change [[GateCode.cnot (e (.inl (.inl a))).val (e (.inr r)).val],
      [GateCode.cnot (e (.inr r)).val (e (.inl (.inl a))).val],
      [GateCode.cnot (e (.inl (.inl a))).val (e (.inr r)).val]] =
      [[GateCode.cnot (chart (.inl (.inl b.val))).val (chart (.inr r)).val],
      [GateCode.cnot (chart (.inr r)).val (chart (.inl (.inl b.val))).val],
      [GateCode.cnot (chart (.inl (.inl b.val))).val (chart (.inr r)).val]]
    rw [same,val]
    rfl

private theorem flatMap_filterMap_owner {I A G : Type} (ls : List I) (f : I → Option A) (stage : A → List G) :
    (ls.filterMap f).flatMap stage = ls.flatMap (fun j => (f j).elim [] stage) := by
  induction ls with
  | nil => rfl
  | cons j ls ih =>
    cases hn : f j <;> simp only [List.filterMap_cons,hn,List.flatMap_cons,Option.elim_none,Option.elim_some,List.nil_append,ih]

private theorem filterSwapOwners {c : ActiveChain} {V : Type} [DecidableEq V] (ls : List c.Register) :
    (ls.filter (fun a => (outRes c a).isSome)).flatMap (namedOutputSwap c V) = ls.flatMap (namedOutputSwap c V) := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    cases owner : outRes c a <;> simp [owner,namedOutputSwap,ih]

set_option maxHeartbeats 800000 in
/-- Every decoded source-ordered swap produces the actual manuscript
output permutation on the shared final chart, including on entangled kets. -/
theorem exteriorSwapStage_action (s : RoundState) (hd : IsHD s.chain)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (name : s.chain.Register → ℕ) (inj : Function.Injective name)
    (ψ : Ket (Wl s.chain s.spectators.Wire)) :
    let e : Wl s.chain s.spectators.Wire ≃ _ := cutHeadAmbient s h rows order name inj
    run ((List.finRange _).flatMap (exteriorSiteProgram true s h rows name inj)) (relabel e ψ) =
      relabel e (run (outSwaps s.chain s.spectators.Wire) ψ) := by
  let c := s.chain
  let e : Wl c s.spectators.Wire ≃ _ := cutHeadAmbient s h rows order name inj
  let sites := List.finRange (nPairs c * (activeNames c).length)
  let swap := namedOutputSwap c s.spectators.Wire
  have shape : sites.flatMap (exteriorSiteProgram true s h rows name inj) =
      ((sites.filterMap exteriorSwapKey).flatMap swap).map (Layer.rename e.toEmbedding) := by
    rw [flatMap_filterMap_owner,List.map_flatMap]
    exact List.flatMap_congr (fun j _ => exteriorSwapSiteProgram_chart s hd h rows order name inj j)
  change run (sites.flatMap (exteriorSiteProgram true s h rows name inj)) (relabel e ψ) = _
  rw [shape,rename_run]
  apply congrArg (relabel e)
  have exact := exteriorRun_perm swap (namedOutputSwap_comm c s.spectators.Wire) (exteriorSwapKeys_perm c hd) ψ
  rw [filterSwapOwners] at exact
  exact exact


/-- The selected output Hadamards act exactly as the renamed manuscript
boundary on every ket. Their serialization order causes no phase. -/
theorem exteriorOutputHadamard_action (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (name : s.chain.Register → ℕ) (inj : Function.Injective name)
    (ψ : Ket (Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)))) :
    let e : Wl s.chain s.spectators.Wire ≃ _ := cutHeadAmbient s h rows order name inj
    run [sortedBoundary (physicalOutputHadamardCut s h rows order name inj)] ψ =
      run [(outLayer s.chain s.spectators.Wire).rename e.toEmbedding] ψ := by
  let e : Wl s.chain s.spectators.Wire ≃ _ := cutHeadAmbient s h rows order name inj
  let pred : Wl s.chain s.spectators.Wire → Bool := fun w => match w with
    | .inl _ => false
    | .inr r => outHadamard s.chain r
  let given := (Finset.univ.filter (fun w : Wl s.chain s.spectators.Wire => pred w = true)).toList
  have gates : ((outLayer s.chain s.spectators.Wire).rename e.toEmbedding).gates =
      (given.map e).map Gate.H := by
    simp only [Layer.rename,outLayer,TerminalChain.boundary,List.map_map,Function.comp_def]
    apply congrArg₂ List.map
    · funext w
      rfl
    · unfold given
      apply congrArg Finset.toList
      ext w
      cases w <;> simp only [Finset.mem_filter,Finset.mem_univ,true_and,pred]
  change run [sortedBoundary (physicalOutputHadamardCut s h rows order name inj)] ψ =
    run [(outLayer s.chain s.spectators.Wire).rename e.toEmbedding] ψ
  apply hadamard_layer_eq
  · intro g member
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp member
    exact ⟨w,rfl⟩
  · intro g member
    rw [gates] at member
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp member
    exact ⟨w,rfl⟩
  · have wires_of_H {W : Type} [DecidableEq W] (ws : List W) : wires (ws.map Gate.H) = ws := by
      induction ws with
      | nil => rfl
      | cons w tail ih => simp [wires]
    simp only [sortedBoundary,gates,wires_of_H]
    ext i
    simp only [List.mem_toFinset,List.mem_filter,List.mem_finRange,true_and,List.mem_map,
      given,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ]
    change pred (e.symm i) = true ↔ _
    exact ⟨fun on => ⟨e.symm i,on,e.apply_symm_apply i⟩,fun ⟨w,on,eq⟩ => by
      rw [← eq,Equiv.symm_apply_apply]
      exact on⟩

/-- The output Hadamards and physical swaps have exactly the manuscript
pre-stage action on the common physical chart. -/
theorem exteriorPreProgram_action (s : RoundState) (hd : IsHD s.chain)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (name : s.chain.Register → ℕ) (inj : Function.Injective name)
    (ψ : Ket (Wl s.chain s.spectators.Wire)) :
    let e : Wl s.chain s.spectators.Wire ≃ _ := cutHeadAmbient s h rows order name inj
    run (sortedBoundary (physicalOutputHadamardCut s h rows order name inj) ::
      ((List.finRange _).flatMap (exteriorSiteProgram true s h rows name inj))) (relabel e ψ) =
      relabel e (run (preProg s.chain s.spectators.Wire) ψ) := by
  let e : Wl s.chain s.spectators.Wire ≃ _ := cutHeadAmbient s h rows order name inj
  let physicalH := sortedBoundary (physicalOutputHadamardCut s h rows order name inj)
  let sourceH := outLayer s.chain s.spectators.Wire
  let swaps := (List.finRange _).flatMap (exteriorSiteProgram true s h rows name inj)
  change run ([physicalH] ++ swaps) (relabel e ψ) =
    relabel e (run ([sourceH] ++ outSwaps s.chain s.spectators.Wire) ψ)
  rw [run_append [physicalH],exteriorOutputHadamard_action s h rows order name inj]
  have changeChart := rename_run e [sourceH] ψ
  change run swaps (run ([sourceH].map (Layer.rename e.toEmbedding)) (relabel e ψ)) = _
  rw [changeChart,exteriorSwapStage_action s hd h rows order name inj,run_append [sourceH]]

end

end DepthReduction.Uniform.TerminalMergeReceiver

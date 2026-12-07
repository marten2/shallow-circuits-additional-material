module

public import DepthReduction.Uniform.TerminalMergeCompactEntrySource
public import DepthReduction.Uniform.TerminalMergeCollectedOverlap

/-! # The source-emitted compact clocks keep the original entry support -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Circuit.TerminalChain Manuscript Merge Manuscript.Pair Paper.Composition
open TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten
  SerializedCircuitRoute

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] Merge.decRes

private theorem touchImage {A B : Type} [DecidableEq A] [DecidableEq B]
    (e : A ↪ B) {p : Program A} {w : A} (h : Relay.Touches p w) :
    Relay.Touches (p.map (Layer.rename e)) (e w) := by
  obtain ⟨l,hl,g,hg,hw⟩ := h
  refine ⟨l.rename e,List.mem_map_of_mem hl,g.rename e,List.mem_map_of_mem hg,?_⟩
  rw [Gate.support_rename]
  exact Finset.mem_map.mpr ⟨w,hw,rfl⟩

private theorem getClock_mem {W : Type} [DecidableEq W] (p : Program W) (i : ℕ)
    {w : W} (h : Relay.Touches [p[i]?.getD idle] w) : Relay.Touches p w := by
  obtain ⟨l,hl,g,hg,hw⟩ := h
  have eq := List.mem_singleton.mp hl
  subst l
  by_cases inside : i < p.length
  · rw [List.getElem?_eq_getElem inside] at hg
    exact ⟨_,List.getElem_mem inside,g,hg,hw⟩
  · rw [List.getElem?_eq_none (by omega)] at hg
    exact (List.not_mem_nil (a := g) hg).elim

/-- All gates in the compact numbered circuit touch only sites used by
the original entry, on the very same extraction chart. -/
theorem physicalCompactEnter_support (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (hd : IsHD s.chain) (ro : NoReadOnly s.chain)
    {w : Fin (PhysicalEntryWidth s)}
    (used : Relay.Touches (physicalCompactEnter s h rows old inj hd ro) w) :
    Relay.Touches ((enterProg s.chain s.spectators.Wire).map
      (Layer.rename (A := Wl s.chain s.spectators.Wire)
        (extractionAmbient s h rows order old inj).toEmbedding)) w := by
  let c := s.chain
  let V := s.spectators.Wire
  let f : Wl c V ≃ Fin (PhysicalEntryWidth s) := endpointAmbient s h rows old inj
  let e : Wl c V ≃ Fin (PhysicalEntryWidth s) := extractionAmbient s h rows order old inj
  have ptr (J : Fin (nPairs c)) (a : ActiveY c J) :
      e (wl (portPos J a)) = f (wl (portPos J a)) :=
    extractionAmbient_endpoint s h rows order old inj J a false
  have dat (J : Fin (nPairs c)) (a : ActiveY c J) :
      e (wl (dataPos J a)) = f (wl (dataPos J a)) := by
    rcases J with ⟨j,hj⟩
    cases j with
    | zero => rfl
    | succ j =>
      change e (wl (symHead (dataPosN c (j+1) hj a))) =
        f (wl (symHead (dataPosN c (j+1) hj a)))
      rw [dataPosN]
      split
      · exact extractionAmbient_endpoint s h rows order old inj _ _ true
      · rfl
  let inputFlag : Wl c V → Bool := fun v => match v with
    | .inl (.inl a) => cInHadamard c (.inl a)
    | .inl (.inr _) => false
    | .inr r => cInHadamard c (.inr r)
  have inputH (v : Wl c V) (on : inputFlag v = true) : e v = f v := by
    dsimp only [inputFlag] at on
    rcases v with v | ⟨J,⟨a,ha⟩⟩ | b | x | z
    · rfl
    · cases a <;> try cases on
      case work a => exact extractionAmbient_endpoint s h rows order old inj J a true
    · cases on
    · cases on
    · cases on
  let bells := physicalCompactBell s h rows old inj hd ro
  change Relay.Touches ([sortedBoundary (physicalInputRoutingCut s h rows old inj)] ++
    [bells[0]?.getD idle,bells[1]?.getD idle]) w at used
  rcases Relay.touches_append.mp used with first | last
  · obtain ⟨l,hl,g,hg,hw⟩ := first
    obtain rfl := List.mem_singleton.mp hl
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
    have pos : w = a := by simpa [Gate.support] using hw
    subst w
    obtain ⟨v,rfl⟩ := f.surjective a
    have flags := (List.mem_filter.mp ha).2
    unfold physicalInputRoutingCut at flags
    have location : (endpointAmbient s h rows old inj).symm (f v) = v :=
      (endpointAmbient s h rows old inj).symm_apply_apply v
    rw [location] at flags
    have on : inputFlag v = true := by
      rcases v with (a|a)|a <;> exact flags
    have agree := inputH v on
    rw [← agree]
    apply touchImage e.toEmbedding
    refine ⟨cInLayer c V,?_,.H v,?_,by simp [Gate.support]⟩
    · change cInLayer c V ∈ [cInLayer c V] ++ bellAll c V
      exact List.mem_append_left _ List.mem_cons_self
    ·
      change Gate.H v ∈ ((Finset.univ.filter _).toList.map Gate.H)
      exact List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,on⟩))
  · have hb : Relay.Touches bells w := by
      change Relay.Touches ([bells[0]?.getD idle] ++ [bells[1]?.getD idle]) w at last
      exact (Relay.touches_append.mp last).elim (getClock_mem bells 0) (getClock_mem bells 1)
    obtain ⟨⟨J,a⟩,_,bit,rfl⟩ := Relay.touches_family (fun _ : BellSite c => Bool)
      (physicalBellPlacement s h rows old inj hd ro) _ _ _ hb
    let data : Wl c V := wl (dataPos J a)
    let port : Wl c V := wl (portPos J a)
    let l : Layer (Wl c V) := ⟨[.cnot data port (wl_injective.ne (dataPos_ne_portPos J a))],by simp⟩
    have clock : l ∈ enterProg c V := by
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨J,List.mem_finRange J,List.mem_flatMap.mpr
        ⟨a,Finset.mem_toList.mpr (Finset.mem_univ _),List.mem_cons_self⟩⟩
    have use (v : Wl c V) (inGate : v ∈ (Gate.cnot data port
        (wl_injective.ne (dataPos_ne_portPos J a))).support) :
        Relay.Touches (enterProg c V) v := ⟨l,clock,_,List.mem_cons_self,inGate⟩
    cases bit
    · change Relay.Touches _ (f data)
      rw [← dat J a]
      exact touchImage e.toEmbedding (use data (by simp [Gate.support]))
    · change Relay.Touches _ (f port)
      rw [← ptr J a]
      exact touchImage e.toEmbedding (use port (by simp [Gate.support]))


/-- Program supplied by the actual local byte stream, with its precise
support contract in addition to the already checked exact action. -/
theorem PreparationOperand.compactEntry_supported {b : ℕ} {w : Query}
    (a : PreparationOperand b w) :
    let chart : Wl a.state.chain a.state.spectators.Wire ≃ Fin (CanonicalMergeOldWidth a.state) :=
      a.extractionBase a.extracted.fresh
    let ref := (enterProg a.state.chain a.state.spectators.Wire).map (Layer.rename chart.toEmbedding)
    ∃ p : Program (Fin (CanonicalMergeOldWidth a.state)),
      (rawCompactPhysicalEnterCode b w).output a.tape = Input.ofList (encode p).bits ∧ depth p = 3 ∧
      (∀ v, Relay.Touches p v → Relay.Touches ref v) ∧ ∀ ξ, run p ξ = run ref ξ := by
  intro chart ref
  let c := a.state.chain
  let old := fun v : c.Register => a.name v.val
  have inj : Function.Injective old := a.injectiveName.comp Subtype.val_injective
  obtain ⟨bs,h,trace⟩ := a.extracted.source_numbering
  dsimp only at trace
  let rows := factorExpandedBanks h
  let p := physicalCompactEnter a.state h rows old inj a.hadamard a.noReadOnly
  have bytes := rawCompactPhysicalEnterCode_output b w a.state a.name a.injectiveName a.cuts a.cutTable
    a.hadamard a.noReadOnly a.degree a.widthExact h trace.1
  have clocks : compactExteriorInputClocks a.state h old inj = (encode p).clocks :=
    (physicalCompactEnter_clocks a.state h rows old inj a.hadamard a.noReadOnly).symm
  change (rawCompactPhysicalEnterCode b w).output a.tape = _ at bytes
  rw [clocks] at bytes
  refine ⟨p,bytes,rfl,?_,?_⟩
  · intro v touch
    change Relay.Touches ((enterProg c a.state.spectators.Wire).map
      (Layer.rename (A := Wl c a.state.spectators.Wire) (a.extractionBase a.extracted.fresh).toEmbedding)) v
    rw [trace.2]
    exact physicalCompactEnter_support a.state h rows (factorExpandedBanks_perm h) old inj
      a.hadamard a.noReadOnly touch
  · intro ξ
    let ψ := relabel chart.symm ξ
    have act := (physicalCompactEnter_run a.state h rows old inj a.hadamard a.noReadOnly _).trans
      (exteriorEnterOnExtractionChart_action a.state h rows (factorExpandedBanks_perm h) old inj ψ)
    have chartEq : chart = extractionAmbient a.state h rows (factorExpandedBanks_perm h) old inj := by
      change a.extractionBase a.extracted.fresh = _
      rw [trace.2]
      rfl
    rw [← chartEq] at act
    have act' := act.trans (rename_run chart (enterProg c a.state.spectators.Wire) ψ).symm
    rwa [Kernels.relabel_relabel_symm] at act'


/-- A runtime address reader can use any injection whose values match the
typed permanent placement. The actual source entry has precisely the
ownership and arbitrary-ket action the overlay needs. -/
theorem ordinaryCompactEntry_route {n k : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (i : Fin k)
    (localProg : Program (Fin (CanonicalMergeOldWidth (ordinaryPreparationSet p ord k i).state)))
    (parsed : let a := ordinaryPreparationSet p ord k i
      read ((rawCompactPhysicalEnterCode 12 exteriorOldCount).output a.tape).toList =
        some ⟨CanonicalMergeOldWidth a.state,localProg⟩)
    (address : Fin (CanonicalMergeOldWidth (ordinaryPreparationSet p ord k i).state) ↪
      Fin (ordinaryCollectedDenseWidth p ord k))
    (addressChart : address.trans (ordinaryDenseCollectedChart p ord k) =
      collectedRoundPlacement (ordinaryPreparationSet p ord k) n i (ordinaryCollectedRoundOrigins p ord k i)) :
    let q := localProg.map (Layer.rename address)
    let ops := ordinaryPreparationSet p ord k
    let placement := ordinaryDenseCollectedChart p ord k
    let ref := collectedEntryProgram ops n i (ordinaryCollectedRoundOrigins p ord k i)
    depth q = 3 ∧
      (∀ v, Relay.Touches q v → ordinaryEntryRound p ord k (placement v) = i.val) ∧
      ∀ ξ, run (q.map (Layer.rename placement)) ξ = run ref ξ := by
  intro q ops placement ref
  let a := ops i
  let e : Wl a.state.chain a.state.spectators.Wire ≃ Fin (CanonicalMergeOldWidth a.state) :=
    a.extractionBase a.extracted.fresh
  let f := collectedRoundPlacement ops n i (ordinaryCollectedRoundOrigins p ord k i)
  obtain ⟨checked,hbytes,hdepth,support,act⟩ := a.compactEntry_supported
  change read ((rawCompactPhysicalEnterCode 12 exteriorOldCount).output a.tape).toList = _ at parsed
  rw [hbytes,Input.toList_ofList,read_encode_bits] at parsed
  have eq : checked = localProg := eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj parsed)).2
  subst localProg
  have toRef : ((enterProg a.state.chain a.state.spectators.Wire).map (Layer.rename e.toEmbedding)).map
      (Layer.rename f) = ref := by
    rw [map_rename_rename]
    unfold ref collectedEntryProgram
    apply rename_congr
    intro v
    change collectedRoundFrame ops n i _ (e.symm (e v)) = collectedRoundFrame ops n i _ v
    rw [Equiv.symm_apply_apply]
  refine ⟨by simpa only [q,depth,List.length_map] using hdepth,?_,?_⟩
  · intro v used
    apply ordinaryEntryRound_of_touches p ord
    obtain ⟨u,hu,rfl⟩ := Relay.touches_rename address checked used
    change Relay.Touches ref ((address.trans placement) u)
    rw [addressChart,← toRef]
    exact touchImage f (support u hu)
  · intro ξ
    rw [map_rename_rename,addressChart,renameRun_congr f checked _ act ξ,toRef]


end

end DepthReduction.Uniform.TerminalMergeReceiver

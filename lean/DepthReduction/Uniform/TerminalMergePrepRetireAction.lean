module

public import DepthReduction.Uniform.TerminalMergePrepAlignment
public import DepthReduction.Uniform.TerminalMergeRetireEmit

/-! # Retirement Hadamards on the common preparation and extraction chart -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Paper.Composition TerminalInput TerminalMergeRecords
  TerminalNamedCut HadamardFusion

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

private theorem extractionRetire_cover {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : c.Register → ℕ) (inj : Function.Injective old) (r : Res c) :
    retireInterval rows (extractionFreshNumbering h rows order old inj r) ↔
      isRetRes c r = true ∧ (Sum.inr r : Pos c) ∉ (mergeChain c).wires := by
  let e := prepHeadNumbering h rows order old inj
  let f := extractionFreshNumbering h rows order old inj
  let on (r : Res c) := isRetRes c r = true ∧ (Sum.inr r : Pos c) ∉ (mergeChain c).wires
  have fixed (v : Res c) (off : ¬ on v) : f v = e v :=
    extractionRetireNumbering_fixed _ _ _ _ _ _ off
  constructor
  · intro inside
    by_contra off
    change retireInterval rows (f r) at inside
    rw [fixed r off] at inside
    exact off ((prepRetireInterval_cover h rows order old inj r).mp inside)
  · intro yes
    by_contra outside
    let u := e.symm (f r)
    have pos : e u = f r := e.apply_symm_apply _
    have off : ¬ on u := fun ok => outside (pos ▸ (prepRetireInterval_cover h rows order old inj u).mpr ok)
    have same : u = r := f.injective ((fixed u off).trans pos)
    exact off (same ▸ yes)

private theorem retireMask_onChart (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (r : Res s.chain) :
    physicalRetireCut s h rows (extractionAmbient s h rows order old inj (.inr r)) = isRetRes s.chain r := by
  let e := retireFreshNumbering h rows
  let f := extractionFreshNumbering h rows order old inj
  let u := e.symm (f r)
  have coord : e u = f r := e.apply_symm_apply _
  have addr : retireAmbient s h rows (.inr u) = extractionAmbient s h rows order old inj (.inr r) :=
    congrArg (fun i => finSumFinEquiv (.inr i)) coord
  have val (v : Res s.chain) : physicalRetireCut s h rows (retireAmbient s h rows (.inr v)) = isRetRes s.chain v := by
    unfold physicalRetireCut
    rw [Equiv.symm_apply_apply]
  by_cases live : resourceRelabel h r ∈ retireRoster rows
  · rw [extractionAmbient_active s h rows order old inj r live,val]
  · have offU : resourceRelabel h u ∉ retireRoster rows := by
      intro hu
      have atU := extractionAmbient_active s h rows order old inj u hu
      have same := (extractionAmbient s h rows order old inj).injective (atU.trans addr)
      exact live ((Sum.inr.inj same) ▸ hu)
    have dead := fun yes => live ((retireRoster_mem_of_transport h rows order r).mpr yes)
    rw [← addr,val]
    obtain ⟨low,criterion⟩ := retireFreshNumbering_off h rows u offU
    have interval : retireInterval rows (e u) ↔ isRetRes s.chain u = true := by
      change (retireRoster rows).length ≤ (e u).val at low
      change (e u).val - (retireRoster rows).length < _ ↔ _ at criterion
      rw [← criterion]
      unfold retireInterval workspacePrefix
      omega
    apply Bool.eq_iff_iff.mpr
    rw [← interval,coord,extractionRetire_cover h rows order old inj r]
    exact and_iff_left dead

/-- The sorted physical clock acts exactly as the terminal Hadamards on
the extraction chart, including the fresh ranks of unused terminal wires. -/
theorem extractionRetireLayer_action (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (ψ : Ket (Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)))) :
    run [sortedBoundary (physicalRetireCut s h rows)] ψ =
      run [@Layer.rename (Res s.chain) _ (Merge.decRes s.chain) _
        (Function.Embedding.inr.trans (extractionAmbient s h rows order old inj).toEmbedding) (retLayer s.chain)] ψ := by
  let e := extractionAmbient s h rows order old inj
  let place : Res s.chain ↪ _ := Function.Embedding.inr.trans e.toEmbedding
  let fresh := (Finset.univ.filter (fun w : Res s.chain => isRetRes s.chain w)).toList
  have gates : ((retLayer s.chain).rename place).gates = (fresh.map place).map Gate.H := by
    change (fresh.map Gate.H).map (Gate.rename place) = _
    simp only [List.map_map,Function.comp_def]
    rfl
  change run [sortedBoundary (physicalRetireCut s h rows)] ψ = run [(retLayer s.chain).rename place] ψ
  apply hadamard_layer_eq
  · intro g gmem
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp gmem
    exact ⟨w,rfl⟩
  · intro g gmem
    rw [gates] at gmem
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp gmem
    exact ⟨w,rfl⟩
  · have wires_of_H {W : Type} [DecidableEq W] (ws : List W) : wires (ws.map Gate.H) = ws := by
      induction ws with
      | nil => rfl
      | cons w tail ih => simp [wires]
    simp only [sortedBoundary,gates,wires_of_H]
    ext i
    simp only [List.mem_toFinset,List.mem_filter,List.mem_finRange,true_and,List.mem_map,
      fresh,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ]
    obtain ⟨v,rfl⟩ := e.surjective i
    cases v with
    | inl v =>
      have same : e (.inl v) = retireAmbient s h rows (.inl v) := rfl
      rw [same]
      have off : physicalRetireCut s h rows (retireAmbient s h rows (.inl v)) = false := by
        unfold physicalRetireCut
        rw [Equiv.symm_apply_apply]
      rw [off]
      constructor
      · intro impossible; contradiction
      · rintro ⟨r,_,eq⟩
        have impossible := e.injective (show e (.inr r) = e (.inl v) from eq)
        cases impossible
    | inr r =>
      rw [retireMask_onChart s h rows order old inj r]
      constructor
      · exact fun on => ⟨r,on,rfl⟩
      · rintro ⟨v,on,eq⟩
        exact (Sum.inr.inj (e.injective eq)) ▸ on

/-- Receiver-head selection fixes every retirement wire. The preparation
therefore has the same retirement action on the selected encoder chart. -/
theorem selectedRetireLayer_action (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (ψ : Ket (Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)))) :
    run [sortedBoundary (physicalRetireCut s h rows)] ψ =
      run [@Layer.rename (Res s.chain) _ (Merge.decRes s.chain) _
        (Function.Embedding.inr.trans (selectedExtractionAmbient s h rows order old inj).toEmbedding)
        (retLayer s.chain)] ψ := by
  rw [extractionRetireLayer_action s h rows order old inj ψ]
  apply congrArg (fun l => run [l] ψ)
  have extL {W : Type} [DecidableEq W] (l m : Layer W) (g : l.gates = m.gates) : l = m := by
    cases l; cases m; cases g; rfl
  apply extL
  change (((Finset.univ.filter _).toList.map Gate.H).map _) =
    (((Finset.univ.filter _).toList.map Gate.H).map _)
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro r hr
  have on := (Finset.mem_filter.mp (Finset.mem_toList.mp hr)).2
  rcases r with w | u | a | q
  · contradiction
  · contradiction
  · rfl
  · contradiction

end

end DepthReduction.Uniform.TerminalMergeReceiver

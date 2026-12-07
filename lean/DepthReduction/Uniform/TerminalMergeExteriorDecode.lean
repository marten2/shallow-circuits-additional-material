module

public import DepthReduction.Uniform.TerminalMergeExteriorStages

/-! # Decode every emitted Bell or swap clock as a legal native program -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Paper.Composition TerminalInput

noncomputable section

set_option backward.isDefEq.respectTransparency false

def exteriorBellSiteProgram (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (name : s.chain.Register → ℕ) (inj : Function.Injective name)
    (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J) :
    Program (Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain))) :=
  let e := endpointAmbient s h rows name inj
  Teleport.bellMeasure (e (wl (dataPos J a))) (e (wl (portPos J a)))
    (e.injective.ne (wl_injective.ne (dataPos_ne_portPos J a)))

private def exteriorSwapSiteProgram (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (name : s.chain.Register → ℕ) (inj : Function.Injective name)
    (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J) :
    Program (Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain))) :=
  let e := endpointAmbient s h rows name inj
  swapProg (e (.inl (.inl a.val))) (e (wl (workPos J a))) (e.injective.ne (by simp [wl,workPos,headPos]))

/-- The gate program read from one selected rectangle position, including
the empty row-group at an unselected position. -/
@[no_expose] def exteriorSiteProgram (outgoing : Bool) (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (name : s.chain.Register → ℕ) (inj : Function.Injective name)
    (j : Fin (nPairs s.chain * (activeNames s.chain).length)) :
    Program (Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain))) :=
  let q := finProdFinEquiv.symm j
  let a := (activeDepthLayout s.chain).symm q.2
  if outgoing then
    (outAt s.chain q.1 a).elim [] (exteriorSwapSiteProgram s h rows name inj q.1)
  else if live : inPair s.chain q.1.val a.val = true then
    exteriorBellSiteProgram s h rows name inj q.1 ⟨a,live⟩
  else []

attribute [local instance] Merge.decRes

/-- The selected source site is a renamed manuscript Bell measurement. -/
theorem exteriorSiteProgram_bell (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (name : s.chain.Register → ℕ) (inj : Function.Injective name)
    (J : Fin (nPairs s.chain)) (q : Fin (activeNames s.chain).length) :
    let a := (activeDepthLayout s.chain).symm q
    let e : Wl s.chain s.spectators.Wire ≃ _ := endpointAmbient s h rows name inj
    exteriorSiteProgram false s h rows name inj (finProdFinEquiv (J,q)) =
      if live : inPair s.chain J.val a.val = true then
        let b : ActiveY s.chain J := ⟨a,live⟩
        (Teleport.bellMeasure (wl (dataPos J b)) (wl (portPos J b))
          (wl_injective.ne (dataPos_ne_portPos J b))).map (Layer.rename e.toEmbedding)
      else [] := by
  unfold exteriorSiteProgram
  rw [Equiv.symm_apply_apply]
  by_cases live : inPair s.chain J.val ((activeDepthLayout s.chain).symm q).val = true
  · simp only [Bool.false_eq_true,ite_false,dite_eq_left live]
    rfl
  · simp only [Bool.false_eq_true,ite_false,dite_eq_right live]

theorem exteriorSiteProgram_encode (outgoing : Bool) (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (name : s.chain.Register → ℕ) (inj : Function.Injective name)
    (j : Fin (nPairs s.chain * (activeNames s.chain).length)) :
    (encode (exteriorSiteProgram outgoing s h rows name inj j)).clocks = exteriorSiteClocks outgoing s h rows name inj j := by
  let q := finProdFinEquiv.symm j
  let a := (activeDepthLayout s.chain).symm q.2
  cases outgoing
  case false =>
    by_cases active : inPair s.chain q.1.val a.val = true
    · have program : exteriorSiteProgram false s h rows name inj j =
          exteriorBellSiteProgram s h rows name inj q.1 ⟨a,active⟩ := by
        unfold exteriorSiteProgram
        exact dite_eq_left active
      have clocks : exteriorSiteClocks false s h rows name inj j =
          exteriorBellSiteClocks s h rows name inj q.1 ⟨a,active⟩ := by
        unfold exteriorSiteClocks
        exact dite_eq_left active
      rw [program,clocks]
      rfl
    · have program : exteriorSiteProgram false s h rows name inj j = [] := by
        unfold exteriorSiteProgram
        exact dite_eq_right active
      have clocks : exteriorSiteClocks false s h rows name inj j = [] := by
        unfold exteriorSiteClocks
        exact dite_eq_right active
      rw [program,clocks]
      rfl
  case true =>
    change (encode ((outAt s.chain q.1 a).elim [] (exteriorSwapSiteProgram s h rows name inj q.1))).clocks =
      (outAt s.chain q.1 a).elim [] (exteriorSwapSiteClocks s h rows name inj q.1)
    cases outAt s.chain q.1 a <;> rfl

/-- The exact counted lists of emitted Bell and swap rows decode to the
typed source-order gate list. -/
theorem exteriorStageClocks_decode (outgoing : Bool) (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (name : s.chain.Register → ℕ) (inj : Function.Injective name) :
    let N := (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)
    let L := List.finRange (nPairs s.chain * (activeNames s.chain).length)
    decode ⟨N,L.flatMap (exteriorSiteClocks outgoing s h rows name inj)⟩ =
      some (L.flatMap (exteriorSiteProgram outgoing s h rows name inj)) := by
  let L := List.finRange (nPairs s.chain * (activeNames s.chain).length)
  let p := L.flatMap (exteriorSiteProgram outgoing s h rows name inj)
  have shape : (encode p).clocks = L.flatMap (exteriorSiteClocks outgoing s h rows name inj) := by
    change (L.flatMap (exteriorSiteProgram outgoing s h rows name inj)).map
      (fun l => l.gates.map GateCode.encode) = _
    rw [List.map_flatMap]
    exact List.flatMap_congr (fun x _ => exteriorSiteProgram_encode outgoing s h rows name inj x)
  change decode ⟨_,L.flatMap (exteriorSiteClocks outgoing s h rows name inj)⟩ = some p
  rw [← shape]
  exact decode_encode p

end

end DepthReduction.Uniform.TerminalMergeReceiver

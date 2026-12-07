module

public import DepthReduction.Uniform.ShorResidueBankNumbering
public import DepthReduction.Uniform.ShorIntervalFrameDecode

/-! # Numbered lookup and flag-copy ports in the residue bank -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open Circuit CircuitCode NativeBank ShorUniform ShorCountTree ShorParityEmit ShorWeightedCopy TerminalSource
open Manuscript.Pair (placeProg)

set_option backward.isDefEq.respectTransparency false

noncomputable section

/-- The embedding for any stage of a sorted site. -/
def bankSitePorts (src : Source) (i : SiteIndex src) : SiteFrame src ↪ Fin (residueNumberedWidth src) :=
  ((Function.Embedding.sigmaMk i).trans (bankPlace src)).trans (residueBankNumbering src).toEmbedding

abbrev lookupWidth (src : Source) := lookupCells src+lookupCells src+lookupColumns src

/-- Lookup inputs and incidence work come after the tree. The lookup
outputs occupy the sorted row in the logical residue output. -/
def lookupPort (src : Source) (w : ℕ) : ℕ :=
  if w < lookupCells src+lookupCells src then
    src.exponentWidth+lookupColumns src+physicalWidth (siteHeight src)+w
  else src.exponentWidth+(w-(lookupCells src+lookupCells src))

def bankLookupPlace (src : Source) (i : SiteIndex src) :
    Fin (lookupWidth src) ↪ Fin (residueNumberedWidth src) :=
  ((layout (lookupCells src) (lookupRows src) (lookupColumns src)).symm.toEmbedding.trans
    (siteLookupPorts src)).trans (bankSitePorts src i)

theorem bankLookupPlace_number (src : Source) (i : SiteIndex src) (w : Fin (lookupWidth src)) :
    (bankLookupPlace src i w).val = siteBankAddress src i.val (lookupPort src w.val) := by
  let e := layout (lookupCells src) (lookupRows src) (lookupColumns src)
  obtain ⟨q,rfl⟩ := e.surjective w
  change (residueBankNumbering src (bankPlace src ⟨i,siteLookupPorts src (e.symm (e q))⟩)).val = _
  rw [Equiv.symm_apply_apply,siteBankAddress_number]
  congr 1
  rcases q with q|(q|q)
  · change src.exponentWidth+lookupColumns src+(physicalWidth (siteHeight src)+q.val) =
      lookupPort src q.val
    simp [lookupPort,show q.val < lookupCells src+lookupCells src by omega]
    omega
  · change src.exponentWidth+q.val = lookupPort src (lookupCells src+lookupCells src+q.val)
    simp [lookupPort]
  · have hq : q.val < lookupCells src := q.isLt
    change src.exponentWidth+lookupColumns src+(physicalWidth (siteHeight src)+(lookupCells src+q.val)) =
      lookupPort src (lookupCells src+q.val)
    simp [lookupPort,show lookupCells src+q.val < lookupCells src+lookupCells src by omega]
    omega

abbrev flagCopyWidth (src : Source) := lookupRows src+lookupCells src

/-- Number the root flag bank and its column copies. -/
def flagCopyPort (src : Source) (w : ℕ) : ℕ :=
  let first := src.exponentWidth+lookupColumns src
  if w < lookupRows src then first+w else first+physicalWidth (siteHeight src)+(w-lookupRows src)

def bankFlagCopyPlace (src : Source) (i : SiteIndex src) :
    Fin (flagCopyWidth src) ↪ Fin (residueNumberedWidth src) :=
  ((finSumFinEquiv : Fin (lookupRows src) ⊕ Fin (lookupCells src) ≃ Fin _).symm.toEmbedding.trans
    (siteBroadcastPorts src)).trans (bankSitePorts src i)

theorem bankFlagCopyPlace_number (src : Source) (i : SiteIndex src) (w : Fin (flagCopyWidth src)) :
    (bankFlagCopyPlace src i w).val = siteBankAddress src i.val (flagCopyPort src w.val) := by
  let e : Fin (lookupRows src) ⊕ Fin (lookupCells src) ≃ Fin (flagCopyWidth src) := finSumFinEquiv
  obtain ⟨q,rfl⟩ := e.surjective w
  change (residueBankNumbering src (bankPlace src ⟨i,siteBroadcastPorts src (e.symm (e q))⟩)).val = _
  rw [Equiv.symm_apply_apply,siteBankAddress_number]
  congr 1
  rcases q with q|q
  · change src.exponentWidth+lookupColumns src+(numbering (siteHeight src) (.inl (siteRootIndex src q))).val =
      flagCopyPort src q.val
    rw [numbering_root]
    simp [siteRootIndex,flagCopyPort,q.isLt]
  · change src.exponentWidth+lookupColumns src+(physicalWidth (siteHeight src)+q.val) =
      flagCopyPort src (lookupRows src+q.val)
    simp [flagCopyPort]
    omega

private theorem targetOrigin (src : Source) :
    rowOrigin (block := lookupColumns src) (fun _ : Fin (lookupRows src) => lookupColumns src) =
      siteBroadcastOrigin src := by
  funext j
  let e : Fin (lookupRows src) × Fin (lookupColumns src) ≃ Fin (lookupCells src) := finProdFinEquiv
  obtain ⟨⟨row,col⟩,rfl⟩ := e.surjective j
  change rowOrigin (block := lookupColumns src) (fun _ : Fin (lookupRows src) => lookupColumns src) (e (row,col)) =
    some (e.symm (e (row,col))).1
  rw [Equiv.symm_apply_apply]
  simp [rowOrigin,e,col.isLt]

/-- The canonical weighted-scatter code with one equal-weight row per
root flag. -/
def flagCopyCode (src : Source) : CircuitCode :=
  layerCode (flagCopyWidth src) (rowRecords (lookupColumns src) (fun _ : Fin (lookupRows src) => lookupColumns src))

/-- Gate order is the emitted order. Its action agrees exactly with
`siteBroadcast`, whose control order is given by `Finset.toList`. -/
theorem flagCopy_decoded (src : Source) :
    ∃ program : Program (Fin (flagCopyWidth src)), (flagCopyCode src).decode = some program ∧
      ∀ ψ : Ket (Fin (lookupRows src) ⊕ Fin (lookupCells src)),
        run program (relabel finSumFinEquiv ψ) =
          relabel finSumFinEquiv (run [Scatter.layer (siteBroadcastOrigin src)] ψ) := by
  obtain ⟨l,_,decoded,_,action⟩ := emitRow_roundtrip (lookupColumns src)
    (fun _ : Fin (lookupRows src) => lookupColumns src) (fun _ => le_rfl)
  refine ⟨[l],decoded,?_⟩
  rw [← targetOrigin]
  exact action

/-- The order-stable layer on the root and copy wires used by the emitter. -/
def orderedFlagLayer (src : Source) : Layer (Fin (lookupRows src) ⊕ Fin (lookupCells src)) :=
  generatedLayer (siteBroadcastOrigin src)

theorem flagCopyCode_decode_layer (src : Source) :
    (flagCopyCode src).decode = some [(orderedFlagLayer src).rename finSumFinEquiv.toEmbedding] := by
  let rs := rowOrigin (block := lookupColumns src) (fun _ : Fin (lookupRows src) => lookupColumns src)
  let e : Fin (lookupRows src) ⊕ Fin (lookupCells src) ≃ Fin (flagCopyWidth src) := finSumFinEquiv
  have dec (is : List (Fin (lookupRows src))) :
      (is.map (fun q => gateCode q.val (lookupRows src+q.val*lookupColumns src) (lookupColumns src))).mapM
        (GateCode.decode (flagCopyWidth src)) =
        some (is.map (fun q => (Scatter.gate rs q).rename e.toEmbedding)) := by
    induction is with
    | nil => rfl
    | cons h is ih =>
      simp only [List.map_cons,List.mapM_cons,ih]
      rw [rowGate_decode (fun _ : Fin (lookupRows src) => lookupColumns src) (fun _ => le_rfl) h]
      rfl
  let l := (orderedFlagLayer src).rename e.toEmbedding
  have gates : l.gates = (List.finRange _).map (fun q => (Scatter.gate rs q).rename e.toEmbedding) := by
    simp only [l,orderedFlagLayer,Layer.rename,generatedLayer,List.map_map,Function.comp_def,generatedGate_eq]
    rw [← targetOrigin src]
  have exactGates : ((rowRecords (lookupColumns src)
      (fun _ : Fin (lookupRows src) => lookupColumns src)).map WeightRecord.gate).mapM
      (GateCode.decode (flagCopyWidth src)) = some l.gates := by
    rw [gates]
    simp only [rowRecords,List.map_map,Function.comp_def,WeightRecord.gate]
    exact dec _
  have decoded : decodeClock (flagCopyWidth src) ((rowRecords (lookupColumns src)
      (fun _ : Fin (lookupRows src) => lookupColumns src)).map WeightRecord.gate) = some l := by
    unfold decodeClock
    rw [exactGates]
    change (if h : l.gates.Pairwise (fun a b => Disjoint a.support b.support) then
      some (⟨l.gates,h⟩ : Layer (Fin (flagCopyWidth src))) else none) = some l
    rw [dite_eq_left l.disjoint]
  change [((rowRecords (lookupColumns src) (fun _ : Fin (lookupRows src) => lookupColumns src)).map
    WeightRecord.gate)].mapM (decodeClock (flagCopyWidth src)) = some [l]
  simp [List.mapM_cons,decoded]

/-- The emitted order of the flag-copy clock acts exactly as the
original root broadcast on arbitrary ambient kets. -/
def orderedSiteFlagLayer (src : Source) : Layer (SiteFrame src) :=
  (orderedFlagLayer src).rename (siteBroadcastPorts src)

theorem orderedSiteFlagLayer_action (src : Source) (ψ : Ket (SiteFrame src)) :
    run [orderedSiteFlagLayer src] ψ = run (siteBroadcast src) ψ := by
  let e := siteBroadcastPorts src
  have same := generatedLayer_action (siteBroadcastOrigin src)
  change run [orderedSiteFlagLayer src] ψ = run (placeProg e [Scatter.layer (siteBroadcastOrigin src)]) ψ
  rw [show [orderedSiteFlagLayer src] = placeProg e [orderedFlagLayer src] by
    rw [Manuscript.Pair.placeProg_eq]; rfl]
  funext y
  rw [Manuscript.Pair.placeProg_apply,Manuscript.Pair.placeProg_apply]
  rw [orderedFlagLayer,same]
theorem orderedSiteFlagLayer_forward (src : Source) (u : Assignment (siteHeight src))
    (x : Fin src.exponentWidth → Bool) (y : Fin (lookupColumns src) → Bool) :
    run [orderedSiteFlagLayer src] (basis (siteWord x y (readyWord _ u) (fun _ => false))) =
      basis (siteWord x y (readyWord _ u) (siteFlags u)) := by
  rw [orderedSiteFlagLayer_action,siteBroadcast_basis]

/-- The same emitted clock erases all lookup flag copies after the
masked parity stage. The prepared root flags remain in place. -/
theorem orderedSiteFlagLayer_reverse (src : Source) (u : Assignment (siteHeight src))
    (x : Fin src.exponentWidth → Bool) (y : Fin (lookupColumns src) → Bool) :
    run [orderedSiteFlagLayer src] (basis (siteWord x y (readyWord _ u) (siteFlags u))) =
      basis (siteWord x y (readyWord _ u) (fun _ => false)) := by
  rw [orderedSiteFlagLayer_action]
  unfold siteBroadcast
  apply residuePlaced_basis
  · rw [residueScatter_basis]
    congr 1
    funext q
    rcases q with q|q
    · rfl
    · change xor (siteFlags u q) (siteFlags u q) = false
      simp
  · intro j off
    rcases j with (j|j)|(j|(j|j))
    · rfl
    · rfl
    · rfl
    · exact False.elim (off ⟨.inr j,rfl⟩)
    · rfl

end
end DepthReduction.Uniform.ShorResidueSource

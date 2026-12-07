module

public import DepthReduction.Uniform.TerminalMergeCollectedParallel
public import DepthReduction.Uniform.TerminalMergeOverlayControl
public import DepthReduction.Uniform.ShorIntervalTreeClock

/-! # Emit overlapping-address circuit rows with disjoint physical support -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit CircuitCode Circuit.OverlappingPrograms Manuscript
open ShorIntervalTreeClock (gates)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

theorem zip_clockGates {W : Type} [DecidableEq W] (p q : Program W) (disjoint : Separate p q) (i : ℕ) :
    gates (zip p q disjoint) i = gates p i ++ gates q i := by
  induction p generalizing q i with
  | nil => rfl
  | cons l p ih =>
    cases q with
    | nil => rw [zip]; simp [gates,idle]
    | cons r q =>
      cases i with
      | zero => rfl
      | succ i => exact ih q (separate_tail disjoint) i

private theorem touchAtClock {W : Type} [DecidableEq W] (p : Program W) (i : ℕ)
    (g : Gate W) (inRow : g ∈ gates p i) {w : W} (wire : w ∈ g.support) : Relay.Touches p w := by
  unfold gates at inRow
  by_cases fit : i < p.length
  · rw [List.getElem?_eq_getElem fit,Option.getD_some] at inRow
    exact ⟨_,List.getElem_mem fit,g,inRow,wire⟩
  · rw [List.getElem?_eq_none (by omega)] at inRow
    exact (List.not_mem_nil (a := g) inRow).elim

private theorem overlayTouches {W : Type} [DecidableEq W] (p q : Program W) (disjoint : Separate p q)
    {w : W} (use : Relay.Touches (zip p q disjoint) w) : Relay.Touches p w ∨ Relay.Touches q w := by
  obtain ⟨l,hl,g,hg,hw⟩ := use
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hl
  have within : g ∈ gates (zip p q disjoint) i := by
    simpa only [gates,List.getElem?_eq_getElem hi,Option.getD_some,eq] using hg
  rw [zip_clockGates,List.mem_append] at within
  exact within.imp (fun h => touchAtClock p i g h hw) (fun h => touchAtClock q i g h hw)

/-- Overlay every round on the same numeric register. Ownership ensures
that row concatenation is legal. The empty family writes three empty rows. -/
theorem ownedClockOverlay {I W : Type} [DecidableEq W] [Fintype W]
    (program : I → Program W) (label : I ↪ ℕ) (owner : W → ℕ)
    (owned : ∀ i w, Relay.Touches (program i) w → owner w = label i)
    (three : ∀ i, depth (program i) = 3) (is : List I) (nd : is.Nodup) :
    ∃ Q : Program W, depth Q = 3 ∧
      (∀ w, Relay.Touches Q w → owner w ∈ is.map label) ∧
      (∀ c, gates Q c = is.flatMap (fun i => gates (program i) c)) ∧
      ∀ ψ, run Q ψ = run (is.flatMap program) ψ := by
  induction is with
  | nil =>
    refine ⟨[idle,idle,idle],rfl,?_,?_,?_⟩
    · rintro w ⟨l,hl,g,hg,_⟩
      simp only [List.mem_cons,List.mem_nil_iff,or_false,or_self] at hl
      subst l
      exact (List.not_mem_nil (a := g) hg).elim
    · intro c
      rcases c with _|_|_|c
      · rfl
      · rfl
      · rfl
      · rfl
    · intro ψ
      simp [run,idle]
  | cons i is ih =>
    obtain ⟨q,dq,oq,gq,aq⟩ := ih (List.nodup_cons.mp nd).2
    have sep : Separate (program i) q := by
      intro l hl m hm g hg f hf
      apply Finset.disjoint_left.mpr
      intro w hw hv
      have later := oq w ⟨m,hm,f,hf,hv⟩
      rw [owned i w ⟨l,hl,g,hg,hw⟩] at later
      obtain ⟨j,hj,e⟩ := List.mem_map.mp later
      exact (List.nodup_cons.mp nd).1 (label.injective e ▸ hj)
    refine ⟨zip (program i) q sep,?_,?_,?_,?_⟩
    · rw [zip_depth,three,dq,max_self]
    · intro w hw
      rcases overlayTouches _ _ sep hw with ha | hb
      · exact List.mem_cons.mpr (Or.inl (owned i w ha))
      · exact List.mem_cons_of_mem _ (oq w hb)
    · intro c
      rw [zip_clockGates,gq,List.flatMap_cons]
    · intro ψ
      rw [zip_run,aq,List.flatMap_cons,run_append]

/-- The selected numeric gate slice of an encoded program is exactly the
encoding of the selected physical layer, with an empty exhausted slice. -/
theorem encode_clockGates {W : ℕ} (p : Program (Fin W)) (c : ℕ) :
    ((encode p).clocks[c]?).getD [] = (gates p c).map GateCode.encode := by
  unfold gates encode
  rw [List.getElem?_map]
  cases p[c]? <;> rfl

theorem ownedClockOverlay_encode {I : Type} {W : ℕ}
    (program : I → Program (Fin W)) (label : I ↪ ℕ) (owner : Fin W → ℕ)
    (owned : ∀ i w, Relay.Touches (program i) w → owner w = label i)
    (three : ∀ i, depth (program i) = 3) (is : List I) (nd : is.Nodup) :
    ∃ Q : Program (Fin W), depth Q = 3 ∧
      (encode Q).clocks = (List.range 3).map (fun c =>
        is.flatMap (fun i => ((encode (program i)).clocks[c]?).getD [])) ∧
      ∀ ψ, run Q ψ = run (is.flatMap program) ψ := by
  obtain ⟨q,dq,_,atWire,act⟩ := ownedClockOverlay program label owner owned three is nd
  refine ⟨q,dq,?_,act⟩
  let rows := (List.range 3).map (fun c =>
    is.flatMap (fun j => ((encode (program j)).clocks[c]?).getD []))
  change (encode q).clocks = rows
  have nQ : (encode q).clocks.length = 3 := by
    simpa only [encode,List.length_map,depth] using dq
  have nR : rows.length = 3 := by simp only [rows,List.length_map,List.length_range]
  apply List.ext_getElem?
  intro i
  by_cases fit : i < 3
  · have inQ : i < (encode q).clocks.length := nQ.symm ▸ fit
    have inR : i < rows.length := nR.symm ▸ fit
    have selected : ((encode q).clocks[i]?).getD [] = rows[i]?.getD [] := by
      rw [encode_clockGates,atWire,List.map_flatMap]
      have inList : i < (List.range 3).length := by simpa only [List.length_range] using fit
      simp only [rows,List.getElem?_map,List.getElem?_eq_getElem inList,List.getElem_range,
        Option.map_some,Option.getD_some,encode_clockGates]
    rw [List.getElem?_eq_getElem inQ,List.getElem?_eq_getElem inR] at selected ⊢
    exact congrArg some selected
  · rw [List.getElem?_eq_none (nQ.symm ▸ Nat.le_of_not_gt fit),List.getElem?_eq_none (nR.symm ▸ Nat.le_of_not_gt fit)]

end

end DepthReduction.Uniform.TerminalMergeReceiver

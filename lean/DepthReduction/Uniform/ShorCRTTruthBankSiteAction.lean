module

public import DepthReduction.Uniform.ShorCRTTruthBankSiteSchedule
public import DepthReduction.Uniform.ShorCRTNativeSumEmit

/-! # Exact synchronous bank semantics of the emitted CRT site schedules -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTTruthBankSiteAction

open Circuit NativeBank ShorUniform ShorRawCRTArm ShorCRTNativePipeline
open ShorCRTTruthBank (BankWires BankWork BankData Residues Output RowWires sitePorts low result move move_involutive)
open ShorCRTTruthSelect (state sourceTable)
open ShorManySum (sourceArms)
open ShorIntervalTreeClock (gates family_gates portEmbedding rename_gates)
open Manuscript.Pair (placeProg placeEquiv PlaceOut placeProg_run placeProg_eq map_rename_rename gate_rename_rename)
open Exact.PlacedReversibleRows (clean_basis zeroExtend of_basis)
open Exact.VasconcelosWideCircuit (relabel_basis)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

noncomputable section

private def localChart (wide : Bool) (src : Source) : RowWires wide src ≃ Local wide src :=
  ShorCRTTruthSiteEmit.chart (addressWidth src) (digits wide src)

private def localProgram (wide : Bool) (src : Source) (s : Site src) : Program (RowWires wide src) :=
  (ShorCRTTruthSiteEmit.program wide src s).map (Layer.rename (localChart wide src).symm.toEmbedding)

/-- The placed physical comparison, fanout, and parity clocks run in
lockstep across the sorted sites. -/
@[no_expose] def program (wide : Bool) (src : Source) : Program (BankWires wide src) :=
  FamilyPreparation.program (fun _ => RowWires wide src) (sitePorts wide src)
    (List.finRange _) (List.nodup_finRange _) (localProgram wide src)

private theorem indexOf {I W : Type} (s : I) (w : W) (is : List I) (h : s ∈ is) :
    ∃ q : FamilyPreparation.Bundle (fun _ : I => W) is,
      FamilyPreparation.index (fun _ : I => W) is q = ⟨s,w⟩ := by
  induction is with
  | nil => simp at h
  | cons i is ih =>
    rcases List.mem_cons.mp h with heq|hmem
    · subst i
      exact ⟨.inl w,rfl⟩
    · obtain ⟨q,hq⟩ := ih hmem
      exact ⟨.inr q,hq⟩

private theorem localProgram_basis (wide : Bool) (src : Source) (s : Site src)
    (x : Fin (addressWidth src) → Bool) (out : Fin (digits wide src) → Bool) :
    run (localProgram wide src s) (basis (state x out (fun _ => false) (fun _ => false))) =
      basis (state x (fun j => xor (out j) (sourceTable wide src s (ShorCRTTruthSelect.index x,j)))
        (fun _ => false) (fun _ => false)) := by
  let e := localChart wide src
  have restore (φ : Ket (RowWires wide src)) : relabel e.symm (relabel e φ) = φ := by
    funext y
    apply congrArg φ
    funext i
    exact congrArg y (e.symm_apply_apply i)
  have act := ShorCRTTruthSiteEmit.placedProgram_basis (sourceTable wide src s)
    (ShorCRTTruthReadoutEmit.native wide src s) rfl x out
  change run (ShorCRTTruthSiteEmit.program wide src s) (relabel e (basis (state x out
      (fun _ => false) (fun _ => false)))) = _ at act
  have back := congrArg (relabel e.symm) act
  change relabel e.symm (run (ShorCRTTruthSiteEmit.program wide src s) (relabel e _)) = relabel e.symm (relabel e _) at back
  rw [← rename_run,restore,restore] at back
  exact back

/-- The emitted family computes the same bank XOR on clean site scratch.
Every site may start with a dirty answer register. -/
theorem program_basis (wide : Bool) (src : Source) (x : Residues src → Bool) (out : Output wide src → Bool) :
    run (program wide src) (basis (Sum.elim (Sum.elim x out) (fun _ => false))) =
      basis (Sum.elim (Sum.elim x (fun j => xor (out j) (result wide src x j))) (fun _ => false)) := by
  unfold program
  apply Exact.PlacedReversibleRows.run_basis
  · intro s
    have same (y : Output wide src → Bool) :
        (fun j => Sum.elim (Sum.elim x y) (fun _ => false) (sitePorts wide src ⟨s,j⟩)) =
          state (low src x s) (fun i => y (s,i)) (fun _ => false) (fun _ => false) := by
      funext j
      rcases j with (j|j)|((j|j)|(j|j)) <;> rfl
    rw [same,same]
    exact localProgram_basis wide src s (low src x s) (fun j => out (s,j))
  · intro j
    rcases j with ⟨(j|j)|j,off⟩
    · rfl
    · obtain ⟨q,hq⟩ := indexOf j.1 (.inl (.inr j.2) : RowWires wide src) (List.finRange _) (List.mem_finRange _)
      exact (off ⟨q,by
        change sitePorts wide src (FamilyPreparation.index _ _ q) = _
        rw [hq]
        rfl⟩).elim
    · rfl

theorem program_clean (wide : Bool) (src : Source) (ψ : Ket (BankData wide src)) :
    run (program wide src) (cleanInput (A := BankWork wide src) ψ) =
      cleanInput (ψ ∘ move wide src) := by
  refine of_basis (program wide src) (move_involutive wide src).toPerm (fun x => ?_) ψ
  rw [clean_basis,clean_basis]
  have z (y : BankData wide src → Bool) : zeroExtend (A := BankWork wide src) y =
      Sum.elim (Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr)) (fun _ => false) := by
    funext j
    rcases j with (i|i)|i <;> rfl
  rw [z,z,program_basis]
  rfl

theorem program_depth (wide : Bool) (src : Source) : depth (program wide src) = clockCount src := by
  rw [program]
  apply family_length
  intro s
  rw [localProgram,depth,List.length_map]
  exact ShorCRTTruthSiteEmit.program_depth wide src s

/-- The same numbered program is obtained by placing the checked emitted
bank program onto the pipeline and then applying its full wire chart. -/
theorem numberedProgram_eq (wide : Bool) (src : Source) :
    numberedProgram wide src =
      (placeProg (bankPlacement wide src) (program wide src)).map (Layer.rename (numberedChart src).toEmbedding) := by
  rw [placeProg_eq,map_rename_rename]
  let e := (bankPlacement wide src).trans (numberedChart src).toEmbedding
  have fit : (numberedProgram wide src).length = ((program wide src).map (Layer.rename e)).length := by
    rw [List.length_map]
    exact (numberedProgram_depth wide src).trans (program_depth wide src).symm
  apply List.ext_getElem fit
  intro i hi hj
  apply Manuscript.Pair.layer_eq_of_gates
  have ordered : gates (numberedProgram wide src) i = gates ((program wide src).map (Layer.rename e)) i := by
    rw [numberedProgram_gates,rename_gates,program,family_gates,List.map_flatMap]
    apply List.flatMap_congr
    intro s _
    simp only [localProgram,rename_gates,List.map_map,Function.comp_def,gate_rename_rename]
    rfl
  simpa only [gates,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] using ordered

/-- The emitted selector can replace the existing numbered selector on any
basis word whose site work bank is zero. Wires outside the placement are
arbitrary. -/
theorem numberedProgram_substitution (wide : Bool) (src : Source) (f : Wires src → Bool)
    (x : Residues src → Bool) (out : Output wide src → Bool)
    (clean : f ∘ bankPlacement wide src = Sum.elim (Sum.elim x out) (fun _ => false)) :
    run (numberedProgram wide src) (relabel (numberedChart src) (basis f)) =
      run (if wide then numberedWideSelector src else numberedRoundSelector src)
        (relabel (numberedChart src) (basis f)) := by
  let e := bankPlacement wide src
  have old : (if wide then numberedWideSelector src else numberedRoundSelector src) =
      (placeProg e (ShorCRTTruthBank.program wide src)).map (Layer.rename (numberedChart src).toEmbedding) := by
    cases wide
    · simp only [Bool.false_eq_true,ite_false,numberedRoundSelector,roundStage,e,bankPlacement,
        ShorCRTTruthSitePorts.bankPorts]
    · simp only [ite_true,numberedWideSelector,wideStage,e,bankPlacement,ShorCRTTruthSitePorts.bankPorts]
  rw [numberedProgram_eq,old,rename_run,rename_run]
  apply congrArg (relabel (numberedChart src))
  have split : basis f = relabel (placeEquiv e)
      (tensor (basis (f ∘ e)) (basis (fun o : PlaceOut e => f o.val))) := by
    rw [← tensor_basis,relabel_basis]
    congr 1
    funext w
    obtain ⟨z,rfl⟩ := (placeEquiv e).surjective w
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    rcases z with z|z <;> simp
  rw [split,placeProg_run,placeProg_run]
  have act : run (program wide src) (basis (f ∘ e)) = run (ShorCRTTruthBank.program wide src) (basis (f ∘ e)) := by
    rw [show f ∘ e = _ from clean,program_basis,ShorCRTTruthBank.program_basis]
  rw [act]

end
end DepthReduction.Uniform.ShorCRTTruthBankSiteAction

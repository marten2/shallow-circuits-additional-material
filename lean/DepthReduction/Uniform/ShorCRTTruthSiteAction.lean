module

public import DepthReduction.Uniform.ShorCRTTruthSiteEmit
public import DepthReduction.Uniform.ShorCRTEqualityComparisonAction

/-! # Exact action of the numbered CRT truth selector stages -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTTruthSiteEmit

open Circuit NativeBank ShorUniform ShorRawCRTArm
open ShorCRTTruthSelect ShorResidueSource TerminalSource
open ShorCRTEqualityFlags (Address Candidate flag)
open Exact.PlacedReversibleRows
open ShorCRTEqualityComparisonEmit (comparisonProgram comparisonProgram_basis numberedState workState)
open ShorCRTEqualityLeavesEmit (localWidth)
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 4096

open Manuscript.Pair (placeProg placeProg_eq map_rename_rename)
open Exact.VasconcelosWideCircuit (relabel_basis)

def copyMove {n d : ℕ} (x : Wires n d → Bool) : Wires n d → Bool :=
  fun w => match w with
  | .inr (.inr (.inl j)) => xor (x w) (x (.inr (.inl (.inl (finProdFinEquiv.symm j).1))))
  | _ => x w

private theorem splitNumbered_flag (n d : ℕ) (j : Candidate n) :
    splitNumbered n d (.inr (.inl (.inl j))) =
      .inl (comparisonChart n (.inl (.inr j))) := rfl

private theorem scatter_transport (n d : ℕ) (x : Wires n d → Bool) :
    Scatter.copyWord (scatterOrigin n d) (x ∘ (splitNumbered n d).symm) =
      copyMove x ∘ (splitNumbered n d).symm := by
  funext z
  obtain ⟨w,rfl⟩ := (splitNumbered n d).surjective z
  rw [Function.comp_apply,Equiv.symm_apply_apply]
  have no (w : Wires n d) (j : Fin (readWidth n d)) (h : ¬ j.val < 2^n*d)
      (e : splitNumbered n d w = .inr j) (hw : copyMove x w = x w) :
      Scatter.copyWord (scatterOrigin n d) (x ∘ (splitNumbered n d).symm)
        (splitNumbered n d w) = copyMove x w := by
    rw [e]
    change xor (x ((splitNumbered n d).symm (.inr j)))
      (((scatterOrigin n d j).map (fun i => x ((splitNumbered n d).symm (.inl i)))).getD false) = _
    rw [scatterOrigin,dite_eq_right h,Option.map_none,Option.getD_none,Bool.xor_false,← e,
      Equiv.symm_apply_apply,hw]
  have yes (w : Wires n d) (j : Fin (localWidth n))
      (e : splitNumbered n d w = .inl j) (hw : copyMove x w = x w) :
      Scatter.copyWord (scatterOrigin n d) (x ∘ (splitNumbered n d).symm)
        (splitNumbered n d w) = copyMove x w := by
    rw [e]
    change x ((splitNumbered n d).symm (.inl j)) = _
    rw [← e,Equiv.symm_apply_apply,hw]
  rcases w with (w|w)|((w|w)|(w|w))
  · exact yes _ _ rfl rfl
  · apply no _ (ShorParityEmit.layout _ _ _ (.inr (.inl w))) _ rfl rfl
    rw [ShorParityEmit.layout_target]
    omega
  · exact yes _ _ rfl rfl
  · exact yes _ _ rfl rfl
  · let j := ShorParityEmit.layout (2^n*d) (2^n) d (.inl w)
    have h : j.val < 2^n*d := w.isLt
    have e : splitNumbered n d (.inr (.inr (.inl w))) = .inr j := rfl
    rw [e]
    change xor (x ((splitNumbered n d).symm (.inr j)))
      (((scatterOrigin n d j).map (fun i => x ((splitNumbered n d).symm (.inl i)))).getD false) = _
    rw [scatterOrigin,dite_eq_left h,Option.map_some,Option.getD_some]
    have wEq : (⟨j.val,h⟩ : Cells n d) = w := Fin.ext rfl
    rw [wEq,← e,Equiv.symm_apply_apply,← splitNumbered_flag,Equiv.symm_apply_apply]
    rfl
  · apply no _ (ShorParityEmit.layout _ _ _ (.inr (.inr w))) _ rfl rfl
    rw [ShorParityEmit.layout_occurrence]
    omega

/-- The enlarged fanout has the same basis update as the typed truth-copy
stage while leaving every inactive coordinate unchanged. -/
theorem fanout_basis (n d : ℕ) (x : Wires n d → Bool) :
    run (fanoutProgram n d) (relabel (chart n d) (basis x)) =
      relabel (chart n d) (basis (copyMove x)) := by
  have splitBasis (y : Wires n d → Bool) :
      relabel (chart n d) (basis y) =
        relabel finSumFinEquiv (basis (y ∘ (splitNumbered n d).symm)) := by
    rw [relabel_basis,relabel_basis]
    rfl
  rw [splitBasis,fanoutProgram,← List.map_singleton,rename_run,generatedLayer_action,residueScatter_basis,
    scatter_transport,splitBasis]

/-- The source readout is just the old typed readout relabeled into the
suffix, with no change in parity clock semantics. -/
theorem parity_rename (n d : ℕ) (p : Program (Fin (readWidth n d))) :
    p.map (Layer.rename (parityPorts n d)) =
      (placeProg ((ShorParityEmit.layout (2^n*d) (2^n) d).symm.toEmbedding.trans (readPorts n d)) p).map
        (Layer.rename (chart n d).toEmbedding) := by
  rw [placeProg_eq,map_rename_rename]
  congr 2
  ext j
  simp only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply]
  rw [chart_parity,Equiv.apply_symm_apply]


private theorem comparison_basis {n d : ℕ} (x : Address n → Bool) (out : Fin d → Bool)
    (f : Candidate n → Bool) (c : Cells n d → Bool) :
    run ((comparisonProgram n).map (Layer.rename (comparePorts n d)))
      (relabel (chart n d) (basis (state x out f c))) =
    relabel (chart n d) (basis (state x out (fun r => xor (f r) (flag x r)) c)) := by
  rw [← placeProg_eq,relabel_basis,relabel_basis]
  apply residuePlaced_basis
  · have restriction (g : Candidate n → Bool) :
        (state x out g c ∘ (chart n d).symm) ∘ comparePorts n d =
          numberedState x g (fun _ => false) (fun _ _ => false) := by
      funext i
      obtain ⟨j,rfl⟩ := (comparisonChart n).surjective i
      rw [Function.comp_apply,Function.comp_apply,← chart_compare,Equiv.symm_apply_apply]
      change state x out g c (flagPorts n d j) = (workState x g _ _ ∘ (comparisonChart n).symm) (comparisonChart n j)
      rw [Function.comp_apply,Equiv.symm_apply_apply]
      rcases j with (j|j)|(j|j) <;> rfl
    rw [restriction,restriction]
    exact comparisonProgram_basis x f
  · intro j off
    obtain ⟨w,rfl⟩ := (chart n d).surjective j
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    rcases w with (w|w)|((w|w)|(w|w)) <;> try rfl
    exact (off ⟨comparisonChart n (.inl (.inr w)),(chart_compare _ _ _).symm⟩).elim

private theorem fanout_state {n d : ℕ} (x : Address n → Bool) (out : Fin d → Bool)
    (f : Candidate n → Bool) (c : Cells n d → Bool) :
    run (fanoutProgram n d) (relabel (chart n d) (basis (state x out f c))) =
      relabel (chart n d) (basis (state x out f (fun j => xor (c j) (f (finProdFinEquiv.symm j).1)))) := by
  rw [fanout_basis]
  congr 2
  funext j
  rcases j with (j|j)|((j|j)|(j|j)) <;> rfl

/-- Clean comparison and copy stages around any locally emitted parity
program that decodes to the checked typed readout. -/
theorem placedProgram_basis {n d : ℕ} (t : Table n d) (p : Program (Fin (readWidth n d)))
    (reader : placeProg ((ShorParityEmit.layout (2^n*d) (2^n) d).symm.toEmbedding.trans (readPorts n d)) p =
      ShorCRTTruthSelect.readout t)
    (x : Address n → Bool) (out : Fin d → Bool) :
    run (placedProgram n d p) (relabel (chart n d) (basis (state x out (fun _ => false) (fun _ => false)))) =
      relabel (chart n d) (basis (state x (fun j => xor (out j) (t (index x,j))) (fun _ => false) (fun _ => false))) := by
  simp only [placedProgram,run_append]
  rw [comparison_basis,fanout_state]
  simp only [Bool.false_xor]
  rw [parity_rename,reader,rename_run,ShorCRTTruthSelect.readout_basis,fanout_state,comparison_basis]
  simp

/-- Exact clean arbitrary-ket semantics of the numbered selector shell. -/
theorem placedProgram_clean {n d : ℕ} (t : Table n d) (p : Program (Fin (readWidth n d)))
    (reader : placeProg ((ShorParityEmit.layout (2^n*d) (2^n) d).symm.toEmbedding.trans (readPorts n d)) p =
      ShorCRTTruthSelect.readout t)
    (ψ : Ket (Data n d)) :
    run (placedProgram n d p) (relabel (chart n d) (cleanInput (A := Work n d) ψ)) =
      relabel (chart n d) (cleanInput (ψ ∘ move t)) := by
  let e := chart n d
  let q := placedProgram n d p
  let q' := q.map (Layer.rename e.symm.toEmbedding)
  have unnumber (φ : Ket (Wires n d)) : relabel e.symm (relabel e φ) = φ := by
    funext y
    apply congrArg φ
    funext i
    exact congrArg y (e.symm_apply_apply i)
  have renumber (φ : Ket (Fin (width n d))) : relabel e (relabel e.symm φ) = φ := by
    funext y
    apply congrArg φ
    funext i
    exact congrArg y (e.apply_symm_apply i)
  have chart_run (φ : Ket (Wires n d)) : run q' φ = relabel e.symm (run q (relabel e φ)) := by
    rw [← rename_run,unnumber]
  have clean : run q' (cleanInput (A := Work n d) ψ) = cleanInput (ψ ∘ move t) := by
    refine of_basis q' (move_involutive t).toPerm (fun x => ?_) ψ
    rw [clean_basis,clean_basis,chart_run]
    have z (y : Data n d → Bool) : zeroExtend (A := Work n d) y =
        state (y ∘ Sum.inl) (y ∘ Sum.inr) (fun _ => false) (fun _ => false) := by
      funext j
      rcases j with (j|j)|((j|j)|(j|j)) <;> rfl
    rw [z,z,placedProgram_basis t p reader,unnumber]
    rfl
  have act := congrArg (relabel e) clean
  rw [chart_run,renumber] at act
  exact act

theorem program_clean (wide : Bool) (src : Source) (s : Fin (ShorManySum.sourceArms src))
    (ψ : Ket (Data (ShorRawCRTArm.addressWidth src) (ShorRawCRTArm.digits wide src))) :
    run (program wide src s) (relabel (chart _ _) (cleanInput (A := Work _ _) ψ)) =
      relabel (chart _ _) (cleanInput (ψ ∘ move (sourceTable wide src s))) := by
  exact placedProgram_clean (sourceTable wide src s) (ShorCRTTruthReadoutEmit.native wide src s) rfl ψ


theorem placedProgram_depth (n d : ℕ) (p : Program (Fin (readWidth n d))) :
    depth (placedProgram n d p) = 40*ShorCountingReadout.height n+60+depth p := by
  have cmp := ShorCRTEqualityComparisonEmit.comparisonProgram_depth n
  change (comparisonProgram n).length = _ at cmp
  simp only [placedProgram,depth,fanoutProgram,List.length_append,List.length_map,List.length_singleton,cmp]
  omega

theorem program_depth (wide : Bool) (src : Source) (s : Fin (ShorManySum.sourceArms src)) :
    depth (program wide src s) = 40*ShorCountingReadout.height (addressWidth src)+65 := by
  rw [program,placedProgram_depth]
  have len : (ShorParityEmit.nativeProgram (2^addressWidth src*digits wide src)
      (2^addressWidth src) (digits wide src)).length = 3 :=
    ShorParityEmit.nativeProgram_depth _ _ _
  simp only [ShorCRTTruthReadoutEmit.native,depth,List.length_append,List.length_singleton,len]


end DepthReduction.Uniform.ShorCRTTruthSiteEmit

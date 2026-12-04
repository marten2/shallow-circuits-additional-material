module

public import DepthReduction.Efficient.RelayPair
public import DepthReduction.GeneralClifford

/-! # Coherent relay pairs on a supplied finite register -/

@[expose] public section

namespace DepthReduction.Efficient.Relay

open Circuit GeneralClifford NativeBank

noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W]

def numberedExteriors (p q : Program W) (hp : IsClifford p) (hq : IsClifford q) : Exterior (Fintype.card W) :=
  ⟨numbered p,numbered_clifford hp,numbered q,numbered_clifford hq⟩

/-- This circuit touches only resource registers. It can run alongside
the source and pairing preparations. -/
def prepareResources (s : Exterior n) : Program s.Scratch :=
  parallel (prepareSlot s.first s.first_clifford) (prepareSlot s.last s.last_clifford)

theorem prepare_resources_depth (s : Exterior n) : depth (prepareResources s) = 36 := by
  rw [prepareResources,parallel_depth,prepareSlot_depth,prepareSlot_depth]
  rfl

def namedCycle (s : Exterior (Fintype.card W)) (m : Program W) : Program (W ⊕ s.Scratch) :=
  (s.cycle (numbered m)).map (Layer.rename (Equiv.sumCongr (Fintype.equivFin W).symm (Equiv.refl _)).toEmbedding)

theorem named_cycle_depth (s : Exterior (Fintype.card W)) (m : Program W) :
    depth (namedCycle s m) = 19 + max (depth m) 5 := by
  simp only [namedCycle,depth,List.length_map]
  change depth (s.cycle (numbered m)) = _
  rw [Exterior.cycle_depth,show depth (numbered m) = depth m from List.length_map ..]
  simp only [depth]
  omega

omit [DecidableEq W] in
private theorem named_tensor {R : Type} (ψ : Ket W) (η : Ket R) :
    relabel (Equiv.sumCongr (Fintype.equivFin W).symm (Equiv.refl R)) (tensor (relabel (Fintype.equivFin W) ψ) η) =
      tensor ψ η := by
  funext x
  simp only [relabel,tensor,Function.comp_def,Equiv.sumCongr_apply,Equiv.refl_apply,Sum.map_inl,Sum.map_inr,
    Equiv.symm_apply_apply]

private theorem numbered_action (p : Program W) (ψ : Ket W) :
    run (numbered p) (relabel (Fintype.equivFin W) ψ) = relabel (Fintype.equivFin W) (run p ψ) :=
  rename_run ..

/-- The detour through the two relay registers implements the supplied
Cliffords and the middle program. All relay wires finish at zero. -/
theorem named_cycle_exact (p q m : Program W) (hp : IsClifford p) (hq : IsClifford q) :
    let s := numberedExteriors p q hp hq
    ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∀ ψ : Ket W,
      run (namedCycle s m) (tensor ψ (run (prepareResources s) (vacuum s.Scratch))) =
        γ • cleanInput (run q (run m (run p ψ))) := by
  let s := numberedExteriors p q hp hq
  let e := Fintype.equivFin W
  let f := Equiv.sumCongr e.symm (Equiv.refl s.Scratch)
  let η := run (prepareResources s) (vacuum s.Scratch)
  obtain ⟨γ,norm,prepared⟩ := s.prepare_exact
  refine ⟨γ,norm,fun ψ => ?_⟩
  have input : run s.prepare (cleanInput (relabel e ψ)) = tensor (relabel e ψ) η := by
    rw [show s.prepare = parallel [] (prepareResources s) from rfl, clean_tensor,parallel_run,run_nil]
    rfl
  have action : run (s.cycle (numbered m)) (tensor (relabel e ψ) η) =
      γ • cleanInput (relabel e (run q (run m (run p ψ)))) := by
    rw [← input,prepared,← linearRun_apply,map_smul,linearRun_apply,Exterior.cycle_exact]
    change γ • cleanInput (run (numbered q) (run (numbered m) (run (numbered p) (relabel e ψ)))) = _
    rw [numbered_action,numbered_action,numbered_action]
  have arranged (χ : Ket W) (ρ : Ket s.Scratch) :
      relabel f (tensor (relabel e χ) ρ) = tensor χ ρ := named_tensor χ ρ
  change run ((s.cycle (numbered m)).map (Layer.rename f.toEmbedding)) (tensor ψ η) = _
  rw [← arranged ψ η,rename_run,action]
  change γ • relabel f (cleanInput (relabel e (run q (run m (run p ψ))))) = _
  rw [clean_tensor,arranged,← clean_tensor]

/-- The logical output is already back at its original physical names.
The last three cleanup layers act solely on the relay scratch. -/
def namedEarlyReturn (s : Exterior (Fintype.card W)) (m : Program W) : Program (W ⊕ s.Scratch) :=
  (s.earlyReturn (numbered m)).map (Layer.rename (Equiv.sumCongr (Fintype.equivFin W).symm (Equiv.refl _)).toEmbedding)

theorem named_early_return_depth (s : Exterior (Fintype.card W)) (m : Program W) :
    depth (namedEarlyReturn s m) = 16 + max (depth m) 5 := by
  simp only [namedEarlyReturn,depth,List.length_map]
  change depth (s.earlyReturn (numbered m)) = _
  rw [Exterior.early_return_depth,show depth (numbered m) = depth m from List.length_map ..]
  rfl

theorem named_early_return_exact (p q m : Program W) (hp : IsClifford p) (hq : IsClifford q) :
    let s := numberedExteriors p q hp hq
    ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∀ ψ : Ket W,
      run (namedEarlyReturn s m) (tensor ψ (run (prepareResources s) (vacuum s.Scratch))) =
        γ • tensor (run q (run m (run p ψ))) s.returnedRecords := by
  let s := numberedExteriors p q hp hq
  let e := Fintype.equivFin W
  let f := Equiv.sumCongr e.symm (Equiv.refl s.Scratch)
  let η := run (prepareResources s) (vacuum s.Scratch)
  obtain ⟨γ,norm,prepared⟩ := s.prepare_exact
  refine ⟨γ,norm,fun ψ => ?_⟩
  have input : run s.prepare (cleanInput (relabel e ψ)) = tensor (relabel e ψ) η := by
    rw [show s.prepare = parallel [] (prepareResources s) from rfl, clean_tensor,parallel_run,run_nil]
    rfl
  have action : run (s.earlyReturn (numbered m)) (tensor (relabel e ψ) η) =
      γ • tensor (relabel e (run q (run m (run p ψ)))) s.returnedRecords := by
    rw [← input,prepared,← linearRun_apply,map_smul,linearRun_apply,Exterior.early_return_exact]
    change γ • tensor (run (numbered q) (run (numbered m) (run (numbered p) (relabel e ψ)))) _ = _
    rw [numbered_action,numbered_action,numbered_action]
  have arranged (χ : Ket W) (ρ : Ket s.Scratch) :
      relabel f (tensor (relabel e χ) ρ) = tensor χ ρ := named_tensor χ ρ
  change run ((s.earlyReturn (numbered m)).map (Layer.rename f.toEmbedding)) (tensor ψ η) = _
  rw [← arranged ψ η,rename_run,action]
  change γ • relabel f (tensor (relabel e (run q (run m (run p ψ)))) s.returnedRecords) = _
  rw [arranged]

end

end DepthReduction.Efficient.Relay

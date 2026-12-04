module

public import DepthReduction.Efficient.NamedRelays

/-! # Relay outputs on the relocated data register

The second relay factors the live output from the old zero register and
the remaining correction records. A following circuit can use the new
register and return just the surviving logical wires.
-/

@[expose] public section

namespace DepthReduction.Efficient.Relay

open Circuit GeneralClifford NativeBank

noncomputable section

set_option synthInstance.maxSize 4096

private theorem relabel_trans {A B C : Type} (e : A ≃ B) (f : B ≃ C) (ψ : Ket A) :
    relabel (e.trans f) ψ = relabel f (relabel e ψ) := rfl

private theorem relabel_cancel {A B : Type} (e : A ≃ B) (ψ : Ket B) :
    relabel e (relabel e.symm ψ) = ψ := by
  funext x
  apply congrArg ψ
  funext w
  simp [Function.comp_def]

private theorem relabel_cancel_back {A B : Type} (e : A ≃ B) (ψ : Ket A) :
    relabel e.symm (relabel e ψ) = ψ := by
  simpa only [Equiv.symm_symm] using relabel_cancel e.symm ψ

abbrev HandoffRest {n : ℕ} (s : Exterior n) :=
  ReturnScratch n s.InWork s.OutWork ⊕ Retired n

/-- Put the relocated live state first, then the original zero register
and the remaining relay scratch. -/
def Exterior.handoffLayout {n : ℕ} (s : Exterior n) :
    s.Physical ≃ Fin n ⊕ (Fin n ⊕ HandoffRest s) :=
  s.finishLayout.trans <| (Equiv.sumCongr
    (Equiv.sumCongr (Equiv.sumComm (Fin n) (Fin n)) (Equiv.refl _)) (Equiv.refl _)).trans <|
    s.flattenReturn.trans (Equiv.sumCongr (Equiv.refl (Fin n)) (Equiv.sumAssoc _ _ _))

theorem Exterior.handoff_layout_old {n : ℕ} (s : Exterior n) (i : Fin n) :
    s.handoffLayout (.inl i) = .inr (.inl i) := rfl

def handoffResidual {n : ℕ} (s : Exterior n) : Ket (HandoffRest s) :=
  tensor (vacuum (ReturnScratch n s.InWork s.OutWork)) (retiredState s.last)

def retireHandoff {n : ℕ} (s : Exterior n) : Program (HandoffRest s) :=
  parallel [] (cleanup s.last)

theorem retire_handoff_depth {n : ℕ} (s : Exterior n) : depth (retireHandoff s) = 5 := by
  rw [retireHandoff,parallel_depth,cleanup_depth]
  rfl

theorem retire_handoff_exact {n : ℕ} (s : Exterior n) :
    run (retireHandoff s) (handoffResidual s) = vacuum (HandoffRest s) := by
  rw [retireHandoff,handoffResidual,parallel_run,run_nil,cleanup_exact,vacuum,← tensor_basis]
  have z : Sum.elim (fun _ : ReturnScratch n s.InWork s.OutWork => false) (fun _ : Retired n => false) =
      (fun _ => false) := by funext w; cases w <;> rfl
  rw [z]
  rfl

theorem Exterior.handoff_factorization {n : ℕ} (s : Exterior n) (m : Program (Fin n)) (ψ : Ket (Fin n)) :
    relabel s.handoffLayout (run (s.handoff m) (s.prepared ψ)) =
      tensor (run s.last (run m (run s.first ψ))) (tensor (vacuum (Fin n)) (handoffResidual s)) := by
  rw [Exterior.handoffLayout,relabel_trans,s.handoff_exact]
  funext x
  let a := run s.last (run m (run s.first ψ)) (x ∘ Sum.inl)
  let b := vacuum (Fin n) (x ∘ Sum.inr ∘ Sum.inl)
  let c := vacuum (ReturnScratch n s.InWork s.OutWork) (x ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl)
  let d := retiredState s.last (x ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr)
  change b*a*c*d = a*(b*(c*d))
  rw [mul_comm b a, mul_assoc (a*b) c d, mul_assoc a b (c*d)]

section Named

variable {W : Type} [Fintype W] [DecidableEq W]

def namedHandoff (s : Exterior (Fintype.card W)) (m : Program W) : Program (W ⊕ s.Scratch) :=
  (s.handoff (numbered m)).map (Layer.rename (Equiv.sumCongr (Fintype.equivFin W).symm (Equiv.refl _)).toEmbedding)

def namedHandoffLayout (s : Exterior (Fintype.card W)) : W ⊕ s.Scratch ≃ W ⊕ (W ⊕ HandoffRest s) :=
  let e := Fintype.equivFin W
  ((Equiv.sumCongr e (Equiv.refl _)).trans s.handoffLayout).trans
    (Equiv.sumCongr e.symm (Equiv.sumCongr e.symm (Equiv.refl _)))

omit [DecidableEq W] in
theorem named_handoff_layout_old (s : Exterior (Fintype.card W)) (w : W) :
    namedHandoffLayout s (.inl w) = .inr (.inl w) := by
  simp [namedHandoffLayout, Exterior.handoff_layout_old]

theorem named_handoff_depth (s : Exterior (Fintype.card W)) (m : Program W) :
    depth (namedHandoff s m) = 14 + max (depth m) 5 := by
  have h := s.handoff_depth (numbered m)
  have numberedDepth : depth (numbered m) = depth m := List.length_map ..
  simpa only [namedHandoff,depth,List.length_map] using h.trans (congrArg (14 + max · 5) numberedDepth)

omit [DecidableEq W] in
private theorem renamed_input {R : Type} (ψ : Ket W) (η : Ket R) :
    relabel (Equiv.sumCongr (Fintype.equivFin W) (Equiv.refl R)) (tensor ψ η) =
      tensor (relabel (Fintype.equivFin W) ψ) η := rfl

theorem named_handoff_exact (p q m : Program W) (hp : IsClifford p) (hq : IsClifford q) :
    let s := numberedExteriors p q hp hq
    ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∀ ψ : Ket W,
      relabel (namedHandoffLayout s)
        (run (namedHandoff s m) (tensor ψ (run (prepareResources s) (vacuum s.Scratch)))) =
        γ • tensor (run q (run m (run p ψ))) (tensor (vacuum W) (handoffResidual s)) := by
  let s := numberedExteriors p q hp hq
  let e := Fintype.equivFin W
  let f := Equiv.sumCongr e (Equiv.refl s.Scratch)
  let g := Equiv.sumCongr e.symm (Equiv.sumCongr e.symm (Equiv.refl (HandoffRest s)))
  let η := run (prepareResources s) (vacuum s.Scratch)
  obtain ⟨γ,norm,prepared⟩ := s.prepare_exact
  refine ⟨γ,norm,fun ψ => ?_⟩
  have input : run s.prepare (cleanInput (relabel e ψ)) = tensor (relabel e ψ) η := by
    rw [show s.prepare = parallel [] (prepareResources s) from rfl, clean_tensor,parallel_run,run_nil]
    rfl
  have ren (c : Program W) (χ : Ket W) :
      run (numbered c) (relabel e χ) = relabel e (run c χ) := rename_run ..
  have action : relabel s.handoffLayout (run (s.handoff (numbered m)) (tensor (relabel e ψ) η)) =
      γ • tensor (relabel e (run q (run m (run p ψ)))) (tensor (vacuum (Fin (Fintype.card W))) (handoffResidual s)) := by
    rw [← input,prepared,← linearRun_apply,map_smul,linearRun_apply]
    change γ • relabel s.handoffLayout (run (s.handoff (numbered m)) (s.prepared (relabel e ψ))) = _
    rw [s.handoff_factorization]
    change γ • tensor (run (numbered q) (run (numbered m) (run (numbered p) (relabel e ψ)))) _ = _
    rw [ren,ren,ren]
  have rel (χ : Ket (W ⊕ s.Scratch)) : relabel f.symm (relabel f χ) = χ := by
    funext x
    apply congrArg χ
    funext w
    simp [Function.comp_def]
  have back (χ : Ket s.Physical) : relabel f (relabel f.symm χ) = χ := by
    funext x
    apply congrArg χ
    funext w
    simp [Function.comp_def]
  change relabel (f.trans (s.handoffLayout.trans g))
    (run ((s.handoff (numbered m)).map (Layer.rename f.symm.toEmbedding)) (tensor ψ η)) = _
  rw [← rel (tensor ψ η),rename_run]
  change relabel g (relabel s.handoffLayout (relabel f
    (relabel f.symm (run (s.handoff (numbered m)) (relabel f (tensor ψ η)))))) = _
  rw [back,show relabel f (tensor ψ η) = tensor (relabel e ψ) η from renamed_input ψ η,action]
  have zero : relabel e.symm (vacuum (Fin (Fintype.card W))) = vacuum W := by
    classical
    funext w
    have h : w ∘ e.symm = (fun _ => false) ↔ w = fun _ => false := by
      constructor
      · intro h; funext i
        simpa only [Function.comp_apply,Equiv.symm_apply_apply] using congrFun h (e i)
      · rintro rfl; rfl
    simp [relabel,vacuum,basis,h]
  change γ • tensor (relabel e.symm (relabel e (run q (run m (run p ψ)))))
    (tensor (relabel e.symm (vacuum (Fin (Fintype.card W)))) (handoffResidual s)) = _
  rw [zero]
  congr 2
  funext v
  apply congrArg (run q (run m (run p ψ)))
  funext w
  simp [Function.comp_def]

end Named

section Selective

variable {W L R K : Type}

private theorem vacuum_relabel {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) :
    relabel e (vacuum A) = vacuum B := by
  classical
  funext x
  have h : x ∘ e = (fun _ => false) ↔ x = fun _ => false := by
    constructor
    · intro hz; funext i
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using congrFun hz (e.symm i)
    · rintro rfl; rfl
  simp [relabel,vacuum,basis,h]

private theorem vacuum_product (A B : Type) [Fintype A] [Fintype B] :
    vacuum (A ⊕ B) = tensor (vacuum A) (vacuum B) := by
  rw [vacuum,vacuum,vacuum,← tensor_basis]
  congr 1
  funext w
  cases w <;> rfl

/-- The old logical register is the destination. The relocated resource
wires and all records are separate tensor factors. -/
def selectiveSplit (L R K : Type) : (L ⊕ R) ⊕ ((L ⊕ R) ⊕ K) ≃
    (L ⊕ L) ⊕ ((R ⊕ R) ⊕ K) where
  toFun
    | .inl (.inl l) => .inl (.inr l)
    | .inl (.inr r) => .inr (.inl (.inl r))
    | .inr (.inl (.inl l)) => .inl (.inl l)
    | .inr (.inl (.inr r)) => .inr (.inl (.inr r))
    | .inr (.inr k) => .inr (.inr k)
  invFun
    | .inl (.inl l) => .inr (.inl (.inl l))
    | .inl (.inr l) => .inl (.inl l)
    | .inr (.inl (.inl r)) => .inl (.inr r)
    | .inr (.inl (.inr r)) => .inr (.inl (.inr r))
    | .inr (.inr k) => .inr (.inr k)
  left_inv := by rintro ((l|r)|((l|r)|k)) <;> rfl
  right_inv := by rintro ((l|l)|((r|r)|k)) <;> rfl

def selectiveLayout (e : W ≃ L ⊕ R) : W ⊕ (W ⊕ K) ≃ (L ⊕ L) ⊕ ((R ⊕ R) ⊕ K) :=
  (Equiv.sumCongr e (Equiv.sumCongr e (Equiv.refl K))).trans (selectiveSplit L R K)

private theorem selective_tensor (e : W ≃ L ⊕ R)
    (newData oldData : Ket L) (newR oldR : Ket R) (extra : Ket K) :
    relabel (selectiveLayout e)
      (tensor (relabel e.symm (tensor newData newR)) (tensor (relabel e.symm (tensor oldData oldR)) extra)) =
      tensor (tensor oldData newData) (tensor (tensor newR oldR) extra) := by
  rw [selectiveLayout,relabel_trans]
  change relabel (selectiveSplit L R K)
    (tensor (relabel e (relabel e.symm (tensor newData newR)))
      (tensor (relabel e (relabel e.symm (tensor oldData oldR))) extra)) = _
  rw [relabel_cancel,relabel_cancel]
  funext x
  let a := newData (x ∘ Sum.inl ∘ Sum.inr)
  let b := newR (x ∘ Sum.inr ∘ Sum.inl ∘ Sum.inl)
  let c := oldData (x ∘ Sum.inl ∘ Sum.inl)
  let d := oldR (x ∘ Sum.inr ∘ Sum.inl ∘ Sum.inr)
  let z := extra (x ∘ Sum.inr ∘ Sum.inr)
  change (a*b)*((c*d)*z) = (c*a)*((b*d)*z)
  ring

variable [Fintype W] [Fintype L] [Fintype R] [Fintype K]
variable [DecidableEq W] [DecidableEq L] [DecidableEq R] [DecidableEq K]

/-- The two active copy layers of a swap suffice for a known-zero
destination. -/
def returnIntoZero (L : Type) [Fintype L] [DecidableEq L] : Program (L ⊕ L) :=
  Reversible.swapRegisters.drop 1

theorem return_into_zero_depth : depth (returnIntoZero L) = 2 := rfl

private theorem zero_copy (ψ : Ket L) :
    run [Scatter.layer (some : L → Option L)] (tensor (vacuum L) ψ) = tensor (vacuum L) ψ := by
  classical
  funext x
  rw [run_singleton, Scatter.layer_act]
  by_cases h : (x ∘ Sum.inl) = fun _ => false
  · have hx : Scatter.copyWord (some : L → Option L) x = x := by
      funext j
      cases j with
      | inl i => rfl
      | inr i =>
        have hi : x (.inl i) = false := congrFun h i
        simp [Scatter.copyWord, hi]
    rw [hx]
  · simp [tensor, vacuum, basis, Scatter.copyWord, Function.comp_def] at h ⊢
    simp [h]

theorem return_into_zero_exact (ψ : Ket L) :
    run (returnIntoZero L) (tensor (vacuum L) ψ) = tensor ψ (vacuum L) := by
  have swap : Reversible.swapRegisters (A := L) =
      [Scatter.layer (some : L → Option L)] ++ returnIntoZero L := rfl
  have body := funext (Reversible.swap_action (tensor (vacuum L) ψ))
  conv_lhs => rw [← zero_copy ψ, ← run_append, ← swap]
  rw [body]
  funext x
  exact mul_comm ..

/-- Return just the original logical subregister while clearing the
relocated resource and the records. The old resource register stays idle. -/
def selectiveReturn (e : W ≃ L ⊕ R) (unprep : Program R) (retire : Program K) :
    Program (W ⊕ (W ⊕ K)) :=
  ScheduleGlues.overlap (selectiveLayout e) (returnIntoZero L) (parallel (parallel unprep []) retire)

omit [Fintype W] [Fintype R] [Fintype K] in
theorem selective_return_depth (e : W ≃ L ⊕ R) (unprep : Program R) (retire : Program K) :
    depth (selectiveReturn e unprep retire) = max 2 (max (depth unprep) (depth retire)) := by
  rw [selectiveReturn,ScheduleGlues.overlap_depth,parallel_depth,parallel_depth,return_into_zero_depth]
  simp [depth]

theorem selective_return_exact (e : W ≃ L ⊕ R) (unprep : Program R) (retire : Program K)
    (ψ : Ket L) (resource : Ket R) (records : Ket K)
    (clearResource : run unprep resource = vacuum R) (clearRecords : run retire records = vacuum K) :
    run (selectiveReturn e unprep retire)
      (tensor (relabel e.symm (tensor ψ resource)) (tensor (vacuum W) records)) =
      tensor (vacuum W) (tensor (relabel e.symm (tensor ψ (vacuum R))) (vacuum K)) := by
  have zero : relabel e.symm (tensor (vacuum L) (vacuum R)) = vacuum W := by
    rw [← vacuum_product,vacuum_relabel]
  have move := ScheduleGlues.overlap_exact (selectiveLayout (K := K) e) (returnIntoZero L)
    (parallel (parallel unprep []) retire) (tensor (vacuum L) ψ) (tensor (tensor resource (vacuum R)) records)
  rw [return_into_zero_exact,parallel_run,parallel_run,run_nil,clearResource,clearRecords] at move
  rw [← selective_tensor e ψ (vacuum L) resource (vacuum R) records, zero, relabel_cancel_back] at move
  rw [← selective_tensor e (vacuum L) ψ (vacuum R) (vacuum R) (vacuum K), zero, relabel_cancel_back] at move
  exact move

end Selective

end

end DepthReduction.Efficient.Relay

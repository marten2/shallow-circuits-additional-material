module

public import DepthReduction.FlagEncoding
public import DepthReduction.PaperRestoration

/-! # Clean restoration from a joint flagged dilation

A single record ket must work for every input to the joint flag and data
program. Both sector actions then follow from the native source encoding.
-/

@[expose] public section

namespace DepthReduction.Paper.Restoration
open Circuit NativeBank
variable {L F R : Type} [DecidableEq L] [DecidableEq F] [DecidableEq R]
variable [Fintype L] [Fintype F] [Fintype R]

def rearrange (W : Program ((L ⊕ Flags F) ⊕ R)) : Program (Wires L F R) :=
  W.map (Layer.rename (Equiv.sumAssoc L (Flags F) R).toEmbedding)

omit [DecidableEq L] [DecidableEq F] [DecidableEq R] [Fintype L] [Fintype F] [Fintype R] in
theorem tensor_sector (b : Bool) (ψ : Ket L) (η : Ket R) :
    relabel (Equiv.sumAssoc L (Flags F) R) (tensor (tensor ψ (basis (fun _ => b))) η) =
      sector b ψ η := by
  funext x
  change (_ * _) * _ = _ * (_ * _)
  exact mul_assoc ..

/-- The exact dirty specification on joint inputs, including inputs in a
superposition over different flag patterns. -/
def Dilation (W : Program ((L ⊕ Flags F) ⊕ R)) (label : L → Flags F)
    (p : Program L) (η : Ket R) : Prop :=
  ∀ φ, run W (cleanInput φ) = tensor (FlagEncoding.action label p φ) η

private noncomputable def attachState {I J : Type} (η : Ket J) : Ket I →ₗ[ℂ] Ket (I ⊕ J) where
  toFun φ := tensor φ η
  map_add' ψ φ := by funext x; exact add_mul ..
  map_smul' z ψ := by funext x; exact mul_assoc ..

private noncomputable def projectZero {I J : Type} : Ket (I ⊕ J) →ₗ[ℂ] Ket I where
  toFun φ x := φ (Sum.elim x fun _ => false)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def flaggedMap (label : L → Flags F) (p : Program L) :
    Ket (L ⊕ Flags F) →ₗ[ℂ] Ket (L ⊕ Flags F) :=
  projectZero.comp ((linearRun (FlagEncoding.compile label p)).comp (attachState (basis fun _ => false)))

private theorem flaggedMap_apply (label : L → Flags F) (p : Program L) (φ : Ket (L ⊕ Flags F)) :
    flaggedMap label p φ = FlagEncoding.action label p φ := by
  change projectZero (linearRun _ (tensor φ _)) = _
  rw [linearRun_apply,← clean_tensor,FlagEncoding.compile_exact]
  funext x
  change cleanInput _ (Sum.elim x fun _ => false) = _
  simp [cleanInput,Function.comp_def]

/-- Basis-state transcripts suffice. The record ket is shared by all data words
and flag patterns, so linear extension also preserves their relative phases. -/
theorem Dilation.of_basis {W : Program ((L ⊕ Flags F) ⊕ R)} {label : L → Flags F}
    {p : Program L} {η : Ket R}
    (entries : ∀ (x : L → Bool) (b : Flags F → Bool),
      run W (cleanInput (tensor (basis x) (basis b))) =
        tensor (tensor (run (p.map (FlagEncoding.selected (b ∘ label))) (basis x)) (basis b)) η) :
    Dilation W label p η := by
  classical
  let left := (linearRun W).comp (attachState (basis fun _ => false))
  let right := (attachState η).comp (flaggedMap label p)
  have lφ (φ) : left φ = run W (cleanInput φ) := by
    change linearRun W (tensor φ _) = _
    rw [linearRun_apply,← clean_tensor]
  have rφ (φ) : right φ = tensor (FlagEncoding.action label p φ) η := by
    change tensor (flaggedMap label p φ) η = _
    rw [flaggedMap_apply]
  have equal (x : L ⊕ Flags F → Bool) : left (basis x) = right (basis x) := by
    let data := x ∘ Sum.inl
    let flags := x ∘ Sum.inr
    have split : basis x = tensor (basis data) (basis flags) := by
      rw [← tensor_basis]
      congr 1
      funext i
      cases i <;> rfl
    rw [lφ,rφ,split,FlagEncoding.action_sector]
    exact entries data flags
  intro φ
  have expand : φ = ∑ x, φ x • basis x := by
    funext y; simp [basis, Finset.sum_apply,mul_ite]
  rw [← lφ,← rφ,expand,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul,map_smul,equal]

theorem Dilation.on_sector {W : Program ((L ⊕ Flags F) ⊕ R)} {label : L → Flags F}
    {p : Program L} {η : Ket R} (h : Dilation W label p η) (b : Bool) (ψ : Ket L) :
    run (rearrange W) (sector b ψ (basis fun _ => false)) =
      sector b (run (p.map (FlagEncoding.selected (fun _ => b))) ψ) η := by
  rw [← tensor_sector,rearrange,rename_run,← clean_tensor,h,FlagEncoding.action_sector,tensor_sector]
  rfl

omit [Fintype L] in
private theorem source_one (p : Program L) :
    p.map (FlagEncoding.selected (fun _ => true)) = p := by
  simp only [show FlagEncoding.selected (A := L) (fun _ => true) = id from funext FlagEncoding.all_one,List.map_id_fun,id_eq]

/-- The zero-sector boundary consists of the original clock layers with
all T gates removed. -/
def cliffordPart (p : Program L) : Program L := p.map (FlagEncoding.selected (fun _ => false))

/-- A source-level exact clean program once a single dirty implementation of the
flagged source has been constructed. The inverse and the flag turns are native. -/
theorem Dilation.clean {W : Program ((L ⊕ Flags F) ⊕ R)} {label : L → Flags F}
    {p : Program L} {η : Ket R} (h : Dilation W label p η) (C : Program L)
    (boundary : ∀ ψ, run C ψ = run (cliffordPart p) ψ) :
    Clean (restore (rearrange W) C) (run p) := by
  apply restore_clean _ _ _ η
  · intro ψ
    simpa only [source_one] using h.on_sector true ψ
  · intro ψ
    rw [boundary]
    exact h.on_sector false ψ

section ExteriorWorkspace
variable {A : Type} [DecidableEq A] [Fintype A]

/-- Exchange the two work registers while retaining the logical register. -/
def exchange (L J A : Type) : ((L ⊕ J) ⊕ A) ≃ ((L ⊕ A) ⊕ J) :=
  ((Equiv.sumAssoc L J A).trans (Equiv.sumCongr (Equiv.refl L) (Equiv.sumComm J A))).trans
    (Equiv.sumAssoc L A J).symm

/-- Reserve disjoint native workspace for the supplied exterior circuit. -/
def reserve (w : Program (Wires L F R)) : Program (Wires (L ⊕ A) F R) :=
  (parallel w ([] : Program A)).map (Layer.rename (exchange _ _ _).toEmbedding)

omit [DecidableEq L] [DecidableEq F] [DecidableEq R] [DecidableEq A] [Fintype L] [Fintype F] [Fintype R] in
private theorem exchange_sector (b : Bool) (ψ : Ket L) (η : Ket R) :
    relabel (exchange _ _ A) (tensor (sector (F := F) b ψ η) (basis fun _ => false)) =
      sector b (cleanInput ψ) η := by
  rw [clean_tensor]
  funext x
  change (_ * _) * _ = (_ * _) * _
  rw [mul_right_comm]
  rfl

omit [Fintype L] [Fintype F] [Fintype R] in
theorem reserve_sector (w : Program (Wires L F R)) (b : Bool) (ψ φ : Ket L) (η : Ket R)
    (h : run w (sector b ψ (basis fun _ => false)) = sector b φ η) :
    run (reserve (A := A) w) (sector b (cleanInput ψ) (basis fun _ => false)) =
      sector b (cleanInput φ) η := by
  rw [← exchange_sector,reserve,rename_run,parallel_run,h,run_nil,exchange_sector]

/-- The returned circuit has all workspace, including the boundary compiler's
private ancillas, in the auxiliary summand of its physical register. -/
noncomputable def withBoundary (W : Program ((L ⊕ Flags F) ⊕ R)) (C : Program (L ⊕ A)) :
    Program (L ⊕ (A ⊕ (Flags F ⊕ R))) :=
  (restore (reserve (rearrange W)) C).map (Layer.rename (Equiv.sumAssoc L A _).toEmbedding)

omit [DecidableEq L] [DecidableEq F] [DecidableEq R] [Fintype L] [Fintype F] [Fintype R] in
private theorem sector_smul (b : Bool) (z : ℂ) (ψ : Ket L) (η : Ket R) :
    sector (F := F) b (z • ψ) η = z • sector b ψ η := by
  funext x
  simp only [sector,tensor,Pi.smul_apply,smul_eq_mul,mul_assoc]

/-- The exterior Clifford may have a separate clean implementation, including
a global phase. No assumption on its action on nonzero workspace is needed. -/
theorem Dilation.clean_with_work {W : Program ((L ⊕ Flags F) ⊕ R)} {label : L → Flags F}
    {p : Program L} {η : Ket R} (h : Dilation W label p η) (C : Program (L ⊕ A))
    (boundary : Clean C (run (cliffordPart p))) :
    Clean (withBoundary W C) (run p) := by
  obtain ⟨z,hz,act⟩ := boundary
  refine ⟨z,hz,?_⟩
  intro ψ
  let w := reserve (A := A) (rearrange W)
  have one : run w (sector true (cleanInput ψ) (basis fun _ => false)) =
      sector true (cleanInput (run p ψ)) η :=
    reserve_sector _ _ _ _ _ (by simpa only [source_one] using h.on_sector true ψ)
  have zero := reserve_sector (A := A) (rearrange W) _ _ _ _ (h.on_sector false (run p ψ))
  change run w (sector false (cleanInput (run p ψ)) (basis fun _ => false)) =
      sector false (cleanInput (run (cliffordPart p) (run p ψ))) η at zero
  have turn : run (parallel C (parallel toggleFlags ([] : Program R))) (sector true (cleanInput (run p ψ)) η) =
      z • sector (F := F) false (cleanInput (run (cliffordPart p) (run p ψ))) η := by
    rw [sector,parallel_run,parallel_run,run_nil,toggleFlags_uniform,act,← sector_smul]
    rfl
  have core : run (restore w C) (cleanInput (cleanInput ψ)) = z • cleanInput (cleanInput (run p ψ)) := by
    rw [← zero_sector (F := F) (cleanInput ψ),restore]
    simp only [run_append,toggle_sector,Bool.not_false,one,turn]
    rw [← zero,← linearRun_apply, map_smul,linearRun_apply, Inverse.cancel,zero_sector]
  rw [withBoundary,← nested_input (A := A) ψ,rename_run,core]
  rw [← nested_input (A := A) (run p ψ)]
  rfl

omit [Fintype A] [Fintype L] [Fintype R] in
theorem withBoundary_depth (W : Program ((L ⊕ Flags F) ⊕ R)) (C : Program (L ⊕ A)) :
    depth (withBoundary W C) = 6 + 5*depth W + max (depth C) 6 := by
  simp only [withBoundary,depth,List.length_map]
  change depth (restore (reserve (rearrange W)) C) = _
  rw [restore_depth]
  have hw : depth (reserve (A := A) (rearrange W)) = depth W := by
    simpa only [reserve,depth,List.length_map, List.length_nil,Nat.max_zero,rearrange] using
      parallel_depth (rearrange W) ([] : Program A)
  rw [hw]
  rfl

omit [Fintype L] [Fintype F] [Fintype R] [Fintype A] in
theorem reserve_append (w v : Program (Wires L F R)) :
    reserve (A := A) (w ++ v) = reserve w ++ reserve v := by
  have pad (u : Program (Wires L F R)) :
      parallel u ([] : Program A) = u.map (parallelLayer · idle) := by cases u <;> rfl
  simp only [reserve,pad,List.map_append]

/-- Restoration in which a supplied program undoes the dilation on clean inputs. -/
noncomputable def withInverse (W V : Program ((L ⊕ Flags F) ⊕ R)) (C : Program (L ⊕ A)) :
    Program (L ⊕ (A ⊕ (Flags F ⊕ R))) :=
  (restoreWith (reserve (rearrange W)) (reserve (rearrange V)) C).map
    (Layer.rename (Equiv.sumAssoc L A _).toEmbedding)

/-- Only the action of the undoing program after the dilation of a clean
input is used. It may be shallower than the gate-by-gate inverse. -/
theorem Dilation.clean_with_inverse {W V : Program ((L ⊕ Flags F) ⊕ R)} {label : L → Flags F}
    {p : Program L} {η : Ket R} (h : Dilation W label p η)
    (undo : ∀ φ, run V (run W (cleanInput φ)) = cleanInput φ) (C : Program (L ⊕ A))
    (boundary : Clean C (run (cliffordPart p))) :
    Clean (withInverse W V C) (run p) := by
  obtain ⟨z,hz,act⟩ := boundary
  refine ⟨z,hz,?_⟩
  intro ψ
  let w := reserve (A := A) (rearrange W)
  let v := reserve (A := A) (rearrange V)
  have one : run w (sector true (cleanInput ψ) (basis fun _ => false)) =
      sector true (cleanInput (run p ψ)) η :=
    reserve_sector _ _ _ _ _ (by simpa only [source_one] using h.on_sector true ψ)
  have zero := reserve_sector (A := A) (rearrange W) _ _ _ _ (h.on_sector false (run p ψ))
  change run w (sector false (cleanInput (run p ψ)) (basis fun _ => false)) =
      sector false (cleanInput (run (cliffordPart p) (run p ψ))) η at zero
  have both : run (rearrange (W ++ V)) (sector false (run p ψ) (basis fun _ => false)) =
      sector (F := F) false (run p ψ) (basis fun _ => false) := by
    rw [← tensor_sector,rearrange,rename_run,← clean_tensor,run_append,undo]
  have back : run v (run w (sector false (cleanInput (run p ψ)) (basis fun _ => false))) =
      sector (F := F) false (cleanInput (run p ψ)) (basis fun _ => false) := by
    have joined := reserve_sector (A := A) (rearrange (W ++ V)) _ _ _ _ both
    have split : rearrange (W ++ V) = rearrange W ++ rearrange V := List.map_append
    rw [split,reserve_append,run_append] at joined
    exact joined
  have turn : run (parallel C (parallel toggleFlags ([] : Program R))) (sector true (cleanInput (run p ψ)) η) =
      z • sector (F := F) false (cleanInput (run (cliffordPart p) (run p ψ))) η := by
    rw [sector,parallel_run,parallel_run,run_nil,toggleFlags_uniform,act,← sector_smul]
    rfl
  have core : run (restoreWith w v C) (cleanInput (cleanInput ψ)) = z • cleanInput (cleanInput (run p ψ)) := by
    rw [← zero_sector (F := F) (cleanInput ψ),restoreWith]
    simp only [run_append,toggle_sector,Bool.not_false,one,turn]
    rw [← zero,← linearRun_apply, map_smul,linearRun_apply,back,zero_sector]
  rw [withInverse,← nested_input (A := A) ψ,rename_run,core]
  rw [← nested_input (A := A) (run p ψ)]
  rfl

omit [Fintype A] [Fintype L] [Fintype R] in
theorem withInverse_depth (W V : Program ((L ⊕ Flags F) ⊕ R)) (C : Program (L ⊕ A)) :
    depth (withInverse W V C) = 6 + depth W + max (depth C) 6 + depth V := by
  simp only [withInverse,depth,List.length_map]
  change depth (restoreWith (reserve (rearrange W)) (reserve (rearrange V)) C) = _
  rw [restoreWith_depth]
  have hw (U : Program ((L ⊕ Flags F) ⊕ R)) : depth (reserve (A := A) (rearrange U)) = depth U := by
    simpa only [reserve,depth,List.length_map, List.length_nil,Nat.max_zero,rearrange] using
      parallel_depth (rearrange U) ([] : Program A)
  rw [hw,hw]
  rfl

end ExteriorWorkspace
end DepthReduction.Paper.Restoration

module

public import DepthReduction.SeedScheduled
public import DepthReduction.HiddenCuts

/-! # Embedding the spatial seed into the retained active-chain model

The complement of the emitted bank support retains every logical and fresh
qubit. Scheduled Hadamards on the complement can be moved into the exit
Clifford, even when the input is entangled across the two registers.
-/

@[expose] public section
namespace DepthReduction.Seed.Native.Spatial
open Circuit NativeBank TerminalChain CutKernel Paper.Composition
noncomputable section
variable (p : Program (Fin n))

def activePort : (chain p).Register ↪ Physical n p.length := (active p).trans Function.Embedding.inr

abbrev Inactive := {w : Physical n p.length // w ∉ Set.range (activePort p)}

def inactiveReg : Paper.Composition.Register := ⟨Inactive p,Fintype.ofFinite _,Classical.decEq _⟩

def roundState : RoundState := ⟨chain p,inactiveReg p⟩

def split : (roundState p).old.Wire ≃ Physical n p.length := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective _ (activePort p).injective) (Equiv.refl _)).trans (Equiv.sumCompl _)

@[simp] theorem split_active (a : (chain p).Register) : split p (.inl a) = .inr (active p a) := rfl
@[simp] theorem split_spectator (w : Inactive p) : split p (.inr w) = w.val := rfl

def missing (j : ℕ) (w : (inactiveReg p).Wire) := decide (transition p w.val = some j)

theorem missing_unique (w : (inactiveReg p).Wire) (i j : ℕ) (hi : missing p i w) (hj : missing p j w) : i = j :=
  Option.some.inj ((of_decide_eq_true hi).symm.trans (of_decide_eq_true hj))

private abbrev chosen {W : Type} [Fintype W] (c : W → Bool) :=
  (Finset.univ.filter fun w => c w).toList

private theorem sweep_H_basis {W : Type} [Fintype W] [DecidableEq W] (qs : List W) (h : qs.Nodup) (x : Bits W) :
    sweep (qs.map Gate.H) (basis x) = entries qs.toFinset x := by
  have base : entries ∅ x = basis x := by
    funext y
    simp [entries,basis,Finset.prod_ite_zero,funext_iff]
  have h := on_cuts ∅ qs h (by simp) (fun _ => 1) x
  simpa only [one_mul,Finset.empty_union,base] using h

private theorem same_H {W : Type} [Fintype W] [DecidableEq W] (a b : Circuit.Layer W) (u v : List W)
    (ha : a.gates = u.map Gate.H) (hb : b.gates = v.map Gate.H) (eq : u.toFinset = v.toFinset) (ψ : Ket W) :
    run [a] ψ = run [b] ψ := by
  have nd (l : Circuit.Layer W) (qs : List W) (h : l.gates = qs.map Gate.H) : qs.Nodup := by
    have pair := l.disjoint
    rw [h,List.pairwise_map] at pair
    exact pair.imp (by intro i j h; simpa [Gate.support] using h)
  classical
  have expand : ψ = ∑ x, ψ x • basis x := by funext y; simp [Finset.sum_apply,basis,mul_ite]
  rw [←linearRun_apply,←linearRun_apply,expand,map_sum,map_sum]
  apply Finset.sum_congr rfl; intro x _
  simp only [map_smul,linearRun_apply,run_singleton,ha,hb,sweep_H_basis u (nd a u ha),
    sweep_H_basis v (nd b v hb),eq]

theorem boundary_split {I J W : Type} [DecidableEq I] [DecidableEq J] [DecidableEq W]
    [Fintype I] [Fintype J] [Fintype W] (e : I ⊕ J ≃ W)
    (c : W → Bool) (a : I → Bool) (b : J → Bool)
    (left : ∀ i, c (e (.inl i)) = a i) (right : ∀ j, c (e (.inr j)) = b j) (ψ : Ket W) :
    run [boundary c] ψ =
    run [(parallelLayer (boundary a) (boundary b)).rename e.toEmbedding] ψ := by
  let u := (chosen a).map (fun i => e (.inl i)) ++ (chosen b).map (fun j => e (.inr j))
  apply same_H _ _ (chosen c) u rfl
  · simp [u,parallelLayer,Layer.rename,boundary,chosen,List.map_map,Function.comp_def,Gate.rename]
  · ext q
    obtain ⟨i,rfl⟩ := e.surjective q
    rcases i with i|j <;> simp [u,chosen,left,right]

private def activeSteps (j : ℕ) (bs : List {b // b ∈ (chain p).banks}) :=
  (bs.zipIdx j).map fun (b,i) => (⟨(chain p).restrictBank b,boundary fun w => Seed.cut (i+1) w.val⟩ :
    Step (chain p).Register)

private theorem scheduled_eq (j : ℕ) (bs : List {b // b ∈ (chain p).banks}) (φ : Ket (roundState p).old.Wire) :
    execute ((schedule (transition p) j (bs.map (liftBank p))).map Tick.step) (relabel (split p) φ) =
      relabel (split p) (execute (HiddenCuts.scheduled (inactiveReg p) (missing p) j (activeSteps p j bs)) φ) := by
  induction bs generalizing j φ with
  | nil => rfl
  | cons b bs ih =>
    let a : Step (chain p).Register := ⟨(chain p).restrictBank b,boundary (fun w => Seed.cut (j+1) w.val)⟩
    let st : Step (roundState p).old.Wire := ⟨(retain (inactiveReg p) a).bank,parallelLayer a.boundary (boundary (missing p j))⟩
    let t : Tick (Physical n p.length) := ⟨liftBank p b,crossing (transition p) j⟩
    have head : action t.step (relabel (split p) φ) = relabel (split p) (action st φ) := by
      rw [←rename_step_action]
      have bank : t.bank = (renameStep (split p) st).bank := by
        change ((chain p).restrictBank b).map (List.map (fun w => Sum.inr (active p w))) =
          (((chain p).restrictBank b).map (List.map Sum.inl)).map (List.map (split p))
        have maps {I J K : Type} (f : I → J) (g : J → K) (xs : List (List I)) :
            xs.map (List.map (fun i => g (f i))) = (xs.map (List.map f)).map (List.map g) := by
          simp [List.map_map,Function.comp_def]
        exact maps (Sum.inl : (chain p).Register → (roundState p).old.Wire) (split p) _
      change run [boundary (fun q => decide (q ∈ crossing (transition p) j))] (NativeBank.action t.bank _) = _
      rw [bank]
      apply boundary_split
      · intro i
        have h := physicalCut_active p (j+1) i
        change decide ((Sum.inr (active p i)) ∈ crossing (transition p) j) = Seed.cut (j+1) i.val
        exact Bool.eq_iff_iff.mpr (by simp [crossing,transition_at,h])
      · intro q
        change decide (q.val ∈ crossing (transition p) j) = missing p j q
        simp [crossing,missing]
    change execute _ (action t.step (relabel (split p) φ)) = relabel (split p) (execute _ (action st φ))
    rw [head]
    exact ih (j+1) (action st φ)

/-- A single Clifford layer restores all physical cuts absent from the emitted support. -/
def hidden : Program (roundState p).old.Wire :=
  parallel ([] : Program (chain p).Register)
    [HiddenCuts.collect (missing p) (missing_unique p) 0 (chain p).steps.length]

theorem hidden_clifford : CliffordProgram (hidden p) := by
  intro l hl g hg
  have : l = parallelLayer (idle : Circuit.Layer (chain p).Register)
      (HiddenCuts.collect (missing p) (missing_unique p) 0 (chain p).steps.length) := List.mem_singleton.mp hl
  subst l
  simp only [parallelLayer,idle,Layer.rename,List.map_nil,List.nil_append] at hg
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
  obtain ⟨w,rfl⟩ := HiddenCuts.only_H (missing p) (missing_unique p) 0 (chain p).steps.length hu
  rfl

theorem execute_retained (ψ : Ket (roundState p).old.Wire) :
    execute (scheduledSteps p) (relabel (split p) ψ) =
      relabel (split p) (run (hidden p) (execute (roundState p).steps ψ)) := by
  have h := scheduled_eq p 0 (chain p).banks.attach ψ
  refine h.trans (congrArg (relabel (split p)) ?_)
  exact HiddenCuts.hoist (inactiveReg p) (missing p) (missing_unique p) 0 (chain p).steps ψ

private theorem back {I J : Type} (e : I ≃ J) (φ : Ket I) : relabel e.symm (relabel e φ) = φ := by
  funext x; apply congrArg φ; funext i; simp [Function.comp_def]

def source : Active := ⟨⟨Fin n,inferInstance,inferInstance⟩,run p⟩

/-- The physical spatial seed identity with its common transcript, before
the finite active/spectator relabeling. -/
def Contracts (record : Ket (Fresh n p.length)) : Prop :=
  ∀ ψ, run (exitProgram p) (execute (scheduledSteps p) (run (entrance p) (tensor ψ (resource p)))) =
    tensor (run p ψ) record

/-- A spatial contraction supplies the actual first pass of the pairing
recursion, with the missing physical readouts in the exit Clifford. -/
def pass (record : Ket (Fresh n p.length)) (h : Contracts p record) : Paper.Composition.Pass (source p) (roundState p).model where
  resource := ⟨Fresh n p.length,inferInstance,inferInstance⟩
  layout := (split p).symm
  prep := prepareAll p
  before := (entrance p).map (Circuit.Layer.rename (split p).symm.toEmbedding)
  after := hidden p ++ (exitProgram p).map (Circuit.Layer.rename (split p).symm.toEmbedding)
  transcript := record
  correct ψ := by
    change run (hidden p ++ (exitProgram p).map (Circuit.Layer.rename (split p).symm.toEmbedding))
      (execute (roundState p).steps (run ((entrance p).map (Circuit.Layer.rename (split p).symm.toEmbedding))
        (relabel (split p).symm (tensor ψ (run (prepareAll p) (basis fun _ => false)))))) =
      relabel (split p).symm (tensor (run p ψ) record)
    rw [run_append,rename_run,prepareAll_exact]
    let u := run (entrance p) (tensor ψ (resource p))
    have named := execute_retained p (relabel (split p).symm u)
    have undo : relabel (split p) (relabel (split p).symm u) = u := back (split p).symm u
    rw [undo] at named
    have hoist := congrArg (relabel (split p).symm) named.symm
    rw [back] at hoist
    change run ((exitProgram p).map (Circuit.Layer.rename (split p).symm.toEmbedding))
      (run (hidden p) (execute (roundState p).steps (relabel (split p).symm u))) = _
    rw [hoist,rename_run]
    exact congrArg (relabel (split p).symm) (h ψ)

theorem pass_cliffords (record) (h : Contracts p record) : (pass p record h).cliffords :=
  ⟨(entrance_clifford p).rename _,(hidden_clifford p).append ((exit_clifford p).rename _)⟩

theorem pass_depth (record) (h : Contracts p record) : depth (pass p record h).prep ≤ 7 := (resources p).1

end
end DepthReduction.Seed.Native.Spatial

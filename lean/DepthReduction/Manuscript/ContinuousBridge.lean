module

public import DepthReduction.Manuscript.PartitionedConsequences

/-! # Exact interpretation of native and single-qubit clocks -/

@[expose] public section

namespace DepthReduction.Manuscript

open Circuit Exact
open ObliviousAA (RegisterKet)
open Paper.Composition (Register)

noncomputable section

variable {R W : Type} [Fintype R] [DecidableEq R] [Fintype W] [DecidableEq W]

/-- A single-qubit gate on a named wire with the remaining wires idle. -/
def singleClock (e : Fin 1 ⊕ R ≃ W) (U : LocalUnitary 1) :
    PartitionedLayer W where
  singles := 1
  unitary := fun _ => U
  nativeWires := ⟨R,inferInstance,inferInstance⟩
  native := []
  nativeDepth := by simp [depth]
  layout := ((Equiv.sumCongr (Equiv.sumEmpty (Fin 1) Empty) (Equiv.refl R))).trans e

private theorem leftLift_slice {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (T : RegisterKet A →L[ℂ] RegisterKet A) (ψ : RegisterKet (A ⊕ B)) (x : A ⊕ B → Bool) :
    (leftLift T ψ).ofLp x = (T (WithLp.toLp 2 (fun a => ψ.ofLp (Sum.elim a (x ∘ Sum.inr))))).ofLp
      (x ∘ Sum.inl) := by
  let e := Equiv.sumComm A B
  let z := x ∘ e.symm
  let χ := wireIsometry e ψ
  have act := congrFun (congrArg (fun y : RegisterKet A => y.ofLp)
    (rightLift_slice T χ (z ∘ Sum.inl))) (z ∘ Sum.inr)
  have he : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by
    funext j
    cases j <;> rfl
  change (rightLift T χ).ofLp (Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr)) = _ at act
  rw [he] at act
  change (rightLift T χ).ofLp z = _
  rw [act]
  have eq : rightSlice χ (z ∘ Sum.inl) =
      WithLp.toLp 2 (fun a => ψ.ofLp (Sum.elim a (x ∘ Sum.inr))) := by
    ext a
    change ψ.ofLp (Sum.elim (z ∘ Sum.inl) a ∘ e) = _
    apply congrArg ψ.ofLp
    funext j
    cases j <;> rfl
  rw [eq]
  rfl

private theorem left_tensor_id {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (T : RegisterKet A →ₗᵢ[ℂ] RegisterKet A) (Q : RegisterKet B →ₗᵢ[ℂ] RegisterKet B)
    (h : ∀ x, Q x = x) :
    (tensorIso T Q).toContinuousLinearMap = leftLift T.toContinuousLinearMap := by
  apply ext_tensor
  intro a b
  rw [tensorIso_clm,tensorOp_tensor,leftLift_tensor]
  change tensorKet (T a) (Q b) = tensorKet (T a) b
  rw [h]

private theorem native_nil_apply {A : Type} [Fintype A] [DecidableEq A] (x : RegisterKet A) :
    nativeIsometry ([] : Program A) x = x := by
  ext v
  rw [nativeIsometry_apply,run_nil]

/-- The selected wire may be entangled with the complement. This
interpretation acts on its two-dimensional slice with all other bits fixed. -/
theorem singleClock_ideal (e : Fin 1 ⊕ R ≃ W) (U : LocalUnitary 1)
    (ψ : RegisterKet W) :
    ((singleClock e U).ideal ψ).ofLp =
      (CGate.local 1 (Function.Embedding.inl.trans e.toEmbedding) U).act ψ.ofLp := by
  funext x
  let f := (Equiv.sumCongr (Equiv.sumEmpty (Fin 1) Empty) (Equiv.refl R)).trans e
  let χ := wireIsometry f.symm ψ
  let a := U.toLinearIsometry
  let b : RegisterKet Empty →ₗᵢ[ℂ] RegisterKet Empty := LinearIsometry.id
  change ((tensorIso (tensorIso a b) (nativeIsometry ([] : Program R))).toContinuousLinearMap χ).ofLp
    (x ∘ f) = _
  rw [left_tensor_id _ _ native_nil_apply,leftLift_slice]
  rw [left_tensor_id a b (fun _ => rfl),leftLift_slice]
  change U (WithLp.toLp 2 (fun v => ψ.ofLp
    (Sum.elim (Sum.elim v ((x ∘ f) ∘ Sum.inl ∘ Sum.inr)) ((x ∘ f) ∘ Sum.inr) ∘ f.symm)))
    (x ∘ f ∘ Sum.inl ∘ Sum.inl) = _
  change _ = U (WithLp.toLp 2 (fun v => ψ.ofLp
    (overwrite (Function.Embedding.inl.trans e.toEmbedding) x v))) (x ∘ e ∘ Sum.inl)
  let port : Fin 1 ↪ W := Function.Embedding.inl.trans e.toEmbedding
  have eq (j : Fin 1 → Bool) :
      Sum.elim (Sum.elim j ((x ∘ f) ∘ Sum.inl ∘ Sum.inr)) ((x ∘ f) ∘ Sum.inr) ∘ f.symm =
        overwrite port x j := by
    funext k
    obtain ⟨k,rfl⟩ := e.surjective k
    cases k with
    | inl i =>
      have h := congrFun (overwrite_on port x j) i
      change Sum.elim _ _ (f.symm (f (.inl (.inl i)))) = overwrite port x j (port i)
      rw [f.symm_apply_apply]
      exact h.symm
    | inr r =>
      have h : e (.inr r) ∉ Set.range port := by
        rintro ⟨i,hi⟩
        have hh : Sum.inl i = Sum.inr r := e.injective hi
        cases hh
      rw [overwrite_off _ _ _ _ h]
      change Sum.elim _ _ (f.symm (f (.inr r))) = x (e (.inr r))
      rw [f.symm_apply_apply]
      rfl
  simp only [eq]
  rfl

/-- An exact native clock occupies the entire native partition. -/
def nativeClock (l : Layer W) : PartitionedLayer W where
  singles := 0
  unitary := fun i => Fin.elim0 i
  nativeWires := ⟨W,inferInstance,inferInstance⟩
  native := [l]
  nativeDepth := by simp [depth]
  layout := Equiv.emptySum Empty W

theorem nativeClock_ideal (l : Layer W) (ψ : RegisterKet W) :
    ((nativeClock l).ideal ψ).ofLp = run [l] ψ.ofLp := by
  funext x
  let e := Equiv.emptySum Empty W
  let S := (wireIsometry e.symm) ψ
  change (tensorIso (LinearIsometry.id : RegisterKet Empty →ₗᵢ[ℂ] _)
    (nativeIsometry [l]) S).ofLp (x ∘ e) = _
  have E : (tensorIso (LinearIsometry.id : RegisterKet Empty →ₗᵢ[ℂ] _)
      (nativeIsometry [l])).toContinuousLinearMap = rightLift (nativeIsometry [l]).toContinuousLinearMap := by
    apply ext_tensor
    intro a b
    rw [tensorIso_clm,tensorOp_tensor,rightLift_tensor]
    rfl
  change ((tensorIso (LinearIsometry.id : RegisterKet Empty →ₗᵢ[ℂ] _)
    (nativeIsometry [l])).toContinuousLinearMap S).ofLp (x ∘ e) = _
  rw [E]
  let s : Empty → Bool := Empty.elim
  have split : Sum.elim s x = x ∘ e := by
    funext j
    cases j with
    | inl a => exact a.elim
    | inr b => rfl
  have action := congrFun (congrArg (fun y : RegisterKet W => y.ofLp)
      (rightLift_slice (nativeIsometry [l]).toContinuousLinearMap S s)) x
  change (rightLift (nativeIsometry [l]).toContinuousLinearMap S).ofLp (Sum.elim s x) =
    (nativeIsometry [l] (rightSlice S s)).ofLp x at action
  rw [← split,action,nativeIsometry_apply]
  rfl

/-- The embedding of native circuits gives exact partitioned clocks,
without introducing any synthesis sites or clocks. -/
theorem partition_native (p : Program W) :
    let bs := p.map nativeClock
    bs.length = cdepth (ofNative p) ∧
    PartitionedLayer.gateCount bs = 0 ∧
    ∀ ψ : RegisterKet W, ((PartitionedLayer.idealRun bs) ψ).ofLp = crun (ofNative p) ψ.ofLp := by
  refine ⟨by simp [cdepth,ofNative],?_⟩
  induction p with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons l p ih =>
    constructor
    · change 0 + PartitionedLayer.gateCount (p.map nativeClock) = 0
      rw [zero_add,ih.1]
    · intro ψ
      simp only [List.map_cons]
      change _ = crun (ofNative (l::p)) ψ.ofLp
      rw [crun_ofNative (l::p)]
      change ((PartitionedLayer.idealRun (p.map nativeClock)) ((nativeClock l).ideal ψ)).ofLp =
        run (l::p) ψ.ofLp
      rw [ih.2,crun_ofNative, nativeClock_ideal]
      rfl

private theorem overwrite_lift {A B : Type} [DecidableEq A] [DecidableEq B]
    {k : ℕ} (p : Fin k ↪ A) (x : A ⊕ B → Bool) (v : Fin k → Bool) :
    overwrite (p.trans Function.Embedding.inl) x v =
      Sum.elim (overwrite p (x ∘ Sum.inl) v) (x ∘ Sum.inr) := by
  funext j
  cases j with
  | inl a =>
    by_cases h : a ∈ Set.range p
    · obtain ⟨i,rfl⟩ := h
      exact (congrFun (overwrite_on (p.trans Function.Embedding.inl) x v) i).trans
        (congrFun (overwrite_on p (x ∘ Sum.inl) v) i).symm
    · rw [overwrite_off _ _ _ _ (by
        rintro ⟨i,hi⟩
        exact h ⟨i,Sum.inl.inj hi⟩)]
      change _ = overwrite p (x ∘ Sum.inl) v a
      rw [overwrite_off _ _ _ _ h]
      rfl
  | inr b =>
    rw [overwrite_off _ _ _ _ (by
      rintro ⟨i,hi⟩
      have bad : Sum.inl (p i) = Sum.inr b := hi
      cases bad)]
    rfl

theorem local_left_tensor {A B : Type} [DecidableEq A] [DecidableEq B]
    {k : ℕ} (p : Fin k ↪ A) (U : LocalUnitary k) (ψ : Ket A) (φ : Ket B) :
    (CGate.local k (p.trans Function.Embedding.inl) U).act (tensor ψ φ) =
      tensor ((CGate.local k p U).act ψ) φ := by
  funext x
  let a := WithLp.toLp 2 (fun v => ψ (overwrite p (x ∘ Sum.inl) v))
  have hs : WithLp.toLp 2 (fun v => tensor ψ φ (overwrite (p.trans Function.Embedding.inl) x v)) =
      φ (x ∘ Sum.inr) • (a : RegisterKet (Fin k)) := by
    ext v
    change tensor ψ φ (overwrite (p.trans Function.Embedding.inl) x v) = _
    rw [overwrite_lift]
    change ψ (overwrite p (x ∘ Sum.inl) v) * φ (x ∘ Sum.inr) =
      φ (x ∘ Sum.inr) * ψ (overwrite p (x ∘ Sum.inl) v)
    exact mul_comm _ _
  change (U _).ofLp (x ∘ Sum.inl ∘ p) = (U a).ofLp (x ∘ Sum.inl ∘ p) * φ (x ∘ Sum.inr)
  rw [hs,map_smul]
  exact mul_comm _ _

/-- A clock either contains only native gates or contains a single
arbitrary single-qubit gate. The supplied layout names its active wire. -/
inductive SeparatedClock : CLayer W → Type 1 where
  | native (l : Layer W) : SeparatedClock (CLayer.ofNative l)
  | oneLocal (R : Register) (e : Fin 1 ⊕ R.Wire ≃ W) (U : LocalUnitary 1) :
      SeparatedClock ⟨[CGate.local 1 (Function.Embedding.inl.trans e.toEmbedding) U],by simp⟩

def SeparatedClock.partition {l : CLayer W} : SeparatedClock l → PartitionedLayer W
  | .native l => nativeClock l
  | .oneLocal _ e U => singleClock e U

/-- Count the gates that actually require bounded synthesis. -/
def CGate.synthesisSite : CGate W → ℕ
  | .local k _ _ => if k = 1 then 1 else 0
  | _ => 0

def synthesisSites (p : CProgram W) : ℕ :=
  (p.map (fun l => (l.gates.map CGate.synthesisSite).sum)).sum

theorem SeparatedClock.singles {l : CLayer W} (s : SeparatedClock l) :
    s.partition.singles = (l.gates.map CGate.synthesisSite).sum := by
  cases s with
  | oneLocal => rfl
  | native l =>
    simp only [SeparatedClock.partition,nativeClock,CLayer.ofNative,List.map_map]
    change 0 = (l.gates.map (fun _ => 0)).sum
    simp

theorem SeparatedClock.action {l : CLayer W} (s : SeparatedClock l) (ψ : RegisterKet W) :
    (s.partition.ideal ψ).ofLp = csweep l.gates ψ.ofLp := by
  cases s with
  | oneLocal R e U => exact singleClock_ideal e U ψ
  | native l =>
    rw [show (SeparatedClock.native l).partition = nativeClock l from rfl,nativeClock_ideal]
    exact (crun_ofNative [l] ψ.ofLp).symm

/-- A concrete supported fragment that retains the original clock boundaries. -/
inductive SeparatedProgram : CProgram W → Type 1 where
  | nil : SeparatedProgram []
  | cons {l : CLayer W} {p : CProgram W} :
      SeparatedClock l → SeparatedProgram p → SeparatedProgram (l::p)

def SeparatedProgram.partition {p : CProgram W} : SeparatedProgram p → List (PartitionedLayer W)
  | .nil => []
  | .cons s sp => s.partition :: sp.partition

theorem SeparatedProgram.partition_spec {p : CProgram W} (sp : SeparatedProgram p) :
    sp.partition.length = cdepth p ∧ PartitionedLayer.gateCount sp.partition = synthesisSites p ∧
    ∀ ψ : RegisterKet W, ((PartitionedLayer.idealRun sp.partition) ψ).ofLp = crun p ψ.ofLp := by
  induction sp with
  | nil => exact ⟨rfl,rfl,fun _ => rfl⟩
  | @cons l p s sp ih =>
    refine ⟨?_,?_,?_⟩
    · simp [SeparatedProgram.partition,cdepth,ih.1]
    · change s.partition.singles + PartitionedLayer.gateCount sp.partition =
        (l.gates.map CGate.synthesisSite).sum + synthesisSites p
      rw [s.singles,ih.2.1]
    · intro ψ
      change ((PartitionedLayer.idealRun sp.partition) (s.partition.ideal ψ)).ofLp =
        crun p (csweep l.gates ψ.ofLp)
      rw [ih.2.2,s.action]

/-- The parametric synthesis bound on the concrete separated syntax. -/
theorem SeparatedProgram.synthesize (vas : VasconcelosBounded)
    {p : CProgram W} (sp : SeparatedProgram p) (δ : ℝ) (hp : 0 < δ) (hs : δ < 1) :
    ∃ (R : Register) (q : Program (W ⊕ R.Wire)),
      CleanApprox q (PartitionedLayer.idealRun sp.partition).toContinuousLinearMap (synthesisSites p*δ) ∧
      depth q ≤ cdepth p * max (vas.depthConstant*(Nat.clog 2 (synthesisPrecision δ+2)+1)) 1 ∧
      Fintype.card R.Wire ≤ synthesisSites p*(vas.ancillaryConstant*(synthesisPrecision δ+1)) := by
  obtain ⟨R,q,h,d,w,_⟩ := vas.synthesize_partitioned sp.partition δ hp hs
  rw [← sp.partition_spec.1, ← sp.partition_spec.2.1]
  exact ⟨R,q,h,d,w⟩

end
end DepthReduction.Manuscript

module

public import DepthReduction.Exact.ContinuousAlgebra
public import DepthReduction.Manuscript.ContinuousBridge

/-! # Exact semantics for mixed clocks with an explicit wire partition -/

@[expose] public section

namespace DepthReduction.Manuscript

open Circuit Exact Assembly
open scoped Nat
open ObliviousAA (RegisterKet cleanEmbedding)
open Paper.Composition (Register)

noncomputable section

variable {A B W : Type} [DecidableEq A] [DecidableEq B] [DecidableEq W]

/-- A one-qubit operation with explicit placement. -/
abbrev OneSite (W : Type) := (Fin 1 ↪ W) × LocalUnitary 1

def OneSite.move (e : A ↪ B) (s : OneSite A) : OneSite B := (s.1.trans e,s.2)

def OneSite.gate (s : OneSite W) : CGate W := .local 1 s.1 s.2

private theorem overwrite_lift_right {k : ℕ} (p : Fin k ↪ B) (x : A ⊕ B → Bool) (v : Fin k → Bool) :
    overwrite (p.trans Function.Embedding.inr) x v =
      Sum.elim (x ∘ Sum.inl) (overwrite p (x ∘ Sum.inr) v) := by
  funext j
  cases j with
  | inl a =>
    rw [overwrite_off _ _ _ _ (by
      rintro ⟨i,hi⟩
      have bad : Sum.inr (p i) = Sum.inl a := hi
      cases bad)]
    rfl
  | inr b =>
    by_cases h : b ∈ Set.range p
    · obtain ⟨i,rfl⟩ := h
      exact (congrFun (overwrite_on (p.trans Function.Embedding.inr) x v) i).trans
        (congrFun (overwrite_on p (x ∘ Sum.inr) v) i).symm
    · rw [overwrite_off _ _ _ _ (by
        rintro ⟨i,hi⟩
        exact h ⟨i,Sum.inr.inj hi⟩)]
      change _ = overwrite p (x ∘ Sum.inr) v b
      rw [overwrite_off _ _ _ _ h]
      rfl

theorem local_right_tensor (s : OneSite B) (ψ : Ket A) (χ : Ket B) :
    (s.move Function.Embedding.inr).gate.act (tensor ψ χ) =
      tensor ψ (s.gate.act χ) := by
  funext x
  let a : RegisterKet (Fin 1) := WithLp.toLp 2 (fun v => χ (overwrite s.1 (x ∘ Sum.inr) v))
  have hs : WithLp.toLp 2 (fun v => tensor ψ χ (overwrite (s.1.trans Function.Embedding.inr) x v)) =
      ψ (x ∘ Sum.inl) • a := by
    ext v
    change tensor ψ χ (overwrite (s.1.trans Function.Embedding.inr) x v) = _
    rw [overwrite_lift_right]
    rfl
  change (s.2 _).ofLp (x ∘ Sum.inr ∘ s.1) = ψ (x ∘ Sum.inl) * (s.2 a).ofLp (x ∘ Sum.inr ∘ s.1)
  change (s.2 (WithLp.toLp 2 (fun v => tensor ψ χ (overwrite (s.1.trans Function.Embedding.inr) x v)))).ofLp _ = _
  rw [hs,map_smul]
  rfl

theorem sweep_local_left (ss : List (OneSite A)) (ψ : Ket A) (χ : Ket B) :
    csweep (ss.map (fun s => (s.move Function.Embedding.inl).gate)) (tensor ψ χ) =
      tensor (csweep (ss.map OneSite.gate) ψ) χ := by
  induction ss generalizing ψ with
  | nil => rfl
  | cons s ss ih =>
    change csweep _ ((s.move Function.Embedding.inl).gate.act (tensor ψ χ)) =
      tensor (csweep _ (s.gate.act ψ)) χ
    have h := local_left_tensor (B := B) s.1 s.2 ψ χ
    change (s.move Function.Embedding.inl).gate.act (tensor ψ χ) = tensor (s.gate.act ψ) χ at h
    rw [h,ih]

theorem sweep_local_right (ss : List (OneSite B)) (ψ : Ket A) (χ : Ket B) :
    csweep (ss.map (fun s => (s.move Function.Embedding.inr).gate)) (tensor ψ χ) =
      tensor ψ (csweep (ss.map OneSite.gate) χ) := by
  induction ss generalizing χ with
  | nil => rfl
  | cons s ss ih =>
    change csweep _ ((s.move Function.Embedding.inr).gate.act (tensor ψ χ)) =
      tensor ψ (csweep _ (s.gate.act χ))
    rw [local_right_tensor,ih]

/-- List the one-qubit gates on the canonical local register. -/
def localSites : (n : ℕ) → (Fin n → LocalUnitary 1) → List (OneSite (localWires n).Wire)
  | 0, _ => []
  | n+1, U => (Function.Embedding.inl,U 0) ::
      (localSites n (fun i => U i.succ)).map (OneSite.move Function.Embedding.inr)

def sweepOp [Fintype W] (gs : List (CGate W)) :
    RegisterKet W →L[ℂ] RegisterKet W :=
  ({ toFun := fun x => WithLp.toLp 2 (csweepLinear gs x.ofLp)
     map_add' := by intro x y; exact congrArg (WithLp.toLp 2) ((csweepLinear gs).map_add _ _)
     map_smul' := by intro z x; exact congrArg (WithLp.toLp 2) ((csweepLinear gs).map_smul _ _) } :
    RegisterKet W →ₗ[ℂ] RegisterKet W).toContinuousLinearMap

theorem sweepOp_apply [Fintype W] (gs : List (CGate W)) (x : RegisterKet W) :
    (sweepOp gs x).ofLp = csweep gs x.ofLp :=
  csweepLinear_apply gs x.ofLp

theorem localSites_action (n : ℕ) (U : Fin n → LocalUnitary 1) (ψ : RegisterKet (localWires n).Wire) :
    csweep ((localSites n U).map OneSite.gate) ψ.ofLp = (localLayer n U ψ).ofLp := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let U' := fun i : Fin n => U i.succ
    have eq : sweepOp ((localSites (n+1) U).map OneSite.gate) = (localLayer (n+1) U).toContinuousLinearMap := by
      apply ext_tensor
      intro x y
      change sweepOp _ (tensorKet x y) = (tensorIso (U 0).toLinearIsometry (localLayer n U')).toContinuousLinearMap
        (tensorKet x y)
      rw [tensorIso_clm,tensorOp_tensor]
      ext v
      rw [sweepOp_apply]
      simp only [localSites,List.map_cons,List.map_map]
      change csweep ((localSites n U').map (fun s => (s.move Function.Embedding.inr).gate))
          ((CGate.local 1 Function.Embedding.inl (U 0)).act (tensor x.ofLp y.ofLp)) v = _
      have hx : (CGate.local 1 (Function.Embedding.refl _) (U 0)).act x.ofLp = ((U 0) x).ofLp := by
        funext z
        change ((U 0) (WithLp.toLp 2 (fun w => x.ofLp (overwrite (Function.Embedding.refl _) z w)))).ofLp z = _
        have hh (w : Fin 1 → Bool) : overwrite (Function.Embedding.refl _) z w = w :=
          overwrite_on (Function.Embedding.refl _) z w
        simp only [hh,WithLp.toLp_ofLp]
      rw [show (CGate.local 1 Function.Embedding.inl (U 0)).act (tensor x.ofLp y.ofLp) =
        tensor ((U 0) x).ofLp y.ofLp from by
          have h : (Function.Embedding.refl (Fin 1)).trans
              (Function.Embedding.inl : Fin 1 ↪ Fin 1 ⊕ (localWires n).Wire) =
              Function.Embedding.inl := Function.Embedding.ext (fun _ => rfl)
          simpa only [hx,h] using local_left_tensor (B := (localWires n).Wire)
            (Function.Embedding.refl (Fin 1)) (U 0) x.ofLp y.ofLp]
      rw [sweep_local_right,ih U' y]
      rfl
    rw [← sweepOp_apply,eq]
    rfl

theorem local_move_support (e : A ↪ B) (s : OneSite A) :
    (s.move e).gate.support = s.gate.support.map e := by
  simp only [OneSite.move,OneSite.gate,CGate.support,Finset.map_map]

theorem disjoint_move (e : A ↪ B) (ss : List (OneSite A))
    (h : ss.Pairwise (fun a b => Disjoint a.gate.support b.gate.support)) :
    (ss.map (OneSite.move e)).Pairwise (fun a b => Disjoint a.gate.support b.gate.support) :=
  h.map _ (by intro a b hab; simpa only [local_move_support,Finset.disjoint_map] using hab)

theorem localSites_disjoint (n : ℕ) (U : Fin n → LocalUnitary 1) :
    (localSites n U).Pairwise (fun a b => Disjoint a.gate.support b.gate.support) := by
  induction n with
  | zero => simp [localSites]
  | succ n ih =>
    rw [localSites,List.pairwise_cons]
    refine ⟨?_,disjoint_move _ _ (ih _)⟩
    intro b hb
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hb
    simp only [OneSite.gate,CGate.support,Finset.disjoint_left,Finset.mem_map]
    rintro _ ⟨i,_,rfl⟩ ⟨j,_,hj⟩
    cases hj

private theorem localSites_length (n : ℕ) (U : Fin n → LocalUnitary 1) :
    (localSites n U).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [localSites,ih]

private theorem sweep_native (gs : List (Gate W)) (ψ : Ket W) :
    csweep (gs.map CGate.native) ψ = sweep gs ψ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih => exact ih (g.act ψ)

private theorem sweep_append (gs hs : List (CGate W)) (ψ : Ket W) :
    csweep (gs ++ hs) ψ = csweep hs (csweep gs ψ) := List.foldl_append

theorem single_native_run (q : Program W) (h : depth q ≤ 1) (ψ : Ket W) :
    run [q.headD idle] ψ = run q ψ := by
  cases q with
  | nil => rfl
  | cons l q =>
    have hq : q.length = 0 := by
      change q.length+1 ≤ 1 at h
      omega
    rw [List.eq_nil_of_length_eq_zero hq]
    rfl

variable [Fintype W]

def PartitionedLayer.nativeClock (b : PartitionedLayer W) : Layer b.nativeWires.Wire :=
  b.native.headD idle

/-- Render one partitioned clock as a single extended circuit clock.
Local gates occupy precisely the local partition. -/
def PartitionedLayer.render (b : PartitionedLayer W) : CLayer W := by
  let eL := Function.Embedding.inl.trans b.layout.toEmbedding
  let eR := Function.Embedding.inr.trans b.layout.toEmbedding
  let ss := (localSites b.singles b.unitary).map (OneSite.move eL)
  let nt := b.nativeClock.rename eR
  refine ⟨ss.map OneSite.gate ++ nt.gates.map CGate.native,List.pairwise_append.mpr ⟨?_,?_,?_⟩⟩
  · exact (disjoint_move eL _ (localSites_disjoint b.singles b.unitary)).map _ (fun _ _ h => h)
  · exact nt.disjoint.map _ (fun _ _ h => h)
  · intro l hl g hg
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hl
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hg
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hs
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
    change Disjoint ((u.move eL).gate.support) ((v.rename eR).support)
    rw [local_move_support,Gate.support_rename]
    simp only [Finset.disjoint_left,Finset.mem_map]
    rintro _ ⟨i,_,rfl⟩ ⟨j,_,hj⟩
    have e : Sum.inr j = Sum.inl i := b.layout.injective hj
    cases e

private theorem sweep_local_equiv (e : A ≃ B) (ss : List (OneSite A)) (ψ : Ket A) :
    csweep (ss.map (fun s => (s.move e.toEmbedding).gate)) (relabel e ψ) =
      relabel e (csweep (ss.map OneSite.gate) ψ) := by
  induction ss generalizing ψ with
  | nil => rfl
  | cons s ss ih =>
    change csweep _ ((s.move e.toEmbedding).gate.act (relabel e ψ)) =
      relabel e (csweep _ (s.gate.act ψ))
    have h := local_equiv s.1 e s.2 ψ
    change (s.move e.toEmbedding).gate.act (relabel e ψ) = relabel e (s.gate.act ψ) at h
    rw [h,ih]

theorem PartitionedLayer.render_sites (b : PartitionedLayer W) :
    synthesisSites [b.render] = b.singles := by
  simp only [synthesisSites,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    PartitionedLayer.render,List.map_append,List.sum_append,List.map_map]
  simp only [Function.comp_def,OneSite.gate,CGate.synthesisSite,Layer.rename,List.map_map]
  change ((localSites b.singles b.unitary).map (fun _ => 1)).sum +
    (b.nativeClock.gates.map (fun _ => 0)).sum = _
  have ones {T : Type} (ls : List T) : (ls.map (fun _ => (1 : ℕ))).sum = ls.length := by
    induction ls <;> simp_all [Nat.add_comm]
  have zeros {T : Type} (ls : List T) : (ls.map (fun _ => (0 : ℕ))).sum = 0 := by
    induction ls <;> simp_all
  rw [ones,zeros,add_zero,localSites_length]

private theorem canonical_sweep (b : PartitionedLayer W)
    (x : RegisterKet ((localWires b.singles).Wire ⊕ b.nativeWires.Wire)) :
    let gs : List (CGate ((localWires b.singles).Wire ⊕ b.nativeWires.Wire)) :=
      (localSites b.singles b.unitary).map (fun s => (s.move Function.Embedding.inl).gate)
    let nt : List (CGate ((localWires b.singles).Wire ⊕ b.nativeWires.Wire)) :=
      (b.nativeClock.gates.map (Gate.rename Function.Embedding.inr)).map CGate.native
    csweep (gs ++ nt) x.ofLp =
      (tensorIso (localLayer b.singles b.unitary) (nativeIsometry b.native) x).ofLp := by
  dsimp only
  let gs : List (CGate ((localWires b.singles).Wire ⊕ b.nativeWires.Wire)) :=
      (localSites b.singles b.unitary).map (fun s => (s.move Function.Embedding.inl).gate)
  let nt : List (CGate ((localWires b.singles).Wire ⊕ b.nativeWires.Wire)) :=
      (b.nativeClock.gates.map (Gate.rename Function.Embedding.inr)).map CGate.native
  have eq : sweepOp (gs ++ nt) =
      (tensorIso (localLayer b.singles b.unitary) (nativeIsometry b.native)).toContinuousLinearMap := by
    apply ext_tensor
    intro y z
    rw [tensorIso_clm,tensorOp_tensor]
    ext v
    rw [sweepOp_apply,sweep_append]
    change csweep nt (csweep gs (tensor y.ofLp z.ofLp)) v = _
    rw [show csweep gs (tensor y.ofLp z.ofLp) =
      tensor ((localLayer b.singles b.unitary y).ofLp) z.ofLp from by
        unfold gs
        rw [sweep_local_left,localSites_action]]
    rw [show csweep nt (tensor ((localLayer b.singles b.unitary y).ofLp) z.ofLp) =
      tensor ((localLayer b.singles b.unitary y).ofLp) (run b.native z.ofLp) from by
        unfold nt
        rw [sweep_native,← single_native_run b.native b.nativeDepth]
        exact parallel_run [] [b.nativeClock] _ _]
    change tensor _ (run b.native z.ofLp) v = tensor _ (nativeIsometry b.native z).ofLp v
    rw [show (nativeIsometry b.native z).ofLp = run b.native z.ofLp from funext (nativeIsometry_apply _ _)]
    rfl
  rw [← sweepOp_apply,eq]
  rfl

theorem PartitionedLayer.render_action (b : PartitionedLayer W) (ψ : RegisterKet W) :
    csweep b.render.gates ψ.ofLp = (b.ideal ψ).ofLp := by
  let e := b.layout
  let x := wireIsometry e.symm ψ
  have back : relabel e x.ofLp = ψ.ofLp := by
    funext v
    change ψ.ofLp (v ∘ e ∘ e.symm) = _
    rw [show v ∘ e ∘ e.symm = v from funext (fun z => congrArg v (e.apply_symm_apply z))]
  let ss : List (OneSite ((localWires b.singles).Wire ⊕ b.nativeWires.Wire)) :=
    (localSites b.singles b.unitary).map (OneSite.move Function.Embedding.inl)
  let nt : List (Gate ((localWires b.singles).Wire ⊕ b.nativeWires.Wire)) :=
    b.nativeClock.gates.map (Gate.rename Function.Embedding.inr)
  have heq : b.render.gates =
      ss.map (fun s => (s.move e.toEmbedding).gate) ++
        (nt.map (Gate.rename e.toEmbedding)).map CGate.native := by
    simp only [PartitionedLayer.render,ss,nt,Layer.rename,List.map_map]
    congr 1
    apply List.map_congr_left
    intro g _
    cases g <;> simp [Function.comp_def,Gate.rename,Finset.map_map, e]
  rw [heq,← back,sweep_append,sweep_local_equiv,sweep_native,rename_sweep,← sweep_native nt]
  change relabel e (csweep (nt.map CGate.native) (csweep (ss.map OneSite.gate) x.ofLp)) =
    relabel e ((tensorIso (localLayer b.singles b.unitary) (nativeIsometry b.native) x).ofLp)
  rw [← sweep_append]
  apply congrArg (relabel e)
  simpa only [ss,nt,List.map_map,Function.comp_def] using canonical_sweep b x

/-- The mixed clock rendering preserves clock count, arbitrary gate
count, and arbitrary-ket semantics. -/
theorem partitioned_render_spec (bs : List (PartitionedLayer W)) :
    let p := bs.map PartitionedLayer.render
    cdepth p = bs.length ∧ synthesisSites p = PartitionedLayer.gateCount bs ∧
    ∀ ψ : RegisterKet W, crun p ψ.ofLp = (PartitionedLayer.idealRun bs ψ).ofLp := by
  refine ⟨by simp [cdepth],?_,?_⟩
  · induction bs with
    | nil => rfl
    | cons b bs ih =>
      change synthesisSites [b.render] + synthesisSites (bs.map PartitionedLayer.render) =
        b.singles + PartitionedLayer.gateCount bs
      rw [b.render_sites,ih]
  · intro ψ
    induction bs generalizing ψ with
    | nil => rfl
    | cons b bs ih =>
      change crun (bs.map PartitionedLayer.render) (csweep b.render.gates ψ.ofLp) = _
      rw [b.render_action,ih]
      rfl

/-- A mixed source equipped with its syntactic wire partition. This
certificate is an equality of gate lists and does not assume semantic
equivalence or the desired resource bounds. -/
structure MixedProgram (p : CProgram W) where
  clocks : List (PartitionedLayer W)
  rendered : clocks.map PartitionedLayer.render = p

theorem MixedProgram.partition_spec {p : CProgram W} (s : MixedProgram p) :
    cdepth p = s.clocks.length ∧ synthesisSites p = PartitionedLayer.gateCount s.clocks ∧
    ∀ ψ : RegisterKet W, crun p ψ.ofLp = (PartitionedLayer.idealRun s.clocks ψ).ofLp := by
  have h := partitioned_render_spec s.clocks
  dsimp only at h
  rw [s.rendered] at h
  exact h

/-- Bounded synthesis on a mixed continuous source with a supplied
syntactic partition. The original clock count and synthesis site count
are the parameters in the bounds. -/
theorem MixedProgram.synthesize (vas : VasconcelosBounded)
    {p : CProgram W} (s : MixedProgram p) (δ : ℝ) (hp : 0 < δ) (hs : δ < 1) :
    ∃ (R : Paper.Composition.Register) (q : Program (W ⊕ R.Wire)),
      CleanApprox q (PartitionedLayer.idealRun s.clocks).toContinuousLinearMap (synthesisSites p*δ) ∧
      depth q ≤ cdepth p * max (vas.depthConstant*(Nat.clog 2 (synthesisPrecision δ+2)+1)) 1 ∧
      Fintype.card R.Wire ≤ synthesisSites p*(vas.ancillaryConstant*(synthesisPrecision δ+1)) ∧
      ((∀ b ∈ s.clocks, FanoutExpansion.OrdinaryProgram b.native) →
        FanoutExpansion.OrdinaryProgram q) := by
  rw [s.partition_spec.1,s.partition_spec.2.1]
  exact vas.synthesize_partitioned s.clocks δ hp hs

/-- Per-clock synthesis depth envelope in the original syntax. -/
def mixedDepth (vas : VasconcelosBounded) (p : CProgram W) (δ : ℝ) : ℕ :=
  cdepth p * max (vas.depthConstant*(Nat.clog 2 (synthesisPrecision δ+2)+1)) 1

/-- Synthesized width envelope using the original syntax counts. -/
def mixedWidth (vas : VasconcelosBounded) (p : CProgram W) (δ : ℝ) : ℕ :=
  Fintype.card W + synthesisSites p*(vas.ancillaryConstant*(synthesisPrecision δ+1))

private theorem MixedProgram.depth_eq {p : CProgram W} (s : MixedProgram p)
    (vas : VasconcelosBounded) (δ : ℝ) : mixedDepth vas p δ = vas.sourceDepth s.clocks δ := by
  simp only [mixedDepth,VasconcelosBounded.sourceDepth,s.partition_spec.1]

private theorem MixedProgram.width_eq {p : CProgram W} (s : MixedProgram p)
    (vas : VasconcelosBounded) (δ : ℝ) : mixedWidth vas p δ = vas.sourceWidth s.clocks δ := by
  simp only [mixedWidth,VasconcelosBounded.sourceWidth,s.partition_spec.2.1]

/-- The shallow bound for the continuous syntax, witnessed by an
exact interpretation of that source on every logical ket. -/
theorem MixedProgram.shallow (vas : VasconcelosBounded)
    {p : CProgram W} (s : MixedProgram p) (δ : ℝ) (hp : 0 < δ) (hs : δ < 1)
    (ord : ∀ b ∈ s.clocks, FanoutExpansion.OrdinaryProgram b.native) {K : ℕ}
    (h : (mixedDepth vas p δ+1)^2 ≤ K*(Fintype.card W+2).log2) :
    ∃ (R a : Register) (q : Program (Fin (Fintype.card (W ⊕ R.Wire)) ⊕ a.Wire))
      (U : RegisterKet W →ₗᵢ[ℂ] RegisterKet W),
      (∀ ψ, (U ψ).ofLp = crun p ψ.ofLp) ∧
      ApproxOn ((cleanEmbedding _ a.Wire).comp
        ((wireIsometry (Fintype.equivFin (W ⊕ R.Wire))).comp (cleanEmbedding W R.Wire)))
        q U.toContinuousLinearMap (synthesisSites p*δ) ∧
      depth q ≤ depthBound ∧
      Fintype.card (Fin (Fintype.card (W ⊕ R.Wire)) ⊕ a.Wire) ≤
        widthConstant*K^8*(mixedWidth vas p δ+2)^(16+ordinaryExponent*K) := by
  rw [s.depth_eq] at h
  obtain ⟨R,a,q,hq,d,w⟩ := vas.shallow_partitioned s.clocks δ hp hs ord h
  rw [s.width_eq,s.partition_spec.2.1]
  exact ⟨R,a,q,PartitionedLayer.idealRun s.clocks,fun ψ => (s.partition_spec.2.2 ψ).symm,hq,d,w⟩

/-- Both NC tradeoffs with the continuous source as the ideal action.
The common synthesis work register indexes the two compiler outputs. -/
theorem MixedProgram.nc (vas : VasconcelosBounded)
    {p : CProgram W} (s : MixedProgram p) (δ : ℝ) (hp : 0 < δ) (hs : δ < 1)
    (ord : ∀ b ∈ s.clocks, FanoutExpansion.OrdinaryProgram b.native) :
    ∃ (R : Register) (U : RegisterKet W →ₗᵢ[ℂ] RegisterKet W),
      (∀ ψ, (U ψ).ofLp = crun p ψ.ofLp) ∧ Fintype.card (W ⊕ R.Wire) ≤ mixedWidth vas p δ ∧
      let n := Fintype.card (W ⊕ R.Wire)
      let J := (wireIsometry (Fintype.equivFin (W ⊕ R.Wire))).comp (cleanEmbedding W R.Wire)
      let ε : ℝ := synthesisSites p*δ
      (∃ (a : Register) (q : Program (Fin n ⊕ a.Wire)),
        ApproxOn ((cleanEmbedding (Fin n) a.Wire).comp J) q U.toContinuousLinearMap ε ∧
        depth q ≤ (mixedDepth vas p δ ⌈/⌉ (n+2).log2.sqrt)*depthBound ∧
        Fintype.card (Fin n ⊕ a.Wire) ≤ widthConstant*4^8*(n+2)^(16+ordinaryExponent*4)) ∧
      (∃ (a : Register) (q : Program (Fin n ⊕ a.Wire)),
        ApproxOn ((cleanEmbedding (Fin n) a.Wire).comp J) q U.toContinuousLinearMap ε ∧
        depth q ≤ depthBound ∧
        Fintype.card (Fin n ⊕ a.Wire) ≤ ordinaryPolynomial n (mixedDepth vas p δ) *
          2^(ordinaryExponent*(mixedDepth vas p δ+1)^2)) := by
  rw [s.width_eq,s.depth_eq,s.partition_spec.2.1]
  obtain ⟨R,w,h⟩ := vas.nc_partitioned s.clocks δ hp hs ord
  exact ⟨R,PartitionedLayer.idealRun s.clocks,fun ψ => (s.partition_spec.2.2 ψ).symm,w,h⟩

end
end DepthReduction.Manuscript

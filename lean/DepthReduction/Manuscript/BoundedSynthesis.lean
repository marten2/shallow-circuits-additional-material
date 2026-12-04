module

public import DepthReduction.Manuscript.ApproxParallel
public import DepthReduction.Manuscript.FreshSynthesis

/-! # Bounded synthesis for parallel single-qubit layers -/

@[expose] public section

namespace DepthReduction.Manuscript

open Circuit Exact FanoutExpansion
open Exact.ObliviousAA (RegisterKet cleanEmbedding cleanEmbedding_apply)
open Paper.Composition (Register)

noncomputable section

/-- Left-to-right coordinates for a layer of disjoint single-qubit gates. -/
abbrev localWires : ℕ → Register
  | 0 => ⟨Empty,inferInstance,inferInstance⟩
  | n+1 => Register.sum ⟨Fin 1,inferInstance,inferInstance⟩ (localWires n)

def localLayer : (n : ℕ) → (Fin n → LocalUnitary 1) →
    RegisterKet (localWires n).Wire →ₗᵢ[ℂ] RegisterKet (localWires n).Wire
  | 0, _ => LinearIsometry.id
  | n+1, U => tensorIso (U 0).toLinearIsometry (localLayer n (fun i => U i.succ))

private def regroup (A B C D : Type) : (A ⊕ B) ⊕ (C ⊕ D) ≃ (A ⊕ C) ⊕ (B ⊕ D) where
  toFun := Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl))
    (Sum.elim (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inr))
  invFun := Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl))
    (Sum.elim (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inr))
  left_inv := by rintro ((a|b)|(c|d)) <;> rfl
  right_inv := by rintro ((a|c)|(b|d)) <;> rfl

private theorem tensor_clean {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [Fintype E] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [DecidableEq D] [DecidableEq E] (e : B ⊕ D ≃ E) :
    tensorIso (cleanEmbedding A C) ((wireIsometry e).comp (cleanEmbedding B D)) =
      (wireIsometry ((regroup A B C D).trans (Equiv.sumCongr (Equiv.refl _) e))).comp
        (cleanEmbedding (A ⊕ B) (C ⊕ D)) := by
  apply LinearIsometry.ext
  intro ψ
  have eq :
      (tensorIso (cleanEmbedding A C) ((wireIsometry e).comp (cleanEmbedding B D))).toContinuousLinearMap =
      ((wireIsometry ((regroup A B C D).trans (Equiv.sumCongr (Equiv.refl _) e))).comp
        (cleanEmbedding (A ⊕ B) (C ⊕ D))).toContinuousLinearMap := by
    apply ext_tensor
    intro x y
    rw [tensorIso_clm,tensorOp_tensor]
    ext v
    let a : A ⊕ C → Bool := v ∘ Sum.inl
    let b : B ⊕ D → Bool := v ∘ Sum.inr ∘ e
    simp only [LinearIsometry.coe_toContinuousLinearMap]
    have wire_apply {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
        (f : I ≃ O) (z : RegisterKet I) (w : O → Bool) :
        (wireIsometry f z).ofLp w = z (w ∘ f) := rfl
    let f := (regroup A B C D).trans (Equiv.sumCongr (Equiv.refl _) e)
    change (cleanEmbedding A C x).ofLp a *
        (wireIsometry e (cleanEmbedding B D y)).ofLp (v ∘ Sum.inr) =
      (wireIsometry f (cleanEmbedding (A ⊕ B) (C ⊕ D) (tensorKet x y))).ofLp v
    rw [wire_apply,wire_apply,cleanEmbedding_apply,cleanEmbedding_apply,cleanEmbedding_apply]
    change cleanInput x.ofLp a * cleanInput y.ofLp b = _
    have zero_iff : (∀ i : C ⊕ D, (Sum.elim (a ∘ Sum.inr) (b ∘ Sum.inr)) i = false) ↔
        (∀ i : C, a (Sum.inr i) = false) ∧ (∀ i : D, b (Sum.inr i) = false) := by
      exact ⟨fun h => ⟨fun c => h (.inl c),fun d => h (.inr d)⟩,
        fun ⟨hc,hd⟩ i => Sum.rec hc hd i⟩
    have work : (v ∘ f ∘ Sum.inr) = Sum.elim (a ∘ Sum.inr) (b ∘ Sum.inr) := by
      funext i
      cases i <;> rfl
    have data : (tensorKet x y).ofLp (v ∘ f ∘ Sum.inl) =
        x (a ∘ Sum.inl) * y (b ∘ Sum.inl) := rfl
    simp only [cleanInput]
    change _ = if (∀ i : C ⊕ D, (v ∘ f ∘ Sum.inr) i = false)
      then (tensorKet x y).ofLp (v ∘ f ∘ Sum.inl) else 0
    simp only [work,zero_iff,data]
    by_cases hc : ∀ i : C, a (Sum.inr i) = false <;>
      by_cases hd : ∀ i : D, b (Sum.inr i) = false <;> simp [hc,hd]
  exact DFunLike.congr_fun eq ψ

/-- Independently synthesized modules form a parallel layer. All
work registers start in zero and the error bound includes leakage on
arbitrary joint inputs. The depth is the maximum of the module depths. -/
theorem parallel_single_modules_with (n : ℕ) (U : Fin n → LocalUnitary 1) (δ : ℝ)
    (workBound depthCap : ℕ) (K : ∀ {W : Type} [DecidableEq W], Program W → Prop)
    (empty : ∀ {W : Type} [DecidableEq W], K ([] : Program W))
    (zip : ∀ {A B : Type} [DecidableEq A] [DecidableEq B] (p : Program A) (q : Program B),
      K p → K q → K (parallel p q))
    (modules : ∀ i, ∃ (R : Register) (p : Program (Fin 1 ⊕ R.Wire)),
      CleanApprox p (U i).toLinearIsometry.toContinuousLinearMap δ ∧
      K p ∧ Fintype.card R.Wire ≤ workBound ∧ depth p ≤ depthCap) :
    ∃ (R W : Register) (e : (localWires n).Wire ⊕ R.Wire ≃ W.Wire)
      (p : Program W.Wire),
      ApproxOn ((wireIsometry e).comp (cleanEmbedding (localWires n).Wire R.Wire))
        p (localLayer n U).toContinuousLinearMap (n*δ) ∧
      K p ∧
      Fintype.card W.Wire ≤ n*(1+workBound) ∧
      depth p ≤ depthCap := by
  induction n with
  | zero =>
    let R : Register := ⟨Empty,inferInstance,inferInstance⟩
    let W := (localWires 0).sum R
    refine ⟨R,W,Equiv.refl _,[],?_,empty,?_,Nat.zero_le _⟩
    · refine ⟨1,by simp,?_⟩
      simp only [Nat.cast_zero,zero_mul,one_smul, norm_le_zero_iff]
      apply sub_eq_zero.mpr
      ext ψ x
      simp [nativeIsometry_apply,localLayer,run_nil]
    · change Fintype.card (Empty ⊕ Empty) ≤ 0 * _
      simp
  | succ n ih =>
    obtain ⟨A,p,ep,op,ap,dp⟩ := modules 0
    obtain ⟨B,W,e,q,eq,oq,wq,dq⟩ := ih (fun i => U i.succ) (fun i => modules i.succ)
    let L : Register := ⟨Fin 1,inferInstance,inferInstance⟩
    refine ⟨A.sum B,(L.sum A).sum W,
      (regroup _ _ _ _).trans (Equiv.sumCongr (Equiv.refl _) e),parallel p q,?_,
      zip _ _ op oq,?_,?_⟩
    · have h := ApproxOn.parallel p q _ _ _ _ ep eq
      rw [tensor_clean e] at h
      rw [Nat.cast_succ,add_mul,one_mul,add_comm _ δ]
      exact h
    · change Fintype.card ((Fin 1 ⊕ A.Wire) ⊕ W.Wire) ≤ _
      simp only [Fintype.card_sum,Fintype.card_fin,Nat.succ_mul]
      omega
    · rw [parallel_depth]
      exact max_le dp dq

theorem parallel_single_modules (n : ℕ) (U : Fin n → LocalUnitary 1) (δ : ℝ)
    (workBound depthCap : ℕ) (ordinary : Prop)
    (modules : ∀ i, ∃ (R : Register) (p : Program (Fin 1 ⊕ R.Wire)),
      CleanApprox p (U i).toLinearIsometry.toContinuousLinearMap δ ∧
      (ordinary → OrdinaryProgram p) ∧ Fintype.card R.Wire ≤ workBound ∧ depth p ≤ depthCap) :
    ∃ (R W : Register) (e : (localWires n).Wire ⊕ R.Wire ≃ W.Wire)
      (p : Program W.Wire),
      ApproxOn ((wireIsometry e).comp (cleanEmbedding (localWires n).Wire R.Wire))
        p (localLayer n U).toContinuousLinearMap (n*δ) ∧
      (ordinary → OrdinaryProgram p) ∧
      Fintype.card W.Wire ≤ n*(1+workBound) ∧
      depth p ≤ depthCap := by
  exact parallel_single_modules_with n U δ workBound depthCap (fun p => ordinary → OrdinaryProgram p)
    (by simp [OrdinaryProgram]) (fun p q hp hq ho => ordinary_parallel p q (hp ho) (hq ho)) modules

/-- The bounded hypothesis synthesizes a full parallel layer. All
work registers start in zero and the error bound includes leakage on
arbitrary joint inputs. The depth is the maximum of the module depths. -/
theorem VasconcelosBounded.synthesize_local_layer (vas : VasconcelosBounded)
    (n : ℕ) (U : Fin n → LocalUnitary 1) (δ : ℝ) (hp : 0 < δ) (hs : δ < 1) :
    ∃ (R W : Register) (e : (localWires n).Wire ⊕ R.Wire ≃ W.Wire)
      (p : Program W.Wire),
      ApproxOn ((wireIsometry e).comp (cleanEmbedding (localWires n).Wire R.Wire))
        p (localLayer n U).toContinuousLinearMap (n*δ) ∧
      OrdinaryProgram p ∧
      Fintype.card W.Wire ≤ n*(1+vas.ancillaryConstant*(synthesisPrecision δ+1)) ∧
      depth p ≤ vas.depthConstant*(Nat.clog 2 (synthesisPrecision δ+2)+1) := by
  have modules (i : Fin n) : ∃ (R : Register) (p : Program (Fin 1 ⊕ R.Wire)),
      CleanApprox p (U i).toLinearIsometry.toContinuousLinearMap δ ∧
      (True → OrdinaryProgram p) ∧
      Fintype.card R.Wire ≤ vas.ancillaryConstant*(synthesisPrecision δ+1) ∧
      depth p ≤ vas.depthConstant*(Nat.clog 2 (synthesisPrecision δ+2)+1) := by
    obtain ⟨R,p,e,o,w,d,_⟩ := vas.synthesize (U i) δ hp hs
    exact ⟨R,p,e,fun _ => o,w,d⟩
  obtain ⟨R,W,e,p,h,o,w,d⟩ := parallel_single_modules n U δ _ _ True modules
  exact ⟨R,W,e,p,h,o trivial,w,d⟩

private def scatterNative (A B C : Type) : (A ⊕ B) ⊕ C ≃ (A ⊕ C) ⊕ B :=
  (Equiv.sumAssoc A B C).trans
    ((Equiv.sumCongr (Equiv.refl A) (Equiv.sumComm B C)).trans (Equiv.sumAssoc A C B).symm)

private theorem tensor_clean_native {A B C E : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype E] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq E]
    (e : A ⊕ C ≃ E) :
    tensorIso ((wireIsometry e).comp (cleanEmbedding A C)) (LinearIsometry.id : RegisterKet B →ₗᵢ[ℂ] _) =
      (wireIsometry ((scatterNative A B C).trans (Equiv.sumCongr e (Equiv.refl B)))).comp
        (cleanEmbedding (A ⊕ B) C) := by
  apply LinearIsometry.ext
  intro ψ
  let f := (scatterNative A B C).trans (Equiv.sumCongr e (Equiv.refl B))
  have eq :
      (tensorIso ((wireIsometry e).comp (cleanEmbedding A C))
        (LinearIsometry.id : RegisterKet B →ₗᵢ[ℂ] _)).toContinuousLinearMap =
      ((wireIsometry f).comp (cleanEmbedding (A ⊕ B) C)).toContinuousLinearMap := by
    apply ext_tensor
    intro x y
    rw [tensorIso_clm,tensorOp_tensor]
    ext v
    let a : A ⊕ C → Bool := v ∘ Sum.inl ∘ e
    let b : B → Bool := v ∘ Sum.inr
    change (wireIsometry e (cleanEmbedding A C x)).ofLp (v ∘ Sum.inl) * y b =
      (wireIsometry f (cleanEmbedding (A ⊕ B) C (tensorKet x y))).ofLp v
    change (cleanEmbedding A C x).ofLp a * y b =
      (cleanEmbedding (A ⊕ B) C (tensorKet x y)).ofLp (v ∘ f)
    rw [cleanEmbedding_apply,cleanEmbedding_apply]
    change (if ∀ c : C, a (Sum.inr c) = false then x (a ∘ Sum.inl) else 0) * y b =
      (if ∀ c : C, a (Sum.inr c) = false then x (a ∘ Sum.inl) * y b else 0)
    split <;> simp
  exact DFunLike.congr_fun eq ψ

/-- Place independently synthesized modules beside the native
part on its own wires. A native part of depth one adds no serial cost. -/
theorem assemble_partitioned_layer_with
    {B : Type} [Fintype B] [DecidableEq B] (q : Program B)
    (n : ℕ) (U : Fin n → LocalUnitary 1) (δ : ℝ) (workBound depthCap : ℕ)
    (K : ∀ {W : Type} [DecidableEq W], Program W → Prop)
    (empty : ∀ {W : Type} [DecidableEq W], K ([] : Program W))
    (zip : ∀ {A B : Type} [DecidableEq A] [DecidableEq B] (p : Program A) (q : Program B),
      K p → K q → K (parallel p q))
    (rename : ∀ {A B : Type} [DecidableEq A] [DecidableEq B] (e : A ↪ B) (p : Program A),
      K p → K (p.map (Layer.rename e)))
    (native : K q)
    (modules : ∀ i, ∃ (R : Register) (p : Program (Fin 1 ⊕ R.Wire)),
      CleanApprox p (U i).toLinearIsometry.toContinuousLinearMap δ ∧
      K p ∧ Fintype.card R.Wire ≤ workBound ∧ depth p ≤ depthCap) :
    ∃ (R : Register) (p : Program (((localWires n).Wire ⊕ B) ⊕ R.Wire)),
      CleanApprox p (tensorIso (localLayer n U) (nativeIsometry q)).toContinuousLinearMap (n*δ) ∧
      K p ∧
      Fintype.card (((localWires n).Wire ⊕ B) ⊕ R.Wire) ≤
        n*(1+workBound) + Fintype.card B ∧
      depth p ≤ max depthCap (depth q) := by
  obtain ⟨R,W,e,s,h,os,ws,ds⟩ := parallel_single_modules_with n U δ workBound depthCap K empty zip modules
  let f := (scatterNative (localWires n).Wire B R.Wire).trans (Equiv.sumCongr e (Equiv.refl B))
  have ex : ApproxOn LinearIsometry.id q (nativeIsometry q).toContinuousLinearMap 0 := by
    refine ⟨1,by simp,?_⟩
    simp only [one_smul,norm_le_zero_iff]
    apply sub_eq_zero.mpr
    ext x v
    rfl
  have h' := ApproxOn.parallel s q _ _ _ _ h ex
  rw [tensor_clean_native e,add_zero] at h'
  have h'' := h'.rename f.symm
  have cancel :
      (wireIsometry f.symm).comp ((wireIsometry f).comp (cleanEmbedding _ R.Wire)) =
        cleanEmbedding ((localWires n).Wire ⊕ B) R.Wire := by
    ext x v
    change (cleanEmbedding ((localWires n).Wire ⊕ B) R.Wire x).ofLp (v ∘ f.symm ∘ f) = _
    rw [show v ∘ f.symm ∘ f = v from funext (fun z => congrArg v (f.symm_apply_apply z))]
  change ApproxOn ((wireIsometry f.symm).comp ((wireIsometry f).comp (cleanEmbedding _ R.Wire))) _ _ _ at h''
  rw [cancel] at h''
  refine ⟨R,_,h'',rename _ _ (zip _ _ os native),?_,?_⟩
  · rw [Fintype.card_congr f,Fintype.card_sum]
    exact Nat.add_le_add_right ws _
  · rw [show depth ((Circuit.parallel s q).map (Layer.rename f.symm.toEmbedding)) =
        depth (Circuit.parallel s q) from List.length_map _,parallel_depth]
    exact max_le_max ds le_rfl

theorem assemble_partitioned_layer
    {B : Type} [Fintype B] [DecidableEq B] (q : Program B)
    (n : ℕ) (U : Fin n → LocalUnitary 1) (δ : ℝ) (workBound depthCap : ℕ)
    (ordinary : Prop)
    (modules : ∀ i, ∃ (R : Register) (p : Program (Fin 1 ⊕ R.Wire)),
      CleanApprox p (U i).toLinearIsometry.toContinuousLinearMap δ ∧
      (ordinary → OrdinaryProgram p) ∧ Fintype.card R.Wire ≤ workBound ∧ depth p ≤ depthCap) :
    ∃ (R : Register) (p : Program (((localWires n).Wire ⊕ B) ⊕ R.Wire)),
      CleanApprox p (tensorIso (localLayer n U) (nativeIsometry q)).toContinuousLinearMap (n*δ) ∧
      (ordinary → OrdinaryProgram q → OrdinaryProgram p) ∧
      Fintype.card (((localWires n).Wire ⊕ B) ⊕ R.Wire) ≤
        n*(1+workBound) + Fintype.card B ∧
      depth p ≤ max depthCap (depth q) := by
  exact assemble_partitioned_layer_with q n U δ workBound depthCap
    (fun p => ordinary → OrdinaryProgram q → OrdinaryProgram p)
    (by simp [OrdinaryProgram])
    (fun p r hp hr ho hq => ordinary_parallel p r (hp ho hq) (hr ho hq))
    (fun e _ hp ho hq => ordinary_rename e (hp ho hq))
    (fun _ hq => hq) (fun i => by
      obtain ⟨R,p,h,o,w,d⟩ := modules i
      exact ⟨R,p,h,fun ho _ => o ho,w,d⟩)

/-- Synthesize the local part of a partitioned layer and run the native
part on its own wires. A native part of depth one adds no serial cost. -/
theorem VasconcelosBounded.synthesize_partitioned_layer (vas : VasconcelosBounded)
    {B : Type} [Fintype B] [DecidableEq B] (q : Program B)
    (n : ℕ) (U : Fin n → LocalUnitary 1) (δ : ℝ) (hp : 0 < δ) (hs : δ < 1) :
    ∃ (R : Register) (p : Program (((localWires n).Wire ⊕ B) ⊕ R.Wire)),
      CleanApprox p (tensorIso (localLayer n U) (nativeIsometry q)).toContinuousLinearMap (n*δ) ∧
      (OrdinaryProgram q → OrdinaryProgram p) ∧
      Fintype.card (((localWires n).Wire ⊕ B) ⊕ R.Wire) ≤
        n*(1+vas.ancillaryConstant*(synthesisPrecision δ+1)) + Fintype.card B ∧
      depth p ≤ max (vas.depthConstant*(Nat.clog 2 (synthesisPrecision δ+2)+1)) (depth q) := by
  have modules (i : Fin n) : ∃ (R : Register) (p : Program (Fin 1 ⊕ R.Wire)),
      CleanApprox p (U i).toLinearIsometry.toContinuousLinearMap δ ∧
      (True → OrdinaryProgram p) ∧
      Fintype.card R.Wire ≤ vas.ancillaryConstant*(synthesisPrecision δ+1) ∧
      depth p ≤ vas.depthConstant*(Nat.clog 2 (synthesisPrecision δ+2)+1) := by
    obtain ⟨R,p,e,o,w,d,_⟩ := vas.synthesize (U i) δ hp hs
    exact ⟨R,p,e,fun _ => o,w,d⟩
  obtain ⟨R,p,h,o,w,d⟩ := assemble_partitioned_layer q n U δ _ _ True modules
  exact ⟨R,p,h,o trivial,w,d⟩

/-- A source clock presented by its partition into single-qubit gates
and a disjoint native layer, with all logical wires named by the layout. -/
structure PartitionedLayer (L : Type) [Fintype L] [DecidableEq L] where
  singles : ℕ
  unitary : Fin singles → LocalUnitary 1
  nativeWires : Register
  native : Program nativeWires.Wire
  nativeDepth : depth native ≤ 1
  layout : (localWires singles).Wire ⊕ nativeWires.Wire ≃ L

variable {L : Type} [Fintype L] [DecidableEq L]

def PartitionedLayer.ideal (b : PartitionedLayer L) : RegisterKet L →ₗᵢ[ℂ] RegisterKet L :=
  (wireIsometry b.layout).comp
    ((tensorIso (localLayer b.singles b.unitary) (nativeIsometry b.native)).comp (wireIsometry b.layout.symm))

theorem localWires_card (n : ℕ) : Fintype.card (localWires n).Wire = n := by
  induction n with
  | zero => change Fintype.card Empty = 0; simp
  | succ n ih =>
    change Fintype.card (Fin 1 ⊕ (localWires n).Wire) = n+1
    simp [Fintype.card_sum,ih,Nat.add_comm]

/-- A partitioned clock becomes a module on the original logical
wires with a private workspace. Native gates survive as given. -/
theorem PartitionedLayer.synthesize (vas : VasconcelosBounded)
    (b : PartitionedLayer L) (δ : ℝ) (hp : 0 < δ) (hs : δ < 1) :
    ∃ c : FreshBlock L, c.ideal = b.ideal ∧ c.error = b.singles*δ ∧
      depth c.program ≤ max (vas.depthConstant*(Nat.clog 2 (synthesisPrecision δ+2)+1)) 1 ∧
      Fintype.card c.work.Wire ≤ b.singles*(vas.ancillaryConstant*(synthesisPrecision δ+1)) ∧
      (OrdinaryProgram b.native → OrdinaryProgram c.program) := by
  obtain ⟨R,p,h,op,wp,dp⟩ :=
    vas.synthesize_partitioned_layer b.native b.singles b.unitary δ hp hs
  let e := (Equiv.sumCongr b.layout (Equiv.refl R.Wire)).toEmbedding
  refine ⟨⟨R,p.map (Layer.rename e),b.ideal,b.singles*δ,h.rename_logical b.layout⟩,rfl,rfl,?_,?_,?_⟩
  · have hh : depth (p.map (Layer.rename e)) = depth p := List.length_map _
    exact hh.le.trans (dp.trans (max_le_max le_rfl b.nativeDepth))
  · change Fintype.card R.Wire ≤ _
    rw [Fintype.card_sum,Fintype.card_sum,localWires_card,Nat.mul_add,Nat.mul_one] at wp
    omega
  · exact fun hn => ordinary_rename e (op hn)

def PartitionedLayer.idealRun : List (PartitionedLayer L) → RegisterKet L →ₗᵢ[ℂ] RegisterKet L
  | [] => LinearIsometry.id
  | b :: bs => (idealRun bs).comp b.ideal

private theorem realize_clocks (vas : VasconcelosBounded)
    (bs : List (PartitionedLayer L)) (δ : ℝ) (hp : 0 < δ) (hs : δ < 1) :
    ∃ cs : List (FreshBlock L),
      FreshBlock.idealRun cs = PartitionedLayer.idealRun bs ∧
      (cs.map FreshBlock.error).sum = ((bs.map PartitionedLayer.singles).sum : ℝ)*δ ∧
      (cs.map (fun b => depth b.program)).sum ≤
        bs.length * max (vas.depthConstant*(Nat.clog 2 (synthesisPrecision δ+2)+1)) 1 ∧
      (cs.map (fun b => Fintype.card b.work.Wire)).sum ≤
        (bs.map PartitionedLayer.singles).sum*(vas.ancillaryConstant*(synthesisPrecision δ+1)) ∧
      ((∀ b ∈ bs, OrdinaryProgram b.native) → ∀ c ∈ cs, OrdinaryProgram c.program) := by
  induction bs with
  | nil => exact ⟨[],rfl,by simp,by simp,by simp,by simp⟩
  | cons b bs ih =>
    obtain ⟨c,ic,ec,dc,wc,oc⟩ := b.synthesize vas δ hp hs
    obtain ⟨cs,ics,ecs,dcs,wcs,ocs⟩ := ih
    refine ⟨c::cs,?_,?_,?_,?_,?_⟩
    · simp [FreshBlock.idealRun,PartitionedLayer.idealRun,ic,ics]
    · simp [ec,ecs,Nat.cast_add,add_mul]
    · simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      simpa only [Nat.add_comm] using Nat.add_le_add dc dcs
    · simp only [List.map_cons,List.sum_cons,Nat.add_mul]
      exact Nat.add_le_add wc wcs
    · intro h d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact oc (h b List.mem_cons_self)
      · exact ocs (fun t ht => h t (List.mem_cons_of_mem _ ht)) d hd

/-- Bounded synthesis on a sequence of partitioned clocks. The
substitution error is uniform over the entire input ket and the depth
overhead is charged once per clock. Workspace is fresh for each gate. -/
theorem VasconcelosBounded.synthesize_partitioned (vas : VasconcelosBounded)
    (bs : List (PartitionedLayer L)) (δ : ℝ) (hp : 0 < δ) (hs : δ < 1) :
    ∃ (R : Register) (p : Program (L ⊕ R.Wire)),
      CleanApprox p (PartitionedLayer.idealRun bs).toContinuousLinearMap
        (((bs.map PartitionedLayer.singles).sum : ℝ)*δ) ∧
      depth p ≤ bs.length * max (vas.depthConstant*(Nat.clog 2 (synthesisPrecision δ+2)+1)) 1 ∧
      Fintype.card R.Wire ≤
        (bs.map PartitionedLayer.singles).sum*(vas.ancillaryConstant*(synthesisPrecision δ+1)) ∧
      ((∀ b ∈ bs, OrdinaryProgram b.native) → OrdinaryProgram p) := by
  obtain ⟨cs,i,e,d,w,o⟩ := realize_clocks vas bs δ hp hs
  obtain ⟨R,p,h,dp,wp,op⟩ := FreshBlock.schedule cs
  rw [i,e] at h
  exact ⟨R,p,h,dp.le.trans d,wp.le.trans w,fun ho => op (o ho)⟩

end
end DepthReduction.Manuscript

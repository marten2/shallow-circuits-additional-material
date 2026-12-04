module

public import DepthReduction.Exact.NSYTransport

/-! # Exact tensor semantics of a normalized NSY source clock -/

@[expose] public section

namespace DepthReduction.Exact.SmallRegister.NSYIdealClock

open Circuit NativeBank MixedSelectorClock CleanClockBatch NSYTransport NSYError ObliviousAA
open Circuit.FamilyPreparation
open scoped BigOperators

noncomputable section

/-- A placed gate acts on its factor and leaves any amplitude depending
only on the complementary wires unchanged. -/
theorem gate_factor {A V : Type} [DecidableEq A] [DecidableEq V]
    (e : A ↪ V) (g : CGate A) (ok : g.NativePhase) (ψ : Ket A) (f : Ket V)
    (fixed : ∀ x y, (∀ j ∉ Set.range e, x j = y j) → f x = f y) :
    (g.rename e).act (fun x => ψ (x ∘ e) * f x) =
      fun x => g.act ψ (x ∘ e) * f x := by
  funext x
  have update (a : A) (b : Bool) :
      Function.update x (e a) b ∘ e = Function.update (x ∘ e) a b := by
    funext j
    by_cases h : j = a
    · subst j
      simp
    · simp [Function.update_of_ne h, Function.update_of_ne (fun eq => h (e.injective eq))]
  have upd_fixed (a : A) (b : Bool) : f (Function.update x (e a) b) = f x := by
    apply fixed
    intro j hj
    exact Function.update_of_ne (fun h => hj ⟨a,h.symm⟩) _ _
  have flip (a : A) (ts : Finset A) :
      flipTargets (e a) (ts.map e) x ∘ e = flipTargets a ts (x ∘ e) := by
    funext j
    simp [flipTargets]
  have flip_fixed (a : A) (ts : Finset A) : f (flipTargets (e a) (ts.map e) x) = f x := by
    apply fixed
    intro j hj
    have ne : j ∉ ts.map e := fun h => by
      obtain ⟨k,_,eq⟩ := Finset.mem_map.mp h
      exact hj ⟨k,eq⟩
    simp [flipTargets,ne]
  cases g with
  | native g =>
    cases g with
    | H a =>
      simp only [CGate.rename,Gate.rename,CGate.act,Gate.act,update,upd_fixed,Function.comp_apply,Slots.H]
      ring
    | S a | T a =>
      simp only [CGate.rename,Gate.rename,CGate.act,Gate.act,Function.comp_apply,mul_assoc]
    | cnot a t h =>
      have single : ({t} : Finset A).map e = {e t} := by simp
      simp only [CGate.rename,Gate.rename,CGate.act,Gate.act,← single,flip,flip_fixed]
    | fanout a ts h =>
      simp only [CGate.rename,Gate.rename,CGate.act,Gate.act,flip,flip_fixed]
  | phase a θ =>
    simp only [CGate.rename,CGate.act,Function.comp_apply,mul_assoc]
  | «local» | mcx | cnz => exact ok.elim

variable {I V : Type} {A : I → Type} [∀ i, DecidableEq (A i)] [DecidableEq V]

/-- The placed product amplitudes, including a separate spectator factor. -/
def placedProduct (loc : ((i : I) × A i) ↪ V) (sites : List I)
    (ψ : (i : I) → Ket (A i)) (f : Ket V) : Ket V :=
  fun x => (sites.map fun i => ψ i (fun j => x (loc ⟨i,j⟩))).prod * f x

def siteEmbedding (loc : ((i : I) × A i) ↪ V) (i : I) : A i ↪ V :=
  ⟨fun j => loc ⟨i,j⟩, fun _ _ h => sigma_mk_injective (loc.injective h)⟩

/-- Run every placed factor in source order. Distinct indices give
disjoint site ports even when several gates have the same kind. -/
theorem sweep_placedProduct (loc : ((i : I) × A i) ↪ V)
    (g : (i : I) → CGate (A i)) (ok : ∀ i, (g i).NativePhase)
    (sites : List I) (nd : sites.Nodup) (ψ : (i : I) → Ket (A i)) (f : Ket V)
    (fixed : ∀ x y, (∀ j, (∀ i ∈ sites, ∀ w : A i, loc ⟨i,w⟩ ≠ j) → x j = y j) →
      f x = f y) :
    csweep (sites.map fun i => (g i).rename (siteEmbedding loc i))
        (placedProduct loc sites ψ f) =
      placedProduct loc sites (fun i => (g i).act (ψ i)) f := by
  induction sites generalizing f with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    let e := siteEmbedding loc i
    let k (x : V → Bool) := (g i).act (ψ i) (x ∘ e)
    have step : (g i |>.rename e).act (placedProduct loc (i :: is) ψ f) =
        placedProduct loc is ψ (fun x => k x * f x) := by
      have stable : ∀ x y, (∀ j ∉ Set.range e, x j = y j) →
          placedProduct loc is ψ f x = placedProduct loc is ψ f y := by
        intro x y h
        have prod : (is.map fun j => ψ j (fun w => x (loc ⟨j,w⟩))) =
            (is.map fun j => ψ j (fun w => y (loc ⟨j,w⟩))) := by
          apply List.map_congr_left
          intro j hj
          congr 1
          funext w
          apply h
          rintro ⟨u,eq⟩
          have same : i = j := congrArg Sigma.fst (loc.injective eq)
          exact fresh (same.symm ▸ hj)
        have eqf : f x = f y := fixed x y (fun j hj => h j (fun ⟨u,hu⟩ => hj i List.mem_cons_self u hu))
        simp only [placedProduct,prod,eqf]
      have input : placedProduct loc (i :: is) ψ f =
          fun x => ψ i (x ∘ e) * placedProduct loc is ψ f x := by
        funext x
        simp only [placedProduct,List.map_cons,List.prod_cons]
        change (ψ i (x ∘ e) * _) * _ = _
        rw [mul_assoc]
      rw [input]
      rw [gate_factor e (g i) (ok i) _ _ stable]
      funext x
      simp only [placedProduct,k]
      ring
    change csweep (is.map _) ((g i |>.rename e).act _) = _
    rw [step]
    have tail_fixed : ∀ x y, (∀ j, (∀ k ∈ is, ∀ w : A k, loc ⟨k,w⟩ ≠ j) → x j = y j) →
        k x * f x = k y * f y := by
      intro x y h
      have eqk : k x = k y := by
        apply congrArg ((g i).act (ψ i))
        funext u
        apply h
        intro j hj w eq
        have same : j = i := congrArg Sigma.fst (loc.injective eq)
        exact fresh (same ▸ hj)
      rw [eqk, fixed x y (fun j hj => h j (fun i hi => hj i (List.mem_cons_of_mem _ hi)))]
    rw [ih nd _ tail_fixed]
    funext x
    have point : k x = (g i).act (ψ i) (fun j => x (loc ⟨i,j⟩)) := rfl
    simp only [placedProduct,List.map_cons,List.prod_cons,point]
    ring

omit [∀ i, DecidableEq (A i)] [DecidableEq V] in
private theorem product_eval (loc : ((i : I) × A i) ↪ V)
    (ψ : (i : I) → Ket (A i)) (is : List I) (x : V → Bool) :
    product A ψ is (x ∘ loc ∘ index A is) =
      (is.map fun i => ψ i (fun j => x (loc ⟨i,j⟩))).prod := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change ψ i (fun j => x (loc ⟨i,j⟩)) * product A ψ is (x ∘ loc ∘ index A is) = _
    rw [ih]
    rfl

omit [∀ i, DecidableEq (A i)] [DecidableEq V] in
theorem placedProduct_layout (loc : ((i : I) × A i) ↪ V)
    (is : List I) (nd : is.Nodup) (ψ : (i : I) → Ket (A i))
    (φ : Ket (Unused A loc is nd)) :
    relabel (layout A loc is nd) (tensor (product A ψ is) φ) =
      placedProduct loc is ψ (fun x => φ (fun w => x w.val)) := by
  funext x
  change product A ψ is (x ∘ loc ∘ index A is) * φ (fun w => x w.val) = _
  rw [product_eval]
  rfl

omit [∀ i, DecidableEq (A i)] [DecidableEq V] in
private theorem index_reaches (is : List I) (i : I) (hi : i ∈ is) (u : A i) :
    ∃ t : Bundle A is, index A is t = ⟨i,u⟩ := by
  induction is with
  | nil => simp at hi
  | cons j js ih =>
    rcases List.mem_cons.mp hi with rfl | hm
    · exact ⟨.inl u,rfl⟩
    · obtain ⟨t,ht⟩ := ih hm
      exact ⟨.inr t,ht⟩

theorem sweep_ideal_product (loc : ((i : I) × A i) ↪ V)
    (g : (i : I) → CGate (A i)) (ok : ∀ i, (g i).NativePhase)
    (is : List I) (nd : is.Nodup) (ψ : (i : I) → Ket (A i))
    (φ : Ket (Unused A loc is nd)) :
    csweep (is.map fun i => (g i).rename (siteEmbedding loc i))
        (relabel (layout A loc is nd) (tensor (product A ψ is) φ)) =
      relabel (layout A loc is nd) (tensor (product A (fun i => (g i).act (ψ i)) is) φ) := by
  rw [placedProduct_layout, placedProduct_layout]
  apply sweep_placedProduct loc g ok is nd
  intro x y h
  apply congrArg φ
  funext w
  apply h
  intro i hi u eq
  obtain ⟨t,ht⟩ := index_reaches is i hi u
  apply w.property
  exact ⟨t,by change loc (index A is t) = w.val; rw [ht,eq]⟩

omit [∀ i, DecidableEq (A i)] [DecidableEq V] in
private theorem batchMap_product (P : (i : I) → Ket (A i) →ₗ[ℂ] Ket (A i))
    (ψ : (i : I) → Ket (A i)) (is : List I) :
    batchMap P is (product A ψ is) = product A (fun i => P i (ψ i)) is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change pairMap (P i) (batchMap P is) (tensor (ψ i) (product A ψ is)) = _
    rw [pairMap_tensor, ih]
    rfl

/-- The placed tensor and the canonical gate sweep agree as operators
on all kets. The proof compares their computational-basis columns. -/
theorem ideal_clock_tensor {I V : Type} {A : I → Type}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [Fintype V] [DecidableEq V]
    (loc : ((i : I) × A i) ↪ V)
    (g : (i : I) → CGate (A i)) (ok : ∀ i, (g i).NativePhase)
    (is : List I) (nd : is.Nodup) :
    let e := layout A loc is nd
    let D := Unused A loc is nd
    registerOp (csweepLinear (is.map fun i => (g i).rename (siteEmbedding loc i))) =
      (Manuscript.wireIsometry e).toContinuousLinearMap.comp
        ((Manuscript.tensorOp (batchOperator (fun i => registerOp (g i).linear) is)
          (ContinuousLinearMap.id ℂ (RegisterKet D))).comp
            (Manuscript.wireIsometry e.symm).toContinuousLinearMap) := by
  classical
  dsimp only
  let e := layout A loc is nd
  let D := Unused A loc is nd
  have pair := registerOp_pairMap (batchMap (fun i => (g i).linear) is)
    (LinearMap.id : Ket D →ₗ[ℂ] Ket D)
  change _ = Manuscript.tensorOp _ (ContinuousLinearMap.id ℂ (RegisterKet D)) at pair
  rw [← registerOp_batchMap, ← pair]
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (V → Bool) ℂ).toBasis.ext
  intro x
  apply WithLp.ofLp_injective
  have bx : ((EuclideanSpace.basisFun (V → Bool) ℂ).toBasis x).ofLp = basis x := by
    funext y
    simp [EuclideanSpace.basisFun_apply,EuclideanSpace.single,basis,eq_comm]
  change csweepLinear _ ((EuclideanSpace.basisFun (V → Bool) ℂ).toBasis x).ofLp =
    relabel e (pairMap (batchMap (fun i => (g i).linear) is) LinearMap.id
      (relabel e.symm ((EuclideanSpace.basisFun (V → Bool) ℂ).toBasis x).ofLp))
  rw [bx,csweepLinear_apply]
  let ψ (i : I) : Ket (A i) := basis (fun j => x (loc ⟨i,j⟩))
  let φ : Ket D := basis (fun w => x w.val)
  have pack : relabel e (tensor (product A ψ is) φ) = basis x := by
    change relabel e (tensor (product A (fun i => basis (fun j => x (loc ⟨i,j⟩))) is) φ) = _
    rw [product_basis A (fun z => x (loc z)), ← tensor_basis]
    have coords : Sum.elim (fun a => x (loc (index A is a))) (fun w : D => x w.val) = x ∘ e := by
      funext j
      cases j <;> rfl
    change relabel e (basis (Sum.elim (fun a => x (loc (index A is a))) (fun w : D => x w.val))) = _
    rw [coords]
    funext y
    have eq : y ∘ e = x ∘ e ↔ y = x :=
      ⟨fun h => funext (fun z => by simpa using congrFun h (e.symm z)), fun h => h ▸ rfl⟩
    simp [relabel,basis,eq]
  rw [← pack,sweep_ideal_product loc g ok is nd ψ φ]
  have unpack : relabel e.symm (relabel e (tensor (product A ψ is) φ)) = tensor (product A ψ is) φ := by
    funext y
    apply congrArg (tensor (product A ψ is) φ)
    funext j
    exact congrArg y (e.symm_apply_apply j)
  rw [unpack,pairMap_tensor,batchMap_product]
  rfl

/-- Isometric wire transport followed by its inverse. -/
theorem wire_cancel {L V : Type} [Fintype L] [Fintype V] [DecidableEq L] [DecidableEq V]
    (e : L ≃ V) :
    (Manuscript.wireIsometry e.symm).toContinuousLinearMap.comp
      (Manuscript.wireIsometry e).toContinuousLinearMap = ContinuousLinearMap.id ℂ _ := by
  ext ψ x
  change ψ ((x ∘ e.symm) ∘ e) = ψ x
  apply congrArg ψ.ofLp
  funext j
  exact congrArg x (e.symm_apply_apply j)

/-- Initializing each private reference commutes with the ideal clock.
The right side applies the original gate sweep before initializing
references. The left side is the placed tensor of ideal initialized
site maps, in exactly the chosen output layout. -/
theorem ideal_clock_initialized {I V Z : Type} {A B : I → Type}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    [Fintype V] [DecidableEq V] [Fintype Z] [DecidableEq Z]
    (loc : ((i : I) × A i) ↪ V)
    (g : (i : I) → CGate (A i)) (ok : ∀ i, (g i).NativePhase)
    (is : List I) (nd : is.Nodup)
    (J : (i : I) → RegisterKet (A i) →L[ℂ] RegisterKet (B i))
    (out : Bundle B is ⊕ Unused A loc is nd ≃ Z) :
    let e := layout A loc is nd
    let D := Unused A loc is nd
    let init := (Manuscript.wireIsometry out).toContinuousLinearMap.comp
      ((Manuscript.tensorOp (batchOperator J is) (ContinuousLinearMap.id ℂ (RegisterKet D))).comp
        (Manuscript.wireIsometry e.symm).toContinuousLinearMap)
    (Manuscript.wireIsometry out).toContinuousLinearMap.comp
      ((Manuscript.tensorOp (batchOperator (fun i => (J i).comp (registerOp (g i).linear)) is)
        (ContinuousLinearMap.id ℂ (RegisterKet D))).comp
          (Manuscript.wireIsometry e.symm).toContinuousLinearMap) =
      init.comp (registerOp (csweepLinear (is.map fun i => (g i).rename (siteEmbedding loc i)))) := by
  dsimp only
  rw [ideal_clock_tensor loc g ok is nd]
  simp only [← ContinuousLinearMap.comp_assoc]
  rw [ContinuousLinearMap.comp_assoc
      ((Manuscript.wireIsometry out).toContinuousLinearMap.comp (Manuscript.tensorOp _ _))
      (Manuscript.wireIsometry (layout A loc is nd).symm).toContinuousLinearMap
      (Manuscript.wireIsometry (layout A loc is nd)).toContinuousLinearMap,
    wire_cancel, ContinuousLinearMap.comp_id]
  conv_rhs =>
    lhs
    rw [ContinuousLinearMap.comp_assoc, Manuscript.tensorOp_comp, batchOperator_comp,
      ContinuousLinearMap.id_comp]

/-- Every normalized source clock has an exact initialized tensor
description using its recovered disjoint support sites. -/
theorem normalized_clock_initialized {V Z : Type} [Fintype V] [DecidableEq V]
    [Fintype Z] [DecidableEq Z] (l : CLayer V) (ok : ∀ g ∈ l.gates, g.NativePhase)
    {B : NSYClock.Site l → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    (J : (i : NSYClock.Site l) → RegisterKet (NSYClock.Wires l i) →L[ℂ] RegisterKet (B i))
    (out : Bundle B (List.finRange l.gates.length) ⊕
      Unused (NSYClock.Wires l) (NSYClock.placement l) (List.finRange l.gates.length)
      (List.nodup_finRange _) ≃ Z) :
    let is := List.finRange l.gates.length
    let A := NSYClock.Wires l
    let loc := NSYClock.placement l
    let nd := List.nodup_finRange l.gates.length
    let D := Unused A loc is nd
    let e := layout A loc is nd
    let pack (T : (i : NSYClock.Site l) → RegisterKet (A i) →L[ℂ] RegisterKet (B i)) :=
      (Manuscript.wireIsometry out).toContinuousLinearMap.comp
        ((Manuscript.tensorOp (batchOperator T is) (ContinuousLinearMap.id ℂ (RegisterKet D))).comp
          (Manuscript.wireIsometry e.symm).toContinuousLinearMap)
    ∃ (g : (i : NSYClock.Site l) → CGate (A i)),
      (∀ i, (g i).NativePhase) ∧ (∀ i, (g i).rename (siteEmbedding loc i) = l.gates.get i) ∧
      pack (fun i => (J i).comp (registerOp (g i).linear)) =
        (pack J).comp (registerOp (csweepLinear l.gates)) := by
  dsimp only
  classical
  have restrict (i : NSYClock.Site l) :
      ∃ g : CGate (NSYClock.Wires l i), g.NativePhase ∧
        g.rename (siteEmbedding (NSYClock.placement l) i) = l.gates.get i :=
    NSYClock.restrict_gate _ (ok _ (List.get_mem _ _))
  choose g h using restrict
  refine ⟨g,fun i => (h i).1,fun i => (h i).2,?_⟩
  have eq := ideal_clock_initialized (NSYClock.placement l) g (fun i => (h i).1)
    (List.finRange l.gates.length) (List.nodup_finRange _) J out
  have gs : (List.finRange l.gates.length).map (fun i => (g i).rename
      (siteEmbedding (NSYClock.placement l) i)) = l.gates := by
    rw [← List.ofFn_eq_map]
    exact (congrArg List.ofFn (funext fun i => (h i).2)).trans (List.ofFn_get _)
  dsimp only at eq
  rwa [gs] at eq

/-- Adding the shared selector to the initialized clock retains the
inactive identity and uses the canonical source sweep on the active slice. -/
theorem initialized_selector_eq {V Z : Type} [Fintype V] [DecidableEq V]
    [Fintype Z] [DecidableEq Z] (l : CLayer V)
    (J T : RegisterKet V →L[ℂ] RegisterKet Z)
    (active : T = J.comp (registerOp (csweepLinear l.gates))) :
    selectorOp J T = (selectorOp J J).comp
      (selectorOp (ContinuousLinearMap.id ℂ _) (registerOp (csweepLinear l.gates))) := by
  rw [selectorOp_comp, ContinuousLinearMap.comp_id, active]

/-- The selected ideal clock fold adds a single exterior control to
the entire phase-one source. The inactive branch stays exactly idle. -/
theorem ideal_selected_fold {V : Type} [Fintype V] [DecidableEq V]
    (p : CProgram V) (ψ : RegisterKet (V ⊕ GuardedNative.Bit)) :
    p.foldl (fun x l => selectorOp (ContinuousLinearMap.id ℂ _)
      (registerOp (csweepLinear l.gates)) x) ψ =
      selectorOp (ContinuousLinearMap.id ℂ _) (registerOp (crunLinear p)) ψ := by
  induction p generalizing ψ with
  | nil =>
    ext x
    have cfg : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
      funext j
      cases j <;> rfl
    change ψ x = ((if x (.inr 0) then ContinuousLinearMap.id ℂ (RegisterKet V)
      else ContinuousLinearMap.id ℂ (RegisterKet V))
      (WithLp.toLp 2 (Spectator.slice ψ.ofLp (x ∘ Sum.inr)))) (x ∘ Sum.inl)
    simp only [ite_self,ContinuousLinearMap.id_apply]
    exact (congrArg ψ.ofLp cfg).symm
  | cons l p ih =>
    rw [List.foldl_cons,ih]
    change ((selectorOp (ContinuousLinearMap.id ℂ _) (registerOp (crunLinear p))).comp
      (selectorOp (ContinuousLinearMap.id ℂ _) (registerOp (csweepLinear l.gates)))) ψ = _
    rw [selectorOp_comp,ContinuousLinearMap.id_comp]
    rfl

/-- Move the shared selector past an unchanged spectator register. -/
def selectorLast (A D : Type) :
    (A ⊕ GuardedNative.Bit) ⊕ D ≃ (A ⊕ D) ⊕ GuardedNative.Bit :=
  (Equiv.sumAssoc A GuardedNative.Bit D).trans
    ((Equiv.sumCongr (Equiv.refl A) (Equiv.sumComm GuardedNative.Bit D)).trans
      (Equiv.sumAssoc A D GuardedNative.Bit).symm)

/-- Tensoring spectators commutes with the selector, up to the same
fixed wire permutation on the input and output layouts. -/
theorem selector_tensor_reorder {A B D : Type}
    [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
    (J T : RegisterKet A →L[ℂ] RegisterKet B) :
    (Manuscript.wireIsometry (selectorLast B D)).toContinuousLinearMap.comp
      (Manuscript.tensorOp (selectorOp J T) (ContinuousLinearMap.id ℂ (RegisterKet D))) =
    (selectorOp (Manuscript.tensorOp J (ContinuousLinearMap.id ℂ (RegisterKet D)))
      (Manuscript.tensorOp T (ContinuousLinearMap.id ℂ (RegisterKet D)))).comp
        (Manuscript.wireIsometry (selectorLast A D)).toContinuousLinearMap := by
  apply Manuscript.ext_tensor
  intro ψ φ
  rw [ContinuousLinearMap.comp_apply, Manuscript.tensorOp_tensor, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply]
  ext x
  let c := x ∘ Sum.inr
  let a := x ∘ Sum.inl ∘ Sum.inl
  let b := x ∘ Sum.inl ∘ Sum.inr
  let ψc : RegisterKet A := WithLp.toLp 2 (Spectator.slice ψ.ofLp c)
  have inp : (WithLp.toLp 2 (Spectator.slice
      (Manuscript.wireIsometry (selectorLast A D) (Manuscript.tensorKet ψ φ)).ofLp c) :
      RegisterKet (A ⊕ D)) = Manuscript.tensorKet ψc φ := by
    ext y
    change ψ ((Sum.elim y c ∘ selectorLast A D) ∘ Sum.inl) *
      φ ((Sum.elim y c ∘ selectorLast A D) ∘ Sum.inr) =
      ψ (Sum.elim (y ∘ Sum.inl) c) * φ (y ∘ Sum.inr)
    have left : (Sum.elim y c ∘ selectorLast A D) ∘ Sum.inl = Sum.elim (y ∘ Sum.inl) c := by
      funext j
      cases j <;> rfl
    have right : (Sum.elim y c ∘ selectorLast A D) ∘ Sum.inr = y ∘ Sum.inr := by
      funext j
      rfl
    rw [left,right]
  change ((if c 0 then T else J) ψc) a * φ b =
    ((if c 0 then Manuscript.tensorOp T (ContinuousLinearMap.id ℂ _)
      else Manuscript.tensorOp J (ContinuousLinearMap.id ℂ _))
        (WithLp.toLp 2 (Spectator.slice
          (Manuscript.wireIsometry (selectorLast A D) (Manuscript.tensorKet ψ φ)).ofLp c))) (x ∘ Sum.inl)
  rw [inp]
  cases c 0 <;> simp only [Bool.false_eq_true, ite_false, ite_true,
    Manuscript.tensorOp_tensor, ContinuousLinearMap.id_apply] <;> rfl

/-- Data wire permutations act on both selector slices in the same way. -/
theorem selector_wire_transport {A B V Z : Type}
    [Fintype A] [Fintype B] [Fintype V] [Fintype Z]
    [DecidableEq A] [DecidableEq B] [DecidableEq V] [DecidableEq Z]
    (e : A ≃ V) (out : B ≃ Z)
    (J T : RegisterKet A →L[ℂ] RegisterKet B) :
    let pre := (Manuscript.wireIsometry e.symm).toContinuousLinearMap
    let post := (Manuscript.wireIsometry out).toContinuousLinearMap
    let bit := Equiv.refl GuardedNative.Bit
    (Manuscript.wireIsometry (Equiv.sumCongr out bit)).toContinuousLinearMap.comp
      ((selectorOp J T).comp
        (Manuscript.wireIsometry (Equiv.sumCongr e.symm bit)).toContinuousLinearMap) =
      selectorOp (post.comp (J.comp pre)) (post.comp (T.comp pre)) := by
  dsimp only
  ext ψ x
  let c := x ∘ Sum.inr
  let a := x ∘ Sum.inl
  let pre := Manuscript.wireIsometry e.symm
  let y := (Manuscript.wireIsometry (Equiv.sumCongr e.symm (Equiv.refl GuardedNative.Bit))) ψ
  have slice : (WithLp.toLp 2 (Spectator.slice y.ofLp c) : RegisterKet A) =
      pre (WithLp.toLp 2 (Spectator.slice ψ.ofLp c)) := by
    ext z
    apply congrArg ψ.ofLp
    funext j
    cases j <;> rfl
  change ((if c 0 then T else J) (WithLp.toLp 2 (Spectator.slice y.ofLp c))) (a ∘ out) = _
  rw [slice]
  let post := Manuscript.wireIsometry out
  change _ = (if c 0 then post.toContinuousLinearMap.comp (T.comp pre.toContinuousLinearMap)
    else post.toContinuousLinearMap.comp (J.comp pre.toContinuousLinearMap))
      (WithLp.toLp 2 (Spectator.slice ψ.ofLp c)) a
  cases c 0 <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> rfl

theorem wire_trans {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] (e : A ≃ B) (f : B ≃ C) :
    (Manuscript.wireIsometry (e.trans f)).toContinuousLinearMap =
      (Manuscript.wireIsometry f).toContinuousLinearMap.comp
        (Manuscript.wireIsometry e).toContinuousLinearMap := rfl

/-- This is the selector placement used by the physical batch: the
selector precedes the spectator register in the split layout and
follows the entire data register in the common layout. -/
def selectorLayout {A D V : Type} (e : A ⊕ D ≃ V) :
    (A ⊕ GuardedNative.Bit) ⊕ D ≃ V ⊕ GuardedNative.Bit :=
  (selectorLast A D).trans (Equiv.sumCongr e (Equiv.refl GuardedNative.Bit))

theorem placed_selector_tensor {A B D V Z : Type}
    [Fintype A] [Fintype B] [Fintype D] [Fintype V] [Fintype Z]
    [DecidableEq A] [DecidableEq B] [DecidableEq D] [DecidableEq V] [DecidableEq Z]
    (e : A ⊕ D ≃ V) (out : B ⊕ D ≃ Z)
    (J T : RegisterKet A →L[ℂ] RegisterKet B) :
    let pre := (Manuscript.wireIsometry e.symm).toContinuousLinearMap
    let post := (Manuscript.wireIsometry out).toContinuousLinearMap
    let pack (P : RegisterKet A →L[ℂ] RegisterKet B) :=
      post.comp ((Manuscript.tensorOp P (ContinuousLinearMap.id ℂ (RegisterKet D))).comp pre)
    (Manuscript.wireIsometry (selectorLayout out)).toContinuousLinearMap.comp
      ((Manuscript.tensorOp (selectorOp J T) (ContinuousLinearMap.id ℂ (RegisterKet D))).comp
        (Manuscript.wireIsometry (selectorLayout e).symm).toContinuousLinearMap) =
      selectorOp (pack J) (pack T) := by
  dsimp only
  unfold selectorLayout
  rw [Equiv.symm_trans, Equiv.sumCongr_symm]
  simp only [Equiv.refl_symm, wire_trans, ← ContinuousLinearMap.comp_assoc]
  let post := (Manuscript.wireIsometry (Equiv.sumCongr out (Equiv.refl GuardedNative.Bit))).toContinuousLinearMap
  let pre := (Manuscript.wireIsometry (Equiv.sumCongr e.symm (Equiv.refl GuardedNative.Bit))).toContinuousLinearMap
  let a := (Manuscript.wireIsometry (selectorLast A D)).toContinuousLinearMap
  let ai := (Manuscript.wireIsometry (selectorLast A D).symm).toContinuousLinearMap
  let b := (Manuscript.wireIsometry (selectorLast B D)).toContinuousLinearMap
  let X := Manuscript.tensorOp (selectorOp J T) (ContinuousLinearMap.id ℂ (RegisterKet D))
  let Y := selectorOp (Manuscript.tensorOp J (ContinuousLinearMap.id ℂ (RegisterKet D)))
    (Manuscript.tensorOp T (ContinuousLinearMap.id ℂ (RegisterKet D)))
  change (((post.comp b).comp X).comp ai).comp pre = _
  rw [ContinuousLinearMap.comp_assoc post b X, selector_tensor_reorder J T,
    ← ContinuousLinearMap.comp_assoc post Y a,
    ContinuousLinearMap.comp_assoc (post.comp Y) a ai]
  have cancel : a.comp ai = ContinuousLinearMap.id ℂ _ := wire_cancel (selectorLast A D).symm
  rw [cancel,ContinuousLinearMap.comp_id,ContinuousLinearMap.comp_assoc]
  exact selector_wire_transport e out _ _

/-- The placed ideal tensor on the physical shared-selector layout
equals the canonical controlled source clock followed by reference
initialization. The same recovered gates can be used in the native
replacement and in this equality. -/
theorem ideal_placed_selected_clock {I V Z : Type} {A B : I → Type}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    [Fintype V] [DecidableEq V] [Fintype Z] [DecidableEq Z]
    (loc : ((i : I) × A i) ↪ V)
    (g : (i : I) → CGate (A i)) (ok : ∀ i, (g i).NativePhase)
    (is : List I) (nd : is.Nodup)
    (l : CLayer V) (recovered : (is.map fun i => (g i).rename (siteEmbedding loc i)) = l.gates)
    (J : (i : I) → RegisterKet (A i) →L[ℂ] RegisterKet (B i))
    (out : Bundle B is ⊕ Unused A loc is nd ≃ Z) :
    let e := layout A loc is nd
    let D := Unused A loc is nd
    let init := (Manuscript.wireIsometry out).toContinuousLinearMap.comp
      ((Manuscript.tensorOp (batchOperator J is) (ContinuousLinearMap.id ℂ (RegisterKet D))).comp
        (Manuscript.wireIsometry e.symm).toContinuousLinearMap)
    let T := batchOperator (fun i => (J i).comp (registerOp (g i).linear)) is
    (Manuscript.wireIsometry (selectorLayout out)).toContinuousLinearMap.comp
      ((Manuscript.tensorOp (selectorOp (batchOperator J is) T)
        (ContinuousLinearMap.id ℂ (RegisterKet D))).comp
          (Manuscript.wireIsometry (selectorLayout e).symm).toContinuousLinearMap) =
      (selectorOp init init).comp
        (selectorOp (ContinuousLinearMap.id ℂ _) (registerOp (csweepLinear l.gates))) := by
  dsimp only
  rw [placed_selector_tensor]
  dsimp only
  have h := ideal_clock_initialized loc g ok is nd J out
  dsimp only at h
  rw [recovered] at h
  rw [h, selectorOp_comp, ContinuousLinearMap.comp_id]

/-- Place a site tensor alongside a spectator on the common input
and output layouts. -/
def placeTensor {A B D V Z : Type}
    [Fintype A] [Fintype B] [Fintype D] [Fintype V] [Fintype Z]
    [DecidableEq A] [DecidableEq B] [DecidableEq D] [DecidableEq V] [DecidableEq Z]
    (e : A ⊕ D ≃ V) (out : B ⊕ D ≃ Z)
    (P : RegisterKet A →L[ℂ] RegisterKet B) : RegisterKet V →L[ℂ] RegisterKet Z :=
  (Manuscript.wireIsometry out).toContinuousLinearMap.comp
    ((Manuscript.tensorOp P (ContinuousLinearMap.id ℂ (RegisterKet D))).comp
      (Manuscript.wireIsometry e.symm).toContinuousLinearMap)

theorem placeTensor_comp {A B C D V Y Z : Type}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype V] [Fintype Y] [Fintype Z]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    [DecidableEq V] [DecidableEq Y] [DecidableEq Z]
    (e : A ⊕ D ≃ V) (mid : B ⊕ D ≃ Y) (out : C ⊕ D ≃ Z)
    (P : RegisterKet A →L[ℂ] RegisterKet B) (Q : RegisterKet B →L[ℂ] RegisterKet C) :
    (placeTensor mid out Q).comp (placeTensor e mid P) = placeTensor e out (Q.comp P) := by
  simp only [placeTensor, ← ContinuousLinearMap.comp_assoc]
  rw [ContinuousLinearMap.comp_assoc
      ((Manuscript.wireIsometry out).toContinuousLinearMap.comp (Manuscript.tensorOp _ _))
      (Manuscript.wireIsometry mid.symm).toContinuousLinearMap
      (Manuscript.wireIsometry mid).toContinuousLinearMap,
    wire_cancel, ContinuousLinearMap.comp_id]
  conv_lhs =>
    lhs
    rw [ContinuousLinearMap.comp_assoc, Manuscript.tensorOp_comp, ContinuousLinearMap.id_comp]

theorem placeTensor_error {A B D V Z : Type}
    [Fintype A] [Fintype B] [Fintype D] [Fintype V] [Fintype Z]
    [DecidableEq A] [DecidableEq B] [DecidableEq D] [DecidableEq V] [DecidableEq Z]
    (e : A ⊕ D ≃ V) (out : B ⊕ D ≃ Z) (P T : RegisterKet A →L[ℂ] RegisterKet B)
    {ε : ℝ} (close : ‖P-T‖ ≤ ε) :
    ‖placeTensor e out P - placeTensor e out T‖ ≤ ε := by
  let id := ContinuousLinearMap.id ℂ (RegisterKet D)
  have diff : Manuscript.tensorOp P id - Manuscript.tensorOp T id = Manuscript.tensorOp (P-T) id := by
    apply Manuscript.ext_tensor
    intro x y
    ext z
    simp only [sub_apply, Manuscript.tensorOp_tensor, PiLp.sub_apply]
    simp only [Manuscript.tensorKet, tensor, PiLp.sub_apply]
    ring
  have b : ‖Manuscript.tensorOp (P-T) id‖ ≤ ε :=
    (Manuscript.norm_tensorOp_le _ _).trans <|
      (mul_le_mul close ContinuousLinearMap.norm_id_le (norm_nonneg _) ((norm_nonneg _).trans close)).trans_eq (mul_one _)
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans close)
  intro x
  have bd : ‖Manuscript.tensorOp P id - Manuscript.tensorOp T id‖ ≤ ε := by
    rw [diff]
    exact b
  simpa only [sub_apply, placeTensor, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap] using
    sandwich_absolute_error (Manuscript.wireIsometry e.symm) (Manuscript.wireIsometry out)
      (Manuscript.tensorOp P id) (Manuscript.tensorOp T id) bd x

/-- Per-site certificates suffice for the actual common-layout clock
error against its canonical source. The estimate includes all retained
reference outputs, before any zero projection. -/
theorem native_placed_clock_error_with_inactive {I V Z E M : Type} {A B F : I → Type}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    [Fintype V] [DecidableEq V] [Fintype Z] [DecidableEq Z]
    [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M]
    (loc : ((i : I) × A i) ↪ V)
    (g : (i : I) → CGate (A i)) (ok : ∀ i, (g i).NativePhase)
    (is : List I) (nd : is.Nodup)
    (l : CLayer V) (recovered : (is.map fun i => (g i).rename (siteEmbedding loc i)) = l.gates)
    (J : (i : I) → RegisterKet (A i) →L[ℂ] RegisterKet (B i))
    (out : Bundle B is ⊕ Unused A loc is nd ≃ Z)
    (work : (Bundle (fun _ : I => GuardedNative.Bit) is ⊕ Bundle F is) ⊕ E ≃ M)
    (p : (i : I) → Program ((B i ⊕ GuardedNative.Bit) ⊕ F i))
    (P : (i : I) → Ket (B i) →ₗ[ℂ] Ket (B i))
    (hp : ∀ i ψ, run (p i) (cleanInput ψ) =
      cleanInput (ControlledPauliBlock.controlledMap (P i) ψ))
    (ε : I → ℝ)
    (p₁ : ∀ i, ‖(registerOp (P i)).comp (J i)‖ ≤ 1)
    (t₁ : ∀ i, ‖(J i).comp (registerOp (g i).linear)‖ ≤ 1)
    (close : ∀ i, ‖(registerOp (P i)).comp (J i) - (J i).comp (registerOp (g i).linear)‖ ≤ ε i) :
    let e := layout A loc is nd
    let init := placeTensor e out (batchOperator J is)
    let embed := (cleanEmbedding (Z ⊕ GuardedNative.Bit) M).toContinuousLinearMap
    ∃ r : Program ((Z ⊕ GuardedNative.Bit) ⊕ M),
      depth r = (is.map fun i => depth (p i)).foldr max 0 + 2 ∧
      ‖(Manuscript.nativeIsometry r).toContinuousLinearMap.comp (embed.comp (selectorOp init init)) -
        embed.comp ((selectorOp init init).comp
          (selectorOp (ContinuousLinearMap.id ℂ _) (registerOp (csweepLinear l.gates))))‖ ≤
        (is.map ε).sum ∧
      (∀ ψ, SelectorInactive ψ →
        Manuscript.nativeIsometry r (embed (selectorOp init init ψ)) =
          embed (selectorOp init init ψ)) := by
  dsimp only
  let e := layout A loc is nd
  let init := placeTensor e out (batchOperator J is)
  let embed := (cleanEmbedding (Z ⊕ GuardedNative.Bit) M).toContinuousLinearMap
  let Q := batchOperator (fun i => registerOp (P i)) is
  let R := batchOperator (fun i => (registerOp (P i)).comp (J i)) is
  let T := batchOperator (fun i => (J i).comp (registerOp (g i).linear)) is
  obtain ⟨r,d,h⟩ := native_batch_placed_operator p P hp is (selectorLayout out) work
  have act : (Manuscript.nativeIsometry r).toContinuousLinearMap.comp (embed.comp (selectorOp init init)) =
      embed.comp (selectorOp init (placeTensor e out R)) := by
    rw [← ContinuousLinearMap.comp_assoc,h, ContinuousLinearMap.comp_assoc]
    rw [placed_selector_tensor out out]
    change embed.comp ((selectorOp (placeTensor out out (ContinuousLinearMap.id ℂ _))
      (placeTensor out out Q)).comp (selectorOp init init)) = _
    rw [selectorOp_comp, placeTensor_comp, placeTensor_comp, ContinuousLinearMap.id_comp,
      batchOperator_comp]
  have ideal : placeTensor e out T = init.comp (registerOp (csweepLinear l.gates)) := by
    have eq := ideal_clock_initialized loc g ok is nd J out
    dsimp only at eq
    rwa [recovered] at eq
  refine ⟨r,d,?_,?_⟩
  · change ‖(Manuscript.nativeIsometry r).toContinuousLinearMap.comp (embed.comp (selectorOp init init)) -
      embed.comp ((selectorOp init init).comp
        (selectorOp (ContinuousLinearMap.id ℂ _) (registerOp (csweepLinear l.gates))))‖ ≤ _
    rw [act, ← initialized_selector_eq l init (placeTensor e out T) ideal, ← ContinuousLinearMap.comp_sub]
    have err := selectorOp_error init (placeTensor e out R) (placeTensor e out T)
      (placeTensor_error e out R T (batch_absolute_error _ _ ε p₁ t₁ close is))
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul (Manuscript.isometry_opNorm_le_one _) err (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
  · intro ψ hψ
    have eq := congrArg (fun (t : RegisterKet (V ⊕ GuardedNative.Bit) →L[ℂ]
      RegisterKet ((Z ⊕ GuardedNative.Bit) ⊕ M)) => t ψ) act
    change Manuscript.nativeIsometry r (embed (selectorOp init init ψ)) =
      embed (selectorOp init (placeTensor e out R) ψ) at eq
    exact eq.trans (congrArg embed (selectorOp_inactive init _ _ ψ hψ))

/-- Per-site certificates suffice for the actual common-layout clock
error against its canonical source. The estimate includes all retained
reference outputs, before any zero projection. -/
theorem native_placed_clock_error {I V Z E M : Type} {A B F : I → Type}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    [Fintype V] [DecidableEq V] [Fintype Z] [DecidableEq Z]
    [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M]
    (loc : ((i : I) × A i) ↪ V)
    (g : (i : I) → CGate (A i)) (ok : ∀ i, (g i).NativePhase)
    (is : List I) (nd : is.Nodup)
    (l : CLayer V) (recovered : (is.map fun i => (g i).rename (siteEmbedding loc i)) = l.gates)
    (J : (i : I) → RegisterKet (A i) →L[ℂ] RegisterKet (B i))
    (out : Bundle B is ⊕ Unused A loc is nd ≃ Z)
    (work : (Bundle (fun _ : I => GuardedNative.Bit) is ⊕ Bundle F is) ⊕ E ≃ M)
    (p : (i : I) → Program ((B i ⊕ GuardedNative.Bit) ⊕ F i))
    (P : (i : I) → Ket (B i) →ₗ[ℂ] Ket (B i))
    (hp : ∀ i ψ, run (p i) (cleanInput ψ) =
      cleanInput (ControlledPauliBlock.controlledMap (P i) ψ))
    (ε : I → ℝ)
    (p₁ : ∀ i, ‖(registerOp (P i)).comp (J i)‖ ≤ 1)
    (t₁ : ∀ i, ‖(J i).comp (registerOp (g i).linear)‖ ≤ 1)
    (close : ∀ i, ‖(registerOp (P i)).comp (J i) - (J i).comp (registerOp (g i).linear)‖ ≤ ε i) :
    let e := layout A loc is nd
    let init := placeTensor e out (batchOperator J is)
    let embed := (cleanEmbedding (Z ⊕ GuardedNative.Bit) M).toContinuousLinearMap
    ∃ r : Program ((Z ⊕ GuardedNative.Bit) ⊕ M),
      depth r = (is.map fun i => depth (p i)).foldr max 0 + 2 ∧
      ‖(Manuscript.nativeIsometry r).toContinuousLinearMap.comp (embed.comp (selectorOp init init)) -
        embed.comp ((selectorOp init init).comp
          (selectorOp (ContinuousLinearMap.id ℂ _) (registerOp (csweepLinear l.gates))))‖ ≤
        (is.map ε).sum := by
  dsimp only
  obtain ⟨r,d,h,_⟩ := native_placed_clock_error_with_inactive loc g ok is nd l recovered J out work
    p P hp ε p₁ t₁ close
  exact ⟨r,d,h⟩

/-- Separate retained logical data and private reference wires after
tensoring the site initialization maps. -/
def bundleCleanLayout {I : Type} (A R : I → Type) : (is : List I) →
    Bundle (fun i => A i ⊕ R i) is ≃ Bundle A is ⊕ Bundle R is
  | [] => (Equiv.sumEmpty Empty Empty).symm
  | i :: is => (Equiv.sumCongr (Equiv.refl (A i ⊕ R i)) (bundleCleanLayout A R is)).trans
      (parallelLayout (A i) (Bundle A is) (R i) (Bundle R is))

/-- The tensor of the local clean reference initializations is one
clean embedding after wire regrouping. -/
theorem batch_clean_initialization {I : Type} {A R : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (R i)] (is : List I) :
    (Manuscript.wireIsometry (bundleCleanLayout A R is)).toContinuousLinearMap.comp
      (batchOperator (fun i => (cleanEmbedding (A i) (R i)).toContinuousLinearMap) is) =
      (cleanEmbedding (Bundle A is) (Bundle R is)).toContinuousLinearMap := by
  induction is with
  | nil =>
    ext ψ x
    change ψ (x ∘ bundleCleanLayout A R []) = cleanEmbedding (Bundle A []) (Bundle R []) ψ x
    have h : ∀ a : Bundle R [], x (.inr a) = false := fun a => nomatch a
    calc
      _ = cleanInput (A := Bundle R []) ψ.ofLp x := by
        unfold cleanInput
        rw [ite_eq_left h]
        apply congrArg ψ.ofLp
        funext j
        exact nomatch j
      _ = _ := (cleanEmbedding_apply ψ x).symm
  | cons i is ih =>
    let e := bundleCleanLayout A R is
    let J (j : I) := (cleanEmbedding (A j) (R j)).toContinuousLinearMap
    let G := batchOperator J is
    let W := Manuscript.wireIsometry e
    let e' := parallelLayout (A i) (Bundle A is) (R i) (Bundle R is)
    change (Manuscript.wireIsometry ((Equiv.sumCongr (Equiv.refl (A i ⊕ R i)) e).trans e')).toContinuousLinearMap.comp
      (Manuscript.tensorOp (J i) G) = _
    apply Manuscript.ext_tensor
    intro x y
    have tail : W (G y) = cleanEmbedding (Bundle A is) (Bundle R is) y :=
      congrArg (fun h : RegisterKet (Bundle A is) →L[ℂ] RegisterKet (Bundle A is ⊕ Bundle R is) => h y) ih
    rw [ContinuousLinearMap.comp_apply, Manuscript.tensorOp_tensor]
    apply WithLp.ofLp_injective
    change relabel ((Equiv.sumCongr (Equiv.refl (A i ⊕ R i)) e).trans e')
        (tensor (J i x).ofLp (G y).ofLp) =
      (cleanEmbedding (A i ⊕ Bundle A is) (R i ⊕ Bundle R is) (Manuscript.tensorKet x y)).ofLp
    have move : relabel ((Equiv.sumCongr (Equiv.refl (A i ⊕ R i)) e).trans e')
        (tensor (J i x).ofLp (G y).ofLp) =
        relabel e' (tensor (J i x).ofLp (W (G y)).ofLp) := by
      funext z
      rfl
    rw [move,tail]
    have init {U S : Type} [Fintype U] [Fintype S] [DecidableEq U] [DecidableEq S]
        (ψ : RegisterKet U) : (cleanEmbedding U S ψ).ofLp = cleanInput ψ.ofLp := by
      funext z
      exact cleanEmbedding_apply _ z
    change relabel e' (tensor (cleanEmbedding (A i) (R i) x).ofLp
      (cleanEmbedding (Bundle A is) (Bundle R is) y).ofLp) = _
    rw [init,init,init]
    exact parallelLayout_clean_tensor x.ofLp y.ofLp

/-- Route a factored site reference bank back to the clean suffix of
the original ambient data register. -/
def placedCleanLayout {I V : Type} (A R : I → Type) (is : List I) (D : Type)
    (e : Bundle A is ⊕ D ≃ V) : Bundle (fun i => A i ⊕ R i) is ⊕ D ≃ V ⊕ Bundle R is :=
  (Equiv.sumCongr (bundleCleanLayout A R is) (Equiv.refl D)).trans
    ((Equiv.sumAssoc (Bundle A is) (Bundle R is) D).trans
      ((Equiv.sumCongr (Equiv.refl (Bundle A is)) (Equiv.sumComm (Bundle R is) D)).trans
        ((Equiv.sumAssoc (Bundle A is) D (Bundle R is)).symm.trans
          (Equiv.sumCongr e (Equiv.refl (Bundle R is))))))

/-- The placed initialization on the entire logical register, with
arbitrary spectator entanglement, is exactly the common clean embedding. -/
theorem placed_clean_initialization {I V D : Type} {A R : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (R i)]
    [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (is : List I) (e : Bundle A is ⊕ D ≃ V) :
    placeTensor e (placedCleanLayout A R is D e)
      (batchOperator (fun i => (cleanEmbedding (A i) (R i)).toContinuousLinearMap) is) =
      (cleanEmbedding V (Bundle R is)).toContinuousLinearMap := by
  let G := batchOperator (fun i => (cleanEmbedding (A i) (R i)).toContinuousLinearMap) is
  let out := placedCleanLayout A R is D e
  let pre := (Manuscript.wireIsometry e).toContinuousLinearMap
  let back := (Manuscript.wireIsometry e.symm).toContinuousLinearMap
  let J := (cleanEmbedding V (Bundle R is)).toContinuousLinearMap
  have split : (Manuscript.wireIsometry (bundleCleanLayout A R is)).toContinuousLinearMap.comp G =
      (cleanEmbedding (Bundle A is) (Bundle R is)).toContinuousLinearMap := batch_clean_initialization is
  have onSplit : (placeTensor e out G).comp pre = J.comp pre := by
    rw [placeTensor, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, wire_cancel,
      ContinuousLinearMap.comp_id]
    apply Manuscript.ext_tensor
    intro x y
    rw [ContinuousLinearMap.comp_apply, Manuscript.tensorOp_tensor, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply]
    ext z
    let a := z ∘ Sum.inl ∘ e ∘ Sum.inl
    let b := z ∘ Sum.inl ∘ e ∘ Sum.inr
    let r := z ∘ Sum.inr
    have move : (z ∘ out) ∘ Sum.inl = Sum.elim a r ∘ bundleCleanLayout A R is := by
      funext j
      cases h : bundleCleanLayout A R is j <;> simp [out,placedCleanLayout,h,a,r]
    have right : (z ∘ out) ∘ Sum.inr = b := by
      funext j
      rfl
    have source : ((z ∘ Sum.inl) ∘ e) = Sum.elim a b := by
      funext j
      cases j <;> rfl
    have head : G x (Sum.elim a r ∘ bundleCleanLayout A R is) =
        cleanEmbedding (Bundle A is) (Bundle R is) x (Sum.elim a r) := by
      exact congrArg (fun h : RegisterKet (Bundle A is) →L[ℂ]
        RegisterKet (Bundle A is ⊕ Bundle R is) => h x (Sum.elim a r)) split
    change G x ((z ∘ out) ∘ Sum.inl) * y ((z ∘ out) ∘ Sum.inr) =
      cleanEmbedding V (Bundle R is) ((Manuscript.wireIsometry e) (Manuscript.tensorKet x y)) z
    rw [move, right, head, cleanEmbedding_apply, cleanEmbedding_apply]
    change (if ∀ w, r w = false then x a else 0) * y b =
      (if ∀ w, r w = false then (Manuscript.tensorKet x y) ((z ∘ Sum.inl) ∘ e) else 0)
    rw [source]
    by_cases h : ∀ w, r w = false
    · rw [ite_eq_left h, ite_eq_left h]
      rfl
    · rw [ite_eq_right h, ite_eq_right h, zero_mul]
  have back_pre : pre.comp back = ContinuousLinearMap.id ℂ _ := wire_cancel e.symm
  have h := congrArg (fun T => ContinuousLinearMap.comp T back) onSplit
  simpa only [ContinuousLinearMap.comp_assoc,back_pre,ContinuousLinearMap.comp_id] using h

/-- Adding the exterior selector before the reference bank yields the
same clean initialization after reordering the two registers. -/
theorem selector_clean_initialization {V R : Type}
    [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq R] :
    let J := (cleanEmbedding V R).toContinuousLinearMap
    (Manuscript.wireIsometry (selectorLast V R)).toContinuousLinearMap.comp
      (cleanEmbedding (V ⊕ GuardedNative.Bit) R).toContinuousLinearMap = selectorOp J J := by
  dsimp only
  ext ψ x
  let a := x ∘ Sum.inl ∘ Sum.inl
  let r := x ∘ Sum.inl ∘ Sum.inr
  let c := x ∘ Sum.inr
  change cleanEmbedding (V ⊕ GuardedNative.Bit) R ψ (x ∘ selectorLast V R) =
    ((if c 0 then (cleanEmbedding V R).toContinuousLinearMap
      else (cleanEmbedding V R).toContinuousLinearMap)
      (WithLp.toLp 2 (Spectator.slice ψ.ofLp c))) (x ∘ Sum.inl)
  simp only [ite_self, LinearIsometry.coe_toContinuousLinearMap]
  rw [cleanEmbedding_apply, cleanEmbedding_apply]
  have coords : (x ∘ selectorLast V R) ∘ Sum.inl = Sum.elim a c := by
    funext j
    cases j <;> rfl
  change (if ∀ j, r j = false then ψ ((x ∘ selectorLast V R) ∘ Sum.inl) else 0) =
    (if ∀ j, r j = false then ψ (Sum.elim a c) else 0)
  rw [coords]

end

end DepthReduction.Exact.SmallRegister.NSYIdealClock

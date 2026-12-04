module

public import DepthReduction.Exact.SuppliedFamilies

/-! # Prepare and erase the resources of a symmetric weight oracle -/

@[expose] public section

namespace DepthReduction.Exact.WeightFlagBank

open Circuit NativeBank BigOperators

noncomputable section

set_option synthInstance.maxSize 2048

abbrev CosetSite (u : ℕ) := Tests u × WeightProbe.Probes u
abbrev CosetWires (u : ℕ) := Σ t : CosetSite u, WeightProbe.Coset u t.2.val

def cosetEmbed {u : ℕ} (w : Work u) : CosetWires u ↪ Bank w where
  toFun p := ⟨p.1.1,.inl (.inr (.inr ⟨p.1.2,p.2⟩))⟩
  inj' := by
    rintro ⟨⟨j,k⟩,i⟩ ⟨⟨j',k'⟩,i'⟩ h
    simp only [Sigma.mk.inj_iff] at h
    obtain ⟨rfl,h⟩ := h
    have h := eq_of_heq h
    simp only [Sum.inl.injEq,Sum.inr.injEq,Sigma.mk.inj_iff] at h
    obtain ⟨rfl,h⟩ := h
    cases eq_of_heq h
    rfl

abbrev Idle {u : ℕ} (w : Work u) := {i : Bank w // i ∉ Set.range (cosetEmbed w)}

instance idleEq {u : ℕ} (w : Work u) : DecidableEq (Idle w) := Classical.decEq _
instance idleFin {u : ℕ} (w : Work u) : Fintype (Idle w) := Fintype.ofFinite _

def cosetLayout {u : ℕ} (w : Work u) : CosetWires u ⊕ Idle w ≃ Bank w :=
  (Equiv.sumCongr (Equiv.ofInjective _ (cosetEmbed w).injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range (cosetEmbed w)))

/-- The state of the flag bank with data copies, probes, readout flags,
and local workspace at zero. -/
def bankResource {u : ℕ} (w : Work u) : Ket (Bank w) :=
  ParallelKetFamilies.productKet (fun j => memberKet w j (fun _ => false) false)

theorem bank_resource_tensor {u : ℕ} (w : Work u) :
    bankResource w = relabel (cosetLayout w) (tensor
      (ParallelKetFamilies.productKet (fun t : CosetSite u => SumCoset.signed (u+1) t.2.val))
      (basis (fun _ => false))) := by
  classical
  funext x
  let f (j : Tests u) (i : Member w j) := x ⟨j,i⟩
  let ok (j : Tests u) :=
    (∀ a : (w j).Wire, f j (.inr a) = false) ∧
      (∀ k, WeightProbe.probeBits (f j ∘ Sum.inl) k = false) ∧
      WeightProbe.dataBits (f j ∘ Sum.inl) = (fun _ => false) ∧
      WeightProbe.targetBit (f j ∘ Sum.inl) = false
  have guard : (∀ j, ok j) ↔ (fun i : Idle w => x i.val) = (fun _ => false) := by
    rw [funext_iff]
    constructor
    · intro h
      rintro ⟨⟨j,i⟩,out⟩
      rcases i with ((k|⟨⟩)|(i|⟨k,i⟩))|i
      · exact (h j).2.1 k
      · exact (h j).2.2.2
      · exact congrFun (h j).2.2.1 i
      · exact (out ⟨⟨(j,k),i⟩,rfl⟩).elim
      · exact (h j).1 i
    · have off (j : Tests u) (i : Member w j)
          (hi : ∀ k a, (⟨j,i⟩ : Bank w) ≠ cosetEmbed w ⟨(j,k),a⟩) :
          (⟨j,i⟩ : Bank w) ∉ Set.range (cosetEmbed w) := by
        rintro ⟨⟨⟨j',k⟩,a⟩,hh⟩
        have eq : j' = j := congrArg Sigma.fst hh
        subst j'
        exact hi k a hh.symm
      intro h j
      refine ⟨fun a => h ⟨⟨j,.inr a⟩,off _ _ (by intro k a e; cases e)⟩,
        fun k => h ⟨⟨j,.inl (.inl (.inl k))⟩,off _ _ (by intro k a e; cases e)⟩,
        funext fun a => h ⟨⟨j,.inl (.inr (.inl a))⟩,off _ _ (by intro k a e; cases e)⟩,
        h ⟨⟨j,.inl (.inl (.inr ()))⟩,off _ _ (by intro k a e; cases e)⟩⟩
  simp only [bankResource,relabel,tensor,basis,ParallelKetFamilies.productKet,Function.comp_def]
  rw [Fintype.prod_prod_type]
  have guard' : (∀ j, ok j) ↔
      (fun i : Idle w => x (cosetLayout w (.inr i))) = (fun _ => false) := guard
  by_cases h : ∀ j, ok j
  · rw [ite_eq_left (guard'.mp h),mul_one]
    apply Finset.prod_congr rfl
    intro j _
    rw [memberKet_coord]
    exact ite_eq_left (h j)
  · rw [ite_eq_right (fun k => h (guard'.mpr k)),mul_zero]
    obtain ⟨j,hj⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [memberKet_coord]
    exact ite_eq_right hj

/-- Prepare the parallel bank from independently prepared signed cosets. -/
theorem prepare_bank {u : ℕ} (w : Work u) (A : CosetSite u → Paper.Composition.Register)
    (p : (t : CosetSite u) → Program (WeightProbe.Coset u t.2.val ⊕ (A t).Wire))
    (z : CosetSite u → ℂ) (D : ℕ) (dep : ∀ t, depth (p t) ≤ D)
    (act : ∀ t, run (p t) (basis (fun _ => false)) =
      tensor (z t • SumCoset.signed (u+1) t.2.val) (basis (fun _ => false))) :
    ∃ (q : Program (Bank w ⊕ (Σ t, (A t).Wire))), depth q ≤ D ∧
      run q (basis (fun _ => false)) = tensor ((∏ t, z t) • bankResource w) (basis (fun _ => false)) := by
  classical
  obtain ⟨family,df,ef⟩ := ParallelKetFamilies.prepare_family p _ D dep act
  let L := CosetWires u
  let S := Σ t : CosetSite u, (A t).Wire
  let J := Idle w
  let e : (CosetWires u ⊕ (Σ t : CosetSite u, (A t).Wire)) ⊕ Idle w ≃
      Bank w ⊕ (Σ t : CosetSite u, (A t).Wire) :=
    (Equiv.sumAssoc L S J).trans ((Equiv.sumCongr (Equiv.refl L) (Equiv.sumComm S J)).trans
      ((Equiv.sumAssoc L J S).symm.trans (Equiv.sumCongr (cosetLayout w) (Equiv.refl S))))
  let q := (parallel family ([] : Program (Idle w))).map (Layer.rename e.toEmbedding)
  refine ⟨q,(List.length_map _).le.trans ((parallel_depth _ _).le.trans
    (max_le df (Nat.zero_le _))),?_⟩
  have initial : relabel e (tensor (basis (fun _ => false)) (basis (fun _ => false))) =
      basis (fun _ => false) := by
    rw [ParallelKetFamilies.tensor_zero_basis,ParallelKetFamilies.relabel_zero_basis]
  have factor : ParallelKetFamilies.productKet (fun t : CosetSite u => z t • SumCoset.signed (u+1) t.2.val) =
      (∏ t,z t) • ParallelKetFamilies.productKet (fun t : CosetSite u => SumCoset.signed (u+1) t.2.val) := by
    funext x
    exact Finset.prod_mul_distrib
  dsimp only [q]
  rw [← initial,rename_run,parallel_run,run_nil,ef,factor,bank_resource_tensor]
  funext x
  simp only [relabel,tensor,Function.comp_def,Pi.smul_apply,smul_eq_mul]
  rw [mul_right_comm]
  simp only [← mul_assoc]
  rfl

abbrev OracleResource {u : ℕ} {B : Type} [DecidableEq B] [Fintype B]
    (w : Work u) (f : Tests u → B → Bool) := Bank w ⊕ DecodeScratch f

def oracleResource {u : ℕ} {B : Type} [DecidableEq B] [Fintype B]
    (w : Work u) (f : Tests u → B → Bool) : Ket (OracleResource w f) :=
  tensor (bankResource w) (basis (fun _ => false))

def oracleLayout {u : ℕ} {B : Type} [DecidableEq B] [Fintype B]
    (w : Work u) (f : Tests u → B → Bool) :
    (Fin u ⊕ B) ⊕ OracleResource w f ≃ (Physical w ⊕ B) ⊕ DecodeScratch f :=
  (Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr
    ((Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _)
        (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm)) (Equiv.refl _))

theorem oracle_tensorize {u : ℕ} {B : Type} [DecidableEq B] [Fintype B]
    (w : Work u) (f : Tests u → B → Bool)
    (p : Program ((Physical w ⊕ B) ⊕ DecodeScratch f))
    (act : ∀ ψ, run p (cleanInput (extended w allClear ψ)) =
      cleanInput (extended w allClear (oracle f ψ))) :
    ∃ (q : Program ((Fin u ⊕ B) ⊕ OracleResource w f)), depth q = depth p ∧
      ∀ ψ, run q (tensor ψ (oracleResource w f)) = tensor (oracle f ψ) (oracleResource w f) := by
  let e := oracleLayout w f
  let q := p.map (Layer.rename e.symm.toEmbedding)
  refine ⟨q,List.length_map _,fun ψ => ?_⟩
  have pack (φ : Ket (Fin u ⊕ B)) :
      relabel e (tensor φ (oracleResource w f)) = cleanInput (extended w allClear φ) := by
    funext x
    have parts : (x ∘ e) ∘ Sum.inl =
        Sum.elim (fun i => x (.inl (.inl (.inl i)))) (fun i => x (.inl (.inr i))) := by
      funext i
      cases i <;> rfl
    unfold relabel tensor
    rw [parts]
    change φ _ * (bankResource w (fun j => x (.inl (.inl (.inr j)))) *
      basis (fun _ => false) (x ∘ Sum.inr)) = _
    classical
    unfold cleanInput
    rw [show extended w allClear φ (x ∘ Sum.inl) =
        φ (Sum.elim (fun i => x (.inl (.inl (.inl i)))) (fun i => x (.inl (.inr i)))) *
         bankResource w (fun j => x (.inl (.inl (.inr j)))) from rfl
       ]
    by_cases h : ∀ d : DecodeScratch f, x (.inr d) = false
    · have eq : x ∘ Sum.inr = (fun _ => false) := funext h
      simp only [ite_eq_left h,basis,ite_eq_left eq,mul_one]
    · have eq : x ∘ Sum.inr ≠ (fun _ => false) := fun a => h (congrFun a)
      simp only [ite_eq_right h,basis,ite_eq_right eq,mul_zero]
  have cancel (φ : Ket ((Fin u ⊕ B) ⊕ OracleResource w f)) :
      relabel e.symm (relabel e φ) = φ := by
    funext x
    simp [relabel,Function.comp_def]
  dsimp only [q]
  rw [← cancel (tensor ψ _),rename_run,pack,act,← pack,cancel]


end
end DepthReduction.Exact.WeightFlagBank

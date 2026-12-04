module

public import DepthReduction.Exact.SelectDemux

/-! # Parallel phase-exact control on disjoint SELECT slots -/

@[expose] public section

namespace DepthReduction.Exact.Select

open Circuit NativeBank SmallRegister
open SmallRegister.GuardedNative (Bit)
open Circuit.FamilyPreparation (Bundle)
open SmallRegister.CleanClockBatch
open Paper.Composition (Register)

noncomputable section

def slotMap {J I : Type} [DecidableEq I] (p : J → Program I) (j : J) :
    Ket (I ⊕ Bit) →ₗ[ℂ] Ket (I ⊕ Bit) :=
  ControlledPauliBlock.controlledMap (linearRun (p j))

/-- Compile independently guarded native branches. Each slot has its
own retained guard and its own returned scratch. Depth charges the
longest branch, and work charges the total number of branch gate sites. -/
theorem controlled_slots_parallel :
    ∃ C K : ℕ, ∀ {J I : Type} [Fintype I] [DecidableEq I]
      (p : J → Program I) (js : List J) (d : ℕ), (∀ j, depth (p j) ≤ d) →
      ∃ (R : Register) (q : Program (Bundle (fun _ => I ⊕ Bit) js ⊕ R.Wire)),
        depth q ≤ K*d ∧
        Fintype.card R.Wire ≤ (js.map fun j => ((p j).map fun l => l.gates.length).sum).sum *
          (Fintype.card I*C+2) ∧
        ∀ ψ, run q (cleanInput ψ) = cleanInput (batchMap (slotMap p) js ψ) := by
  classical
  obtain ⟨C,build⟩ := NSYReplacement.compile_exact_native_program
  let K := max 36 (max (2*toffoliDepth+1) (70*Manuscript.depthBound+246)) + 2
  refine ⟨C,K,fun {J I} _ _ p js d dp => ?_⟩
  choose F q h using fun j : J => build (p j)
  let W (j : J) := (F j).Wire
  let : ∀ j, Fintype (W j) := fun j => (F j).finite
  let : ∀ j, DecidableEq (W j) := fun j => (F j).decidable
  obtain ⟨r,dr,hr⟩ := parallel_clean_batch (F := W) q (slotMap p) (fun j => (h j).2.2) js
  let R : Register := ⟨Bundle W js,inferInstance,inferInstance⟩
  refine ⟨R,r,?_,?_,hr⟩
  · rw [dr,Nat.mul_comm K d]
    have hq (j : J) : depth (q j) ≤ d*K := (h j).1.trans (Nat.mul_le_mul_right _ (dp j))
    clear dr hr R r
    induction js with
    | nil => exact Nat.zero_le _
    | cons j js ih => exact max_le (hq j) ih
  · change Fintype.card (Bundle W js) ≤ _
    rw [bundle_card]
    let c := Fintype.card I*C+2
    have widths (j : J) : Fintype.card (W j) ≤ ((p j).map fun l => l.gates.length).sum*c := (h j).2.1
    clear dr hr R r
    induction js with
    | nil => simp
    | cons j js ih =>
      simp only [List.map_cons,List.sum_cons,Nat.add_mul]
      exact Nat.add_le_add (widths j) ih

private theorem slotMap_tensor {J I : Type} [DecidableEq I] (p : J → Program I) (j : J)
    (ψ : Ket I) (b : Bool) : slotMap p j (tensor ψ (basis fun _ : Bit => b)) =
      tensor (if b then run (p j) ψ else ψ) (basis fun _ : Bit => b) := by
  funext x
  let a : Ket Bit := basis (fun _ => b)
  change (if x (.inr 0) then
    linearRun (p j) (Spectator.slice (tensor ψ a) (x ∘ Sum.inr)) (x ∘ Sum.inl)
    else tensor ψ a x) = tensor (if b then run (p j) ψ else ψ) a x
  have slice : Spectator.slice (tensor ψ a) (x ∘ Sum.inr) = a (x ∘ Sum.inr) • ψ := by
    funext y
    simp [Spectator.slice,tensor,Pi.smul_apply,smul_eq_mul,mul_comm]
  have eq : (x ∘ Sum.inr) = (fun _ : Bit => b) ↔ x (.inr 0) = b := by
    constructor
    · exact fun h => congrFun h 0
    · intro h
      funext i
      have ii : i = 0 := Subsingleton.elim _ _
      rwa [ii]
  rw [slice,map_smul]
  simp only [Pi.smul_apply,smul_eq_mul,linearRun_apply,tensor]
  change (if x (.inr 0) then a (x ∘ Sum.inr)*run (p j) ψ (x ∘ Sum.inl)
    else ψ (x ∘ Sum.inl)*a (x ∘ Sum.inr)) =
    (if b then run (p j) ψ else ψ) (x ∘ Sum.inl)*a (x ∘ Sum.inr)
  cases hx : x (.inr 0) <;> cases b <;> simp [a,basis,eq,hx]

/-- The batched map executes just the selected branch on the routed
product embedding, with every inactive slot and flag preserved. -/
theorem batchMap_one_hot_slots {J I : Type} [DecidableEq I] [DecidableEq J]
    (p : J → Program I) (js : List J) (j : J) (ψ : Ket I) :
    let input (k : J) := tensor (if k = j then ψ else basis (fun _ => false))
      (basis fun _ : Bit => decide (k = j))
    let output (k : J) := tensor (if k = j then run (p j) ψ else basis (fun _ => false))
      (basis fun _ : Bit => decide (k = j))
    batchMap (slotMap p) js (FamilyPreparation.product (fun _ => I ⊕ Bit) input js) =
      FamilyPreparation.product (fun _ => I ⊕ Bit) output js := by
  let input (k : J) := tensor (if k = j then ψ else basis (fun _ => false))
    (basis fun _ : Bit => decide (k = j))
  let output (k : J) := tensor (if k = j then run (p j) ψ else basis (fun _ => false))
    (basis fun _ : Bit => decide (k = j))
  let W := fun _ : J => I ⊕ Bit
  change batchMap (slotMap p) js (FamilyPreparation.product W input js) = FamilyPreparation.product W output js
  induction js with
  | nil => rfl
  | cons k js ih =>
    change MixedSelectorClock.pairMap (slotMap p k) (batchMap (slotMap p) js)
      (tensor (input k) (FamilyPreparation.product W input js)) =
        tensor (output k) (FamilyPreparation.product W output js)
    rw [MixedSelectorClock.pairMap_tensor,ih]
    apply congrArg (fun a => tensor a (FamilyPreparation.product W output js))
    dsimp only [input,output]
    rw [slotMap_tensor]
    by_cases hk : k = j <;> simp [hk]

theorem index_surjective_on {J A : Type} (js : List J) (j : J) (h : j ∈ js) (a : A) :
    ∃ v : Bundle (fun _ : J => A) js, FamilyPreparation.index _ js v = ⟨j,a⟩ := by
  induction js with
  | nil => simp at h
  | cons k js ih =>
    rcases List.mem_cons.mp h with eq|hm
    · subst k
      exact ⟨.inl a,rfl⟩
    · obtain ⟨v,hv⟩ := ih hm
      exact ⟨.inr v,hv⟩

/-- Identify the parallel compiler's product layout with the public
flag bank and the flat array of slot data wires. -/
def flatSlotLayout (J I : Type) [Fintype J] [DecidableEq J] :
    Bundle (fun _ : J => I ⊕ Bit) Finset.univ.toList ≃ J ⊕ (J × I) := by
  let is := (Finset.univ : Finset J).toList
  let f := FamilyPreparation.index (fun _ : J => I ⊕ Bit) is
  have inj : Function.Injective f := FamilyPreparation.index_injective _
    (Finset.nodup_toList (Finset.univ : Finset J))
  have sur : Function.Surjective f := by
    rintro ⟨j,a⟩
    exact index_surjective_on is j (by simp [is]) a
  exact (Equiv.ofBijective f ⟨inj,sur⟩).trans
    { toFun := fun v => v.2.elim (fun i => .inr (v.1,i)) (fun _ => .inl v.1)
      invFun := Sum.elim (fun j => ⟨j,.inr 0⟩) (fun a => ⟨a.1,.inl a.2⟩)
      left_inv := by
        rintro ⟨j,i|i⟩
        · rfl
        · rw [show i = 0 from Subsingleton.elim _ _]
          rfl
      right_inv := by rintro (j|⟨j,i⟩) <;> rfl }

/-- The flat public order retains the original data as an idle register
while the checked batch runs on the disjoint flags and slot wires. -/
def batchDemuxLayout (J I : Type) [Fintype J] [DecidableEq J] :
    Bundle (fun _ : J => I ⊕ Bit) Finset.univ.toList ⊕ I ≃ DemuxWires J I :=
  (Equiv.sumCongr (flatSlotLayout J I) (Equiv.refl I)).trans <|
    (Equiv.sumAssoc J (J × I) I).trans <|
      (Equiv.sumCongr (Equiv.refl J) (Equiv.sumComm (J × I) I)).trans (Equiv.sumAssoc J I (J × I)).symm

/-- Placement of the guarded batch on the demultiplexer's public wires.
The joint ket of slots, flags and idle original data can be entangled. -/
theorem controlled_slots_on_demux :
    ∃ C K : ℕ, ∀ {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
      (p : J → Program I) (d : ℕ), (∀ j, depth (p j) ≤ d) →
      ∃ (R : Register) (q : Program (DemuxWires J I ⊕ R.Wire)),
        depth q ≤ K*d ∧ Fintype.card R.Wire ≤
          ((Finset.univ.toList.map fun j => ((p j).map fun l => l.gates.length).sum).sum) * (Fintype.card I*C+2) ∧
        ∀ ψ, run q (cleanInput ψ) = cleanInput (relabel (batchDemuxLayout J I)
          (MixedSelectorClock.pairMap (batchMap (slotMap p) Finset.univ.toList) LinearMap.id
            (relabel (batchDemuxLayout J I).symm ψ))) := by
  obtain ⟨C,K,construct⟩ := controlled_slots_parallel
  refine ⟨C,K,fun {J I} _ _ _ _ p d dp => ?_⟩
  let js := (Finset.univ : Finset J).toList
  let L := Bundle (fun _ : J => I ⊕ Bit) js
  obtain ⟨R,r,dr,wr,hr⟩ := construct p js d dp
  let A : Register := ⟨Empty,inferInstance,inferInstance⟩
  obtain ⟨v,dv,hv⟩ := CleanMixedClock.parallel_clean_pair r ([] : Program (I ⊕ A.Wire))
    (batchMap (slotMap p) js) LinearMap.id hr (fun _ => rfl)
  let e := Equiv.sumCongr (batchDemuxLayout J I) (Equiv.sumEmpty R.Wire Empty)
  let q := v.map (Layer.rename e.toEmbedding)
  refine ⟨R,q,?_,wr,?_⟩
  · exact (show depth q = depth v from List.length_map _).le.trans (dv.trans_le (max_le dr (Nat.zero_le _)))
  · intro ψ
    have transport (χ : Ket (L ⊕ I)) : relabel e (cleanInput χ) = cleanInput (relabel (batchDemuxLayout J I) χ) := by
      funext y
      have zero : (∀ i : R.Wire ⊕ Empty, y (.inr ((Equiv.sumEmpty R.Wire Empty) i)) = false) ↔
          ∀ i : R.Wire, y (.inr i) = false := by
        constructor
        · intro h i
          exact h (.inl i)
        · rintro h (i|i)
          · exact h i
          · exact i.elim
      change (if (∀ i : R.Wire ⊕ Empty, y (.inr ((Equiv.sumEmpty R.Wire Empty) i)) = false)
        then χ ((y ∘ Sum.inl) ∘ batchDemuxLayout J I) else 0) = _
      simpa only [cleanInput,relabel] using ite_congr (propext zero) (fun _ => rfl) (fun _ => rfl)
    have input : relabel (batchDemuxLayout J I) (relabel (batchDemuxLayout J I).symm ψ) = ψ := by
      funext x
      apply congrArg ψ
      funext i
      exact congrArg x ((batchDemuxLayout J I).apply_symm_apply i)
    calc
      _ = run q (relabel e (cleanInput (relabel (batchDemuxLayout J I).symm ψ))) := by
        rw [transport,input]
      _ = _ := by rw [show q = _ from rfl,rename_run,hv,transport]

/-- The bundled product of basis words is the basis word obtained by
reading every port from its indexed local word. -/
theorem slotProduct_basis {J I : Type} (js : List J) (x : J → I ⊕ Bit → Bool) :
    FamilyPreparation.product (fun _ => I ⊕ Bit) (fun j => basis (x j)) js =
      basis (fun k => x (FamilyPreparation.index _ js k).1 (FamilyPreparation.index _ js k).2) := by
  induction js with
  | nil =>
    funext w
    have eq : w = fun k => x (FamilyPreparation.index _ [] k).1 (FamilyPreparation.index _ [] k).2 := by
      funext k
      exact k.elim
    simp [FamilyPreparation.product,basis,eq]
  | cons j js ih =>
    change tensor (basis (x j)) (FamilyPreparation.product _ _ js) = _
    rw [ih,← tensor_basis]
    apply congrArg basis
    funext a
    cases a <;> rfl

/-- The exact basis chart for the demultiplexer output and the guarded
batch, including the idle zero data word. -/
theorem routed_slot_basis {J I : Type} [Fintype J] [DecidableEq J]
    (j : J) (x : I → Bool) :
    let localWord (k : J) : I ⊕ Bit → Bool := Sum.elim
      (if k = j then x else fun _ => false) (fun _ => decide (k = j))
    relabel (batchDemuxLayout J I)
      (tensor (FamilyPreparation.product (fun _ => I ⊕ Bit) (fun k => basis (localWord k))
        (Finset.univ : Finset J).toList) (basis (fun _ : I => false))) = basis (demuxOutput j x) := by
  dsimp only
  rw [slotProduct_basis,← tensor_basis]
  let L := Bundle (fun _ : J => I ⊕ Bit) Finset.univ.toList
  let indexed := FamilyPreparation.index (fun _ : J => I ⊕ Bit) (Finset.univ : Finset J).toList
  let v : L ⊕ I → Bool := Sum.elim (fun u =>
    (Sum.elim (if (indexed u).1 = j then x else fun _ => false)
      (fun _ => decide ((indexed u).1 = j))) (indexed u).2) (fun _ => false)
  have word : demuxOutput j x ∘ batchDemuxLayout J I = v := by
    funext k
    rcases k with u|i
    · have front : flatSlotLayout J I u =
          (indexed u).2.elim (fun i => .inr ((indexed u).1,i)) (fun _ => .inl (indexed u).1) := rfl
      have e : batchDemuxLayout J I (.inl u) =
          (indexed u).2.elim (fun i => .inr ((indexed u).1,i)) (fun _ => .inl (.inl (indexed u).1)) := by
        change (Equiv.sumAssoc J I (J × I)).symm
          ((Equiv.sumCongr (Equiv.refl J) (Equiv.sumComm (J × I) I))
            ((Equiv.sumAssoc J (J × I) I) (.inl (flatSlotLayout J I u)))) = _
        rw [front]
        rcases (indexed u).2 with i|i <;> rfl
      change demuxOutput j x (batchDemuxLayout J I (.inl u)) = v (.inl u)
      rw [e]
      cases h : (indexed u).2 <;> by_cases same : (indexed u).1 = j <;> simp [v,demuxOutput,h,same]
    · rfl
  funext y
  change basis v (y ∘ batchDemuxLayout J I) = basis (demuxOutput j x) y
  rw [← word]
  have eq : (y ∘ batchDemuxLayout J I) = demuxOutput j x ∘ batchDemuxLayout J I ↔ y = demuxOutput j x := by
    constructor
    · intro h
      funext k
      obtain ⟨a,rfl⟩ := (batchDemuxLayout J I).surjective k
      exact congrFun h a
    · rintro rfl
      rfl
  by_cases hy : y = demuxOutput j x
  · subst y
    simp [basis]
  · have hc := mt eq.mp hy
    simp [basis,hy,hc]

/-- The local tensor on a selected slot. Other slots contain zero data
and all flags carry the same one-hot word throughout the batch. -/
def singleSlot {J I : Type} [DecidableEq J] (j : J) (ψ : Ket I) (k : J) : Ket (I ⊕ Bit) :=
  tensor (if k = j then ψ else basis (fun _ => false)) (basis fun _ : Bit => decide (k = j))

private theorem inactive_product {J I : Type} [DecidableEq J] (js : List J)
    (j : J) (h : j ∉ js) (ψ φ : Ket I) :
    FamilyPreparation.product (fun _ => I ⊕ Bit) (singleSlot j ψ) js =
      FamilyPreparation.product (fun _ => I ⊕ Bit) (singleSlot j φ) js := by
  induction js with
  | nil => rfl
  | cons k js ih =>
    have hk : k ≠ j := fun eq => h (eq ▸ List.mem_cons_self)
    have hj : j ∉ js := fun hm => h (List.mem_cons_of_mem _ hm)
    change tensor (singleSlot j ψ k) _ = tensor (singleSlot j φ k) _
    rw [ih hj]
    simp [singleSlot,hk]

/-- Expand only the active factor, while every other slot remains fixed. -/
theorem singleSlot_expand {J I : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
    (js : List J) (nd : js.Nodup) (j : J) (hj : j ∈ js) (ψ : Ket I) :
    FamilyPreparation.product (fun _ => I ⊕ Bit) (singleSlot j ψ) js =
      ∑ x : I → Bool, (ψ x) • FamilyPreparation.product (fun _ => I ⊕ Bit) (singleSlot j (basis x)) js := by
  induction js with
  | nil => simp at hj
  | cons k js ih =>
    have tail := (List.nodup_cons.mp nd).2
    by_cases h : k = j
    · subst k
      have absent := (List.nodup_cons.mp nd).1
      funext y
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      change (((I ⊕ Bit) ⊕ Bundle (fun _ : J => I ⊕ Bit) js) → Bool) at y
      change tensor (singleSlot j ψ j) (FamilyPreparation.product _ _ js) y =
        ∑ x : I → Bool, ψ x * tensor (singleSlot j (basis x) j)
          (FamilyPreparation.product _ _ js) y
      simp only [tensor]
      have same (x : I → Bool) := inactive_product js j absent (basis x) ψ
      simp only [same,singleSlot,ite_true,decide_true,tensor]
      let x := (y ∘ Sum.inl) ∘ Sum.inl
      let coef := basis (fun _ : Bit => true) ((y ∘ Sum.inl) ∘ Sum.inr) *
        FamilyPreparation.product (fun _ => I ⊕ Bit) (singleSlot j ψ) js (y ∘ Sum.inr)
      have pull (v : I → Bool) : ψ v * (basis v x * basis (fun _ : Bit => true) ((y ∘ Sum.inl) ∘ Sum.inr) *
          FamilyPreparation.product (fun _ => I ⊕ Bit) (singleSlot j ψ) js (y ∘ Sum.inr)) =
          (ψ v*basis v x)*coef := by dsimp [coef]; ring
      calc
        _ = ψ x * coef := by dsimp only [x,coef,singleSlot]; ring
        _ = (∑ v : I → Bool, ψ v * basis v x)*coef := by
          rw [show (∑ v : I → Bool, ψ v * basis v x) = ψ x by simp [basis,Finset.sum_ite_eq]]
        _ = _ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun v _ => (pull v).symm)
    · have mem : j ∈ js := (List.mem_cons.mp hj).resolve_left (Ne.symm h)
      funext y
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      change (((I ⊕ Bit) ⊕ Bundle (fun _ : J => I ⊕ Bit) js) → Bool) at y
      change tensor (singleSlot j ψ k) (FamilyPreparation.product _ _ js) y =
        ∑ x : I → Bool, ψ x * tensor (singleSlot j (basis x) k)
          (FamilyPreparation.product _ _ js) y
      have sum := congrFun (ih tail mem) (y ∘ Sum.inr)
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at sum
      simp only [tensor]
      simp only [singleSlot,h,ite_false,decide_false]
      rw [sum,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x _ => by ring)

/-- The selected data ket in the public flag, idle data and slot layout. -/
def routedSlotKet {J I : Type} [Fintype J] [DecidableEq J] (j : J) (ψ : Ket I) : Ket (DemuxWires J I) :=
  relabel (batchDemuxLayout J I) (tensor
    (FamilyPreparation.product (fun _ => I ⊕ Bit) (singleSlot j ψ) (Finset.univ : Finset J).toList)
    (basis (fun _ : I => false)))

theorem routedSlotKet_expansion {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    (j : J) (ψ : Ket I) : routedSlotKet j ψ = ∑ x : I → Bool, ψ x • basis (demuxOutput j x) := by
  let js := (Finset.univ : Finset J).toList
  have verb (x : I → Bool) (k : J) : singleSlot j (basis x) k = basis
      (Sum.elim (if k = j then x else fun _ => false) (fun _ : Bit => decide (k = j))) := by
    unfold singleSlot
    by_cases h : k = j <;> simp only [h,ite_true,ite_false,← tensor_basis]
  unfold routedSlotKet
  rw [singleSlot_expand js (Finset.nodup_toList _) j (by simp [js]) ψ]
  funext y
  simp only [relabel,tensor,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  have step := congrFun (routed_slot_basis j x) y
  dsimp only at step
  simp only [← verb] at step
  simp only [relabel,tensor] at step
  rw [mul_assoc,step]

/-- Exact selected action on the very same routed ket used by the
forward and inverse demultiplexer. -/
theorem controlled_slots_routed :
    ∃ C K : ℕ, ∀ {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
      (p : J → Program I) (d : ℕ), (∀ j, depth (p j) ≤ d) →
      ∃ (R : Register) (q : Program (DemuxWires J I ⊕ R.Wire)),
        depth q ≤ K*d ∧ Fintype.card R.Wire ≤
          ((Finset.univ.toList.map fun j => ((p j).map fun l => l.gates.length).sum).sum) * (Fintype.card I*C+2) ∧
        ∀ j ψ, run q (cleanInput (routedSlotKet j ψ)) = cleanInput (routedSlotKet j (run (p j) ψ)) := by
  obtain ⟨C,K,construct⟩ := controlled_slots_on_demux
  refine ⟨C,K,fun {J I} _ _ _ _ p d dp => ?_⟩
  obtain ⟨R,q,dq,wq,hq⟩ := construct p d dp
  refine ⟨R,q,dq,wq,fun j ψ => ?_⟩
  let e := batchDemuxLayout J I
  have inverse (v : Ket _) : relabel e.symm (relabel e v) = v := by
    funext x
    apply congrArg v
    funext i
    exact congrArg x (e.symm_apply_apply i)
  rw [hq]
  simp only [routedSlotKet]
  rw [inverse,MixedSelectorClock.pairMap_tensor,LinearMap.id_apply]
  have action := batchMap_one_hot_slots p (Finset.univ : Finset J).toList j ψ
  exact congrArg (fun v => cleanInput (relabel e (tensor v (basis (fun _ : I => false))))) action

end
end DepthReduction.Exact.Select

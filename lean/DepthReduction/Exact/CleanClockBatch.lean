module

public import DepthReduction.Exact.CleanMixedClock
public import DepthReduction.FamilyPreparation

/-! # Parallel placement for batches with private clean flags -/

@[expose] public section

namespace DepthReduction.Exact.SmallRegister.CleanClockBatch

open Circuit GuardedNative MixedSelectorClock CleanMixedClock
open Circuit.FamilyPreparation (Bundle)
open scoped BigOperators

noncomputable section

variable {I : Type}

instance bundleFintype (W : I → Type) [∀ i, Fintype (W i)] :
    (is : List I) → Fintype (Bundle W is)
  | [] => inferInstanceAs (Fintype Empty)
  | i :: is => letI := bundleFintype W is; inferInstanceAs (Fintype (W i ⊕ Bundle W is))

theorem bundle_card (W : I → Type) [∀ i, Fintype (W i)] (is : List I) :
    Fintype.card (Bundle W is) = (is.map fun i => Fintype.card (W i)).sum := by
  induction is with
  | nil => exact Fintype.card_empty
  | cons i is ih =>
    change Fintype.card (W i ⊕ Bundle W is) = (Fintype.card (W i) :: _).sum
    rw [List.sum_cons]
    rw [Fintype.card_sum, ih]

/-- Tensor of the retained maps, interpreted on arbitrary joint kets. -/
def batchMap {A : I → Type} (P : (i : I) → Ket (A i) →ₗ[ℂ] Ket (A i)) :
    (is : List I) → Ket (Bundle A is) →ₗ[ℂ] Ket (Bundle A is)
  | [] => LinearMap.id
  | i :: is => pairMap (P i) (batchMap P is)

/-- Zip heterogeneous sites at the maximum local depth, returning every
private flag to zero even when the retained registers are entangled. -/
theorem parallel_clean_batch {A F : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (F i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (F i)]
    (p : (i : I) → Program (A i ⊕ F i))
    (P : (i : I) → Ket (A i) →ₗ[ℂ] Ket (A i))
    (hp : ∀ i ψ, run (p i) (cleanInput ψ) = cleanInput (P i ψ)) (is : List I) :
    ∃ r : Program (Bundle A is ⊕ Bundle F is),
      depth r = (is.map fun i => depth (p i)).foldr max 0 ∧
      ∀ ψ, run r (cleanInput ψ) = cleanInput (batchMap P is ψ) := by
  induction is with
  | nil => exact ⟨[], rfl, fun _ => rfl⟩
  | cons i is ih =>
    obtain ⟨q, dq, hq⟩ := ih
    obtain ⟨r, dr, hr⟩ := parallel_clean_pair (p i) q (P i) (batchMap P is) (hp i) hq
    refine ⟨r, ?_, hr⟩
    change depth r = max (depth (p i)) _
    rw [dr, dq]

/-- Route site-local copy wires into a single bank. -/
def copyLayout (A : I → Type) : (is : List I) →
    Bundle (fun i => A i ⊕ Bit) is ≃ Bundle A is ⊕ Bundle (fun _ => Bit) is
  | [] => (Equiv.sumEmpty Empty Empty).symm
  | i :: is => (Equiv.sumCongr (Equiv.refl (A i ⊕ Bit)) (copyLayout A is)).trans
      (parallelLayout (A i) (Bundle A is) Bit (Bundle (fun _ => Bit) is))

/-- The tensor of the active site maps for a fixed copy word. -/
def copyMap {A : I → Type} (P : (i : I) → Ket (A i) →ₗ[ℂ] Ket (A i)) :
    (is : List I) → (Bundle (fun _ => Bit) is → Bool) →
      Ket (Bundle A is) →ₗ[ℂ] Ket (Bundle A is)
  | [], _ => LinearMap.id
  | i :: is, c => pairMap (if c (.inl 0) then P i else LinearMap.id)
      (copyMap P is (c ∘ Sum.inr))

private theorem sum_word {A B : Type} (x : A ⊕ B → Bool) :
    Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
  funext j
  cases j <;> rfl

theorem copyMap_false {A : I → Type} (P : (i : I) → Ket (A i) →ₗ[ℂ] Ket (A i))
    (is : List I) : copyMap P is (fun _ => false) = LinearMap.id := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change pairMap (if false then P i else LinearMap.id)
      (copyMap P is (fun _ => false)) = LinearMap.id
    rw [ih]
    apply LinearMap.ext
    intro ψ
    funext x
    change ψ (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr)) = ψ x
    rw [sum_word]

theorem copyMap_true {A : I → Type} (P : (i : I) → Ket (A i) →ₗ[ℂ] Ket (A i))
    (is : List I) : copyMap P is (fun _ => true) = batchMap P is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change pairMap (if true then P i else LinearMap.id)
      (copyMap P is (fun _ => true)) = pairMap (P i) (batchMap P is)
    rw [ih]
    rfl

/-- Routing preserves each copy slice, even when the data across sites
are entangled and the copies are in superposition. -/
theorem batch_copy_slice {A : I → Type} (P : (i : I) → Ket (A i) →ₗ[ℂ] Ket (A i))
    (is : List I) (ψ : Ket (Bundle (fun i => A i ⊕ Bit) is))
    (x : Bundle A is → Bool) (c : Bundle (fun _ => Bit) is → Bool) :
    batchMap (fun i => ControlledPauliBlock.controlledMap (P i)) is ψ
        (Sum.elim x c ∘ copyLayout A is) =
      copyMap P is c (fun y => ψ (Sum.elim y c ∘ copyLayout A is)) x := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    let e := copyLayout A is
    let a := x ∘ Sum.inl
    let b := x ∘ Sum.inr
    let α := c ∘ Sum.inl
    let β := c ∘ Sum.inr
    let f := fun y => ControlledPauliBlock.controlledMap (P i) (Spectator.slice ψ y) (Sum.elim a α)
    have cfg (y : Bundle A is → Bool) (u : A i → Bool) :
        Sum.elim (Sum.elim u α) (Sum.elim y β ∘ e) =
          Sum.elim (Sum.elim u y) c ∘ copyLayout A (i :: is) := by
      funext j
      rcases j with ((j|j)|j)
      · rfl
      · rfl
      · change Sum.elim y β (e j) =
          Sum.elim (Sum.elim u y) c (parallelLayout _ _ _ _ (.inr (e j)))
        cases e j <;> rfl
    have out := cfg b a
    dsimp only [a, b] at out
    have eta : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := sum_word (A := A i) (B := Bundle A is) x
    rw [eta] at out
    change batchMap (fun j => ControlledPauliBlock.controlledMap (P j)) (i :: is) ψ
      (Sum.elim x c ∘ copyLayout A (i :: is)) = _
    calc
      _ = batchMap (fun j => ControlledPauliBlock.controlledMap (P j)) (i :: is) ψ
          (Sum.elim (Sum.elim a α) (Sum.elim b β ∘ e)) := congrArg _ out.symm
      _ = _ := ?_
    change batchMap (fun j => ControlledPauliBlock.controlledMap (P j)) is f
        (Sum.elim b β ∘ e) = _
    rw [ih]
    change copyMap P is β (fun y => f (Sum.elim y β ∘ e)) b =
      copyMap P is β (fun y => (if α 0 then P i else LinearMap.id)
        (fun u => ψ (Sum.elim (Sum.elim u y) c ∘ copyLayout A (i :: is))) a) b
    apply congrArg (fun z => copyMap P is β z b)
    funext y
    change (if α 0 then P i (fun u => ψ (Sum.elim (Sum.elim u α) (Sum.elim y β ∘ e))) a
        else ψ (Sum.elim (Sum.elim a α) (Sum.elim y β ∘ e))) = _
    simp only [cfg]
    cases α 0 <;> rfl

/-- Add just one broadcast and its inverse around a copy-slice middle.
The middle is required to preserve the copies only on clean private flags. -/
theorem sandwich_clean_batch {L B F : Type} [Fintype B] [Fintype F]
    [DecidableEq L] [DecidableEq B] [DecidableEq F]
    (U : (B → Bool) → Ket L →ₗ[ℂ] Ket L)
    (mid : Program (((L ⊕ Bit) ⊕ B) ⊕ F))
    (act : ∀ ψ, run mid (cleanInput ψ) = cleanInput (copiedClock U ψ)) :
    ∃ r : Program ((L ⊕ Bit) ⊕ (B ⊕ F)), depth r = depth mid + 2 ∧
      ∀ ψ, run r (cleanInput ψ) = cleanInput (fun x =>
        U (fun _ => x (.inr 0)) (Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl)) := by
  let c := parallel (selectorCopy (L := L) (B := B)) ([] : Program F)
  let e := Equiv.sumAssoc (L ⊕ Bit) B F
  refine ⟨(c ++ mid ++ c).map (Layer.rename e.toEmbedding), ?_, ?_⟩
  · have dc : depth c = 1 := rfl
    simp only [depth, List.length_map, List.length_append] at *
    omega
  · intro ψ
    rw [← nested_input (A := B) (B := F), rename_run, run_append, run_append]
    have cAct (φ : Ket ((L ⊕ Bit) ⊕ B)) :
        run c (cleanInput φ) = cleanInput (φ ∘ selectorMove) := by
      rw [logical_action, selectorCopy_action]
    rw [cAct, act, cAct, copiedClock_sandwich, nested_input]

/-- Compile a whole disjoint native batch with one copy clock on either
side. Site reference registers are retained and may leak on the active
slice. Only the private guard flags and selector copies start and end zero. -/
theorem native_clean_batch {A F : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (F i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (F i)]
    (p : (i : I) → Program ((A i ⊕ Bit) ⊕ F i))
    (P : (i : I) → Ket (A i) →ₗ[ℂ] Ket (A i))
    (hp : ∀ i ψ, run (p i) (cleanInput ψ) =
      cleanInput (ControlledPauliBlock.controlledMap (P i) ψ)) (is : List I) :
    ∃ r : Program ((Bundle A is ⊕ Bit) ⊕ (Bundle (fun _ => Bit) is ⊕ Bundle F is)),
      depth r = (is.map fun i => depth (p i)).foldr max 0 + 2 ∧
      ∀ ψ, run r (cleanInput ψ) =
        cleanInput (ControlledPauliBlock.controlledMap (batchMap P is) ψ) := by
  let J := Bundle (fun i => A i ⊕ Bit) is
  let L := Bundle A is
  let B := Bundle (fun _ => Bit) is
  let W := Bundle F is
  let e := copyLayout A is
  obtain ⟨q, dq, hq⟩ := parallel_clean_batch p _ hp is
  let E : ((J ⊕ W) ⊕ Bit) ≃ (((L ⊕ Bit) ⊕ B) ⊕ W) :=
    ((Equiv.sumAssoc J W Bit).trans
      ((Equiv.sumCongr (Equiv.refl J) (Equiv.sumComm W Bit)).trans
        (Equiv.sumAssoc J Bit W).symm)).trans
      (Equiv.sumCongr ((Equiv.sumCongr e (Equiv.refl Bit)).trans
        ((Equiv.sumAssoc L B Bit).trans
          ((Equiv.sumCongr (Equiv.refl L) (Equiv.sumComm B Bit)).trans
            (Equiv.sumAssoc L Bit B).symm))) (Equiv.refl W))
  have points (l : L → Bool) (b : B → Bool) (f : W → Bool) (c : Bit → Bool) :
      Sum.elim (Sum.elim (Sum.elim l c) b) f ∘ E =
        Sum.elim (Sum.elim (Sum.elim l b ∘ e) f) c := by
    funext j
    rcases j with ((j|j)|j)
    · cases h : e j <;> simp [E, h]
    · rfl
    · rfl
  let raw := parallel q ([] : Program Bit)
  let mid := raw.map (Layer.rename E.toEmbedding)
  have dm : depth mid = depth q := by
    change List.length (raw.map _) = _
    rw [List.length_map]
    simpa only [raw, depth, List.length_nil, Nat.max_zero] using parallel_depth q ([] : Program Bit)
  have hm (ψ : Ket ((L ⊕ Bit) ⊕ B)) :
      run mid (cleanInput ψ) = cleanInput (copiedClock (copyMap P is) ψ) := by
    let lifted := relabel E.symm (cleanInput ψ)
    have pack : relabel E lifted = cleanInput ψ := by
      funext v
      apply congrArg (cleanInput ψ)
      funext j
      exact congrArg v (E.apply_symm_apply j)
    change run (raw.map (Layer.rename E.toEmbedding)) (cleanInput ψ) = _
    rw [← pack, rename_run]
    funext v
    let l := v ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl
    let b := v ∘ Sum.inl ∘ Sum.inr
    let f := v ∘ Sum.inr
    let c := v ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr
    have out : v = Sum.elim (Sum.elim (Sum.elim l c) b) f := by
      funext j
      rcases j with (((j|j)|j)|j) <;> rfl
    let src : Ket J := fun y => ψ (Sum.elim (Sum.elim (y ∘ e.symm ∘ Sum.inl) c)
      (y ∘ e.symm ∘ Sum.inr))
    have input : Spectator.slice lifted c = cleanInput src := by
      funext y
      let u := y ∘ Sum.inl
      let w := y ∘ Sum.inr
      have word : Sum.elim y c ∘ E.symm =
          Sum.elim (Sum.elim (Sum.elim (u ∘ e.symm ∘ Sum.inl) c)
            (u ∘ e.symm ∘ Sum.inr)) w := by
        have h := congrArg (fun z => z ∘ E.symm)
          (points (u ∘ e.symm ∘ Sum.inl) (u ∘ e.symm ∘ Sum.inr) w c)
        have data : Sum.elim (u ∘ e.symm ∘ Sum.inl) (u ∘ e.symm ∘ Sum.inr) ∘ e = u := by
          change Sum.elim ((u ∘ e.symm) ∘ Sum.inl) ((u ∘ e.symm) ∘ Sum.inr) ∘ e = u
          rw [sum_word]
          funext j
          exact congrArg u (e.symm_apply_apply j)
        rw [data] at h
        have ycfg : Sum.elim u w = y := sum_word y
        rw [ycfg] at h
        rw [← h]
        funext j
        exact congrArg _ (E.apply_symm_apply j)
      change cleanInput ψ (Sum.elim y c ∘ E.symm) = _
      rw [word]
      rfl
    change run raw lifted (v ∘ E) = _
    conv_lhs => rw [out, points]
    have slice := congrFun (Spectator.parallel_slice q lifted c) (Sum.elim (Sum.elim l b ∘ e) f)
    change run raw lifted _ = run q (Spectator.slice lifted c) _ at slice
    rw [slice, input, hq]
    have route := batch_copy_slice P is src l b
    change (if ∀ j : W, f j = false then
      batchMap (fun i => ControlledPauliBlock.controlledMap (P i)) is src (Sum.elim l b ∘ e)
      else 0) = _
    rw [route]
    have orig (y : L → Bool) : src (Sum.elim y b ∘ e) = ψ (Sum.elim (Sum.elim y c) b) := by
      change ψ (Sum.elim (Sum.elim _ c) _) = _
      apply congrArg ψ
      apply congrArg₂ Sum.elim
      · apply congrArg (fun z => Sum.elim z c)
        funext j
        change Sum.elim y b (e (e.symm (.inl j))) = y j
        rw [e.apply_symm_apply]
        rfl
      · funext j
        change Sum.elim y b (e (e.symm (.inr j))) = b j
        rw [e.apply_symm_apply]
        rfl
    have recover : (fun y => src (Sum.elim y b ∘ e)) =
        (fun y => ψ (Sum.elim (Sum.elim y c) b)) := funext orig
    rw [recover]
    rfl
  obtain ⟨r, dr, hr⟩ := sandwich_clean_batch (copyMap P is) mid hm
  refine ⟨r, by rw [dr, dm, dq], ?_⟩
  intro ψ
  rw [hr]
  congr 1
  funext x
  cases h : x (.inr 0)
  · simp [h, copyMap_false, ControlledPauliBlock.controlledMap, Spectator.slice]
  · simp [h, copyMap_true, ControlledPauliBlock.controlledMap]

/-- One selector copy per site and exactly the sum of private flag widths. -/
theorem batch_work_width (F : I → Type) [∀ i, Fintype (F i)] (is : List I) :
    Fintype.card (Bundle (fun _ => Bit) is ⊕ Bundle F is) =
      is.length + (is.map fun i => Fintype.card (F i)).sum := by
  rw [Fintype.card_sum, bundle_card, bundle_card]
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, Fintype.card_fin, List.sum_cons, List.length_cons] at *
    omega

/-- Uniform local budgets give a uniform batch clock bound and a linear
bound on the number of clean work wires. -/
theorem native_clean_batch_uniform {A F : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (F i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (F i)]
    (p : (i : I) → Program ((A i ⊕ Bit) ⊕ F i))
    (P : (i : I) → Ket (A i) →ₗ[ℂ] Ket (A i))
    (hp : ∀ i ψ, run (p i) (cleanInput ψ) =
      cleanInput (ControlledPauliBlock.controlledMap (P i) ψ)) (is : List I) (d w : ℕ)
    (hd : ∀ i ∈ is, depth (p i) ≤ d) (hw : ∀ i ∈ is, Fintype.card (F i) ≤ w) :
    ∃ r : Program ((Bundle A is ⊕ Bit) ⊕ (Bundle (fun _ => Bit) is ⊕ Bundle F is)),
      depth r ≤ d + 2 ∧
      Fintype.card (Bundle (fun _ => Bit) is ⊕ Bundle F is) ≤ is.length * (w + 1) ∧
      ∀ ψ, run r (cleanInput ψ) =
        cleanInput (ControlledPauliBlock.controlledMap (batchMap P is) ψ) := by
  obtain ⟨r, dr, hr⟩ := native_clean_batch p P hp is
  refine ⟨r, ?_, ?_, hr⟩
  · rw [dr]
    apply Nat.add_le_add_right
    clear r dr hr hw
    induction is with
    | nil => exact Nat.zero_le _
    | cons i is ih =>
      change max (depth (p i)) _ ≤ d
      exact max_le (hd i (List.mem_cons_self ..))
        (ih fun j hj => hd j (List.mem_cons_of_mem _ hj))
  · rw [batch_work_width, Nat.mul_add, Nat.mul_one, Nat.add_comm is.length]
    apply Nat.add_le_add_right
    clear r dr hr hd
    induction is with
    | nil => exact Nat.zero_le _
    | cons i is ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have head := hw i (List.mem_cons_self ..)
      have tail := ih fun j hj => hw j (List.mem_cons_of_mem _ hj)
      omega

end

end DepthReduction.Exact.SmallRegister.CleanClockBatch

module

public import DepthReduction.Exact.GuardedNative
public import DepthReduction.Exact.PhaseTags

/-! # Physical HTH projection around a selector block -/

@[expose] public section

namespace DepthReduction.Exact.SmallRegister.HTHProjection

open Circuit IntervalSelect
open GuardedNative (Bit)
open scoped BigOperators InnerProductSpace

noncomputable section
set_option synthInstance.maxSize 1024

/-- The physical inverse row is the conjugate of the original
preparation column. -/
theorem inverse_zero_row {W : Type} [Fintype W] [DecidableEq W]
    (p : Program W) (φ : Ket W) :
    run (Inverse.program p) φ (fun _ => false) =
    ∑ w : W → Bool, star (run p (NativeBank.basis (fun _ => false)) w) * φ w := by
  let v : ObliviousAA.RegisterKet W := WithLp.toLp 2 φ
  let e : ObliviousAA.RegisterKet W := WithLp.toLp 2 (NativeBank.basis (fun _ => false))
  have eval (z : ObliviousAA.RegisterKet W) : ⟪e,z⟫_ℂ = z (fun _ => false) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
    simp [e,NativeBank.basis,ite_mul]
  have h := ContinuousLinearMap.adjoint_inner_right
    (Manuscript.nativeIsometry p).toContinuousLinearMap e v
  rw [← ControlledKernelError.native_inverse_is_adjoint,eval] at h
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct] at h
  have f (w : W → Bool) : ((Manuscript.nativeIsometry p).toContinuousLinearMap e).ofLp w =
      run p (NativeBank.basis (fun _ => false)) w := Manuscript.nativeIsometry_apply p e w
  have g : ((Manuscript.nativeIsometry (Inverse.program p)).toContinuousLinearMap v).ofLp
      (fun _ => false) = run (Inverse.program p) φ (fun _ => false) :=
    Manuscript.nativeIsometry_apply (Inverse.program p) v _
  rw [g] at h
  refine h.trans (Finset.sum_congr rfl ?_)
  intro w _
  change φ w * star (((Manuscript.nativeIsometry p).toContinuousLinearMap e).ofLp w) = _
  rw [f,mul_comm]

/-- Prepare HTH coins, run a native program with a transcript-diagonal
zero block, and undo the coin preparation. The middle may leak into
its own work. -/
def projectHTH {L R : Type} [DecidableEq L] [DecidableEq R] {n : ℕ}
    (p : Program ((L ⊕ Fin n) ⊕ R)) : Program (L ⊕ (Fin n ⊕ R)) :=
  let coin := GuardedNative.hthClock n
  let pre := parallel (parallel ([] : Program L) coin) ([] : Program R)
  let post := parallel (parallel ([] : Program L) (Inverse.program coin)) ([] : Program R)
  (pre ++ p ++ post).map (Layer.rename (Equiv.sumAssoc L (Fin n) R).toEmbedding)

theorem projectHTH_depth {L R : Type} [DecidableEq L] [DecidableEq R] {n : ℕ}
    (p : Program ((L ⊕ Fin n) ⊕ R)) : depth (projectHTH p) ≤ depth p+15 := by
  let coin := GuardedNative.hthClock n
  have hc : depth coin = 3 := rfl
  have hi := Inverse.depth_program coin
  have z₁ := parallel_depth ([] : Program L) coin
  have z₂ := parallel_depth ([] : Program L) (Inverse.program coin)
  have z₃ := parallel_depth (parallel ([] : Program L) coin) ([] : Program R)
  have z₄ := parallel_depth (parallel ([] : Program L) (Inverse.program coin)) ([] : Program R)
  simp only [depth,List.length_nil,Nat.zero_max,Nat.max_zero] at *
  change ((parallel (parallel [] coin) ([] : Program R) ++ p ++
    parallel (parallel [] (Inverse.program coin)) ([] : Program R)).map _).length ≤ _
  simp only [List.length_map,List.length_append]
  omega

theorem projectHTH_block {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] {n : ℕ}
    (p : Program ((L ⊕ Fin n) ⊕ R))
    (branches : (Fin n → Bool) → (Ket L →ₗ[ℂ] Ket L))
    (hp : ∀ ψ, FreshBlocks.block (run p) ψ = dispatch branches ψ)
    (ψ : Ket L) (x : L → Bool) :
    FreshBlocks.block (run (projectHTH p)) ψ x =
      ∑ w : Fin n → Bool, coinWeight (realZeroBias : ℂ) w * branches w ψ x := by
  let coin := GuardedNative.hthClock n
  let a := parallel ([] : Program L) coin
  let b := parallel ([] : Program L) (Inverse.program coin)
  let start := run a (cleanInput ψ)
  have init : start = tensor ψ (transcriptAmp (t := n)) := by
    change run a (cleanInput ψ) = _
    rw [clean_tensor,parallel_run,run_nil]
    rw [GuardedNative.hthClock_transcript]
  have exit : run b (dispatch branches start) (Sum.elim x fun _ => false) =
      ∑ w : Fin n → Bool, coinWeight (realZeroBias : ℂ) w * branches w ψ x := by
    have h := congrFun (Spectator.parallel_right_slice (Inverse.program coin)
      (dispatch branches start) x) (fun _ => false)
    change run b (dispatch branches start) (Sum.elim x fun _ => false) = _ at h
    rw [h,inverse_zero_row]
    apply Finset.sum_congr rfl
    intro w _
    have sl : Spectator.slice start w = transcriptAmp w • ψ := by
      rw [init]
      funext y
      change ψ y * transcriptAmp w = transcriptAmp w * ψ y
      exact mul_comm _ _
    have term : Spectator.rightSlice (dispatch branches start) x w =
        transcriptAmp w * branches w ψ x := by
      change branches w (Spectator.slice start w) x = _
      rw [sl,map_smul]
      rfl
    rw [term,show run coin (NativeBank.basis (fun _ => false)) w =
      transcriptAmp w from congrFun (GuardedNative.hthClock_transcript n) w,
      ← mul_assoc,transcript_amp_weight]
  let e := Equiv.sumAssoc L (Fin n) R
  change run (projectHTH p) (cleanInput ψ) (Sum.elim x fun _ => false) = _
  rw [← nested_input (A := Fin n) (B := R) ψ]
  change run ((parallel a [] ++ p ++ parallel b []).map (Layer.rename e.toEmbedding))
    (relabel e (cleanInput (cleanInput ψ))) _ = _
  rw [rename_run]
  have coord : (Sum.elim x (fun _ => false)) ∘ e =
      Sum.elim (Sum.elim x (fun _ => false)) (fun _ => false) := by
    funext j
    rcases j with (l|w)|r <;> rfl
  simp only [relabel,coord,run_append]
  rw [logical_action]
  have slice := congrFun (Spectator.parallel_slice b (run p (cleanInput start))
    (fun _ : R => false)) (Sum.elim x (fun _ => false))
  change run (parallel b []) (run p (cleanInput start))
      (Sum.elim (Sum.elim x (fun _ => false)) (fun _ => false)) =
    run b (FreshBlocks.block (run p) start) (Sum.elim x (fun _ => false)) at slice
  rw [slice,hp,exit]

/-- The physical HTH projection gives the verified majority average
when the supplied middle block selects A or B from its transcript. -/
theorem projectHTH_majority {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] {n : ℕ}
    (p : Program ((L ⊕ Fin n) ⊕ R)) (A B : Ket L →ₗ[ℂ] Ket L)
    (hp : ∀ ψ, FreshBlocks.block (run p) ψ =
      dispatch (fun w => if n < 2*zeroCount w then A else B) ψ) :
    ∀ ψ, FreshBlocks.block (run (projectHTH p)) ψ =
      (majorityWeight n (realZeroBias : ℂ) • A +
        (1-majorityWeight n (realZeroBias : ℂ)) • B) ψ := by
  intro ψ
  funext x
  rw [projectHTH_block p _ hp]
  have h := congrArg (fun T : Ket L →ₗ[ℂ] Ket L => T ψ x)
    (majority_selector_average n (realZeroBias : ℂ) A B)
  rw [← h]
  simp only [LinearMap.sum_apply,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro w _
  split <;> rfl

/-- Coefficient of the raw candidate in the cyclotomic field. This
retains the relative phase of the two supplied branch matrices. -/
def selectorEntry (n : ℕ) (a b : K8) : K8 :=
  majorityWeight n zeroBias*a + (1-majorityWeight n zeroBias)*b

theorem selectorEntry_embedding (n : ℕ) (a b : K8) :
    complexEmbedding (selectorEntry n a b) =
      majorityWeight n (realZeroBias : ℂ)*complexEmbedding a +
        (1-majorityWeight n (realZeroBias : ℂ))*complexEmbedding b := by
  simp only [selectorEntry,map_add,map_mul,map_sub,map_one,complexEmbedding_majorityWeight]

/-- At odd coin count, the second embedding exchanges the two weights.
This equality uses the actual cyclotomic involution rather than a
hypothesized complementary probability. -/
theorem selectorEntry_sigma (n : ℕ) (odd : Odd n) (a b : K8) :
    sigma (selectorEntry n a b) =
      (1-majorityWeight n zeroBias)*sigma a + majorityWeight n zeroBias*sigma b := by
  rw [selectorEntry,map_add,map_mul sigma,map_mul sigma,map_sub sigma,map_one,
    sigma_majorityWeight n odd]
  ring

theorem selectorEntry_sigma_embedding (n : ℕ) (odd : Odd n) (a b : K8) :
    complexEmbedding (sigma (selectorEntry n a b)) =
      (1-majorityWeight n (realZeroBias : ℂ))*complexEmbedding (sigma a) +
        majorityWeight n (realZeroBias : ℂ)*complexEmbedding (sigma b) := by
  rw [selectorEntry_sigma n odd]
  simp only [map_add,map_mul,map_sub,map_one,complexEmbedding_majorityWeight]

/-- HTH projection on arbitrary data kets agrees with the physical
embedding of the candidate matrix, column by column. -/
theorem projectHTH_candidate_matrix {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] {n : ℕ}
    (p : Program ((L ⊕ Fin n) ⊕ R))
    (A B : Ket L →ₗ[ℂ] Ket L) (a b : Matrix (L → Bool) (L → Bool) K8)
    (pa : ∀ i j, A (NativeBank.basis j) i = complexEmbedding (a i j))
    (pb : ∀ i j, B (NativeBank.basis j) i = complexEmbedding (b i j))
    (hp : ∀ ψ, FreshBlocks.block (run p) ψ =
      dispatch (fun w => if n < 2*zeroCount w then A else B) ψ) :
    ∀ i j, FreshBlocks.block (run (projectHTH p)) (NativeBank.basis j) i =
      complexEmbedding (selectorEntry n (a i j) (b i j)) := by
  intro i j
  rw [projectHTH_majority p A B hp,selectorEntry_embedding]
  simp [pa,pb,smul_eq_mul]

/-- The Boolean flag write used before and after the branch program. -/
def flagMove {L W : Type} (f : (W → Bool) → Bool) (x : (L ⊕ W) ⊕ Unit → Bool) :
    (L ⊕ W) ⊕ Unit → Bool :=
  Sum.elim (x ∘ Sum.inl) (fun u => xor (x (.inr u)) (f (x ∘ Sum.inl ∘ Sum.inr)))

theorem flagMove_involutive {L W : Type} (f : (W → Bool) → Bool) :
    Function.Involutive (flagMove (L := L) f) := by
  intro x
  funext j
  rcases j with j|j
  · rfl
  · change xor (xor (x (.inr j)) (f (x ∘ Sum.inl ∘ Sum.inr)))
      (f (x ∘ Sum.inl ∘ Sum.inr)) = x (.inr j)
    cases x (.inr j) <;> cases f (x ∘ Sum.inl ∘ Sum.inr) <;> rfl

/-- Select a branch while preserving both its transcript and its flag. -/
def flagDispatch {L W : Type} (U : Bool → (Ket L →ₗ[ℂ] Ket L))
    (ψ : Ket ((L ⊕ W) ⊕ Unit)) : Ket ((L ⊕ W) ⊕ Unit) :=
  fun x =>
    let w := x ∘ Sum.inl ∘ Sum.inr
    let flag := x ∘ Sum.inr
    U (flag ()) (fun y => ψ (Sum.elim (Sum.elim y w) flag)) (x ∘ Sum.inl ∘ Sum.inl)

/-- Phase-exact projection through a computed flag. The middle may
leak into its own scratch. Reversing the flag writer cancels its phase
exactly on the projected block. -/
theorem native_flag_projection {L W A B : Type} [Fintype L] [Fintype W]
    [Fintype A] [Fintype B] [DecidableEq L] [DecidableEq W] [DecidableEq A] [DecidableEq B]
    (f : (W → Bool) → Bool) (prep : Program (((L ⊕ W) ⊕ Unit) ⊕ A))
    (mid : Program (((L ⊕ W) ⊕ Unit) ⊕ B)) (z : ℂ) (hz : z ≠ 0)
    (U : Bool → (Ket L →ₗ[ℂ] Ket L))
    (hp : ∀ ψ, run prep (cleanInput ψ) = z • cleanInput (ψ ∘ flagMove f))
    (hm : ∀ ψ, FreshBlocks.block (run mid) ψ = flagDispatch U ψ) :
    ∃ p : Program ((L ⊕ W) ⊕ (Unit ⊕ ((A ⊕ B) ⊕ A))),
      depth p ≤ 5*depth prep+depth mid ∧
      ∀ ψ x, FreshBlocks.block (run p) ψ x =
        U (f (x ∘ Sum.inr)) (Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl) := by
  have smulBlock {S : Type} [Fintype S] [DecidableEq S]
      (q : Program (((L ⊕ W) ⊕ Unit) ⊕ S)) (a : ℂ) (ψ : Ket ((L ⊕ W) ⊕ Unit)) :
      FreshBlocks.block (run q) (a • ψ) = a • FreshBlocks.block (run q) ψ := by
    have e : cleanInput (A := S) (a • ψ) = a • cleanInput ψ := by
      funext x
      simp only [cleanInput,Pi.smul_apply,smul_eq_mul,mul_ite,mul_zero]
    funext x
    change run q (cleanInput (a • ψ)) _ = a * run q (cleanInput ψ) _
    rw [e,← linearRun_apply,map_smul,linearRun_apply]
    rfl
  have cancel (ψ : Ket ((L ⊕ W) ⊕ Unit)) :
      (ψ ∘ flagMove f) ∘ flagMove f = ψ := by
    funext x
    exact congrArg ψ (flagMove_involutive f x)
  have he (ψ : Ket ((L ⊕ W) ⊕ Unit)) :
      run (Inverse.program prep) (cleanInput ψ) = z⁻¹ • cleanInput (ψ ∘ flagMove f) := by
    have h := hp (ψ ∘ flagMove f)
    rw [cancel] at h
    have e := congrArg (run (Inverse.program prep)) h
    rw [Inverse.cancel,← linearRun_apply,map_smul,linearRun_apply] at e
    have e' := congrArg (fun t => z⁻¹ • t) e
    simpa only [smul_smul,inv_mul_cancel₀ hz,one_smul] using e'.symm
  obtain ⟨pq,dpq,eq₁⟩ := OrdinarySelect.native_projected_pair prep mid
  obtain ⟨r,dr,eq₂⟩ := OrdinarySelect.native_projected_pair pq (Inverse.program prep)
  let e := Equiv.sumAssoc (L ⊕ W) Unit ((A ⊕ B) ⊕ A)
  refine ⟨r.map (Layer.rename e.toEmbedding),?_,?_⟩
  · have inv := Inverse.depth_program prep
    simp only [depth,List.length_map] at *
    omega
  · intro ψ x
    change run (r.map (Layer.rename e.toEmbedding)) (cleanInput ψ) (Sum.elim x (fun _ => false)) = _
    rw [← nested_input (A := Unit) (B := (A ⊕ B) ⊕ A) ψ,rename_run]
    have coord : Sum.elim x (fun _ => false) ∘ e =
        Sum.elim (Sum.elim x (fun _ => false)) (fun _ => false) := by
      funext j
      rcases j with (j|j)|j <;> rfl
    simp only [relabel,coord]
    change FreshBlocks.block (run r) (cleanInput ψ) (Sum.elim x (fun _ => false)) = _
    rw [eq₂,eq₁]
    have blockPrep (φ : Ket ((L ⊕ W) ⊕ Unit)) :
        FreshBlocks.block (run prep) φ = z • (φ ∘ flagMove f) := by
      funext y
      change run prep (cleanInput φ) (Sum.elim y (fun _ => false)) = _
      rw [hp]
      simp only [Pi.smul_apply,cleanInput,Sum.elim_inr,implies_true,ite_true]
      rfl
    have blockUndo (φ : Ket ((L ⊕ W) ⊕ Unit)) :
        FreshBlocks.block (run (Inverse.program prep)) φ = z⁻¹ • (φ ∘ flagMove f) := by
      funext y
      change run (Inverse.program prep) (cleanInput φ) (Sum.elim y (fun _ => false)) = _
      rw [he]
      simp only [Pi.smul_apply,cleanInput,Sum.elim_inr,implies_true,ite_true]
      rfl
    rw [blockPrep,smulBlock,hm,smulBlock,blockUndo,smul_smul,mul_inv_cancel₀ hz,one_smul]
    change flagDispatch U (cleanInput ψ ∘ flagMove f) (flagMove f (Sum.elim x (fun _ => false))) = _
    have c : flagMove f (Sum.elim x (fun _ => false)) =
        Sum.elim x (fun _ => f (x ∘ Sum.inr)) := by
      funext j
      rcases j with j|j
      · rfl
      · change xor false (f (x ∘ Sum.inr)) = f (x ∘ Sum.inr)
        cases f (x ∘ Sum.inr) <;> rfl
    rw [c]
    change U (f (x ∘ Sum.inr)) (fun y =>
      cleanInput ψ (flagMove f (Sum.elim (Sum.elim y (x ∘ Sum.inr)) (fun _ => f (x ∘ Sum.inr)))))
      (x ∘ Sum.inl) = _
    apply congrArg (fun φ => U (f (x ∘ Sum.inr)) φ (x ∘ Sum.inl))
    funext y
    have u : flagMove f (Sum.elim (Sum.elim y (x ∘ Sum.inr)) (fun _ => f (x ∘ Sum.inr))) =
        Sum.elim (Sum.elim y (x ∘ Sum.inr)) (fun _ => false) := by
      funext j
      rcases j with j|j
      · rfl
      · change xor (f (x ∘ Sum.inr)) (f (x ∘ Sum.inr)) = false
        cases f (x ∘ Sum.inr) <;> rfl
    rw [u]
    simp only [cleanInput,Sum.elim_inr,implies_true,ite_true,Spectator.slice]
    rfl

/-- Realize the HTH majority average on a native program. The
checked threshold writer supplies the majority flag and its inverse
erases it, with disjoint work for the two visits and the branch. -/
theorem native_hth_majority :
    ∃ C E : ℕ, ∀ {L B : Type} [Fintype L] [Fintype B] [DecidableEq L] [DecidableEq B]
      (k : ℕ) (mid : Program (((L ⊕ Fin (2*k+1)) ⊕ Unit) ⊕ B))
      (U : Bool → (Ket L →ₗ[ℂ] Ket L))
      (_ : ∀ ψ, FreshBlocks.block (run mid) ψ = flagDispatch U ψ),
      ∃ (R : Paper.Composition.Register) (p : Program (L ⊕ (Fin (2*k+1) ⊕ R.Wire))),
        depth p ≤ 5*Manuscript.depthBound+depth mid+15 ∧
        Fintype.card R.Wire ≤ 1 + 2*(C*(2*k+5)^E) + Fintype.card B ∧
        ∀ ψ, FreshBlocks.block (run p) ψ =
          (majorityWeight (2*k+1) (realZeroBias : ℂ) • U true +
            (1-majorityWeight (2*k+1) (realZeroBias : ℂ)) • U false) ψ := by
  obtain ⟨C,E,H⟩ := majority_native
  refine ⟨C,E,?_⟩
  intro L B _ _ _ _ k mid U hm
  let W := Fin (2*k+1)
  let f (w : W → Bool) := decide (2*k+1 < 2*zeroCount w)
  obtain ⟨A,q,⟨z,hz,hq⟩,d,w⟩ := H k
  let j : W ⊕ Unit ↪ (L ⊕ W) ⊕ Unit :=
    ⟨Sum.elim (fun w => .inl (.inr w)) Sum.inr,by
      intro a b h
      rcases a with a|a <;> rcases b with b|b <;> simp_all⟩
  let mv (x : W ⊕ Unit → Bool) : W ⊕ Unit → Bool :=
    Sum.elim (x ∘ Sum.inl) (fun u => xor (x (.inr u)) (f (x ∘ Sum.inl)))
  have act (ψ : Ket (W ⊕ Unit)) :
      run q (cleanInput ψ) = z • cleanInput (ψ ∘ mv) := by
    rw [hq]
    congr 2
    funext x
    exact majorityOracle_apply k ψ x
  obtain ⟨r,G,rd,gr,keep,hr⟩ := Manuscript.Classical.place_phased j q mv z act
  have move : G = flagMove (L := L) f := by
    funext x i
    rcases i with (l|w)|u
    · apply keep
      rintro ⟨i|i,h⟩ <;> cases h
    · exact congrFun (gr x) (.inl w)
    · exact congrFun (gr x) (.inr u)
  have nz : z ≠ 0 := by intro e; simp [e] at hz
  obtain ⟨s,sd,hs⟩ := native_flag_projection f r mid z nz U
    (by simpa only [move] using hr) hm
  let R : Paper.Composition.Register :=
    ⟨Unit ⊕ ((A.Wire ⊕ B) ⊕ A.Wire),inferInstance,inferInstance⟩
  refine ⟨R,projectHTH s,?_,?_,?_⟩
  · have hd := projectHTH_depth s
    omega
  · simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit] at w
    change Fintype.card (Unit ⊕ ((A.Wire ⊕ B) ⊕ A.Wire)) ≤ _
    simp only [Fintype.card_sum,Fintype.card_unit]
    omega
  · apply projectHTH_majority
    intro ψ
    funext x
    rw [hs]
    change U (f (x ∘ Sum.inr)) (Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl) =
      (if 2*k+1 < 2*zeroCount (x ∘ Sum.inr) then U true else U false)
        (Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl)
    by_cases h : 2*k+1 < 2*zeroCount (x ∘ Sum.inr) <;> simp [f,h]

/-- Embed the approximation on control zero and the exact identity
on control one. -/
def approximationDispatch {L : Type} (T : Ket L →ₗ[ℂ] Ket L) :
    Ket (L ⊕ Bit) →ₗ[ℂ] Ket (L ⊕ Bit) where
  toFun := dispatch (fun w => if w 0 then LinearMap.id else T)
  map_add' ψ φ := by
    funext x
    exact congrFun ((if x (.inr 0) then LinearMap.id else T).map_add
      (Spectator.slice ψ (x ∘ Sum.inr)) (Spectator.slice φ (x ∘ Sum.inr))) (x ∘ Sum.inl)
  map_smul' z ψ := by
    funext x
    exact congrFun ((if x (.inr 0) then LinearMap.id else T).map_smul
      z (Spectator.slice ψ (x ∘ Sum.inr))) (x ∘ Sum.inl)

theorem approximationDispatch_average {L : Type} (p : ℂ) (A B : Ket L →ₗ[ℂ] Ket L)
    (ψ : Ket (L ⊕ Bit)) :
    (p • approximationDispatch A + (1-p) • approximationDispatch B) ψ =
      approximationDispatch (p • A + (1-p) • B) ψ := by
  funext x
  by_cases h : x (.inr 0)
  · simp [approximationDispatch,dispatch,h,smul_eq_mul]
    ring
  · simp [approximationDispatch,dispatch,h]

/-- The physical majority and HTH circuits preserve the exact inactive
identity of the two supplied approximation branches. -/
theorem native_hth_approximation_arm :
    ∃ C E : ℕ, ∀ {L B : Type} [Fintype L] [Fintype B] [DecidableEq L] [DecidableEq B]
      (k : ℕ) (mid : Program ((((L ⊕ Bit) ⊕ Fin (2*k+1)) ⊕ Unit) ⊕ B))
      (A D : Ket L →ₗ[ℂ] Ket L)
      (_ : ∀ ψ, FreshBlocks.block (run mid) ψ =
        flagDispatch (fun b => if b then approximationDispatch A else approximationDispatch D) ψ),
      ∃ (R : Paper.Composition.Register)
        (p : Program ((L ⊕ Bit) ⊕ (Fin (2*k+1) ⊕ R.Wire))),
        depth p ≤ 5*Manuscript.depthBound+depth mid+15 ∧
        Fintype.card R.Wire ≤ 1 + 2*(C*(2*k+5)^E) + Fintype.card B ∧
        ∀ ψ, FreshBlocks.block (run p) ψ =
          approximationDispatch (majorityWeight (2*k+1) (realZeroBias : ℂ) • A +
            (1-majorityWeight (2*k+1) (realZeroBias : ℂ)) • D) ψ := by
  obtain ⟨C,E,H⟩ := native_hth_majority
  refine ⟨C,E,?_⟩
  intro L B _ _ _ _ k mid A D hm
  obtain ⟨R,p,d,w,h⟩ := H k mid (fun b => if b then approximationDispatch A else approximationDispatch D) hm
  refine ⟨R,p,d,w,?_⟩
  intro ψ
  rw [h]
  simpa only [ite_true,ite_false,Bool.false_eq_true] using
    approximationDispatch_average (majorityWeight (2*k+1) (realZeroBias : ℂ)) A D ψ

/-- View an embedded cyclotomic matrix as an operator in the ket norm. -/
def entryOperator {I : Type} [Fintype I] [DecidableEq I]
    (embed : K8 →ₐ[ℚ] ℂ) (M : Matrix I I K8) :
    EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I :=
  (Matrix.toEuclideanLin (M.map embed)).toContinuousLinearMap

private theorem toOperator_add_smul {I : Type} [Fintype I] [DecidableEq I]
    (x y : ℝ) (A B : Matrix I I ℂ) :
    (Matrix.toEuclideanLin (x • A + y • B)).toContinuousLinearMap =
      x • (Matrix.toEuclideanLin A).toContinuousLinearMap +
      y • (Matrix.toEuclideanLin B).toContinuousLinearMap := by
  ext v : 1
  change Matrix.toEuclideanLin (x • A + y • B) v =
    x • Matrix.toEuclideanLin A v + y • Matrix.toEuclideanLin B v
  rw [map_add,LinearMap.add_apply]
  have sm (r : ℝ) (M : Matrix I I ℂ) :
      Matrix.toEuclideanLin (r • M) v = r • Matrix.toEuclideanLin M v := by
    change Matrix.toEuclideanLin ((r : ℂ) • M) v = (r : ℂ) • Matrix.toEuclideanLin M v
    rw [map_smul,LinearMap.smul_apply]
  rw [sm,sm]

/-- The actual matrix of the HTH average obeys the two-embedding
operator error estimate, with the input branch accuracy and
contractivity explicit. -/
theorem hth_candidate_two_embedding_error {I : Type} [Fintype I] [DecidableEq I]
    (m : ℕ) (A B U : Matrix I I K8) :
    let n := 2*(2*m+7)+1
    let C : Matrix I I K8 := fun i j => selectorEntry n (A i j) (B i j)
    let E₀ := entryOperator complexEmbedding
    let E₁ := entryOperator (complexEmbedding.comp sigma.toAlgHom)
    ‖E₀ A-E₀ U‖ ≤ 1/(96*((2 : ℝ)^m)^2) →
    ‖E₁ B-E₁ U‖ ≤ 1/(96*((2 : ℝ)^m)^2) →
    ‖E₀ B‖ ≤ 1 → ‖E₁ A‖ ≤ 1 → ‖E₀ U‖ ≤ 1 → ‖E₁ U‖ ≤ 1 →
    ‖E₀ C-E₀ U‖ ≤ 1/(32*((2 : ℝ)^m)^2) ∧
    ‖E₁ C-E₁ U‖ ≤ 1/(32*((2 : ℝ)^m)^2) := by
  intro n C E₀ E₁ ha hb b₀ a₁ u₀ u₁
  let p := majorityWeight n realZeroBias
  have P : majorityWeight n (realZeroBias : ℂ) = (p : ℂ) := by
    unfold p majorityWeight coinWeight
    push_cast
    apply Finset.sum_congr rfl
    intro w _
    split_ifs
    · push_cast
      apply Finset.prod_congr rfl
      intro i _
      cases w i <;> simp
    · simp
  have odd : Odd n := ⟨2*m+7,rfl⟩
  have c₀ : E₀ C = p • E₀ A + (1-p) • E₀ B := by
    change (Matrix.toEuclideanLin (C.map complexEmbedding)).toContinuousLinearMap = _
    have eq : C.map complexEmbedding =
        p • A.map complexEmbedding + (1-p) • B.map complexEmbedding := by
      ext i j
      change complexEmbedding (selectorEntry n (A i j) (B i j)) = _
      rw [selectorEntry_embedding,P]
      simp [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul]
    rw [eq,toOperator_add_smul]
    rfl
  have c₁ : E₁ C = (1-p) • E₁ A + p • E₁ B := by
    let E := complexEmbedding.comp sigma.toAlgHom
    change (Matrix.toEuclideanLin (C.map E)).toContinuousLinearMap = _
    have eq : C.map E = (1-p) • A.map E + p • B.map E := by
      ext i j
      change complexEmbedding (sigma (selectorEntry n (A i j) (B i j))) = _
      rw [selectorEntry_sigma_embedding n odd,P]
      simp [E,Matrix.add_apply,Matrix.smul_apply,Complex.real_smul]
    rw [eq,toOperator_add_smul]
    rfl
  rw [c₀,c₁]
  exact selector_two_embeddings m (E₀ A) (E₁ A) (E₀ B) (E₁ B) (E₀ U) (E₁ U) ha hb b₀ a₁ u₀ u₁

/-- Join the physical HTH wrapper to the tagged residual and exact
OAA. The selector-conditioned branch program and residual equality
are explicit inputs. -/
theorem amplify_hth_with_tagged_residual :
    ∃ C E K D F M G H J V Q P : ℕ,
      ∀ {L B : Type} [Fintype L] [Fintype B] [DecidableEq L] [DecidableEq B]
      (k n : ℕ) (mid : Program ((((L ⊕ Bit) ⊕ Fin (2*k+1)) ⊕ Unit) ⊕ B))
      (A₀ A₁ : Ket L →ₗ[ℂ] Ket L)
      (hm : ∀ ψ, FreshBlocks.block (run mid) ψ =
        flagDispatch (fun b => if b then approximationDispatch A₀ else approximationDispatch A₁) ψ)
      (entries : List (ℤ × PhaseTags.TaggedPauli L)) (_ : signedMass entries ≤ 2^n)
      (U : ObliviousAA.RegisterKet L ≃ₗᵢ[ℂ] ObliviousAA.RegisterKet L),
      let T := majorityWeight (2*k+1) (realZeroBias : ℂ) • A₀ +
        (1-majorityWeight (2*k+1) (realZeroBias : ℂ)) • A₁
      (_ : ((2 : ℂ)^n)⁻¹ • (entries.map (fun e => e.1 • PhaseTags.taggedMap e.2)).sum =
        unitaryKetMap U - T) →
      ∃ (X R S : Paper.Composition.Register)
        (out : CProgram (L ⊕ ((Bit ⊕ ((Fin (2*k+1) ⊕ X.Wire) ⊕ (Fin (n+1) ⊕ R.Wire))) ⊕ S.Wire))),
        SeparatedClocks out ∧ CClean out (fun ψ => (U (WithLp.toLp 2 ψ)).ofLp) ∧
        cdepth out ≤ 6*(5*Manuscript.depthBound+depth mid+15+
          (1260*Manuscript.depthBound+4426)+2)+2*(70*Manuscript.depthBound+256) ∧
        Fintype.card X.Wire ≤ 1 + 2*(C*(2*k+5)^E) + Fintype.card B ∧
        Fintype.card R.Wire ≤ (K*(n+2) + (entries.length+3) +
          (entries.length+3)*(2*(n+3))*(D*(n+8)^F) + (entries.length+3)*(1+2*Fintype.card L)*M) +
          (2 + G*(n+2) + (entries.length+3) +
          (entries.length+3)*(2*(n+3))*(H*(n+8)^J) + (entries.length+3)*5*V) ∧
        Fintype.card S.Wire ≤ Q*((2*k+1)+Fintype.card X.Wire+(n+1)+Fintype.card R.Wire+6)^P := by
  obtain ⟨C,E,hth⟩ := native_hth_approximation_arm
  obtain ⟨K,D,F,M,G,H,J,V,Q,P,oaa⟩ := PhaseTags.amplify_with_tagged_residual
  refine ⟨C,E,K,D,F,M,G,H,J,V,Q,P,?_⟩
  intro L B _ _ _ _ k n mid A₀ A₁ hm entries fits U T residual
  obtain ⟨X,p,pd,pw,pe⟩ := hth k mid A₀ A₁ hm
  obtain ⟨R,S,out,sep,clean,d,rw',sw⟩ := oaa n entries fits p U T residual pe
  refine ⟨X,R,S,out,sep,clean,?_,pw,rw',?_⟩
  · exact d.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6
      (Nat.add_le_add_right (Nat.add_le_add_right pd _) 2)) _)
  · simpa only [Fintype.card_sum,Fintype.card_fin] using sw

end
end DepthReduction.Exact.SmallRegister.HTHProjection

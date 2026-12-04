module

public import DepthReduction.Exact.NSYIdealClock

/-! # Native replacements and reference allocation for normalized NSY sites -/

@[expose] public section

namespace DepthReduction.Exact.SmallRegister.NSYReplacement

open Circuit GuardedNative ObliviousAA

noncomputable section

/-- Controlled fanout on a named support. The exact bank keeps its
selector and all data wires and restores its private flags. -/
theorem native_controlled_fanout :
    ∃ C : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (c : W) (ts : Finset W) (fresh : c ∉ ts),
      ∃ (R : Paper.Composition.Register) (q : Program ((W ⊕ Bit) ⊕ R.Wire)),
        depth q ≤ 70 * Manuscript.depthBound + 246 ∧
        Fintype.card R.Wire ≤ ts.card * C ∧
        ∀ ψ, run q (cleanInput ψ) = cleanInput
          (ControlledPauliBlock.controlledMap (Gate.fanout c ts fresh).linear ψ) := by
  obtain ⟨C,E,h⟩ := controlled_fanout_bank
  refine ⟨C*8^E,?_⟩
  intro W _ _ c ts fresh
  let A := {w : W // w ∉ ts}
  let B := {w : W // w ∈ ts}
  let e : (Bit ⊕ A) ⊕ B ≃ W ⊕ Bit :=
    (Equiv.sumAssoc Bit A B).trans ((Equiv.sumCongr (Equiv.refl Bit)
      ((Equiv.sumComm A B).trans (Equiv.sumCompl (· ∈ ts)))).trans (Equiv.sumComm Bit W))
  obtain ⟨R,p,d,w,act⟩ := h (fun _ : B => Sum.inl (0 : Bit)) (fun _ => Sum.inr (⟨c,fresh⟩ : A))
  let E := Equiv.sumCongr e (Equiv.refl R.Wire)
  refine ⟨R,p.map (Layer.rename E.toEmbedding),by simpa only [depth,List.length_map] using d,?_ ,?_⟩
  · simpa only [B,Fintype.card_coe] using w
  intro ψ
  have move (χ : Ket ((Bit ⊕ A) ⊕ B)) :
      relabel E (cleanInput χ) = cleanInput (relabel e χ) := by
    funext x
    rfl
  have rev : relabel e (relabel e.symm ψ) = ψ := by
    funext x
    apply congrArg ψ
    funext j
    exact congrArg x (e.apply_symm_apply j)
  have inp := move (relabel e.symm ψ)
  rw [rev] at inp
  rw [← inp,rename_run,act,move]
  congr 1
  funext x
  let y := x ∘ e
  have cfg : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
    funext j
    cases j <;> rfl
  have step (j : (Bit ⊕ A) ⊕ B) :
      Sum.elim (y ∘ Sum.inl) (fun b => xor (y (.inr b))
        (y (.inl (.inl 0)) && y (.inl (.inr (⟨c,fresh⟩ : A))))) j =
        (if x (.inr 0) then Sum.elim (flipTargets c ts (x ∘ Sum.inl)) (x ∘ Sum.inr) else x) (e j) := by
    rcases j with ((j|j)|j)
    · change x (.inr j) = (if x (.inr 0) then
        Sum.elim (flipTargets c ts (x ∘ Sum.inl)) (x ∘ Sum.inr) else x) (.inr j)
      cases x (.inr 0) <;> simp
    · change x (.inl j.val) = (if x (.inr 0) then
        Sum.elim (flipTargets c ts (x ∘ Sum.inl)) (x ∘ Sum.inr) else x) (.inl j.val)
      cases x (.inr 0) <;> simp [flipTargets,j.property]
    · change xor (x (.inl j.val)) (x (.inr 0) && x (.inl c)) =
        (if x (.inr 0) then Sum.elim (flipTargets c ts (x ∘ Sum.inl)) (x ∘ Sum.inr) else x) (.inl j.val)
      cases x (.inr 0) <;> simp [flipTargets,j.property]
  have action : (Sum.elim (y ∘ Sum.inl) (fun b => xor (y (.inr b))
        (y (.inl (.inl 0)) && y (.inl (.inr (⟨c,fresh⟩ : A)))))) ∘ e.symm =
      (if x (.inr 0) then Sum.elim (flipTargets c ts (x ∘ Sum.inl)) (x ∘ Sum.inr) else x) := by
    funext j
    exact (step (e.symm j)).trans (congrArg _ (e.apply_symm_apply j))
  change ψ _ = _
  rw [action]
  cases hc : x (.inr 0) <;>
    simp [hc,ControlledPauliBlock.controlledMap,Gate.linear,Gate.act,Spectator.slice]

/-- The gate on its own support extends to any named data register,
with the exterior selector and the private clean bank unchanged. -/
theorem native_controlled_place {A D W F : Type}
    [Fintype A] [Fintype D] [Fintype F]
    [DecidableEq A] [DecidableEq D] [DecidableEq W] [DecidableEq F]
    (e : A ⊕ D ≃ W) (g : CGate A) (ok : g.NativePhase)
    (p : Program ((A ⊕ Bit) ⊕ F))
    (hp : ∀ ψ, run p (cleanInput ψ) = cleanInput (ControlledPauliBlock.controlledMap g.linear ψ)) :
    ∃ r : Program ((W ⊕ Bit) ⊕ F), depth r = depth p ∧
      ∀ ψ, run r (cleanInput ψ) = cleanInput
        (ControlledPauliBlock.controlledMap (g.rename (Function.Embedding.inl.trans e.toEmbedding)).linear ψ) := by
  let data := NSYIdealClock.selectorLayout e
  obtain ⟨r,d,h⟩ := NSYClock.place_clean_clock data (Equiv.sumEmpty F Empty) p _ hp
  refine ⟨r,d,?_⟩
  intro ψ
  rw [h]
  congr 1
  funext x
  let a := x ∘ Sum.inl ∘ e ∘ Sum.inl
  let s := x ∘ Sum.inl ∘ e ∘ Sum.inr
  let c := x ∘ Sum.inr
  let src := relabel data.symm ψ
  have slice (u : A → Bool) : Spectator.slice (Spectator.slice src s) c u =
      Spectator.slice ψ c (Sum.elim u s ∘ e.symm) := by
    apply congrArg ψ
    funext j
    rcases j with j|j
    · have h' := e.apply_symm_apply j
      dsimp [data,NSYIdealClock.selectorLayout,NSYIdealClock.selectorLast] at *
      cases hj : e.symm j <;> simp [hj]
    · rfl
  have out : x ∘ data = Sum.elim (Sum.elim a c) s := by
    funext j
    rcases j with ((j|j)|j) <;> rfl
  change MixedSelectorClock.pairMap (ControlledPauliBlock.controlledMap g.linear) LinearMap.id
    src (x ∘ data) = _
  rw [out]
  change (if c 0 then g.act (Spectator.slice (Spectator.slice src s) c) a
    else src (Sum.elim (Sum.elim a c) s)) =
      (if c 0 then (g.rename (Function.Embedding.inl.trans e.toEmbedding)).act
        (Spectator.slice ψ c) (x ∘ Sum.inl) else ψ x)
  have idle : src (Sum.elim (Sum.elim a c) s) = ψ x := by
    rw [← out]
    apply congrArg ψ
    funext j
    exact congrArg x (data.apply_symm_apply j)
  have act : g.act (Spectator.slice (Spectator.slice src s) c) a =
        (g.rename (Function.Embedding.inl.trans e.toEmbedding)).act
          (Spectator.slice ψ c) (x ∘ Sum.inl) := by
    let l : CLayer A := ⟨[g],by simp⟩
    have allowed : NativePhase [l] := by
      intro q hq u hu
      obtain rfl := List.mem_singleton.mp hq
      obtain rfl := List.mem_singleton.mp hu
      exact ok
    have eact := crun_place_slice_equiv [l] allowed e (Spectator.slice ψ c) a s
    have pos : Sum.elim a s ∘ e.symm = x ∘ Sum.inl := by
      have z : Sum.elim a s = (x ∘ Sum.inl) ∘ e := by
        funext j
        cases j <;> rfl
      rw [z]
      funext j
      exact congrArg (x ∘ Sum.inl) (e.apply_symm_apply j)
    rw [pos] at eact
    exact (congrArg (fun z => g.act z a) (funext slice)).trans eact.symm
  rw [act,idle]

private def onePort {W : Type} (w : W) : Bit ↪ W :=
  ⟨fun _ => w,fun _ _ _ => Subsingleton.elim _ _⟩

private def oneLayout {W : Type} (w : W) : Bit ⊕ {v : W // v ∉ Set.range (onePort w)} ≃ W := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective _ (onePort w).injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range (onePort w)))

private theorem controlled_h_site {W : Type} [Fintype W] [DecidableEq W] (w : W) :
    ∃ r : Program ((W ⊕ Bit) ⊕ Empty), depth r ≤ 36 ∧
      ∀ ψ, run r (cleanInput ψ) = cleanInput (ControlledPauliBlock.controlledMap (Gate.H w).linear ψ) := by
  classical
  obtain ⟨p,d,hp⟩ := native_controlled_h
  let p' := parallel p ([] : Program Empty)
  have he (ψ : Ket (Bit ⊕ Bit)) :
      run p' (cleanInput ψ) = cleanInput (ControlledPauliBlock.controlledMap (CGate.native (.H 0)).linear ψ) := by
    rw [logical_action,hp]
    rfl
  obtain ⟨r,dr,hr⟩ := native_controlled_place (oneLayout w) (.native (.H 0)) trivial p' he
  have depth' : depth p' = depth p := by
    simpa only [p',depth,List.length_nil,Nat.max_zero] using parallel_depth p ([] : Program Empty)
  exact ⟨r,dr.trans_le (depth'.trans_le d),hr⟩

private def smallDiagonal (t : Bool) : Gate Bit := if t then .T 0 else .S 0
private def diagonalAt {W : Type} [DecidableEq W] (t : Bool) (w : W) : Gate W :=
  if t then .T w else .S w

private theorem controlled_diagonal_site {W : Type} [Fintype W] [DecidableEq W] (w : W) (t : Bool) :
    ∃ r : Program ((W ⊕ Bit) ⊕ Bit), depth r = 2*toffoliDepth+1 ∧
      ∀ ψ, run r (cleanInput ψ) =
        cleanInput (ControlledPauliBlock.controlledMap (diagonalAt t w).linear ψ) := by
  classical
  obtain ⟨p,d,hp⟩ := NSYClock.native_guarded_diagonal t
  have exactOp : NSYClock.diagonal (if t then eighthRoot else Complex.I) =
      (CGate.native (smallDiagonal t)).linear := by
    apply LinearMap.ext
    intro ψ
    cases t <;> rfl
  rw [exactOp] at hp
  obtain ⟨r,dr,hr⟩ := native_controlled_place (oneLayout w) (.native (smallDiagonal t)) trivial p hp
  refine ⟨r,dr.trans d,?_⟩
  cases t <;> exact hr

/-- All native gates of a recovered clock have a phase-one controlled
replacement with one absolute depth bound and linear clean flag width. -/
theorem native_controlled_gate_family :
    ∃ C : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (g : Gate W),
      ∃ (F : Paper.Composition.Register) (r : Program ((W ⊕ Bit) ⊕ F.Wire)),
        depth r ≤ max 36 (max (2*toffoliDepth+1) (70*Manuscript.depthBound+246)) ∧
        Fintype.card F.Wire ≤ Fintype.card W * C + 1 ∧
        ∀ ψ, run r (cleanInput ψ) = cleanInput (ControlledPauliBlock.controlledMap g.linear ψ) := by
  obtain ⟨C,h⟩ := native_controlled_fanout
  refine ⟨C,?_⟩
  intro W _ _ g
  cases g with
  | H w =>
    obtain ⟨r,d,hr⟩ := controlled_h_site w
    exact ⟨⟨Empty,inferInstance,inferInstance⟩,r,d.trans (le_max_left _ _),
      by simp,hr⟩
  | S w =>
    obtain ⟨r,d,hr⟩ := controlled_diagonal_site w false
    refine ⟨⟨Bit,inferInstance,inferInstance⟩,r,?_,by simp,hr⟩
    exact d.trans_le ((le_max_left _ _).trans (le_max_right _ _))
  | T w =>
    obtain ⟨r,d,hr⟩ := controlled_diagonal_site w true
    refine ⟨⟨Bit,inferInstance,inferInstance⟩,r,?_,by simp,hr⟩
    exact d.trans_le ((le_max_left _ _).trans (le_max_right _ _))
  | cnot c t fresh =>
    obtain ⟨F,r,d,w,hr⟩ := h c {t} (by simpa using fresh)
    exact ⟨F,r,d.trans ((le_max_right _ _).trans (le_max_right _ _)),
      (w.trans (Nat.mul_le_mul_right _ (Finset.card_le_univ _))).trans (Nat.le_succ _),hr⟩
  | fanout c ts fresh =>
    obtain ⟨F,r,d,w,hr⟩ := h c ts fresh
    exact ⟨F,r,d.trans ((le_max_right _ _).trans (le_max_right _ _)),
      (w.trans (Nat.mul_le_mul_right _ (Finset.card_le_univ _))).trans (Nat.le_succ _),hr⟩

/-- The active phase-site approximation has the standard clean
embedding for its retained reference. The same replacement is exactly
controlled on arbitrary retained reference states. -/
theorem native_controlled_phase_bit {W : Type} [Fintype W] [DecidableEq W]
    (v : Program (Bit ⊕ W)) (θ ε : ℝ) (hε : 0 ≤ ε)
    (close : Manuscript.CleanApprox v (CleanMixedClock.phaseBasis θ).toLinearIsometry.toContinuousLinearMap ε) :
    let R := Bit ⊕ W
    let J := (cleanEmbedding Bit R).toContinuousLinearMap
    let P := WorkspacePhasePair.guardedReference (WorkspacePhasePair.pairMap v)
    ∃ r : Program (((Bit ⊕ R) ⊕ Bit) ⊕ Bit), depth r ≤ 5*depth v+22 ∧
      (∀ ψ, run r (cleanInput ψ) = cleanInput (ControlledPauliBlock.controlledMap P ψ)) ∧
      ‖(NSYTransport.registerOp P).comp J -
        J.comp (NSYTransport.registerOp (CGate.phase 0 θ : CGate Bit).linear)‖ ≤ 2*ε := by
  dsimp only
  let R := Bit ⊕ W
  let χ := cleanEmbedding Bit W (LocalSynthesis.ket false)
  let J := (cleanEmbedding Bit R).toContinuousLinearMap
  have ref : χ.ofLp = NativeBank.basis (fun _ : R => false) := by
    funext x
    rw [cleanEmbedding_apply]
    have split : x = (fun _ : R => false) ↔
        x ∘ Sum.inl = (fun _ : Bit => false) ∧ ∀ j : W, x (.inr j) = false := by
      constructor
      · intro h
        rw [h]
        exact ⟨rfl,fun _ => rfl⟩
      · rintro ⟨a,b⟩
        funext j
        cases j with
        | inl i => exact congrFun a i
        | inr i => exact b i
    change cleanInput (NativeBank.basis (fun _ : Bit => false)) x = _
    simp only [cleanInput,NativeBank.basis,split]
    by_cases h : ∀ j : W, x (.inr j) = false <;>
      by_cases k : x ∘ Sum.inl = (fun _ : Bit => false) <;> simp [h,k]
  have pack : NSYError.branchVectors (S := Bit) (fun _ => χ) = J := by
    ext ψ x
    rw [LinearIsometry.coe_toContinuousLinearMap,cleanEmbedding_apply]
    change ψ (x ∘ Sum.inl) * χ (x ∘ Sum.inr) = _
    have zero : x ∘ Sum.inr = (fun _ : R => false) ↔ ∀ j : R, x (.inr j) = false := funext_iff
    change ψ (x ∘ Sum.inl) * χ.ofLp (x ∘ Sum.inr) = _
    rw [ref]
    simp only [NativeBank.basis,cleanInput,zero]
    by_cases h : ∀ j : R, x (.inr j) = false <;> simp [h]
  have target : NSYError.branchVectors (fun s : Bit → Bool =>
      (if s 0 then Complex.exp ((θ : ℂ)*Complex.I) else 1) • χ) =
        J.comp (NSYTransport.registerOp (CGate.phase 0 θ : CGate Bit).linear) := by
    ext ψ x
    rw [ContinuousLinearMap.comp_apply,LinearIsometry.coe_toContinuousLinearMap,cleanEmbedding_apply]
    have zero : x ∘ Sum.inr = (fun _ : R => false) ↔ ∀ j : R, x (.inr j) = false := funext_iff
    let z := if x (.inl 0) then Complex.exp ((θ : ℂ)*Complex.I) else 1
    change ψ (x ∘ Sum.inl) * (z * χ.ofLp (x ∘ Sum.inr)) =
      (if ∀ j : R, x (.inr j) = false then
        (if x (.inl 0) then Complex.exp (Complex.I * θ) else 1) * ψ (x ∘ Sum.inl) else 0)
    rw [ref]
    simp only [NativeBank.basis,zero]
    have coeff : (if x (.inl 0) then Complex.exp (Complex.I * θ) else 1) = z := by
      simp only [z,mul_comm Complex.I]
    rw [coeff]
    by_cases h : ∀ j : R, x (.inr j) = false <;> simp [h,mul_comm]
  obtain ⟨r,d,h⟩ := WorkspacePhasePair.native_guarded_pair_clean v
  refine ⟨r,d,h,?_⟩
  have bound := NSYTransport.guarded_active_tensor_input v θ ε hε close
  dsimp only at bound
  rw [pack,target] at bound
  exact bound

/-- Relabel the active map on the retained register. -/
def renameMap {A B : Type} (e : A ≃ B) (P : Ket A →ₗ[ℂ] Ket A) : Ket B →ₗ[ℂ] Ket B where
  toFun ψ := relabel e (P (relabel e.symm ψ))
  map_add' ψ χ := congrArg (relabel e) (P.map_add (relabel e.symm ψ) (relabel e.symm χ))
  map_smul' z ψ := congrArg (relabel e) (P.map_smul z (relabel e.symm ψ))

theorem rename_controlled_clean {A B F : Type} [Fintype F]
    [DecidableEq A] [DecidableEq B] [DecidableEq F]
    (e : A ≃ B) (p : Program ((A ⊕ Bit) ⊕ F)) (P : Ket A →ₗ[ℂ] Ket A)
    (hp : ∀ ψ, run p (cleanInput ψ) = cleanInput (ControlledPauliBlock.controlledMap P ψ)) :
    let data := Equiv.sumCongr e (Equiv.refl Bit)
    let all := Equiv.sumCongr data (Equiv.refl F)
    ∀ ψ, run (p.map (Layer.rename all.toEmbedding)) (cleanInput ψ) =
      cleanInput (ControlledPauliBlock.controlledMap (renameMap e P) ψ) := by
  dsimp only
  let data := Equiv.sumCongr e (Equiv.refl Bit)
  let all := Equiv.sumCongr data (Equiv.refl F)
  intro ψ
  have move (χ : Ket (A ⊕ Bit)) : relabel all (cleanInput χ) = cleanInput (relabel data χ) := by
    funext x
    rfl
  have back : relabel data (relabel data.symm ψ) = ψ := by
    funext x
    apply congrArg ψ
    funext j
    exact congrArg x (data.apply_symm_apply j)
  have inp := move (relabel data.symm ψ)
  rw [back] at inp
  rw [← inp,rename_run,hp,move]
  congr 1
  funext x
  have active : Spectator.slice (relabel data.symm ψ) (x ∘ Sum.inr) =
      relabel e.symm (Spectator.slice ψ (x ∘ Sum.inr)) := by
    funext y
    apply congrArg ψ
    funext j
    cases j <;> rfl
  have s : ((x ∘ data) ∘ Sum.inr) = x ∘ Sum.inr := rfl
  change (if x (.inr 0) then P (Spectator.slice (relabel data.symm ψ) ((x ∘ data) ∘ Sum.inr))
    ((x ∘ data) ∘ Sum.inl) else relabel data (relabel data.symm ψ) x) =
    (if x (.inr 0) then relabel e (P (relabel e.symm (Spectator.slice ψ (x ∘ Sum.inr))))
      (x ∘ Sum.inl) else ψ x)
  rw [s,active,back]
  rfl

/-- Clean-input operator errors transport along a data permutation,
while the retained references keep their original names. -/
theorem controlled_site_error_rename {A B R : Type} [Fintype A] [Fintype B] [Fintype R]
    [DecidableEq A] [DecidableEq B] [DecidableEq R]
    (e : A ≃ B) (P : Ket (A ⊕ R) →ₗ[ℂ] Ket (A ⊕ R))
    (U : Ket A →ₗ[ℂ] Ket A) (ε : ℝ)
    (h : ‖(NSYTransport.registerOp P).comp (cleanEmbedding A R).toContinuousLinearMap -
      (cleanEmbedding A R).toContinuousLinearMap.comp (NSYTransport.registerOp U)‖ ≤ ε) :
    let E := Equiv.sumCongr e (Equiv.refl R)
    ‖(NSYTransport.registerOp (renameMap E P)).comp (cleanEmbedding B R).toContinuousLinearMap -
      (cleanEmbedding B R).toContinuousLinearMap.comp (NSYTransport.registerOp (renameMap e U))‖ ≤ ε := by
  dsimp only
  let E := Equiv.sumCongr e (Equiv.refl R)
  let pre := Manuscript.wireIsometry e.symm
  let post := Manuscript.wireIsometry E
  have init (ψ : RegisterKet B) :
      cleanEmbedding B R ψ = post (cleanEmbedding A R (pre ψ)) := by
    ext x
    rw [cleanEmbedding_apply]
    change cleanInput ψ.ofLp x = cleanEmbedding A R (pre ψ) (x ∘ E)
    rw [cleanEmbedding_apply]
    have a : (((x ∘ E) ∘ Sum.inl) ∘ e.symm) = x ∘ Sum.inl := by
      funext j
      exact congrArg (x ∘ Sum.inl) (e.apply_symm_apply j)
    change cleanInput ψ.ofLp x =
      (if ∀ j : R, x (.inr j) = false then ψ ((((x ∘ E) ∘ Sum.inl) ∘ e.symm)) else 0)
    rw [a]
    rfl
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans h)
  intro ψ
  have act : NSYTransport.registerOp (renameMap E P) (cleanEmbedding B R ψ) =
      post (NSYTransport.registerOp P (cleanEmbedding A R (pre ψ))) := by
    rw [init]
    ext x
    change P (relabel E.symm (relabel E (cleanEmbedding A R (pre ψ)).ofLp)) (x ∘ E) = _
    have back : relabel E.symm (relabel E (cleanEmbedding A R (pre ψ)).ofLp) =
        (cleanEmbedding A R (pre ψ)).ofLp := by
      funext y
      apply congrArg (cleanEmbedding A R (pre ψ)).ofLp
      funext j
      exact congrArg y (E.symm_apply_apply j)
    rw [back]
    rfl
  have target : cleanEmbedding B R (NSYTransport.registerOp (renameMap e U) ψ) =
      post (cleanEmbedding A R (NSYTransport.registerOp U (pre ψ))) := by
    rw [init]
    congr 2
    ext x
    change U (pre ψ).ofLp ((x ∘ e.symm) ∘ e) = _
    have coord : (x ∘ e.symm) ∘ e = x := by
      funext j
      exact congrArg x (e.symm_apply_apply j)
    rw [coord]
    rfl
  change ‖NSYTransport.registerOp (renameMap E P) (cleanEmbedding B R ψ) -
    cleanEmbedding B R (NSYTransport.registerOp (renameMap e U) ψ)‖ ≤ _
  rw [act,target]
  simpa only [ContinuousLinearMap.comp_apply,LinearIsometry.coe_toContinuousLinearMap] using
    NSYError.sandwich_absolute_error pre post
      ((NSYTransport.registerOp P).comp (cleanEmbedding A R).toContinuousLinearMap)
      ((cleanEmbedding A R).toContinuousLinearMap.comp (NSYTransport.registerOp U)) h ψ

/-- Compile a recovered continuous phase site. Its data register is
the singleton support of the phase gate. -/
theorem native_controlled_phase_singleton {A W : Type} [Fintype A] [DecidableEq A]
    [Fintype W] [DecidableEq W] (w : A) (singleton : ∀ a : A, a = w)
    (v : Program (Bit ⊕ W)) (θ ε : ℝ) (hε : 0 ≤ ε)
    (close : Manuscript.CleanApprox v (CleanMixedClock.phaseBasis θ).toLinearIsometry.toContinuousLinearMap ε) :
    let R := Bit ⊕ W
    let J := (cleanEmbedding A R).toContinuousLinearMap
    ∃ (r : Program (((A ⊕ R) ⊕ Bit) ⊕ Bit)) (P : Ket (A ⊕ R) →ₗ[ℂ] Ket (A ⊕ R)),
      depth r ≤ 5*depth v+22 ∧
      (∀ ψ, run r (cleanInput ψ) = cleanInput (ControlledPauliBlock.controlledMap P ψ)) ∧
      ‖(NSYTransport.registerOp P).comp J -
        J.comp (NSYTransport.registerOp (CGate.phase w θ).linear)‖ ≤ 2*ε := by
  dsimp only
  let R := Bit ⊕ W
  let J := (cleanEmbedding A R).toContinuousLinearMap
  let e : Bit ≃ A := ⟨fun _ => w,fun _ => 0,fun _ => Subsingleton.elim _ _,fun a => (singleton a).symm⟩
  let E := Equiv.sumCongr e (Equiv.refl R)
  let all := Equiv.sumCongr (Equiv.sumCongr E (Equiv.refl Bit)) (Equiv.refl Bit)
  obtain ⟨r,d,act,err⟩ := native_controlled_phase_bit v θ ε hε close
  let P := WorkspacePhasePair.guardedReference (WorkspacePhasePair.pairMap v)
  refine ⟨r.map (Layer.rename all.toEmbedding), renameMap E P,
    by simpa only [depth,List.length_map] using d, rename_controlled_clean E r P act,?_⟩
  have source : renameMap e (CGate.phase 0 θ : CGate Bit).linear = (CGate.phase w θ).linear := by
    apply LinearMap.ext
    intro ψ
    funext x
    change (if x (e 0) then Complex.exp (Complex.I * θ) else 1) * ψ ((x ∘ e) ∘ e.symm) =
      (if x w then Complex.exp (Complex.I * θ) else 1) * ψ x
    have coord : (x ∘ e) ∘ e.symm = x := by
      funext a
      exact congrArg x (e.apply_symm_apply a)
    rw [coord]
    rfl
  have b := controlled_site_error_rename e P (CGate.phase 0 θ : CGate Bit).linear _ err
  dsimp only at b
  rwa [source] at b

/-- A recovered gate occupies its whole support register. In the
phase case this gives the singleton witness for the phase compiler. -/
theorem recovered_support {W : Type} [DecidableEq W] (g : CGate W)
    (q : CGate {w : W // w ∈ g.support})
    (eq : q.rename (Function.Embedding.subtype _) = g) (a : {w : W // w ∈ g.support}) :
    a ∈ q.support := by
  have h : a.val ∈ (q.rename (Function.Embedding.subtype _)).support :=
    Eq.mpr (congrArg (fun s : Finset W => a.val ∈ s) (congrArg CGate.support eq)) a.property
  rw [CGate.support_rename] at h
  obtain ⟨b,hb,ab⟩ := Finset.mem_map.mp h
  exact ((Function.Embedding.subtype _).injective ab) ▸ hb

/-- The gate certificate consumed by the full-workspace clock theorem. -/
structure SiteReplacement {A : Type} [Fintype A] [DecidableEq A] (g : CGate A) (ε : ℝ) where
  ref : Paper.Composition.Register
  flags : Paper.Composition.Register
  op : Ket (A ⊕ ref.Wire) →ₗ[ℂ] Ket (A ⊕ ref.Wire)
  program : Program (((A ⊕ ref.Wire) ⊕ Bit) ⊕ flags.Wire)
  action : ∀ ψ, run program (cleanInput ψ) = cleanInput (ControlledPauliBlock.controlledMap op ψ)
  error : let J := (cleanEmbedding A ref.Wire).toContinuousLinearMap
    ‖(NSYTransport.registerOp op).comp J - J.comp (NSYTransport.registerOp g.linear)‖ ≤ ε

/-- Adding an empty reference register leaves the retained native
gate's operator exactly equal to its initialized ideal action. -/
theorem native_empty_reference {W : Type} [Fintype W] [DecidableEq W] (g : Gate W) :
    (NSYTransport.registerOp ((CGate.native g).rename (Function.Embedding.inl : W ↪ W ⊕ Empty)).linear).comp
      (cleanEmbedding W Empty).toContinuousLinearMap =
      (cleanEmbedding W Empty).toContinuousLinearMap.comp (NSYTransport.registerOp (CGate.native g).linear) := by
  let l : CLayer W := ⟨[.native g],by simp⟩
  have ok : NativePhase [l] := nativePhase_ofNative [⟨[g],by simp⟩]
  ext ψ x
  simp only [ContinuousLinearMap.comp_apply,LinearIsometry.coe_toContinuousLinearMap]
  have init (χ : RegisterKet W) : (cleanEmbedding W Empty χ).ofLp = cleanInput χ.ofLp := by
    funext y
    exact cleanEmbedding_apply _ y
  have h := congrFun (crun_place_slice [l] ok (cleanInput ψ.ofLp) (x ∘ Sum.inr)) (x ∘ Sum.inl)
  have cfg : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
    funext j
    cases j <;> rfl
  change (g.rename Function.Embedding.inl).act (cleanEmbedding W Empty ψ).ofLp x =
    (cleanEmbedding W Empty (NSYTransport.registerOp (CGate.native g).linear ψ)).ofLp x
  rw [init,init]
  have inp : Spectator.slice (cleanInput (A := Empty) ψ.ofLp) (x ∘ Sum.inr) = ψ.ofLp := by
    funext y
    have z : ∀ a : Empty, (Sum.elim y (x ∘ Sum.inr)) (.inr a) = false := fun a => nomatch a
    change (if ∀ a : Empty, (Sum.elim y (x ∘ Sum.inr)) (.inr a) = false then
      ψ.ofLp (Sum.elim y (x ∘ Sum.inr) ∘ Sum.inl) else 0) = ψ.ofLp y
    rw [ite_eq_left z]
    rfl
  change (g.rename Function.Embedding.inl).act (cleanInput ψ.ofLp)
    (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr)) =
      g.act (Spectator.slice (cleanInput ψ.ofLp) (x ∘ Sum.inr)) (x ∘ Sum.inl) at h
  rw [cfg,inp] at h
  change _ = (if ∀ j : Empty, x (.inr j) = false then g.act ψ.ofLp (x ∘ Sum.inl) else 0)
  rw [ite_eq_left (fun j => nomatch j)]
  exact h

/-- Supply native and continuous-phase replacements for every recovered
gate, using only the bounded one-qubit synthesis certificate for phases. -/
theorem replacement_family_uniform (vas : Manuscript.VasconcelosBounded)
    : ∃ C : ℕ, ∀ (N sites a b : ℕ) (η : ℝ), 0 < η → η < 1 →
    η⁻¹ ≤ ((N : ℝ)+2)^a → (sites : ℝ)+1 ≤ ((N : ℝ)+2)^b →
    let τ := Manuscript.synthesisTolerance sites η
    let K := 2*(a+b+1)+2
    let width := Manuscript.Assembly.widthConstant*((vas.ancillaryConstant+2)*(vas.depthConstant+1)*K^2)^8 *
          (N+2)^(16+(Manuscript.Assembly.ordinaryExponent*((vas.depthConstant+1)^2*9))*K)
    let D := max (5*Manuscript.depthBound+22)
      (max 36 (max (2*toffoliDepth+1) (70*Manuscript.depthBound+246)))
    ∀ {A : Type} [Fintype A] [DecidableEq A] (g : CGate A)
      (_ok : g.NativePhase) (_full : ∀ w, w ∈ g.support),
      ∃ s : SiteReplacement g (2*τ),
        depth s.program ≤ D ∧ Fintype.card s.ref.Wire ≤ 1+width ∧
        Fintype.card s.flags.Wire ≤ Fintype.card A * C + 1 := by
  dsimp only
  obtain ⟨C,native⟩ := native_controlled_gate_family
  refine ⟨C,?_⟩
  intro N sites a b η pos small inv count
  intro A _ _ g ok full
  have τpos := (Manuscript.synthesisTolerance_bounds sites pos small).1
  cases g with
  | native g =>
    obtain ⟨F,p,d,w,act⟩ := native g
    obtain ⟨r,dr,hr⟩ := native_controlled_place (Equiv.refl (A ⊕ Empty)) (.native g) trivial p act
    let R : Paper.Composition.Register := ⟨Empty,inferInstance,inferInstance⟩
    refine ⟨⟨R,F,((CGate.native g).rename Function.Embedding.inl).linear,r,hr,?_⟩,
      (dr.trans_le d).trans (le_max_right _ _),by simp,w⟩
    dsimp only [R]
    rw [native_empty_reference,sub_self,norm_zero]
    positivity
  | phase w θ =>
    have singleton (u : A) : u = w := by simpa [CGate.support] using full u
    obtain ⟨R,v,hv,dv,wv⟩ := compile_bounded_site vas (CleanMixedClock.phaseBasis θ)
      N sites a b η pos small inv count
    obtain ⟨r,P,d,hp,err⟩ := native_controlled_phase_singleton w singleton v θ _ τpos.le hv
    let S : Paper.Composition.Register := ⟨Bit ⊕ R.Wire,inferInstance,inferInstance⟩
    let F : Paper.Composition.Register := ⟨Bit,inferInstance,inferInstance⟩
    refine ⟨⟨S,F,P,r,hp,err⟩,?_,?_,by simp [F]⟩
    · exact (d.trans (by omega : 5*depth v+22 ≤ 5*Manuscript.depthBound+22)).trans (le_max_left _ _)
    · simpa only [S,Fintype.card_sum,Fintype.card_fin] using Nat.add_le_add_left wv 1
  | «local» | mcx | cnz => exact ok.elim

theorem replacement_family (vas : Manuscript.VasconcelosBounded)
    (N sites a b : ℕ) (η : ℝ) (pos : 0 < η) (small : η < 1)
    (inv : η⁻¹ ≤ ((N : ℝ)+2)^a) (count : (sites : ℝ)+1 ≤ ((N : ℝ)+2)^b) :
    let τ := Manuscript.synthesisTolerance sites η
    let K := 2*(a+b+1)+2
    let width := Manuscript.Assembly.widthConstant*((vas.ancillaryConstant+2)*(vas.depthConstant+1)*K^2)^8 *
          (N+2)^(16+(Manuscript.Assembly.ordinaryExponent*((vas.depthConstant+1)^2*9))*K)
    let D := max (5*Manuscript.depthBound+22)
      (max 36 (max (2*toffoliDepth+1) (70*Manuscript.depthBound+246)))
    ∃ C : ℕ, ∀ {A : Type} [Fintype A] [DecidableEq A] (g : CGate A)
      (_ok : g.NativePhase) (_full : ∀ w, w ∈ g.support),
      ∃ s : SiteReplacement g (2*τ),
        depth s.program ≤ D ∧ Fintype.card s.ref.Wire ≤ 1+width ∧
        Fintype.card s.flags.Wire ≤ Fintype.card A * C + 1 := by
  obtain ⟨C,h⟩ := replacement_family_uniform vas
  exact ⟨C,h N sites a b η pos small inv count⟩

/-- Test the controlled action on a normalized true selector. This
recovers the contraction bound of the active map from native execution. -/
theorem controlled_active_norm {A F : Type} [Fintype A] [Fintype F]
    [DecidableEq A] [DecidableEq F] (q : Program ((A ⊕ Bit) ⊕ F)) (P : Ket A →ₗ[ℂ] Ket A)
    (act : ∀ ψ, run q (cleanInput ψ) = cleanInput (ControlledPauliBlock.controlledMap P ψ)) :
    ‖NSYTransport.registerOp P‖ ≤ 1 := by
  let c := LocalSynthesis.ket true
  let J := NSYError.branchVectors (S := A) (fun _ => c)
  have iso (ψ : RegisterKet A) : ‖J ψ‖ = ‖ψ‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Manuscript.norm_sq_slices, EuclideanSpace.norm_sq_eq ψ]
    apply Finset.sum_congr rfl
    intro s _
    have hs := NSYError.branchVectors_slice (fun _ : A → Bool => c) ψ s
    change Manuscript.rightSlice (J ψ) s = ψ s • c at hs
    rw [hs, norm_smul, LocalSynthesis.ket_norm, mul_one]
  have selected (ψ : RegisterKet A) :
      ControlledPauliBlock.controlledMap P (J ψ).ofLp =
        (J (NSYTransport.registerOp P ψ)).ofLp := by
    funext x
    let a := x ∘ Sum.inl
    let b := x ∘ Sum.inr
    have si : Spectator.slice (J ψ).ofLp b = c b • ψ.ofLp := by
      funext y
      change ψ y * c b = c b * ψ y
      ring
    change (if b 0 then P (Spectator.slice (J ψ).ofLp b) a else ψ a * c b) = P ψ.ofLp a * c b
    rw [si,map_smul]
    cases h : b 0
    · have off : b ≠ LocalSynthesis.label true := fun e => by
        have eq := congrFun e 0
        rw [h] at eq
        contradiction
      have cz : c b = 0 := by
        change NativeBank.basis (LocalSynthesis.label true) b = 0
        simp [NativeBank.basis,off]
      simp only [Bool.false_eq_true, ite_false, cz, mul_zero]
    · simp only [ite_true]
      exact mul_comm _ _
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro ψ
  have act' : Manuscript.nativeIsometry q (cleanEmbedding (A ⊕ Bit) F (J ψ)) =
      cleanEmbedding (A ⊕ Bit) F (J (NSYTransport.registerOp P ψ)) := by
    ext x
    rw [Manuscript.nativeIsometry_apply]
    have init (v : RegisterKet (A ⊕ Bit)) : (cleanEmbedding (A ⊕ Bit) F v).ofLp = cleanInput v.ofLp := by
      funext y
      exact cleanEmbedding_apply _ y
    rw [init,act,selected,cleanEmbedding_apply]
  have norms := congrArg norm act'
  rw [LinearIsometry.norm_map,LinearIsometry.norm_map,LinearIsometry.norm_map,iso,iso] at norms
  rw [one_mul, norms]

theorem SiteReplacement.active_contraction {A : Type} [Fintype A] [DecidableEq A]
    {g : CGate A} {ε : ℝ} (s : SiteReplacement g ε) :
    ‖(NSYTransport.registerOp s.op).comp (cleanEmbedding A s.ref.Wire).toContinuousLinearMap‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (controlled_active_norm s.program s.op s.action)
      (Manuscript.isometry_opNorm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

theorem ideal_gate_contraction {A R : Type} [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R]
    (g : CGate A) (ok : g.NativePhase) :
    ‖(cleanEmbedding A R).toContinuousLinearMap.comp (NSYTransport.registerOp g.linear)‖ ≤ 1 := by
  let l : CLayer A := ⟨[g],by simp⟩
  have allowed : NativePhase [l] := by
    intro q hq t ht
    obtain rfl := List.mem_singleton.mp hq
    obtain rfl := List.mem_singleton.mp ht
    exact ok
  have eq : NSYTransport.registerOp g.linear = (continuousUnitary [l] allowed).toLinearIsometry.toContinuousLinearMap := by
    ext ψ x
    change g.act ψ.ofLp x = ((continuousUnitary [l] allowed) ψ).ofLp x
    rw [continuousUnitary_apply]
    rfl
  rw [eq]
  exact Manuscript.isometry_opNorm_le_one
    ((cleanEmbedding A R).comp (continuousUnitary [l] allowed).toLinearIsometry)

private theorem uniform_sum {I : Type} (f : I → ℕ) (is : List I) (b : ℕ)
    (bound : ∀ i, f i ≤ b) : (is.map f).sum ≤ is.length*b := by
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
    exact Nat.add_le_add ih (bound i)

private theorem uniform_max {I : Type} (f : I → ℕ) (is : List I) (b : ℕ)
    (bound : ∀ i, f i ≤ b) : (is.map f).foldr max 0 ≤ b := by
  induction is with
  | nil => exact Nat.zero_le _
  | cons i is ih => exact max_le (bound i) ih

private theorem real_sum_constant {I : Type} (is : List I) (x : ℝ) :
    (is.map fun _ => x).sum = (is.length : ℝ)*x := by
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.cast_succ]
    ring


private theorem batch_identity {I : Type} {A : I → Type}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (is : List I) :
    NSYError.batchOperator (fun i => ContinuousLinearMap.id ℂ (RegisterKet (A i))) is =
      ContinuousLinearMap.id ℂ _ := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [NSYError.batchOperator,ih]
    apply Manuscript.ext_tensor
    intro x y
    rw [Manuscript.tensorOp_tensor]
    rfl

/-- A parallel native clock admits a phase-exact coherent control using
constant depth and clean guard wires. The inactive arm is the identity
on the entire original clock register. -/
theorem compile_exact_native_clock :
    ∃ C : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (l : Layer V),
      ∃ (F : Paper.Composition.Register) (q : Program ((V ⊕ Bit) ⊕ F.Wire)),
        depth q ≤ max 36 (max (2*toffoliDepth+1) (70*Manuscript.depthBound+246)) + 2 ∧
        Fintype.card F.Wire ≤ l.gates.length*(Fintype.card V*C+2) ∧
        ∀ ψ, run q (cleanInput ψ) =
          cleanInput (ControlledPauliBlock.controlledMap (linearRun [l]) ψ) := by
  classical
  obtain ⟨C, compile⟩ := native_controlled_gate_family
  refine ⟨C,?_⟩
  intro V _ _ l
  let L := CLayer.ofNative l
  let I := NSYClock.Site L
  let A := NSYClock.Wires L
  let loc := NSYClock.placement L
  let is := List.finRange L.gates.length
  have len : is.length = l.gates.length := by simp [is,L,CLayer.ofNative]
  have nd : is.Nodup := List.nodup_finRange _
  have ok : ∀ g ∈ L.gates, g.NativePhase := by
    intro g hg
    exact nativePhase_ofNative [l] L (by simp [ofNative,L]) g hg
  obtain ⟨g,good,recovered⟩ := NSYTransport.recover_ideal_clock L ok
  have recover (i : I) : (g i).rename (Function.Embedding.subtype _) = L.gates.get i := by
    have eq := congrArg (fun (t : List (CGate V)) => t[i.val]?) recovered
    simpa using eq
  have gs : (is.map fun i => (g i).rename (NSYIdealClock.siteEmbedding loc i)) = L.gates := by
    rw [← List.ofFn_eq_map]
    exact (congrArg List.ofFn (funext recover)).trans (List.ofFn_get _)
  have hg (i : I) : ∃ t : Gate (A i), g i = CGate.native t := by
    have mem : L.gates.get i ∈ L.gates := List.get_mem _ _
    obtain ⟨t,_,ht⟩ := List.mem_map.mp (show L.gates.get i ∈ l.gates.map CGate.native from mem)
    have h := (recover i).trans ht.symm
    cases e : g i
    all_goals first | exact ⟨_,rfl⟩ | rw [e] at h; cases h
  choose t ht using hg
  choose flags p hp using (fun i : I => compile (t i))
  let Fs := fun i : I => (flags i).Wire
  let e := Circuit.FamilyPreparation.layout A loc is nd
  let F' := Circuit.FamilyPreparation.Bundle (fun _ : I => Bit) is ⊕ Circuit.FamilyPreparation.Bundle Fs is
  let F : Paper.Composition.Register := ⟨F',inferInstance,inferInstance⟩
  let J := fun i : I => ContinuousLinearMap.id ℂ (RegisterKet (A i))
  let P := fun i : I => (t i).linear
  have active (i : I) : NSYTransport.registerOp (P i) = NSYTransport.registerOp (g i).linear := by
    rw [ht i]
    rfl
  have contract (i : I) : ‖NSYTransport.registerOp (P i)‖ ≤ 1 :=
    controlled_active_norm (p i) (P i) (hp i).2.2
  have compLeft (i : I) : (NSYTransport.registerOp (P i)).comp (J i) =
      NSYTransport.registerOp (P i) := by
    ext x : 1
    rfl
  have compRight (i : I) : (J i).comp (NSYTransport.registerOp (g i).linear) =
      NSYTransport.registerOp (g i).linear := by
    ext x : 1
    rfl
  obtain ⟨q,d,h,_⟩ := NSYIdealClock.native_placed_clock_error_with_inactive loc g good is nd L gs J e
    (Equiv.sumEmpty F' Empty) p P (fun i => (hp i).2.2) (fun _ => 0)
    (fun i => by rw [compLeft]; exact contract i)
    (fun i => by rw [compRight,← active i]; exact contract i)
    (fun i => by rw [compLeft,compRight,active i,sub_self,norm_zero])
  refine ⟨F,q,?_,?_,?_⟩
  · rw [d]
    exact Nat.add_le_add_right (uniform_max _ _ _ (fun i => (hp i).1)) 2
  · change Fintype.card F' ≤ _
    rw [show Fintype.card F' = _ from CleanClockBatch.batch_work_width Fs is]
    have w (i : I) : Fintype.card (Fs i) ≤ Fintype.card V*C+1 :=
      (hp i).2.1.trans (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)) _)
    have sums := uniform_sum (fun i => Fintype.card (Fs i)) is _ w
    rw [← len,show Fintype.card V*C+2 = 1+(Fintype.card V*C+1) by omega,Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_left sums _
  · have init : NSYIdealClock.placeTensor e e (NSYError.batchOperator J is) =
        ContinuousLinearMap.id ℂ (RegisterKet V) := by
      have bt : NSYError.batchOperator J is = ContinuousLinearMap.id ℂ _ := batch_identity is
      rw [bt]
      have ten : Manuscript.tensorOp
          (ContinuousLinearMap.id ℂ (RegisterKet (Circuit.FamilyPreparation.Bundle A is)))
          (ContinuousLinearMap.id ℂ (RegisterKet (Circuit.FamilyPreparation.Unused A loc is nd))) =
          ContinuousLinearMap.id ℂ _ := by
        apply Manuscript.ext_tensor
        intro x y
        rw [Manuscript.tensorOp_tensor]
        rfl
      rw [NSYIdealClock.placeTensor,ten,ContinuousLinearMap.id_comp]
      exact NSYIdealClock.wire_cancel e.symm
    have selId : NSYTransport.selectorOp (ContinuousLinearMap.id ℂ (RegisterKet V))
        (ContinuousLinearMap.id ℂ (RegisterKet V)) = ContinuousLinearMap.id ℂ _ := by
      ext ψ x
      change ((if x (.inr 0) then _ else _) :
          RegisterKet V →L[ℂ] RegisterKet V)
        (WithLp.toLp 2 (Spectator.slice ψ.ofLp (x ∘ Sum.inr))) (x ∘ Sum.inl) = _
      rw [ite_self]
      change ψ (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr)) = ψ x
      have merge : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext j; cases j <;> rfl
      rw [merge]
    rw [init,selId,ContinuousLinearMap.comp_id,ContinuousLinearMap.id_comp] at h
    have eNorm : _ ≤ (0 : ℝ) := h.trans_eq (by simp)
    have operator := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm eNorm (norm_nonneg _)))
    intro ψ
    have act := congrArg (fun T => T (WithLp.toLp 2 ψ)) operator
    apply funext
    intro x
    have ax := congrArg (fun u : RegisterKet ((V ⊕ Bit) ⊕ F.Wire) => u x) act
    have ctrl : NSYTransport.selectorOp (ContinuousLinearMap.id ℂ (RegisterKet V))
        (NSYTransport.registerOp (csweepLinear L.gates)) (WithLp.toLp 2 ψ) =
        WithLp.toLp 2 (ControlledPauliBlock.controlledMap (linearRun [l]) ψ) := by
      have src : csweepLinear L.gates = linearRun [l] := by
        apply LinearMap.ext
        intro u
        rw [csweepLinear_apply,linearRun_apply,← crun_ofNative]
        rfl
      rw [src]
      ext w
      by_cases hw : w (.inr 0)
      · change ((if w (.inr 0) then _ else _) :
            RegisterKet V →L[ℂ] RegisterKet V)
          (WithLp.toLp 2 (Spectator.slice ψ (w ∘ Sum.inr))) (w ∘ Sum.inl) =
          ControlledPauliBlock.controlledMap (linearRun [l]) ψ w
        rw [if_pos hw]
        simp [ControlledPauliBlock.controlledMap,hw,NSYTransport.registerOp]
      · change ((if w (.inr 0) then _ else _) :
            RegisterKet V →L[ℂ] RegisterKet V)
          (WithLp.toLp 2 (Spectator.slice ψ (w ∘ Sum.inr))) (w ∘ Sum.inl) =
          ControlledPauliBlock.controlledMap (linearRun [l]) ψ w
        rw [if_neg hw]
        have merge : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by funext j; cases j <;> rfl
        simp [ControlledPauliBlock.controlledMap,hw,Spectator.slice,merge]
    have emb : (cleanEmbedding (V ⊕ Bit) F' (WithLp.toLp 2 ψ)).ofLp = cleanInput ψ :=
      funext (cleanEmbedding_apply (WithLp.toLp 2 ψ))
    simpa only [ContinuousLinearMap.comp_apply,ctrl,Manuscript.nativeIsometry_apply,emb,
      LinearIsometry.coe_toContinuousLinearMap,cleanEmbedding_apply] using ax


/-- Compile a whole native program coherently on the same selector.
Guard flags are separate across clocks and returned exactly. -/
theorem compile_exact_native_program :
    ∃ C : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (p : Program V),
      ∃ (F : Paper.Composition.Register) (q : Program ((V ⊕ Bit) ⊕ F.Wire)),
        depth q ≤ depth p * (max 36 (max (2*toffoliDepth+1) (70*Manuscript.depthBound+246)) + 2) ∧
        Fintype.card F.Wire ≤ (p.map fun l => l.gates.length).sum * (Fintype.card V*C+2) ∧
        ∀ ψ, run q (cleanInput ψ) = cleanInput (ControlledPauliBlock.controlledMap (linearRun p) ψ) := by
  obtain ⟨C,h⟩ := compile_exact_native_clock
  refine ⟨C,?_⟩
  intro V _ _ p
  induction p with
  | nil =>
    refine ⟨⟨Empty,inferInstance,inferInstance⟩,[],by simp [depth],by simp,?_⟩
    intro ψ
    rw [run_nil,show linearRun ([] : Program V) = LinearMap.id from rfl]
    congr 1
    funext w
    have merge : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by funext j; cases j <;> rfl
    simp [ControlledPauliBlock.controlledMap,Spectator.slice,merge]
  | cons l p ih =>
    obtain ⟨F,u,du,wu,hu⟩ := h l
    obtain ⟨G,v,dv,wv,hv⟩ := ih
    let W : Paper.Composition.Register := ⟨F.Wire ⊕ G.Wire,inferInstance,inferInstance⟩
    refine ⟨W,onSharedData u v,?_,?_,?_⟩
    · rw [onSharedData_depth]
      simp only [depth,List.length_cons,Nat.succ_mul] at du dv ⊢
      omega
    · change Fintype.card (F.Wire ⊕ G.Wire) ≤ _
      rw [Fintype.card_sum]
      simpa only [List.map_cons,List.sum_cons,Nat.add_mul] using Nat.add_le_add wu wv
    · intro ψ
      rw [onSharedData_exact _ _ _ _ hu hv,controlled_map_comp]
      congr 2

/-- Compile a concrete normalized source clock, with no supplied
per-clock accuracy assumption. References may leak through the active
sites, while the shared selector copies and guard flags are returned. -/
theorem compile_normalized_clock_with_inactive_uniform (vas : Manuscript.VasconcelosBounded)
    : ∃ C : ℕ, ∀ (N sites a b : ℕ) (η : ℝ), 0 < η → η < 1 →
    η⁻¹ ≤ ((N : ℝ)+2)^a → (sites : ℝ)+1 ≤ ((N : ℝ)+2)^b →
    let τ := Manuscript.synthesisTolerance sites η
    let K := 2*(a+b+1)+2
    let width := Manuscript.Assembly.widthConstant*((vas.ancillaryConstant+2)*(vas.depthConstant+1)*K^2)^8 *
          (N+2)^(16+(Manuscript.Assembly.ordinaryExponent*((vas.depthConstant+1)^2*9))*K)
    let D := max (5*Manuscript.depthBound+22)
      (max 36 (max (2*toffoliDepth+1) (70*Manuscript.depthBound+246)))
    ∀ {V : Type} [Fintype V] [DecidableEq V] (l : CLayer V)
      (_ok : ∀ g ∈ l.gates, g.NativePhase),
      ∃ (R F : Paper.Composition.Register) (q : Program (((V ⊕ R.Wire) ⊕ Bit) ⊕ F.Wire)),
        depth q ≤ D+2 ∧ Fintype.card R.Wire ≤ l.gates.length*(1+width) ∧
        Fintype.card F.Wire ≤ l.gates.length*(Fintype.card V*C+2) ∧
        let embed := (cleanEmbedding ((V ⊕ R.Wire) ⊕ Bit) F.Wire).toContinuousLinearMap.comp
          ((Manuscript.wireIsometry (NSYIdealClock.selectorLast V R.Wire)).toContinuousLinearMap.comp
            (cleanEmbedding (V ⊕ Bit) R.Wire).toContinuousLinearMap)
        ‖(Manuscript.nativeIsometry q).toContinuousLinearMap.comp embed -
          embed.comp (NSYTransport.selectorOp (ContinuousLinearMap.id ℂ _)
            (NSYTransport.registerOp (csweepLinear l.gates)))‖ ≤ (l.gates.length : ℝ)*(2*τ) ∧
        (∀ ψ, NSYTransport.SelectorInactive ψ → Manuscript.nativeIsometry q (embed ψ) = embed ψ) := by
  classical
  dsimp only
  obtain ⟨C,uniform⟩ := replacement_family_uniform vas
  refine ⟨C,?_⟩
  intro N sites a b η pos small inv count
  let compile := @uniform N sites a b η pos small inv count
  dsimp only at compile ⊢
  intro V _ _ l ok
  let I := NSYClock.Site l
  let A := NSYClock.Wires l
  let loc := NSYClock.placement l
  let is := List.finRange l.gates.length
  have len : is.length = l.gates.length := List.length_finRange
  have nd : is.Nodup := List.nodup_finRange _
  obtain ⟨g,good,recovered⟩ := NSYTransport.recover_ideal_clock l ok
  have recover (i : I) : (g i).rename (Function.Embedding.subtype _) = l.gates.get i := by
    have eq := congrArg (fun (t : List (CGate V)) => t[i.val]?) recovered
    simpa using eq
  have gs : (is.map fun i => (g i).rename (NSYIdealClock.siteEmbedding loc i)) = l.gates := by
    rw [← List.ofFn_eq_map]
    exact (congrArg List.ofFn (funext recover)).trans (List.ofFn_get _)
  let τ := Manuscript.synthesisTolerance sites η
  have haveSite (i : I) := compile (g i) (good i)
    (fun w => recovered_support (l.gates.get i) (g i) (recover i) w)
  choose s hs using haveSite
  let Rs := fun i : I => (s i).ref.Wire
  let Fs := fun i : I => (s i).flags.Wire
  let B := fun i : I => A i ⊕ Rs i
  let e := FamilyPreparation.layout A loc is nd
  let out := NSYIdealClock.placedCleanLayout A Rs is _ e
  let F' := FamilyPreparation.Bundle (fun _ : I => Bit) is ⊕ FamilyPreparation.Bundle Fs is
  let R : Paper.Composition.Register := ⟨FamilyPreparation.Bundle Rs is,inferInstance,inferInstance⟩
  let F : Paper.Composition.Register := ⟨F',inferInstance,inferInstance⟩
  let J := fun i : I => (cleanEmbedding (A i) (Rs i)).toContinuousLinearMap
  obtain ⟨q,d,h,fix⟩ := NSYIdealClock.native_placed_clock_error_with_inactive loc g good is nd l gs J out
    (Equiv.sumEmpty F' Empty) (fun i => (s i).program) (fun i => (s i).op)
    (fun i => (s i).action) (fun _ => 2*τ) (fun i => (s i).active_contraction)
    (fun i => ideal_gate_contraction (R := Rs i) (g i) (good i)) (fun i => (s i).error)
  refine ⟨R,F,q,?_,?_,?_,?_,?_⟩
  · rw [d]
    exact Nat.add_le_add_right (uniform_max _ _ _ (fun i => (hs i).1)) 2
  · change Fintype.card (FamilyPreparation.Bundle Rs is) ≤ _
    rw [CleanClockBatch.bundle_card]
    rw [← len]
    exact uniform_sum (fun i => Fintype.card (Rs i)) is _ (fun i => (hs i).2.1)
  · change Fintype.card F' ≤ _
    rw [show Fintype.card F' = _ from CleanClockBatch.batch_work_width Fs is]
    have w (i : I) : Fintype.card (Fs i) ≤ Fintype.card V*C+1 :=
      (hs i).2.2.trans (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)) _)
    have s := uniform_sum (fun i => Fintype.card (Fs i)) is _ w
    rw [← len,show Fintype.card V*C+2 = 1+(Fintype.card V*C+1) by omega, Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_left s _
  · have eq := NSYIdealClock.placed_clean_initialization (A := A) (R := Rs) is e
    rw [eq,← NSYIdealClock.selector_clean_initialization] at h
    rw [real_sum_constant,len] at h
    simpa only [ContinuousLinearMap.comp_assoc] using h
  · have eq := NSYIdealClock.placed_clean_initialization (A := A) (R := Rs) is e
    rw [eq,← NSYIdealClock.selector_clean_initialization] at fix
    exact fix

theorem compile_normalized_clock_with_inactive (vas : Manuscript.VasconcelosBounded)
    (N sites a b : ℕ) (η : ℝ) (pos : 0 < η) (small : η < 1)
    (inv : η⁻¹ ≤ ((N : ℝ)+2)^a) (count : (sites : ℝ)+1 ≤ ((N : ℝ)+2)^b) :
    let τ := Manuscript.synthesisTolerance sites η
    let K := 2*(a+b+1)+2
    let width := Manuscript.Assembly.widthConstant*((vas.ancillaryConstant+2)*(vas.depthConstant+1)*K^2)^8 *
          (N+2)^(16+(Manuscript.Assembly.ordinaryExponent*((vas.depthConstant+1)^2*9))*K)
    let D := max (5*Manuscript.depthBound+22)
      (max 36 (max (2*toffoliDepth+1) (70*Manuscript.depthBound+246)))
    ∃ C : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (l : CLayer V)
      (_ok : ∀ g ∈ l.gates, g.NativePhase),
      ∃ (R F : Paper.Composition.Register) (q : Program (((V ⊕ R.Wire) ⊕ Bit) ⊕ F.Wire)),
        depth q ≤ D+2 ∧ Fintype.card R.Wire ≤ l.gates.length*(1+width) ∧
        Fintype.card F.Wire ≤ l.gates.length*(Fintype.card V*C+2) ∧
        let embed := (cleanEmbedding ((V ⊕ R.Wire) ⊕ Bit) F.Wire).toContinuousLinearMap.comp
          ((Manuscript.wireIsometry (NSYIdealClock.selectorLast V R.Wire)).toContinuousLinearMap.comp
            (cleanEmbedding (V ⊕ Bit) R.Wire).toContinuousLinearMap)
        ‖(Manuscript.nativeIsometry q).toContinuousLinearMap.comp embed -
          embed.comp (NSYTransport.selectorOp (ContinuousLinearMap.id ℂ _)
            (NSYTransport.registerOp (csweepLinear l.gates)))‖ ≤ (l.gates.length : ℝ)*(2*τ) ∧
        (∀ ψ, NSYTransport.SelectorInactive ψ → Manuscript.nativeIsometry q (embed ψ) = embed ψ) := by
  obtain ⟨C,h⟩ := compile_normalized_clock_with_inactive_uniform vas
  exact ⟨C,h N sites a b η pos small inv count⟩

/-- Compile a concrete normalized source clock, with no supplied
per-clock accuracy assumption. References may leak through the active
sites, while the shared selector copies and guard flags are returned. -/
theorem compile_normalized_clock (vas : Manuscript.VasconcelosBounded)
    (N sites a b : ℕ) (η : ℝ) (pos : 0 < η) (small : η < 1)
    (inv : η⁻¹ ≤ ((N : ℝ)+2)^a) (count : (sites : ℝ)+1 ≤ ((N : ℝ)+2)^b) :
    let τ := Manuscript.synthesisTolerance sites η
    let K := 2*(a+b+1)+2
    let width := Manuscript.Assembly.widthConstant*((vas.ancillaryConstant+2)*(vas.depthConstant+1)*K^2)^8 *
          (N+2)^(16+(Manuscript.Assembly.ordinaryExponent*((vas.depthConstant+1)^2*9))*K)
    let D := max (5*Manuscript.depthBound+22)
      (max 36 (max (2*toffoliDepth+1) (70*Manuscript.depthBound+246)))
    ∃ C : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (l : CLayer V)
      (_ok : ∀ g ∈ l.gates, g.NativePhase),
      ∃ (R F : Paper.Composition.Register) (q : Program (((V ⊕ R.Wire) ⊕ Bit) ⊕ F.Wire)),
        depth q ≤ D+2 ∧ Fintype.card R.Wire ≤ l.gates.length*(1+width) ∧
        Fintype.card F.Wire ≤ l.gates.length*(Fintype.card V*C+2) ∧
        let embed := (cleanEmbedding ((V ⊕ R.Wire) ⊕ Bit) F.Wire).toContinuousLinearMap.comp
          ((Manuscript.wireIsometry (NSYIdealClock.selectorLast V R.Wire)).toContinuousLinearMap.comp
            (cleanEmbedding (V ⊕ Bit) R.Wire).toContinuousLinearMap)
        ‖(Manuscript.nativeIsometry q).toContinuousLinearMap.comp embed -
          embed.comp (NSYTransport.selectorOp (ContinuousLinearMap.id ℂ _)
            (NSYTransport.registerOp (csweepLinear l.gates)))‖ ≤ (l.gates.length : ℝ)*(2*τ) := by
  dsimp only
  obtain ⟨C,c⟩ := compile_normalized_clock_with_inactive vas N sites a b η pos small inv count
  refine ⟨C,fun l ok => ?_⟩
  obtain ⟨R,F,q,d,wr,wf,h,_⟩ := c l ok
  exact ⟨R,F,q,d,wr,wf,h⟩

/-- Move a concrete clock into the ordinary clean-workspace layout
used by schedule telescoping. Both retained references and temporary
flags are included in the output error. -/
theorem flatten_clock_workspace_with_fixed {L V R F : Type}
    [Fintype L] [Fintype V] [Fintype R] [Fintype F]
    [DecidableEq L] [DecidableEq V] [DecidableEq R] [DecidableEq F]
    (e : L ⊕ R ≃ V) (q : Program (V ⊕ F)) (T : RegisterKet L →L[ℂ] RegisterKet L)
    (ε : ℝ) (S : RegisterKet L → Prop)
    (fix : ∀ ψ, S ψ → Manuscript.nativeIsometry q
      (cleanEmbedding V F (Manuscript.wireIsometry e (cleanEmbedding L R ψ))) =
      cleanEmbedding V F (Manuscript.wireIsometry e (cleanEmbedding L R ψ)))
    (h :
      let J : RegisterKet L →L[ℂ] RegisterKet (V ⊕ F) :=
        (cleanEmbedding V F).toContinuousLinearMap.comp
          ((Manuscript.wireIsometry e).toContinuousLinearMap.comp (cleanEmbedding L R).toContinuousLinearMap)
      ‖(Manuscript.nativeIsometry q).toContinuousLinearMap.comp J - J.comp T‖ ≤ ε) :
    ∃ r : Program (L ⊕ (R ⊕ F)), depth r = depth q ∧
      let J := (cleanEmbedding L (R ⊕ F)).toContinuousLinearMap
      ‖(Manuscript.nativeIsometry r).toContinuousLinearMap.comp J - J.comp T‖ ≤ ε ∧
      (∀ ψ, S ψ → Manuscript.nativeIsometry r (J ψ) = J ψ) := by
  let E := (Equiv.sumCongr e.symm (Equiv.refl F)).trans (Equiv.sumAssoc L R F)
  let r := q.map (Layer.rename E.toEmbedding)
  let J := (cleanEmbedding V F).toContinuousLinearMap.comp
    ((Manuscript.wireIsometry e).toContinuousLinearMap.comp (cleanEmbedding L R).toContinuousLinearMap)
  let move := Manuscript.wireIsometry E
  have init (ψ : RegisterKet L) : move (J ψ) = cleanEmbedding L (R ⊕ F) ψ := by
    have clean {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
        (x : RegisterKet A) : (cleanEmbedding A B x).ofLp = cleanInput x.ofLp := by
      funext y
      exact cleanEmbedding_apply _ y
    apply WithLp.ofLp_injective
    change relabel E (cleanEmbedding V F ((Manuscript.wireIsometry e) (cleanEmbedding L R ψ))).ofLp =
      (cleanEmbedding L (R ⊕ F) ψ).ofLp
    rw [clean,clean]
    have route (v : Ket (L ⊕ R)) :
        relabel E (cleanInput (A := F) (relabel e v)) =
          relabel (Equiv.sumAssoc L R F) (cleanInput (A := F) v) := by
      funext x
      let y := x ∘ Equiv.sumAssoc L R F
      have coords : ((x ∘ E) ∘ Sum.inl) ∘ e = y ∘ Sum.inl := by
        funext j
        exact congrArg y (show Sum.inl (e.symm (e j)) = Sum.inl j by rw [e.symm_apply_apply])
      change (if ∀ f : F, y (.inr f) = false then v (((x ∘ E) ∘ Sum.inl) ∘ e) else 0) =
        (if ∀ f : F, y (.inr f) = false then v (y ∘ Sum.inl) else 0)
      rw [coords]
    change relabel E (cleanInput (A := F) (relabel e (cleanEmbedding L R ψ).ofLp)) = _
    rw [route,clean,nested_input]
  have phys (ψ : RegisterKet (V ⊕ F)) :
      Manuscript.nativeIsometry r (move ψ) = move (Manuscript.nativeIsometry q ψ) := by
    ext x
    rw [Manuscript.nativeIsometry_apply]
    change run (q.map (Layer.rename E.toEmbedding)) (relabel E ψ.ofLp) x = _
    rw [rename_run]
    change run q ψ.ofLp (x ∘ E) = (Manuscript.nativeIsometry q ψ).ofLp (x ∘ E)
    rw [Manuscript.nativeIsometry_apply]
  refine ⟨r,List.length_map _,?_,?_⟩
  · have nonneg : 0 ≤ ε := (norm_nonneg _).trans h
    apply ContinuousLinearMap.opNorm_le_bound _ nonneg
    intro ψ
    change ‖Manuscript.nativeIsometry r (cleanEmbedding L (R ⊕ F) ψ) -
      cleanEmbedding L (R ⊕ F) (T ψ)‖ ≤ _
    rw [← init, ← init, phys, ← map_sub, move.norm_map]
    exact (((Manuscript.nativeIsometry q).toContinuousLinearMap.comp J - J.comp T).le_opNorm ψ).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  · intro ψ hs
    change Manuscript.nativeIsometry r (cleanEmbedding L (R ⊕ F) ψ) = _
    rw [← init,phys]
    exact (congrArg move (fix ψ hs)).trans (init ψ)

/-- Move a concrete clock into the ordinary clean-workspace layout
used by schedule telescoping. Both retained references and temporary
flags are included in the output error. -/
theorem flatten_clock_workspace {L V R F : Type}
    [Fintype L] [Fintype V] [Fintype R] [Fintype F]
    [DecidableEq L] [DecidableEq V] [DecidableEq R] [DecidableEq F]
    (e : L ⊕ R ≃ V) (q : Program (V ⊕ F)) (T : RegisterKet L →L[ℂ] RegisterKet L)
    (ε : ℝ)
    (h :
      let J : RegisterKet L →L[ℂ] RegisterKet (V ⊕ F) :=
        (cleanEmbedding V F).toContinuousLinearMap.comp
          ((Manuscript.wireIsometry e).toContinuousLinearMap.comp (cleanEmbedding L R).toContinuousLinearMap)
      ‖(Manuscript.nativeIsometry q).toContinuousLinearMap.comp J - J.comp T‖ ≤ ε) :
    ∃ r : Program (L ⊕ (R ⊕ F)), depth r = depth q ∧
      let J := (cleanEmbedding L (R ⊕ F)).toContinuousLinearMap
      ‖(Manuscript.nativeIsometry r).toContinuousLinearMap.comp J - J.comp T‖ ≤ ε := by
  obtain ⟨r,d,h',_⟩ := flatten_clock_workspace_with_fixed e q T ε (fun _ => False)
    (fun _ h => h.elim) h
  exact ⟨r,d,h'⟩

/-- Enlarge a clock's clean bank and place it into named slots
without adding depth or changing the full-workspace error. -/
theorem pad_clock_workspace_with_fixed {L R S M : Type}
    [Fintype L] [Fintype R] [Fintype S] [Fintype M]
    [DecidableEq L] [DecidableEq R] [DecidableEq S] [DecidableEq M]
    (e : R ⊕ S ≃ M) (q : Program (L ⊕ R)) (T : RegisterKet L →L[ℂ] RegisterKet L)
    (ε : ℝ) (fixed : RegisterKet L → Prop)
    (fix : ∀ ψ, fixed ψ → Manuscript.nativeIsometry q (cleanEmbedding L R ψ) = cleanEmbedding L R ψ)
    (h : let J := (cleanEmbedding L R).toContinuousLinearMap
      ‖(Manuscript.nativeIsometry q).toContinuousLinearMap.comp J - J.comp T‖ ≤ ε) :
    ∃ r : Program (L ⊕ M), depth r = depth q ∧
      let J := (cleanEmbedding L M).toContinuousLinearMap
      ‖(Manuscript.nativeIsometry r).toContinuousLinearMap.comp J - J.comp T‖ ≤ ε ∧
      (∀ ψ, fixed ψ → Manuscript.nativeIsometry r (J ψ) = J ψ) := by
  let V := L ⊕ R
  let p := parallel q ([] : Program S)
  let J := (cleanEmbedding L R).toContinuousLinearMap
  let add := cleanEmbedding V S
  have act (ψ : RegisterKet V) :
      Manuscript.nativeIsometry p (add ψ) = add (Manuscript.nativeIsometry q ψ) := by
    ext x
    rw [Manuscript.nativeIsometry_apply,cleanEmbedding_apply]
    have inp : (add ψ).ofLp = cleanInput ψ.ofLp := by
      funext y
      exact cleanEmbedding_apply _ y
    rw [inp,logical_action]
    simp only [cleanInput, Manuscript.nativeIsometry_apply]
  have widen : ‖(Manuscript.nativeIsometry p).toContinuousLinearMap.comp (add.toContinuousLinearMap.comp J) -
      (add.toContinuousLinearMap.comp J).comp T‖ ≤ ε := by
    apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans h)
    intro ψ
    change ‖Manuscript.nativeIsometry p (add (J ψ)) - add (J (T ψ))‖ ≤ _
    rw [act,← map_sub,add.norm_map]
    exact (((Manuscript.nativeIsometry q).toContinuousLinearMap.comp J - J.comp T).le_opNorm ψ).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have widen' :
      let J' : RegisterKet L →L[ℂ] RegisterKet (V ⊕ S) :=
        add.toContinuousLinearMap.comp
          ((Manuscript.wireIsometry (Equiv.refl V)).toContinuousLinearMap.comp J)
      ‖(Manuscript.nativeIsometry p).toContinuousLinearMap.comp J' - J'.comp T‖ ≤ ε := by
    have id : (Manuscript.wireIsometry (Equiv.refl V)).toContinuousLinearMap =
        ContinuousLinearMap.id ℂ (RegisterKet V) := rfl
    simpa only [id,ContinuousLinearMap.id_comp] using widen
  have fixed' (ψ : RegisterKet L) (hs : fixed ψ) :
      Manuscript.nativeIsometry p (add (cleanEmbedding L R ψ)) = add (cleanEmbedding L R ψ) := by
    rw [act,fix ψ hs]
  obtain ⟨mid,dm,hm,hf⟩ := flatten_clock_workspace_with_fixed (Equiv.refl V) p T ε fixed fixed' widen'
  let E := Equiv.sumCongr (Equiv.refl L) e
  let move := Manuscript.wireIsometry E
  let r := mid.map (Layer.rename E.toEmbedding)
  have init (ψ : RegisterKet L) : move (cleanEmbedding L (R ⊕ S) ψ) = cleanEmbedding L M ψ := by
    ext x
    have clean {B : Type} [Fintype B] [DecidableEq B] (y : L ⊕ B → Bool) :=
      cleanEmbedding_apply ψ y
    change cleanEmbedding L (R ⊕ S) ψ (x ∘ E) = _
    rw [clean,clean]
    have flags : (∀ j : R ⊕ S, x (.inr (e j)) = false) ↔ ∀ j : M, x (.inr j) = false :=
      (e.surjective.forall (p := fun j => x (.inr j) = false)).symm
    change (if ∀ j : R ⊕ S, x (.inr (e j)) = false then ψ (x ∘ Sum.inl) else 0) = _
    simp only [cleanInput,flags]
  have phys (ψ : RegisterKet (L ⊕ (R ⊕ S))) :
      Manuscript.nativeIsometry r (move ψ) = move (Manuscript.nativeIsometry mid ψ) := by
    ext x
    rw [Manuscript.nativeIsometry_apply]
    change run (mid.map (Layer.rename E.toEmbedding)) (relabel E ψ.ofLp) x = _
    rw [rename_run]
    change run mid ψ.ofLp (x ∘ E) = (Manuscript.nativeIsometry mid ψ).ofLp (x ∘ E)
    rw [Manuscript.nativeIsometry_apply]
  refine ⟨r,?_ ,?_,?_⟩
  · have dp : depth p = depth q := by
      simpa only [p,depth,List.length_nil,Nat.max_zero] using parallel_depth q ([] : Program S)
    exact (List.length_map _).trans (dm.trans dp)
  · let K := (cleanEmbedding L (R ⊕ S)).toContinuousLinearMap
    apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hm)
    intro ψ
    change ‖Manuscript.nativeIsometry r (cleanEmbedding L M ψ) - cleanEmbedding L M (T ψ)‖ ≤ _
    rw [← init, ← init, phys, ← map_sub, move.norm_map]
    exact (((Manuscript.nativeIsometry mid).toContinuousLinearMap.comp K - K.comp T).le_opNorm ψ).trans
      (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
  · intro ψ hs
    change Manuscript.nativeIsometry r (cleanEmbedding L M ψ) = cleanEmbedding L M ψ
    rw [← init,phys]
    exact congrArg move (hf ψ hs)

/-- Enlarge a clock's clean bank and place it into named slots
without adding depth or changing the full-workspace error. -/
theorem pad_clock_workspace {L R S M : Type}
    [Fintype L] [Fintype R] [Fintype S] [Fintype M]
    [DecidableEq L] [DecidableEq R] [DecidableEq S] [DecidableEq M]
    (e : R ⊕ S ≃ M) (q : Program (L ⊕ R)) (T : RegisterKet L →L[ℂ] RegisterKet L)
    (ε : ℝ)
    (h : let J := (cleanEmbedding L R).toContinuousLinearMap
      ‖(Manuscript.nativeIsometry q).toContinuousLinearMap.comp J - J.comp T‖ ≤ ε) :
    ∃ r : Program (L ⊕ M), depth r = depth q ∧
      let J := (cleanEmbedding L M).toContinuousLinearMap
      ‖(Manuscript.nativeIsometry r).toContinuousLinearMap.comp J - J.comp T‖ ≤ ε := by
  obtain ⟨r,d,h',_⟩ := pad_clock_workspace_with_fixed e q T ε (fun _ => False)
    (fun _ h => h.elim) h
  exact ⟨r,d,h'⟩

/-- Execute a physical schedule with separate retained work for each
clock index. The ideal trajectory initializes the entire bank, while
the actual output may retain leakage from any earlier clock. -/
theorem schedule_on_disjoint_bank_with_fixed {I L : Type} [Fintype I] [DecidableEq I]
    [Fintype L] [DecidableEq L] (W : I → Type)
    [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (p : (i : I) → Program (L ⊕ W i))
    (U : I → RegisterKet L ≃ₗᵢ[ℂ] RegisterKet L) (ε : I → ℝ)
    (close : ∀ i, let J := (cleanEmbedding L (W i)).toContinuousLinearMap
      ‖(Manuscript.nativeIsometry (p i)).toContinuousLinearMap.comp J -
        J.comp (U i).toLinearIsometry.toContinuousLinearMap‖ ≤ ε i)
    (fixed : RegisterKet L → Prop)
    (fix : ∀ i ψ, fixed ψ → Manuscript.nativeIsometry (p i) (cleanEmbedding L (W i) ψ) =
      cleanEmbedding L (W i) ψ) (is : List I) :
    let M := (i : I) × W i
    ∃ r : Program (L ⊕ M), depth r = (is.map fun i => depth (p i)).sum ∧
      (∀ ψ, ‖WorkspacePhasePair.asUnitary r (cleanEmbedding L M ψ) -
        cleanEmbedding L M (is.foldl (fun x i => U i x) ψ)‖ ≤ (is.map ε).sum * ‖ψ‖) ∧
      (∀ ψ, fixed ψ → Manuscript.nativeIsometry r (cleanEmbedding L M ψ) = cleanEmbedding L M ψ) := by
  classical
  dsimp only
  let M := (i : I) × W i
  have placement (i : I) :
      ∃ r : Program (L ⊕ M), depth r = depth (p i) ∧
        let J := (cleanEmbedding L M).toContinuousLinearMap
        ‖(Manuscript.nativeIsometry r).toContinuousLinearMap.comp J -
          J.comp (U i).toLinearIsometry.toContinuousLinearMap‖ ≤ ε i ∧
        (∀ ψ, fixed ψ → Manuscript.nativeIsometry r (J ψ) = J ψ) := by
    let loc : W i ↪ M := ⟨Sigma.mk i,fun _ _ h => sigma_mk_injective h⟩
    let S := {x : M // x ∉ Set.range loc}
    let e : W i ⊕ S ≃ M :=
      (Equiv.sumCongr (Equiv.ofInjective loc loc.injective) (Equiv.refl S)).trans
        (Equiv.sumCompl (· ∈ Set.range loc))
    exact pad_clock_workspace_with_fixed e (p i) (U i).toLinearIsometry.toContinuousLinearMap (ε i)
      fixed (fix i) (close i)
  choose q hq using placement
  refine ⟨is.flatMap q,?_ ,?_,?_⟩
  · induction is with
    | nil => rfl
    | cons i is ih =>
      rw [List.flatMap_cons,show depth (q i ++ is.flatMap q) = depth (q i) + depth (is.flatMap q)
        from List.length_append,hq i |>.1,ih,List.map_cons,List.sum_cons]
  · have one i (ψ : RegisterKet L) :
        ‖WorkspacePhasePair.asUnitary (q i) (cleanEmbedding L M ψ) -
          cleanEmbedding L M (U i ψ)‖ ≤ ε i * ‖ψ‖ := by
      have eq : WorkspacePhasePair.asUnitary (q i) (cleanEmbedding L M ψ) =
          Manuscript.nativeIsometry (q i) (cleanEmbedding L M ψ) := by
        ext x
        rw [WorkspacePhasePair.asUnitary_apply,Manuscript.nativeIsometry_apply]
      rw [eq]
      let J := (cleanEmbedding L M).toContinuousLinearMap
      let F := (Manuscript.nativeIsometry (q i)).toContinuousLinearMap.comp J -
        J.comp (U i).toLinearIsometry.toContinuousLinearMap
      exact (F.le_opNorm ψ).trans (mul_le_mul_of_nonneg_right (hq i).2.1 (norm_nonneg _))
    exact WorkspacePhasePair.native_schedule_clean_error q U ε one is
  · intro ψ hp
    apply WithLp.ofLp_injective
    have fixedRun (i : I) : run (q i) (cleanEmbedding L M ψ).ofLp =
        (cleanEmbedding L M ψ).ofLp := by
      funext x
      rw [← Manuscript.nativeIsometry_apply]
      exact congrArg (fun y : RegisterKet (L ⊕ M) => y x) ((hq i).2.2 ψ hp)
    have scheduleRun : run (is.flatMap q) (cleanEmbedding L M ψ).ofLp =
        (cleanEmbedding L M ψ).ofLp := by
      induction is with
      | nil => rfl
      | cons i is ih => rw [List.flatMap_cons,run_append,fixedRun,ih]
    funext x
    rw [Manuscript.nativeIsometry_apply,scheduleRun]

/-- Execute a physical schedule with separate retained work for each
clock index. The ideal trajectory initializes the entire bank, while
the actual output may retain leakage from any earlier clock. -/
theorem schedule_on_disjoint_bank {I L : Type} [Fintype I] [DecidableEq I]
    [Fintype L] [DecidableEq L] (W : I → Type)
    [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (p : (i : I) → Program (L ⊕ W i))
    (U : I → RegisterKet L ≃ₗᵢ[ℂ] RegisterKet L) (ε : I → ℝ)
    (close : ∀ i, let J := (cleanEmbedding L (W i)).toContinuousLinearMap
      ‖(Manuscript.nativeIsometry (p i)).toContinuousLinearMap.comp J -
        J.comp (U i).toLinearIsometry.toContinuousLinearMap‖ ≤ ε i)
    (is : List I) :
    let M := (i : I) × W i
    ∃ r : Program (L ⊕ M), depth r = (is.map fun i => depth (p i)).sum ∧
      ∀ ψ, ‖WorkspacePhasePair.asUnitary r (cleanEmbedding L M ψ) -
        cleanEmbedding L M (is.foldl (fun x i => U i x) ψ)‖ ≤ (is.map ε).sum * ‖ψ‖ := by
  obtain ⟨r,d,h,_⟩ := schedule_on_disjoint_bank_with_fixed W p U ε close (fun _ => False)
    (fun _ _ h => h.elim) is
  exact ⟨r,d,h⟩

/-- The selected ideal action of a unitary is again a unitary,
including on an entangled selector. -/
def selectorUnitary {V : Type} [Fintype V] [DecidableEq V]
    (U : RegisterKet V ≃ₗᵢ[ℂ] RegisterKet V) :
    RegisterKet (V ⊕ Bit) ≃ₗᵢ[ℂ] RegisterKet (V ⊕ Bit) := by
  let id := ContinuousLinearMap.id ℂ (RegisterKet V)
  let A := NSYTransport.selectorOp id U.toLinearIsometry.toContinuousLinearMap
  let B := NSYTransport.selectorOp id U.symm.toLinearIsometry.toContinuousLinearMap
  have idsel : NSYTransport.selectorOp id id = ContinuousLinearMap.id ℂ _ := by
    ext ψ x
    have cfg : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
      funext j
      cases j <;> rfl
    change ((if x (.inr 0) then id else id)
      (WithLp.toLp 2 (Spectator.slice ψ.ofLp (x ∘ Sum.inr)))) (x ∘ Sum.inl) = ψ x
    simp only [ite_self,id,ContinuousLinearMap.id_apply]
    exact congrArg ψ.ofLp cfg
  have ab : A.comp B = ContinuousLinearMap.id ℂ _ := by
    rw [show A.comp B = _ from NSYTransport.selectorOp_comp _ _ _ _,ContinuousLinearMap.id_comp]
    have h : U.toLinearIsometry.toContinuousLinearMap.comp U.symm.toLinearIsometry.toContinuousLinearMap = id := by
      ext ψ x
      exact congrArg (fun y : RegisterKet V => y x) (U.apply_symm_apply ψ)
    rw [h,idsel]
  have ba : B.comp A = ContinuousLinearMap.id ℂ _ := by
    rw [show B.comp A = _ from NSYTransport.selectorOp_comp _ _ _ _,ContinuousLinearMap.id_comp]
    have h : U.symm.toLinearIsometry.toContinuousLinearMap.comp U.toLinearIsometry.toContinuousLinearMap = id := by
      ext ψ x
      exact congrArg (fun y : RegisterKet V => y x) (U.symm_apply_apply ψ)
    rw [h,idsel]
  refine ⟨LinearEquiv.ofLinearMap A.toLinearMap B.toLinearMap
    (congrArg ContinuousLinearMap.toLinearMap ab) (congrArg ContinuousLinearMap.toLinearMap ba),?_⟩
  intro ψ
  change ‖A ψ‖ = ‖ψ‖
  let swap := Manuscript.wireIsometry (Equiv.sumComm V Bit)
  rw [← swap.norm_map (A ψ), ← swap.norm_map ψ]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Manuscript.norm_sq_slices,Manuscript.norm_sq_slices]
  apply Finset.sum_congr rfl
  intro s _
  have sl : Manuscript.rightSlice (swap (A ψ)) s =
      (if s 0 then U.toLinearIsometry.toContinuousLinearMap else id) (Manuscript.rightSlice (swap ψ) s) := by
    ext x
    have inp : (WithLp.toLp 2 (Spectator.slice ψ.ofLp s) : RegisterKet V) =
        Manuscript.rightSlice (swap ψ) s := by
      ext y
      apply congrArg ψ.ofLp
      funext j
      cases j <;> rfl
    change ((if s 0 then U.toLinearIsometry.toContinuousLinearMap else id)
      (WithLp.toLp 2 (Spectator.slice ψ.ofLp s))) x = _
    rw [inp]
  rw [sl]
  cases s 0 <;> simp only [Bool.false_eq_true,ite_true,ite_false,id,ContinuousLinearMap.id_apply,
    LinearIsometry.coe_toContinuousLinearMap,LinearIsometry.norm_map]

theorem selectorUnitary_operator {V : Type} [Fintype V] [DecidableEq V]
    (U : RegisterKet V ≃ₗᵢ[ℂ] RegisterKet V) :
    (selectorUnitary U).toLinearIsometry.toContinuousLinearMap =
      NSYTransport.selectorOp (ContinuousLinearMap.id ℂ _) U.toLinearIsometry.toContinuousLinearMap := rfl

/-- Compile all clocks of a normalized native/phase program into a
physical selected schedule with disjoint retained banks. The error
budget charges gate occurrences, and depth grows only with source clocks. -/
theorem compile_normalized_schedule_with_inactive_uniform (vas : Manuscript.VasconcelosBounded)
    : ∃ C : ℕ, ∀ (N sites a b : ℕ) (η : ℝ), 0 < η → η < 1 →
    η⁻¹ ≤ ((N : ℝ)+2)^a → (sites : ℝ)+1 ≤ ((N : ℝ)+2)^b →
    let τ := Manuscript.synthesisTolerance sites η
    let K := 2*(a+b+1)+2
    let width := Manuscript.Assembly.widthConstant*((vas.ancillaryConstant+2)*(vas.depthConstant+1)*K^2)^8 *
          (N+2)^(16+(Manuscript.Assembly.ordinaryExponent*((vas.depthConstant+1)^2*9))*K)
    let D := max (5*Manuscript.depthBound+22)
      (max 36 (max (2*toffoliDepth+1) (70*Manuscript.depthBound+246)))
    ∀ {V : Type} [Fintype V] [DecidableEq V] (p : CProgram V) (_ok : NativePhase p),
      ∃ (M : Paper.Composition.Register) (r : Program ((V ⊕ Bit) ⊕ M.Wire)),
        depth r ≤ cdepth p*(D+2) ∧
        Fintype.card M.Wire ≤ cdepth p*Fintype.card V*(Fintype.card V*C+2+(1+width)) ∧
        (∀ ψ, ‖WorkspacePhasePair.asUnitary r (cleanEmbedding (V ⊕ Bit) M.Wire ψ) -
          cleanEmbedding (V ⊕ Bit) M.Wire
            (NSYTransport.selectorOp (ContinuousLinearMap.id ℂ _)
              (NSYTransport.registerOp (crunLinear p)) ψ)‖ ≤
                (((p.map fun l => l.gates.length).sum : ℕ) : ℝ)*(2*τ)*‖ψ‖) ∧
        (∀ ψ, NSYTransport.SelectorInactive ψ → Manuscript.nativeIsometry r
          (cleanEmbedding (V ⊕ Bit) M.Wire ψ) = cleanEmbedding (V ⊕ Bit) M.Wire ψ) := by
  classical
  dsimp only
  obtain ⟨C,uniform⟩ := compile_normalized_clock_with_inactive_uniform vas
  refine ⟨C,?_⟩
  intro N sites a b η pos small inv count
  let compile := @uniform N sites a b η pos small inv count
  dsimp only at compile ⊢
  intro V _ _ p ok
  let I := Fin p.length
  let L := V ⊕ Bit
  let τ := Manuscript.synthesisTolerance sites η
  let l := fun i : I => p.get i
  have good (i : I) := ok (l i) (List.get_mem p i)
  choose R F q bounds using (fun i : I => compile (l i) (good i))
  let W := fun i : I => (R i).Wire ⊕ (F i).Wire
  let T (i : I) := NSYTransport.selectorOp (ContinuousLinearMap.id ℂ (RegisterKet V))
    (NSYTransport.registerOp (csweepLinear (l i).gates))
  let U (i : I) := selectorUnitary (continuousUnitary [l i] (by
    intro k hk
    obtain rfl := List.mem_singleton.mp hk
    exact good i))
  have TU (i : I) : (U i).toLinearIsometry.toContinuousLinearMap = T i := selectorUnitary_operator _
  let ε (i : I) := ((l i).gates.length : ℝ)*(2*τ)
  have flattened (i : I) : ∃ r : Program (L ⊕ W i),
      depth r = depth (q i) ∧
      let J := (cleanEmbedding L (W i)).toContinuousLinearMap
      ‖(Manuscript.nativeIsometry r).toContinuousLinearMap.comp J -
        J.comp (U i).toLinearIsometry.toContinuousLinearMap‖ ≤ ε i ∧
      (∀ ψ, NSYTransport.SelectorInactive ψ → Manuscript.nativeIsometry r (J ψ) = J ψ) := by
    rw [TU]
    exact flatten_clock_workspace_with_fixed (NSYIdealClock.selectorLast V (R i).Wire)
      (q i) (T i) (ε i) NSYTransport.SelectorInactive (bounds i).2.2.2.2 (bounds i).2.2.2.1
  choose r hr using flattened
  let is := List.finRange p.length
  obtain ⟨s,ds,hs,exactIdle⟩ := schedule_on_disjoint_bank_with_fixed W r U ε (fun i => (hr i).2.1)
    NSYTransport.SelectorInactive (fun i => (hr i).2.2) is
  let M : Paper.Composition.Register := ⟨(i : I) × W i,inferInstance,inferInstance⟩
  refine ⟨M,s,?_,?_,?_,exactIdle⟩
  · rw [ds]
    have h := uniform_sum (fun i => depth (r i)) is _ (fun i => (hr i).1.trans_le (bounds i).1)
    have len : is.length = cdepth p := List.length_finRange
    rwa [len] at h
  · change Fintype.card ((i : I) × W i) ≤ _
    rw [Fintype.card_sigma]
    let refWidth := 1+Manuscript.Assembly.widthConstant*
      ((vas.ancillaryConstant+2)*(vas.depthConstant+1)*(2*(a+b+1)+2)^2)^8 *
      (N+2)^(16+(Manuscript.Assembly.ordinaryExponent*((vas.depthConstant+1)^2*9))*(2*(a+b+1)+2))
    let flagWidth := Fintype.card V*C+2
    have bound (i : I) : Fintype.card (W i) ≤ Fintype.card V * (flagWidth+refWidth) := by
      change Fintype.card ((R i).Wire ⊕ (F i).Wire) ≤ _
      rw [Fintype.card_sum,Nat.add_comm]
      calc
        _ ≤ (l i).gates.length*flagWidth + (l i).gates.length*refWidth :=
          Nat.add_le_add (bounds i).2.2.1 (bounds i).2.1
        _ = (l i).gates.length*(flagWidth+refWidth) := (Nat.mul_add _ _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ (NSYClock.site_count (l i) (good i))
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at sum
    have cardI : Fintype.card I = cdepth p := Fintype.card_fin _
    rw [cardI, ← Nat.mul_assoc] at sum
    exact sum
  · intro ψ
    have order : is.map l = p := by
      rw [← List.ofFn_eq_map]
      exact List.ofFn_get _
    have fold : is.foldl (fun x i => U i x) ψ =
      p.foldl (fun x l => NSYTransport.selectorOp (ContinuousLinearMap.id ℂ _)
        (NSYTransport.registerOp (csweepLinear l.gates)) x) ψ := by
      rw [← order,List.foldl_map]
      apply congrFun (congrArg (fun f => is.foldl f) ?_) ψ
      funext x i
      exact congrArg (fun (t : RegisterKet L →L[ℂ] RegisterKet L) => t x) (TU i)
    have sum : (is.map ε).sum = (((p.map fun l => l.gates.length).sum : ℕ) : ℝ)*(2*τ) := by
      have cast (js : List I) : (js.map fun i => ((l i).gates.length : ℝ)).sum =
          ((js.map fun i => (l i).gates.length).sum : ℝ) := by
        induction js with
        | nil => simp
        | cons i js ih => simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih]
      change (is.map fun i => ((l i).gates.length : ℝ)*(2*τ)).sum = _
      have ls : is.map (fun i => (l i).gates.length) = p.map (fun l => l.gates.length) := by
        simpa only [List.map_map,Function.comp_def] using congrArg (List.map fun l : CLayer V => l.gates.length) order
      rw [List.sum_map_mul_right,cast,ls]
    have h := hs ψ
    rw [fold,NSYIdealClock.ideal_selected_fold,sum] at h
    exact h

theorem compile_normalized_schedule_with_inactive (vas : Manuscript.VasconcelosBounded)
    (N sites a b : ℕ) (η : ℝ) (pos : 0 < η) (small : η < 1)
    (inv : η⁻¹ ≤ ((N : ℝ)+2)^a) (count : (sites : ℝ)+1 ≤ ((N : ℝ)+2)^b) :
    let τ := Manuscript.synthesisTolerance sites η
    let K := 2*(a+b+1)+2
    let width := Manuscript.Assembly.widthConstant*((vas.ancillaryConstant+2)*(vas.depthConstant+1)*K^2)^8 *
          (N+2)^(16+(Manuscript.Assembly.ordinaryExponent*((vas.depthConstant+1)^2*9))*K)
    let D := max (5*Manuscript.depthBound+22)
      (max 36 (max (2*toffoliDepth+1) (70*Manuscript.depthBound+246)))
    ∃ C : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (p : CProgram V) (_ok : NativePhase p),
      ∃ (M : Paper.Composition.Register) (r : Program ((V ⊕ Bit) ⊕ M.Wire)),
        depth r ≤ cdepth p*(D+2) ∧
        Fintype.card M.Wire ≤ cdepth p*Fintype.card V*(Fintype.card V*C+2+(1+width)) ∧
        (∀ ψ, ‖WorkspacePhasePair.asUnitary r (cleanEmbedding (V ⊕ Bit) M.Wire ψ) -
          cleanEmbedding (V ⊕ Bit) M.Wire
            (NSYTransport.selectorOp (ContinuousLinearMap.id ℂ _)
              (NSYTransport.registerOp (crunLinear p)) ψ)‖ ≤
                (((p.map fun l => l.gates.length).sum : ℕ) : ℝ)*(2*τ)*‖ψ‖) ∧
        (∀ ψ, NSYTransport.SelectorInactive ψ → Manuscript.nativeIsometry r
          (cleanEmbedding (V ⊕ Bit) M.Wire ψ) = cleanEmbedding (V ⊕ Bit) M.Wire ψ) := by
  obtain ⟨C,h⟩ := compile_normalized_schedule_with_inactive_uniform vas
  exact ⟨C,h N sites a b η pos small inv count⟩

/-- Compile all clocks of a normalized native/phase program into a
physical selected schedule with disjoint retained banks. The error
budget charges gate occurrences, and depth grows only with source clocks. -/
theorem compile_normalized_schedule (vas : Manuscript.VasconcelosBounded)
    (N sites a b : ℕ) (η : ℝ) (pos : 0 < η) (small : η < 1)
    (inv : η⁻¹ ≤ ((N : ℝ)+2)^a) (count : (sites : ℝ)+1 ≤ ((N : ℝ)+2)^b) :
    let τ := Manuscript.synthesisTolerance sites η
    let K := 2*(a+b+1)+2
    let width := Manuscript.Assembly.widthConstant*((vas.ancillaryConstant+2)*(vas.depthConstant+1)*K^2)^8 *
          (N+2)^(16+(Manuscript.Assembly.ordinaryExponent*((vas.depthConstant+1)^2*9))*K)
    let D := max (5*Manuscript.depthBound+22)
      (max 36 (max (2*toffoliDepth+1) (70*Manuscript.depthBound+246)))
    ∃ C : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (p : CProgram V) (_ok : NativePhase p),
      ∃ (M : Paper.Composition.Register) (r : Program ((V ⊕ Bit) ⊕ M.Wire)),
        depth r ≤ cdepth p*(D+2) ∧
        Fintype.card M.Wire ≤ cdepth p*Fintype.card V*(Fintype.card V*C+2+(1+width)) ∧
        (∀ ψ, ‖WorkspacePhasePair.asUnitary r (cleanEmbedding (V ⊕ Bit) M.Wire ψ) -
          cleanEmbedding (V ⊕ Bit) M.Wire
            (NSYTransport.selectorOp (ContinuousLinearMap.id ℂ _)
              (NSYTransport.registerOp (crunLinear p)) ψ)‖ ≤
                (((p.map fun l => l.gates.length).sum : ℕ) : ℝ)*(2*τ)*‖ψ‖) := by
  dsimp only
  obtain ⟨C,c⟩ := compile_normalized_schedule_with_inactive vas N sites a b η pos small inv count
  refine ⟨C,fun p ok => ?_⟩
  obtain ⟨M,r,d,w,h,_⟩ := c p ok
  exact ⟨M,r,d,w,h⟩

/-- Reference slots are indexed by clock occurrence and then by gate
occurrence, so equal gates or repeated supports never share a slot. -/
abbrev Occurrence {W : Type} [DecidableEq W] (p : CProgram W) :=
  (j : Fin p.length) × NSYClock.Site (p.get j)

abbrev ReferenceBank {W : Type} [DecidableEq W] (p : CProgram W)
    (R : Occurrence p → Type) := (s : Occurrence p) × R s

def referenceSlot {W : Type} [DecidableEq W] (p : CProgram W)
    (R : Occurrence p → Type) (s : Occurrence p) : R s ↪ ReferenceBank p R :=
  ⟨Sigma.mk s, fun _ _ h => sigma_mk_injective h⟩

theorem referenceSlots_disjoint {W : Type} [DecidableEq W] (p : CProgram W)
    (R : Occurrence p → Type) (s t : Occurrence p) (h : s ≠ t) :
    Disjoint (Set.range (referenceSlot p R s)) (Set.range (referenceSlot p R t)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,e⟩
  exact h ((congrArg Sigma.fst e).symm)

theorem occurrence_count {W : Type} [Fintype W] [DecidableEq W]
    (p : CProgram W) (ok : NativePhase p) :
    Fintype.card (Occurrence p) ≤ cdepth p * Fintype.card W := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Fin p.length, Fintype.card W :=
      Finset.sum_le_sum (fun j _ => by
        simpa [NSYClock.Site] using NSYClock.site_count (p.get j) (ok _ (List.get_mem _ _)))
    _ = _ := by simp [cdepth]

theorem referenceBank_width {W : Type} [Fintype W] [DecidableEq W]
    (p : CProgram W) (ok : NativePhase p)
    (R : Occurrence p → Type) [∀ s, Fintype (R s)] (w : ℕ)
    (bound : ∀ s, Fintype.card (R s) ≤ w) :
    Fintype.card (ReferenceBank p R) ≤ cdepth p * Fintype.card W * w := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Occurrence p, w := Finset.sum_le_sum (fun s _ => bound s)
    _ = Fintype.card (Occurrence p) * w := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (occurrence_count p ok)

end

end DepthReduction.Exact.SmallRegister.NSYReplacement

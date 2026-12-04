module

public import DepthReduction.Manuscript.ClassicalReadout

/-! # Connect shared inputs outside the ordinary forest evaluator -/

@[expose] public section

namespace DepthReduction.Manuscript.Classical

open Circuit NativeBank BigOperators Exact.FanoutExpansion

noncomputable section

/-- Add a spectator to a clean circuit. Keep its common phase and
its ordinary-gate property, when present. -/
theorem frame_left {I J A : Type} [DecidableEq I] [DecidableEq J] [DecidableEq A] [Fintype I] [Fintype A]
    (p : Program (J ⊕ A)) (F : (J → Bool) → J → Bool) (z : ℂ)
    (act : ∀ ψ, run p (cleanInput ψ) = z • cleanInput (ψ ∘ F)) :
    ∃ q : Program ((I ⊕ J) ⊕ A), depth q = depth p ∧ (OrdinaryProgram p → OrdinaryProgram q) ∧
      ∀ ψ, run q (cleanInput ψ) =
        z • cleanInput (ψ ∘ fun x => Sum.elim (x ∘ Sum.inl) (F (x ∘ Sum.inr))) := by
  let e := (Equiv.sumAssoc I J A).symm
  let q := (parallel ([] : Program I) p).map (Layer.rename e.toEmbedding)
  refine ⟨q,(List.length_map _).trans ((parallel_depth [] p).trans (zero_max _)),
    fun h => ordinary_rename _ (ordinary_parallel _ _ (by simp [OrdinaryProgram]) h),?_⟩
  intro ψ
  let χ := relabel e.symm (cleanInput (A := A) ψ)
  have pack : relabel e χ = cleanInput (A := A) ψ := by
    funext x
    simp [χ,relabel,Function.comp_def]
  rw [← pack]
  dsimp only [q]
  rw [rename_run]
  funext v
  let i := v ∘ e ∘ Sum.inl
  let j := v ∘ e ∘ Sum.inr
  have slice : Spectator.rightSlice χ i = cleanInput (A := A) (fun y => ψ (Sum.elim i y)) := by
    funext x
    let y := (Sum.elim i x) ∘ e.symm
    have data : y ∘ Sum.inl = Sum.elim i (x ∘ Sum.inl) := by
      funext j
      cases j <;> rfl
    change cleanInput ψ y = _
    unfold cleanInput
    rw [data]
    rfl
  have parts : Sum.elim i j = v ∘ e := by
    funext k
    cases k <;> rfl
  have eq := congrFun (Spectator.parallel_right_slice p χ i) j
  change run (parallel ([] : Program I) p) χ (Sum.elim i j) = run p (Spectator.rightSlice χ i) j at eq
  rw [parts,slice,act] at eq
  exact eq

/-- Execute the same exact copy on either side of a forest oracle.
Only the copy depends on sharing in the original Boolean circuit. -/
theorem connect_inputs {I L O A : Type} [Fintype I] [Fintype L] [Fintype O] [Fintype A]
    [DecidableEq I] [DecidableEq L] [DecidableEq O] [DecidableEq A]
    (src : L → I) (copy : Program (I ⊕ L))
    (p : Program ((L ⊕ O) ⊕ A)) (f : (L → Bool) → O → Bool) (z : ℂ)
    (hc : ∀ ψ, run copy ψ = ψ ∘ Scatter.copyWord (some ∘ src))
    (hp : ∀ ψ, run p (cleanInput ψ) = z • cleanInput (ψ ∘ xorWrite f)) :
    ∃ q : Program ((I ⊕ O) ⊕ (L ⊕ A)), depth q = 2*depth copy+depth p ∧
      (OrdinaryProgram copy → OrdinaryProgram p → OrdinaryProgram q) ∧
      ∀ ψ, run q (cleanInput ψ) =
        z • cleanInput (ψ ∘ xorWrite (fun x => f (x ∘ src))) := by
  let W := (I ⊕ L) ⊕ O
  let eW := (Equiv.sumAssoc I L O).symm
  let lift := Equiv.sumCongr eW (Equiv.refl A)
  obtain ⟨p',dp,op,ep⟩ := frame_left (I := I) p (xorWrite f) z hp
  let mid := p'.map (Layer.rename lift.toEmbedding)
  let c (x : W → Bool) : W → Bool := Sum.elim (Scatter.copyWord (some ∘ src) (x ∘ Sum.inl)) (x ∘ Sum.inr)
  let b (x : W → Bool) : W → Bool := Sum.elim (x ∘ Sum.inl) fun o =>
    xor (x (.inr o)) (f (fun l => x (.inl (.inr l))) o)
  let prep := parallel (parallel copy ([] : Program O)) ([] : Program A)
  have load (ψ : Ket W) : run prep (cleanInput ψ) = cleanInput (ψ ∘ c) := by
    rw [show prep = _ from rfl,logical_action]
    exact congrArg cleanInput (funext (Exact.ControlledIncrement.parallel_left_word _ _ hc ψ))
  have use (ψ : Ket W) : run mid (cleanInput ψ) = z • cleanInput (ψ ∘ b) := by
    have form (φ : Ket W) : relabel lift (cleanInput (A := A) (relabel eW.symm φ)) = cleanInput φ := by
      funext x
      have data : ((x ∘ lift) ∘ Sum.inl) ∘ eW.symm = x ∘ Sum.inl := by
        funext j
        simp [lift,Function.comp_def]
      change (if ∀ a : A, x (.inr a) = false then φ (((x ∘ lift) ∘ Sum.inl) ∘ eW.symm)
        else 0) = cleanInput φ x
      rw [data]
      rfl
    dsimp only [mid]
    rw [← form ψ,rename_run,ep]
    change z • relabel lift (cleanInput (relabel eW.symm ψ ∘ _)) = _
    apply congrArg (fun η => z • η)
    rw [← form (ψ ∘ b)]
    apply congrArg (fun θ => relabel lift (cleanInput θ))
    funext x
    apply congrArg ψ
    funext i
    rcases i with (i|i)|i <;> rfl
  let raw := prep ++ mid ++ prep
  have action (ψ : Ket W) : run raw (cleanInput ψ) = z • cleanInput (ψ ∘ c ∘ b ∘ c) := by
    dsimp only [raw]
    rw [run_append,run_append,load,use,← linearRun_apply,map_smul,linearRun_apply,load]
    rfl
  let layout : W ⊕ A ≃ (I ⊕ O) ⊕ (L ⊕ A) :=
    (Equiv.sumCongr ((Equiv.sumAssoc I L O).trans
      ((Equiv.sumCongr (Equiv.refl I) (Equiv.sumComm L O)).trans
        (Equiv.sumAssoc I O L).symm)) (Equiv.refl A)).trans (Equiv.sumAssoc (I ⊕ O) L A)
  let q := raw.map (Layer.rename layout.toEmbedding)
  refine ⟨q,?_,?_,?_⟩
  · have dc : depth prep = depth copy :=
      (parallel_depth (parallel copy ([] : Program O)) ([] : Program A)).trans
        ((max_zero _).trans ((parallel_depth copy ([] : Program O)).trans (max_zero _)))
    have dm : depth mid = depth p := (List.length_map _).trans dp
    have d : depth q = depth prep + (depth mid + depth prep) := by simp [q,raw,depth]
    rw [d,dc,dm]
    omega
  · intro oc o
    have hc' : OrdinaryProgram prep := ordinary_parallel _ _
      (ordinary_parallel _ _ oc (by simp [OrdinaryProgram])) (by simp [OrdinaryProgram])
    exact ordinary_rename _ (ordinary_append (ordinary_append hc' (ordinary_rename _ (op o))) hc')
  · intro ψ
    let d (v : W → Bool) : I ⊕ O → Bool := Sum.elim (fun i => v (.inl (.inl i))) (v ∘ Sum.inr)
    let T (ψ : Ket (I ⊕ O)) : Ket W := fun v =>
      if ∀ l : L, v (.inl (.inr l)) = false then ψ (d v) else 0
    have packed (φ : Ket (I ⊕ O)) : relabel layout (cleanInput (A := A) (T φ)) =
        cleanInput (A := L ⊕ A) φ := by
      classical
      funext x
      let v := x ∘ layout
      change cleanInput (A := A) (T φ) v = cleanInput (A := L ⊕ A) φ x
      have guard : (∀ y : L ⊕ A, x (.inr y) = false) ↔
          (∀ l : L, x (.inr (.inl l)) = false) ∧ (∀ a : A, x (.inr (.inr a)) = false) := by
        constructor
        · intro h; exact ⟨fun l => h (.inl l),fun a => h (.inr a)⟩
        · rintro ⟨h,k⟩ (l|a)
          · exact h l
          · exact k a
      have coords : d (v ∘ Sum.inl) = x ∘ Sum.inl := by
        funext i
        rcases i with i|i <;> rfl
      unfold cleanInput
      by_cases goodL : ∀ l : L, x (.inr (.inl l)) = false <;>
        by_cases goodA : ∀ a : A, x (.inr (.inr a)) = false
      · rw [ite_eq_left (show ∀ a : A, v (.inr a) = false from goodA),ite_eq_left (guard.mpr ⟨goodL,goodA⟩)]
        change (if ∀ l : L, x (.inr (.inl l)) = false then _ else 0) = _
        rw [ite_eq_left goodL,coords]
      · rw [ite_eq_right (show ¬ ∀ a : A, v (.inr a) = false from goodA),
          ite_eq_right (fun k => goodA (guard.mp k).2)]
      · rw [ite_eq_left (show ∀ a : A, v (.inr a) = false from goodA),
          ite_eq_right (fun k => goodL (guard.mp k).1)]
        exact ite_eq_right goodL
      · rw [ite_eq_right (show ¬ ∀ a : A, v (.inr a) = false from goodA),
          ite_eq_right (fun k => goodA (guard.mp k).2)]
    have logic : T ψ ∘ c ∘ b ∘ c = T (ψ ∘ xorWrite (fun x => f (x ∘ src))) := by
      classical
      funext x
      have same (i : L) : c (b (c x)) (.inl (.inr i)) = x (.inl (.inr i)) := by
        let hit := x (.inl (.inl (src i)))
        change xor (xor (x (.inl (.inr i))) hit) hit = _
        cases x (.inl (.inr i)) <;> cases hit <;> rfl
      change (if ∀ i : L, c (b (c x)) (.inl (.inr i)) = false then _ else 0) =
        if ∀ i : L, x (.inl (.inr i)) = false then _ else 0
      simp only [same]
      split
      · rename_i good
        apply congrArg ψ
        funext j
        rcases j with i|o
        · rfl
        · change xor (x (.inr o)) (f (fun i => c x (.inl (.inr i))) o) =
            xor (x (.inr o)) (f (fun i => x (.inl (.inl (src i)))) o)
          have inputs : (fun i => c x (.inl (.inr i))) = (fun i => x (.inl (.inl (src i)))) := by
            funext i
            change xor (x (.inl (.inr i))) (x (.inl (.inl (src i)))) = _
            rw [good,Bool.false_xor]
          rw [inputs]
      · rfl
    dsimp only [q]
    rw [← packed ψ,rename_run,action,logic]
    change z • relabel layout (cleanInput (T (ψ ∘ xorWrite (fun x => f (x ∘ src))))) = _
    rw [packed]

/-- Embed the logical ports of a phased clean pullback, leaving the
other logical wires as spectators. -/
theorem place_phased {I W A : Type} [DecidableEq I] [DecidableEq W] [DecidableEq A]
    [Fintype W] [Fintype A] (j : I ↪ W) (p : Program (I ⊕ A))
    (F : (I → Bool) → I → Bool) (z : ℂ)
    (act : ∀ ψ, run p (cleanInput ψ) = z • cleanInput (ψ ∘ F)) :
    ∃ (q : Program (W ⊕ A)) (G : (W → Bool) → W → Bool),
      depth q = depth p ∧ (∀ x, G x ∘ j = F (x ∘ j)) ∧
      (∀ x i, i ∉ Set.range j → G x i = x i) ∧
      ∀ ψ, run q (cleanInput ψ) = z • cleanInput (ψ ∘ G) := by
  classical
  let J := {w : W // w ∉ Set.range j}
  let : Fintype J := Fintype.ofFinite _
  let : DecidableEq J := Classical.decEq _
  let e : J ⊕ I ≃ W := (Equiv.sumComm J I).trans
    ((Equiv.sumCongr (Equiv.ofInjective _ j.injective) (Equiv.refl J)).trans
      (Equiv.sumCompl (· ∈ Set.range j)))
  let E := Equiv.sumCongr e (Equiv.refl A)
  obtain ⟨mid,dm,_,em⟩ := frame_left (I := J) p F z act
  let q := mid.map (Layer.rename E.toEmbedding)
  let G (x : W → Bool) := Sum.elim (fun i : J => x i.val) (F (x ∘ j)) ∘ e.symm
  have cfg (x : W → Bool) :
      G x ∘ e = Sum.elim (fun i : J => x i.val) (F (x ∘ j)) := by
    funext j
    simp [G,Function.comp_def]
  refine ⟨q,G,(List.length_map _).trans dm,?_,?_,?_⟩
  · intro x
    funext i
    exact congrFun (cfg x) (.inr i)
  · intro x i h
    exact congrFun (cfg x) (.inl ⟨i,h⟩)
  · intro ψ
    have form (φ : Ket W) : relabel E (cleanInput (A := A) (relabel e.symm φ)) = cleanInput φ := by
      funext x
      simp [E,relabel,cleanInput,Function.comp_def]
    dsimp only [q]
    rw [← form ψ,rename_run,em]
    change z • relabel E (cleanInput (relabel e.symm ψ ∘ _)) = _
    apply congrArg (fun η => z • η)
    rw [← form (ψ ∘ G)]
    apply congrArg (fun η => relabel E (cleanInput η))
    funext v
    apply congrArg ψ
    have d : Sum.elim (v ∘ Sum.inl) (F (v ∘ Sum.inr)) ∘ e.symm = G (v ∘ e.symm) := by
      unfold G
      congr 1
      funext i
      rcases i with i|i
      · change v (.inl i) = v (e.symm (e (.inl i)))
        rw [e.symm_apply_apply]
      · apply congrFun (congrArg F ?_) i
        funext j
        change v (.inr j) = v (e.symm (e (.inr j)))
        rw [e.symm_apply_apply]
    exact d

end

end DepthReduction.Manuscript.Classical

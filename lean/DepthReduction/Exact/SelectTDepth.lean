module

public import DepthReduction.Exact.SelectCompiler
public import DepthReduction.Exact.CliffordPhase

/-! # Phase-exact lowering of native SELECT branches with bounded T-depth -/

@[expose] public section

namespace DepthReduction.Exact.Select

open Circuit NativeBank SmallRegister
open SmallRegister.IntervalSelect (dispatch)
open Paper.Composition (Register)

noncomputable section

def cliffordWork (n : ℕ) : ℕ := 69*n+86*n^2+1

/-- Phase-exact compression of each maximal Clifford segment. Arbitrarily
long initial, intermediate and final Clifford segments cost one compiler
call each. The input T-containing clocks are retained intact. -/
theorem phase_exact_tClocks {W : Type} [Fintype W] [DecidableEq W]
    (p pre : Program W) (hp : GeneralClifford.IsClifford pre) :
    ∃ (R : Register) (q : Program (W ⊕ R.Wire)),
      depth q ≤ (FanoutExpansion.tClocks p+1)*(GeneralClifford.depthBound+1) ∧
      Fintype.card R.Wire ≤ (FanoutExpansion.tClocks p+1)*cliffordWork (Fintype.card W) ∧
      ∀ ψ, run q (cleanInput ψ) = cleanInput (run (pre ++ p) ψ) := by
  classical
  induction p generalizing pre with
  | nil =>
    obtain ⟨R,r,dr,wr,act⟩ := CliffordPhase.phase_exact_clifford pre hp
    refine ⟨R,r,?_,?_,?_⟩
    · simpa only [FanoutExpansion.tClocks,List.countP_nil,zero_add,one_mul] using dr.trans (Nat.le_succ _)
    · rw [Fintype.card_sum] at wr
      simp only [FanoutExpansion.tClocks,List.countP_nil,zero_add,one_mul,cliffordWork]
      exact (Nat.le_add_left ..).trans wr
    · simpa only [List.append_nil] using act
  | cons l p ih =>
    have counts : FanoutExpansion.tClocks (l::p) =
        FanoutExpansion.tClocks p + if FanoutExpansion.NoT l then 0 else 1 := by
      by_cases h : FanoutExpansion.NoT l <;> simp [FanoutExpansion.tClocks,h]
    by_cases h : FanoutExpansion.NoT l
    · have hc : GeneralClifford.IsClifford (pre++[l]) := by
        intro a ha g hg i
        rcases List.mem_append.mp ha with ha|ha
        · exact hp a ha g hg i
        · obtain rfl := List.mem_singleton.mp ha
          exact h g hg i
      rw [counts,ite_eq_left h,Nat.add_zero]
      simpa only [List.append_assoc,List.singleton_append] using ih (pre++[l]) hc
    · obtain ⟨A,a,da,wa,ha⟩ := CliffordPhase.phase_exact_clifford pre hp
      obtain ⟨B,b,db,wb,hb⟩ := ih [] (by simp [GeneralClifford.IsClifford])
      let front := a ++ parallel [l] ([] : Program A.Wire)
      have fa (ψ : Ket W) : run front (cleanInput ψ) = cleanInput (run [l] (run pre ψ)) := by
        rw [show front = _ from rfl,run_append,ha,logical_action]
      refine ⟨A.sum B,onSharedData front b,?_,?_,?_⟩
      · rw [onSharedData_depth,show depth front = depth a + 1 from List.length_append ..,counts,ite_eq_right h, Nat.add_mul]
        omega
      · change Fintype.card (A.Wire ⊕ B.Wire) ≤ _
        rw [Fintype.card_sum,counts,ite_eq_right h,Nat.add_mul,one_mul]
        rw [Fintype.card_sum] at wa
        have aw : Fintype.card A.Wire ≤ cliffordWork (Fintype.card W) :=
          (Nat.le_add_left ..).trans wa
        omega
      · intro ψ
        simp only [onSharedData_exact _ _ _ _ fa hb,run_append,List.nil_append]
        rfl

/-- Pad returned native scratch to a common register while preserving
phase-one semantics and clock count. -/
theorem pad_native_exact {W A : Type} [Fintype W] [DecidableEq W] [Fintype A] [DecidableEq A]
    (p : Program (W ⊕ A)) (U : Ket W → Ket W)
    (h : ∀ ψ, run p (cleanInput ψ) = cleanInput (U ψ))
    (M : ℕ) (fits : Fintype.card A ≤ M) :
    ∃ q : Program (W ⊕ Fin M), depth q = depth p ∧
      ∀ ψ, run q (cleanInput ψ) = cleanInput (U ψ) := by
  let B := Fin (M-Fintype.card A)
  let e : A ⊕ B ≃ Fin M := Fintype.equivOfCardEq (by
    simp only [B,Fintype.card_sum,Fintype.card_fin]; omega)
  let E := Equiv.sumCongr (Equiv.refl W) e
  let r := appendWork (B := B) p
  refine ⟨r.map (Layer.rename E.toEmbedding),?_,?_⟩
  · rw [show depth (r.map (Layer.rename E.toEmbedding)) = depth r from List.length_map _]
    have dr : depth r = depth (parallel p ([] : Program B)) := List.length_map ..
    rw [dr,parallel_depth]
    exact max_eq_left (Nat.zero_le _)
  · intro ψ
    have ren (φ : Ket W) : relabel E (cleanInput φ) = cleanInput φ := by
      funext x
      have eq : (∀ a : A ⊕ B, x (.inr (e a)) = false) ↔ ∀ b : Fin M, x (.inr b) = false :=
        ⟨fun ht b => by simpa using ht (e.symm b),fun ht a => ht (e a)⟩
      simp only [relabel,cleanInput,Function.comp_def,E,Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,Equiv.refl_apply]
      exact ite_congr (propext eq) (fun _ => rfl) (fun _ => rfl)
    have step (φ : Ket W) : run r (cleanInput φ) = cleanInput (U φ) := by
      change run ((parallel p ([] : Program B)).map (Layer.rename (Equiv.sumAssoc W A B).toEmbedding)) _ = _
      rw [← nested_input (A := A) (B := B) φ,rename_run,clean_tensor (A := B),
        parallel_run,h,run_nil,← clean_tensor,nested_input]
    rw [← ren ψ,rename_run,step,ren]


/-- Exchange the branch scratch and address registers, retaining wire
indices in each. -/
def branchWorkLayout (W A Z : Type) : (W ⊕ A) ⊕ Z ≃ (W ⊕ Z) ⊕ A where
  toFun := Sum.elim (Sum.elim (fun i => .inl (.inl i)) Sum.inr) (fun z => .inl (.inr z))
  invFun := Sum.elim (Sum.elim (fun i => .inl (.inl i)) Sum.inr) (fun a => .inl (.inr a))
  left_inv := by rintro ((i|a)|z) <;> rfl
  right_inv := by rintro ((i|z)|a) <;> rfl

/-- Move the remaining clean branch wires outside the data-and-address
register after dispatch. The equality includes address superpositions. -/
theorem dispatch_branchWork {W A : Type} [Fintype A] {m : ℕ}
    (F : (Fin m → Bool) → Ket W →ₗ[ℂ] Ket W)
    (G : (Fin m → Bool) → Ket (W ⊕ A) →ₗ[ℂ] Ket (W ⊕ A))
    (h : ∀ a ψ, G a (cleanInput ψ) = cleanInput (F a ψ))
    (ψ : Ket (W ⊕ Fin m)) :
    relabel (branchWorkLayout W A (Fin m)) (dispatch G
      (relabel (branchWorkLayout W A (Fin m)).symm (cleanInput ψ))) =
      cleanInput (dispatch F ψ) := by
  funext y
  let a : Fin m → Bool := fun i => y (.inl (.inr i))
  have sl : Spectator.slice (relabel (branchWorkLayout W A (Fin m)).symm (cleanInput ψ)) a =
      cleanInput (A := A) (Spectator.slice ψ a) := by
    funext v
    have eq : (Sum.elim v a) ∘ (branchWorkLayout W A (Fin m)).symm =
        Sum.elim (Sum.elim (v ∘ Sum.inl) a) (v ∘ Sum.inr) := by
      funext i
      rcases i with ((i|i)|i) <;> rfl
    change cleanInput ψ ((Sum.elim v a) ∘ (branchWorkLayout W A (Fin m)).symm) = _
    rw [eq]
    rfl
  change G a (Spectator.slice (relabel (branchWorkLayout W A (Fin m)).symm (cleanInput ψ)) a)
    (fun i => y (branchWorkLayout W A (Fin m) (.inl i))) = _
  rw [sl,h]
  rfl

/-- Promote any clean implementation of the enlarged dispatch to one
with both sets of private work in the output zero bank. -/
theorem select_release_branchWork {W A R : Type} [Fintype A] [Fintype R]
    [DecidableEq W] [DecidableEq A] [DecidableEq R] {m : ℕ}
    (F : (Fin m → Bool) → Ket W →ₗ[ℂ] Ket W)
    (G : (Fin m → Bool) → Ket (W ⊕ A) →ₗ[ℂ] Ket (W ⊕ A))
    (h : ∀ a ψ, G a (cleanInput ψ) = cleanInput (F a ψ))
    (p : Program (((W ⊕ A) ⊕ Fin m) ⊕ R)) (act : Clean p (dispatch G)) :
    let e := (Equiv.sumCongr (branchWorkLayout W A (Fin m)) (Equiv.refl R)).trans
      (Equiv.sumAssoc (W ⊕ Fin m) A R)
    Clean (p.map (Layer.rename e.toEmbedding)) (dispatch F) := by
  let Z := Fin m
  let e := (Equiv.sumCongr (branchWorkLayout W A Z) (Equiv.refl R)).trans
    (Equiv.sumAssoc (W ⊕ Z) A R)
  have pack (φ : Ket ((W ⊕ A) ⊕ Z)) :
      relabel e (cleanInput (A := R) φ) = relabel (Equiv.sumAssoc (W ⊕ Z) A R)
        (cleanInput (A := R) (relabel (branchWorkLayout W A Z) φ)) := by
    funext x
    rfl
  obtain ⟨z,hz,act⟩ := act
  refine ⟨z,hz,fun ψ => ?_⟩
  let χ := relabel (branchWorkLayout W A Z).symm (cleanInput (A := A) ψ)
  have unwrap : relabel (branchWorkLayout W A Z) χ = cleanInput (A := A) ψ := by
    funext x
    change cleanInput (A := A) ψ (x ∘ (branchWorkLayout W A Z) ∘ (branchWorkLayout W A Z).symm) = _
    apply congrArg (cleanInput (A := A) ψ)
    funext i
    exact congrArg x ((branchWorkLayout W A Z).apply_symm_apply i)
  have initial : relabel e (cleanInput (A := R) χ) = cleanInput (A := A ⊕ R) ψ := by
    rw [pack,unwrap,nested_input]
  change run (p.map (Layer.rename e.toEmbedding)) (cleanInput (A := A ⊕ R) ψ) = _
  rw [← initial,rename_run,act]
  change z • relabel e (cleanInput (A := R) (dispatch G χ)) = _
  rw [pack,show relabel (branchWorkLayout W A Z) (dispatch G χ) =
    cleanInput (A := A) (dispatch F ψ) from dispatch_branchWork F G h ψ,nested_input]

/-- Corollary 2.7(1) for arbitrary native circuit length. Only the input
T-containing clocks have a fixed bound. Each branch is normalized
phase-exactly before dispatch, and the final 144-clock compiler introduces
at most one phase shared by all addresses. -/
theorem exact_select_constant_t_144 (t : ℕ) :
    ∃ L C E : ℕ, ∀ {I : Type} [Fintype I] [DecidableEq I]
      {M : ℕ} (p : Fin M → Program I), 0 < M →
      (∀ j, FanoutExpansion.tClocks (p j) ≤ t) →
      let m := Nat.clog 2 M
      let U (a : Fin m → Bool) := linearRun (padBranches p (IntervalFlags.addressEquiv m a))
      ∃ (R : Register) (q u : Program ((I ⊕ Fin m) ⊕ R.Wire)),
        depth q ≤ 144 ∧ Clean q (dispatch U) ∧
        FanoutExpansion.OrdinaryProgram u ∧ FanoutExpansion.tClocks u ≤ 144 ∧
        depth u ≤ L*Nat.clog 2 (Fintype.card I+M+4) ∧ Clean u (dispatch U) ∧
        Fintype.card ((I ⊕ Fin m) ⊕ R.Wire) ≤ C*(Fintype.card I+M+4)^E := by
  classical
  let d := (t+1)*(GeneralClifford.depthBound+1)
  obtain ⟨_,C₀,E₀,build⟩ := exact_select_ct_144_padded d
  let w (s : ℕ) := C₀*(s+(t+1)*cliffordWork s+4)^E₀
  have poly : AbsoluteCollapse.PolynomialWidth w := by
    unfold w cliffordWork
    crt_poly
  obtain ⟨C,E,bound⟩ := poly
  refine ⟨144*(2*(Nat.clog 2 C+E)+1),C,E,fun {I} _ _ {M} p pos hp => ?_⟩
  let n := Fintype.card I
  let m := Nat.clog 2 M
  let w₀ := (t+1)*cliffordWork n
  let A := Fin w₀
  have branch (j : Fin M) : ∃ r : Program (I ⊕ A), depth r ≤ d ∧
      ∀ ψ, run r (cleanInput ψ) = cleanInput (run (p j) ψ) := by
    obtain ⟨R,q,dq,wq,hq⟩ := phase_exact_tClocks (p j) [] (by simp [GeneralClifford.IsClifford])
    have wfit : Fintype.card R.Wire ≤ w₀ :=
      wq.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (hp j) 1))
    obtain ⟨r,dr,hr⟩ := pad_native_exact q (run (p j)) hq w₀ wfit
    exact ⟨r,dr ▸ dq.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (hp j) 1)),hr⟩
  choose qs qd qh using branch
  obtain ⟨R,v,_,dv,vc,_,_,_,_,wv⟩ := build qs pos qd
  let F (a : Fin m → Bool) := linearRun (padBranches p (IntervalFlags.addressEquiv m a))
  let G (a : Fin m → Bool) := linearRun (padBranches qs (IntervalFlags.addressEquiv m a))
  have act (a : Fin m → Bool) (ψ : Ket I) : G a (cleanInput ψ) = cleanInput (F a ψ) := by
    simp only [G,F,linearRun_apply,padBranches]
    split
    · exact qh _ ψ
    · rfl
  let e := (Equiv.sumCongr (branchWorkLayout I A (Fin m)) (Equiv.refl R.Wire)).trans
    (Equiv.sumAssoc (I ⊕ Fin m) A R.Wire)
  let q := v.map (Layer.rename e.toEmbedding)
  let S := (⟨A,inferInstance,inferInstance⟩ : Register).sum R
  have qc : Clean q (dispatch F) := select_release_branchWork F G act v vc
  have dq : depth q ≤ 144 := (List.length_map _).le.trans dv
  have size : Fintype.card ((I ⊕ Fin m) ⊕ S.Wire) ≤ C*(n+M+4)^E := by
    rw [← Fintype.card_congr e]
    refine wv.trans (?_ : _ ≤ w (n+M)) |>.trans (bound (n+M))
    have hn : n ≤ n+M := Nat.le_add_right ..
    simp only [Fintype.card_sum,Fintype.card_fin,A,w,w₀]
    apply Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
    rw [show n+(t+1)*cliffordWork n+M+4 = n+M+(t+1)*cliffordWork n+4 from by ac_rfl]
    unfold cliffordWork
    gcongr
  obtain ⟨u,ord,dt,du,eq⟩ := ShorModExp.logarithmic_expansion q 144 C E (n+M) dq size
  obtain ⟨z,hz,qa⟩ := qc
  exact ⟨S,q,u,dq,⟨z,hz,qa⟩,ord,dt,du,⟨z,hz,fun ψ => (eq _).trans (qa ψ)⟩,size⟩

end
end DepthReduction.Exact.Select

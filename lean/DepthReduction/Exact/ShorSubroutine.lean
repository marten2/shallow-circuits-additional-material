module

public import DepthReduction.Exact.ShorBoolean

/-! # Exact coherent period-finding with a supplied Fourier gradient -/

@[expose] public section

namespace DepthReduction.Exact.ShorModExp

open Circuit NativeBank DyadicCatalysis CatalyticQFT ThresholdLayer
open Paper.Composition (Register)

noncomputable section

/-- Apply a local action on the first register, allowing an arbitrary
entangled second register. -/
def leftAction {L J : Type} (F : Ket L → Ket L) (ψ : Ket (L ⊕ J)) : Ket (L ⊕ J) :=
  fun x => F (Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl)

private theorem leftAction_smul {L J : Type} (F : Ket L →ₗ[ℂ] Ket L) (z : ℂ)
    (ψ : Ket (L ⊕ J)) : leftAction F (z • ψ) = z • leftAction F ψ := by
  funext x
  change F (z • Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl) = _
  rw [map_smul]
  rfl

private def refLayout (L R A : Type) : (L ⊕ A) ⊕ R ≃ (L ⊕ R) ⊕ A :=
  ((Equiv.sumAssoc L A R).trans (Equiv.sumCongr (Equiv.refl L) (Equiv.sumComm A R))).trans
    (Equiv.sumAssoc L R A).symm

/-- The same supplied resource works for every spectator slice. -/
theorem supplied_left_reference {L J A : Type} [DecidableEq L] [DecidableEq J] [DecidableEq A] [Fintype J]
    (p : Program (L ⊕ A)) (ρ : Ket A) (F : Ket L → Ket L)
    (act : ∀ ψ, run p (tensor ψ ρ) = tensor (F ψ) ρ) :
    ∃ q : Program ((L ⊕ J) ⊕ A), depth q = depth p ∧
      ∀ ψ, run q (tensor ψ ρ) = tensor (leftAction F ψ) ρ := by
  let e := refLayout L J A
  let q := (parallel p ([] : Program J)).map (Layer.rename e.toEmbedding)
  refine ⟨q,?_,?_⟩
  · have eq : depth q = depth (parallel p ([] : Program J)) := List.length_map _
    rw [eq,parallel_depth]
    exact max_eq_left (Nat.zero_le _)
  · intro ψ
    let x : Ket ((L ⊕ A) ⊕ J) := relabel e.symm (tensor ψ ρ)
    have he : relabel e x = tensor ψ ρ := by
      funext y
      change tensor ψ ρ (y ∘ e ∘ e.symm) = tensor ψ ρ y
      exact congrArg (tensor ψ ρ) (funext fun j => congrArg y (e.apply_symm_apply j))
    rw [← he,show q = _ from rfl,rename_run]
    funext y
    let u := y ∘ Sum.inl ∘ Sum.inl
    let a := y ∘ Sum.inr
    let j := y ∘ Sum.inl ∘ Sum.inr
    have merge : y ∘ e = Sum.elim (Sum.elim u a) j := by
      funext i
      rcases i with (i|i)|i <;> rfl
    change run (parallel p ([] : Program J)) x (y ∘ e) = _
    rw [merge]
    change Spectator.slice (run (parallel p ([] : Program J)) x) j (Sum.elim u a) = _
    rw [Spectator.parallel_slice]
    have slice : Spectator.slice x j = tensor (Spectator.slice ψ j) ρ := by
      funext v
      change tensor ψ ρ (Sum.elim v j ∘ e.symm) = _
      unfold tensor
      congr 2
      · funext i
        cases i <;> rfl
    rw [slice,act]
    change F (Spectator.slice ψ j) u * ρ a = _
    rfl

/-- Reversing the checked QFT circuit gives its inverse on the very
same catalyst sector, with physical zero-work return. -/
theorem inverse_qft_supplied :
    ∃ D C E : ℕ, ∀ n, ∃ (R : Register) (p : Program (SubtractionPreparation.Words n ⊕ R.Wire)),
      depth p ≤ D ∧ Fintype.card (SubtractionPreparation.Words n ⊕ R.Wire) ≤ C*(n+4)^E ∧
      ∀ ψ : Ket (Fin n), run p (maskCatalystInput (gradient n) ψ) =
        maskCatalystInput (gradient n) (maskWordFourierInverse n ψ) := by
  obtain ⟨D,C,E,h⟩ := native_catalytic_qft_exact
  refine ⟨4*D,C,E,fun n => ?_⟩
  obtain ⟨R,p,d,_,w,act⟩ := h n
  refine ⟨R,Inverse.compact p,(Inverse.compact_depth_le _).trans (Nat.mul_le_mul_left _ d),w,?_⟩
  intro ψ
  have inv : ∀ φ, maskWordFourier n (maskWordFourierInverse n φ) = φ := by
    have left : Function.LeftInverse (maskWordFourierInverse n) (maskWordFourier n) :=
      mask_word_fourier_inverse_left n
    have injective := left.injective
    have onto := LinearMap.injective_iff_surjective.mp injective
    intro φ
    obtain ⟨v,rfl⟩ := onto φ
    rw [mask_word_fourier_inverse_left]
  have step := Inverse.compact_cancel p (maskCatalystInput (W := R.Wire) (gradient n) (maskWordFourierInverse n ψ))
  rw [act,inv] at step
  exact step

def periodFindingWith (fourier : (m : ℕ) → Ket (Fin m) →ₗ[ℂ] Ket (Fin m)) (n N a : ℕ) (ψ : Ket (Fin (2*n) ⊕ Fin n)) : Ket (Fin (2*n) ⊕ Fin n) :=
  let prepared := run (parallel [Seed.Native.allH (2*n)] ([] : Program (Fin n))) ψ
  leftAction (fourier (2*n)) (prepared ∘ writeMove (modExpBits n N a))

def periodFindingKet := periodFindingWith maskWordFourierInverse

private def catalystLayout (L A C B : Type) : L ⊕ (A ⊕ (C ⊕ B)) ≃ (L ⊕ C) ⊕ (A ⊕ B) :=
  (Equiv.sumCongr (Equiv.refl L) ((Equiv.sumAssoc A C B).symm.trans
    ((Equiv.sumCongr (Equiv.sumComm A C) (Equiv.refl B)).trans (Equiv.sumAssoc C A B)))).trans
      (Equiv.sumAssoc L C (A ⊕ B)).symm

private theorem catalyst_layout_input {L A C B : Type} [Fintype A] [Fintype B]
    (γ : Ket C) (ψ : Ket L) :
    relabel (catalystLayout L A C B)
      (tensor ψ (tensor (basis (fun _ : A => false)) (tensor γ (basis (fun _ : B => false))))) =
      maskCatalystInput (W := A ⊕ B) γ ψ := by
  change _ = cleanInput (tensor ψ γ)
  rw [clean_tensor,← ParallelKetFamilies.tensor_zero_basis]
  funext x
  simp [relabel,catalystLayout,tensor,Function.comp_def]
  ring

/-- The coherent part of period finding. With the logical registers
initially zero this is Hadamards, modular exponentiation, then the
chosen Fourier transform on the exponent. The identity also holds for arbitrary logical
input kets and restores the one supplied gradient exactly. -/
def ShorCircuitFamilyWith (fourier : (m : ℕ) → Ket (Fin m) →ₗ[ℂ] Ket (Fin m))
    (lower : ℕ) : Prop :=
    ∃ D K C E : ℕ, ∀ n N a : ℕ, lower ≤ N → N ≤ 2^n →
      ∃ (R : Register) (p : Program (((Fin (2*n) ⊕ Fin n) ⊕ Fin (2*n)) ⊕ R.Wire)),
        FanoutExpansion.OrdinaryProgram p ∧ FanoutExpansion.tClocks p ≤ D ∧
        depth p ≤ K*Nat.clog 2 (n+4) ∧
        Fintype.card (((Fin (2*n) ⊕ Fin n) ⊕ Fin (2*n)) ⊕ R.Wire) ≤ C*(n+4)^E ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ ψ : Ket (Fin (2*n) ⊕ Fin n),
          run p (maskCatalystInput (gradient (2*n)) ψ) =
            z • maskCatalystInput (gradient (2*n)) (periodFindingWith fourier n N a ψ)

def ShorCircuitFamily := ShorCircuitFamilyWith maskWordFourierInverse

/-- Constant native fanout depth before expanding fanout, with the same
supplied-catalyst action as the ordinary circuit family. -/
def ShorNativeCircuitFamily (fourier : (m : ℕ) → Ket (Fin m) →ₗ[ℂ] Ket (Fin m))
    (lower : ℕ) : Prop :=
    ∃ D C E : ℕ, ∀ n N a : ℕ, lower ≤ N → N ≤ 2^n →
      ∃ (R : Register) (p : Program (((Fin (2*n) ⊕ Fin n) ⊕ Fin (2*n)) ⊕ R.Wire)),
        depth p ≤ D ∧
        Fintype.card (((Fin (2*n) ⊕ Fin n) ⊕ Fin (2*n)) ⊕ R.Wire) ≤ C*(n+4)^E ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ ψ : Ket (Fin (2*n) ⊕ Fin n),
          run p (maskCatalystInput (gradient (2*n)) ψ) =
            z • maskCatalystInput (gradient (2*n)) (periodFindingWith fourier n N a ψ)

private theorem native_shor_with (fourierAction : (m : ℕ) → Ket (Fin m) →ₗ[ℂ] Ket (Fin m))
    (haveFourier : ∃ D C E : ℕ, ∀ n, ∃ (R : Register) (p : Program (SubtractionPreparation.Words n ⊕ R.Wire)),
      depth p ≤ D ∧ Fintype.card (SubtractionPreparation.Words n ⊕ R.Wire) ≤ C*(n+4)^E ∧
      ∀ ψ : Ket (Fin n), run p (maskCatalystInput (gradient n) ψ) =
        maskCatalystInput (gradient n) (fourierAction n ψ)) (lower : ℕ)
    (build : ∃ D C E : ℕ, ∀ r n N a : ℕ, lower ≤ N → N ≤ 2^n →
      ∃ (R : Register) (p : Program ((Fin r ⊕ Fin n) ⊕ R.Wire)),
        Clean p (· ∘ writeMove (modExpBits n N a)) ∧ depth p ≤ D ∧
        Fintype.card ((Fin r ⊕ Fin n) ⊕ R.Wire) ≤ C*(r+n+4)^E) :
    ShorNativeCircuitFamily fourierAction lower := by
  obtain ⟨D,C,E,modular⟩ := build
  obtain ⟨G,B,F,fourier⟩ := haveFourier
  let depthCap := 1+D+G
  let sizeCap := 5+C*3^E+B*2^F
  let ex := max 1 (max E F)
  refine ⟨depthCap,sizeCap,ex,?_⟩
  intro n N a low high
  let L := Fin (2*n) ⊕ Fin n
  let Cg := Fin (2*n)
  let γ := gradient (2*n)
  obtain ⟨A,u,⟨z,hz,eu⟩,du,wu⟩ := modular (2*n) n N a low high
  obtain ⟨T,q,dq,wq,eq⟩ := fourier (2*n)
  let γT := tensor γ (basis (fun _ : T.Wire => false))
  let v := q.map (Layer.rename (Equiv.sumAssoc (Fin (2*n)) Cg T.Wire).toEmbedding)
  have carry (x : Ket (Fin (2*n))) :
      relabel (Equiv.sumAssoc (Fin (2*n)) Cg T.Wire) (maskCatalystInput γ x) = tensor x γT := by
    rw [show maskCatalystInput γ x = cleanInput (tensor x γ) from rfl,clean_tensor]
    funext y
    simp [relabel,tensor,γT,Function.comp_def,mul_assoc]
  have effect (ψ : Ket (Fin (2*n))) : run v (tensor ψ γT) =
      tensor (fourierAction (2*n) ψ) γT := by
    rw [← carry ψ,show v = _ from rfl,rename_run,eq,carry]
  obtain ⟨w,dw,ew⟩ := supplied_left_reference (J := Fin n) v γT (fourierAction (2*n)) effect
  have uAct (ψ : Ket L) : run u (tensor ψ (basis (fun _ : A.Wire => false))) =
      tensor (z • (ψ ∘ writeMove (modExpBits n N a))) (basis (fun _ => false)) := by
    rw [← clean_tensor,eu,← Manuscript.cleanInput_smul,clean_tensor]
  let e := catalystLayout L A.Wire Cg T.Wire
  let pair := onSharedData u w
  let h := parallel [Seed.Native.allH (2*n)] ([] : Program (Fin n))
  let first := parallel h ([] : Program (A.Wire ⊕ (Cg ⊕ T.Wire)))
  let core := (first++pair).map (Layer.rename e.toEmbedding)
  let R : Register := ⟨A.Wire ⊕ T.Wire,inferInstance,inferInstance⟩
  have actual (ψ : Ket L) : run core (maskCatalystInput (W := R.Wire) γ ψ) =
      z • maskCatalystInput (W := R.Wire) γ (periodFindingWith fourierAction n N a ψ) := by
    rw [← catalyst_layout_input γ ψ,show core = _ from rfl,rename_run,run_append]
    rw [show first = _ from rfl,parallel_run,run_nil]
    rw [show pair = _ from rfl,RadixNode.onSharedData_supplied _ _ _ _ _ _ uAct ew]
    rw [leftAction_smul]
    have scale (φ : Ket L) : relabel e (tensor (z • φ) (tensor (basis (fun _ : A.Wire => false)) γT)) =
        z • relabel e (tensor φ (tensor (basis (fun _ : A.Wire => false)) γT)) := by
      funext y
      simp only [relabel,tensor,Pi.smul_apply,smul_eq_mul,mul_assoc]
    rw [scale]
    change z • relabel (catalystLayout L A.Wire Cg T.Wire)
      (tensor (periodFindingWith fourierAction n N a ψ) (tensor (basis (fun _ : A.Wire => false))
        (tensor γ (basis (fun _ : T.Wire => false))))) = _
    rw [catalyst_layout_input]
  have ncap : depth core ≤ depthCap := by
    have e : depth core = depth (first++pair) := List.length_map _
    rw [e,show depth (first++pair) = depth first+depth pair from List.length_append,
      show first = _ from rfl,parallel_depth,show pair = _ from rfl,onSharedData_depth,dw]
    have hdepth : depth h = 1 := by rw [show h = _ from rfl,parallel_depth]; rfl
    rw [hdepth,show depth ([] : Program (A.Wire ⊕ (Cg ⊕ T.Wire))) = 0 from rfl,max_eq_left (by omega)]
    have vd : depth v = depth q := List.length_map _
    rw [vd]
    dsimp [depthCap]
    omega
  have wc : Fintype.card ((L ⊕ Cg) ⊕ R.Wire) ≤ sizeCap*(n+4)^ex := by
    have hd : 1 ≤ n+4 := by omega
    have en : n+4 ≤ (n+4)^ex := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < n+4) (le_max_left 1 _)
    have a1 : Fintype.card ((Fin (2*n) ⊕ Fin n) ⊕ A.Wire) ≤ (C*3^E)*(n+4)^ex := by
      refine wu.trans ?_
      calc
        _ ≤ C*(3*(n+4))^E := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = (C*3^E)*(n+4)^E := by rw [mul_pow,Nat.mul_assoc]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd
          ((le_max_left E F).trans (le_max_right 1 _)))
    have a2 : Fintype.card (SubtractionPreparation.Words (2*n) ⊕ T.Wire) ≤ (B*2^F)*(n+4)^ex := by
      refine wq.trans ?_
      calc
        _ ≤ B*(2*(n+4))^F := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = (B*2^F)*(n+4)^F := by rw [mul_pow,Nat.mul_assoc]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd
          ((le_max_right E F).trans (le_max_right 1 _)))
    simp only [L,Cg,R,SubtractionPreparation.Words,Fintype.card_sum,Fintype.card_fin] at a1 a2 ⊢
    calc
      _ ≤ 5*(n+4)^ex+(C*3^E)*(n+4)^ex+(B*2^F)*(n+4)^ex := by omega
      _ = _ := by dsimp only [sizeCap]; simp only [Nat.add_mul]
  exact ⟨R,core,ncap,wc,z,hz,actual⟩

private theorem exact_shor_with (fourierAction : (m : ℕ) → Ket (Fin m) →ₗ[ℂ] Ket (Fin m))
    (haveFourier : ∃ D C E : ℕ, ∀ n, ∃ (R : Register) (p : Program (SubtractionPreparation.Words n ⊕ R.Wire)),
      depth p ≤ D ∧ Fintype.card (SubtractionPreparation.Words n ⊕ R.Wire) ≤ C*(n+4)^E ∧
      ∀ ψ : Ket (Fin n), run p (maskCatalystInput (gradient n) ψ) =
        maskCatalystInput (gradient n) (fourierAction n ψ)) (lower : ℕ)
    (build : ∃ D C E : ℕ, ∀ r n N a : ℕ, lower ≤ N → N ≤ 2^n →
      ∃ (R : Register) (p : Program ((Fin r ⊕ Fin n) ⊕ R.Wire)),
        Clean p (· ∘ writeMove (modExpBits n N a)) ∧ depth p ≤ D ∧
        Fintype.card ((Fin r ⊕ Fin n) ⊕ R.Wire) ≤ C*(r+n+4)^E) :
    ShorCircuitFamilyWith fourierAction lower := by
  obtain ⟨D,C,E,native⟩ := native_shor_with fourierAction haveFourier lower build
  refine ⟨D,D*(2*(Nat.clog 2 C+E)+1),C,E,fun n N a low high => ?_⟩
  obtain ⟨R,p,dp,wp,z,hz,act⟩ := native n N a low high
  obtain ⟨q,ord,t,d,eq⟩ := logarithmic_expansion p D C E n dp wp
  exact ⟨R,q,ord,t,d,wp,z,hz,fun ψ => (eq _).trans (act ψ)⟩

/-- The original interface for a supplied Boolean arithmetic network. -/
theorem exact_shor_subroutine (H : ModularProductNetworks) : ShorCircuitFamily 2 :=
  exact_shor_with maskWordFourierInverse inverse_qft_supplied 2 (native_mod_exp H)

/-- The coherent Shor stage from the internally verified CRT circuit.
The `lower = 1` instance includes the degenerate modulus-one circuit. -/
theorem exact_shor_subroutine_unconditional : ShorCircuitFamily 1 :=
  exact_shor_with maskWordFourierInverse inverse_qft_supplied 1 native_mod_exp_unconditional

/-- The same coherent Shor stage via the internally constructed Boolean
threshold certificate and the generic reversible threshold compiler. -/
theorem exact_shor_subroutine_via_thresholds : ShorCircuitFamily 2 :=
  exact_shor_subroutine internalNetworks

private theorem forward_qft_supplied :
    ∃ D C E : ℕ, ∀ n, ∃ (R : Register) (p : Program (SubtractionPreparation.Words n ⊕ R.Wire)),
      depth p ≤ D ∧ Fintype.card (SubtractionPreparation.Words n ⊕ R.Wire) ≤ C*(n+4)^E ∧
      ∀ ψ : Ket (Fin n), run p (maskCatalystInput (gradient n) ψ) =
        maskCatalystInput (gradient n) (maskWordFourier n ψ) := by
  obtain ⟨D,C,E,h⟩ := native_catalytic_qft_exact
  refine ⟨D,C,E,fun n => ?_⟩
  obtain ⟨R,p,d,_,w,act⟩ := h n
  exact ⟨R,p,d,w,act⟩

/-- The forward-transform convention of Corollary 3.5 at constant native
fanout depth, before the ordinary CNOT-tree expansion. -/
theorem native_shor_subroutine_forward : ShorNativeCircuitFamily maskWordFourier 1 :=
  native_shor_with maskWordFourier forward_qft_supplied 1 native_mod_exp_unconditional

/-- The forward-transform convention of Corollary 3.5, with a single
supplied gradient and without a modular arithmetic certificate. -/
theorem exact_shor_subroutine_forward : ShorCircuitFamilyWith maskWordFourier 1 :=
  exact_shor_with maskWordFourier forward_qft_supplied 1 native_mod_exp_unconditional

end
end DepthReduction.Exact.ShorModExp

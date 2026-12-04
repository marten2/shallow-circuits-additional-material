module

public import DepthReduction.Exact.NativeScalar
public import DepthReduction.Exact.SelectTDepth

/-! # Square-root-logarithmic ordinary-depth SELECT -/

@[expose] public section

namespace DepthReduction.Exact.Select

open Circuit NativeBank Manuscript
open SmallRegister
open SmallRegister.IntervalSelect (dispatch)
open Paper.Composition (Register)
open AbsoluteCollapse (PolynomialWidth)

noncomputable section

private theorem shallow_width_poly (K C E : ℕ) :
    PolynomialWidth (fun s => C*((s+1)*(K*(s+2)))^8*(s+2)^E+1) := by
  let x := PolynomialWidth.identity
  let c := PolynomialWidth.constant
  have a := x.add (c 1)
  have b := x.add (c 2)
  exact (((c C).mul ((a.mul ((c K).mul b)).pow 8)).mul (b.pow E)).add (c 1)

/-- Compress an ordinary branch at the square-root-logarithmic
threshold, and correct the branch phase using its native amplitude. -/
theorem shallow_branch_phase_exact (K : ℕ) :
    ∃ C E : ℕ, ∀ {I : Type} [Fintype I] [DecidableEq I] (s : ℕ)
      (p : Program I), Fintype.card I ≤ s → FanoutExpansion.OrdinaryProgram p →
      (depth p+1)^2 ≤ K*(s+2).log2 →
      ∃ (R : Register) (q : Program (I ⊕ R.Wire)),
        depth q ≤ 144 ∧ Fintype.card (I ⊕ R.Wire) ≤ C*(s+4)^E ∧
        ∀ ψ, run q (cleanInput ψ) = cleanInput (run p ψ) := by
  let C₀ := DepthCompiler.direct144
  let exp := C₀.ordinaryExponent
  let f (s : ℕ) := C₀.widthFactor*((s+1)*(K*(s+2)))^8*(s+2)^(exp*K)+1
  have poly : PolynomialWidth f := shallow_width_poly K _ _
  obtain ⟨C,E,cap⟩ := poly
  refine ⟨C,E,fun {I} _ _ s p nle ord small => ?_⟩
  let Z : Register := ⟨Empty,inferInstance,inferInstance⟩
  let u := parallel p ([] : Program Z.Wire)
  have card : Fintype.card (I ⊕ Z.Wire) ≤ s := by
    simpa [Z,Fintype.card_sum] using nle
  have du : depth u ≤ depth p := (parallel_depth p []).trans_le (max_le le_rfl (Nat.zero_le _))
  have uo := FanoutExpansion.ordinary_parallel p ([] : Program Z.Wire) ord (by simp [FanoutExpansion.OrdinaryProgram])
  obtain ⟨R,r,rc,rd,rw⟩ := CompilerCompression.ordinary C₀ Z u (run p)
    s (depth p) card du uo (logical_action p)
  obtain ⟨q,qd,qa⟩ := NativeScalar.clean_phase_exact p r rc
  let A : Register := ⟨R.Wire ⊕ Unit,inferInstance,inferInstance⟩
  refine ⟨A,q,qd.trans (max_le rd (by decide)),?_,qa⟩
  have dep : depth p+1 ≤ K*(s+2) :=
    (by nlinarith : depth p+1 ≤ (depth p+1)^2).trans
      (small.trans (Nat.mul_le_mul_left _ (Nat.log2_le_self _)))
  have ex : 2^(exp*(depth p+1)^2) ≤ (s+2)^(exp*K) := by
    calc
      _ ≤ 2^(exp*(K*(s+2).log2)) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ small)
      _ = (2^(s+2).log2)^(exp*K) := by rw [← pow_mul,← Nat.mul_assoc,Nat.mul_comm (s+2).log2]
      _ ≤ _ := Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _
  have bound : C₀.ordinaryWidth s (depth p)+1 ≤ f s := by
    unfold DepthCompiler.ordinaryWidth f
    change C₀.widthFactor*((s+1)*(depth p+1))^8*2^(exp*(depth p+1)^2)+1 ≤ _
    gcongr
  have size : Fintype.card (I ⊕ A.Wire) = Fintype.card (I ⊕ R.Wire)+1 := by
    simp [A,Fintype.card_sum,Nat.add_assoc]
  rw [size]
  exact ((Nat.add_le_add_right rw 1).trans bound).trans (cap s)

/-- Square-root-logarithmic ordinary-depth native SELECT, with
polynomial total width in data width plus branch count. The final
native and ordinary implementations carry only one common phase. -/
theorem exact_select_ordinary_shallow_144 (K : ℕ) :
    ∃ L C E : ℕ, ∀ {I : Type} [Fintype I] [DecidableEq I]
      {M : ℕ} (p : Fin M → Program I), 0 < M →
      (∀ j, FanoutExpansion.OrdinaryProgram (p j)) →
      (∀ j, (depth (p j)+1)^2 ≤ K*(Fintype.card I+M+2).log2) →
      let m := Nat.clog 2 M
      let U (a : Fin m → Bool) := linearRun (padBranches p (IntervalFlags.addressEquiv m a))
      ∃ (R : Register) (q u : Program ((I ⊕ Fin m) ⊕ R.Wire)),
        depth q ≤ 144 ∧ Clean q (dispatch U) ∧
        FanoutExpansion.OrdinaryProgram u ∧ FanoutExpansion.tClocks u ≤ 144 ∧
        depth u ≤ L*Nat.clog 2 (Fintype.card I+M+4) ∧ Clean u (dispatch U) ∧
        Fintype.card ((I ⊕ Fin m) ⊕ R.Wire) ≤ C*(Fintype.card I+M+4)^E := by
  obtain ⟨B,F,normalize⟩ := shallow_branch_phase_exact K
  obtain ⟨_,C₀,E₀,build⟩ := exact_select_ct_144_padded 144
  let w (s : ℕ) := C₀*(s+B*(s+4)^F+4)^E₀
  have poly : PolynomialWidth w := by unfold w; crt_poly
  obtain ⟨C,E,cap⟩ := poly
  refine ⟨144*(2*(Nat.clog 2 C+E)+1),C,E,fun {I} _ _ {M} p pos ord dep => ?_⟩
  let n := Fintype.card I
  let s := n+M
  let m := Nat.clog 2 M
  let A := Fin (B*(s+4)^F)
  have branch (j : Fin M) : ∃ r : Program (I ⊕ A), depth r ≤ 144 ∧
      ∀ ψ, run r (cleanInput ψ) = cleanInput (run (p j) ψ) := by
    obtain ⟨R,q,qd,qw,qa⟩ := normalize s (p j) (Nat.le_add_right ..) (ord j) (dep j)
    have fit := (Nat.le_add_left (Fintype.card R.Wire) n).trans
      (by simpa only [Fintype.card_sum,n] using qw)
    obtain ⟨r,rd,ra⟩ := pad_native_exact q (run (p j)) qa (B*(s+4)^F) fit
    exact ⟨r,rd.le.trans qd,ra⟩
  choose qs qd qa using branch
  obtain ⟨R,v,_,vd,vc,_,_,_,_,vw⟩ := build qs pos qd
  let U (a : Fin m → Bool) := linearRun (padBranches p (IntervalFlags.addressEquiv m a))
  let V (a : Fin m → Bool) := linearRun (padBranches qs (IntervalFlags.addressEquiv m a))
  have act (a : Fin m → Bool) (ψ : Ket I) : V a (cleanInput ψ) = cleanInput (U a ψ) := by
    simp only [U,V,linearRun_apply,padBranches]
    split
    · exact qa _ ψ
    · rfl
  let e := (Equiv.sumCongr (branchWorkLayout I A (Fin m)) (Equiv.refl R.Wire)).trans
    (Equiv.sumAssoc (I ⊕ Fin m) A R.Wire)
  let q := v.map (Layer.rename e.toEmbedding)
  let S := (⟨A,inferInstance,inferInstance⟩ : Register).sum R
  have qc : Clean q (dispatch U) := select_release_branchWork U V act v vc
  have dq : depth q ≤ 144 := (List.length_map _).le.trans vd
  have size : Fintype.card ((I ⊕ Fin m) ⊕ S.Wire) ≤ C*(s+4)^E := by
    rw [← Fintype.card_congr e]
    refine vw.trans (?_ : _ ≤ w s) |>.trans (cap s)
    simp only [w,A,Fintype.card_sum,Fintype.card_fin,← show n = Fintype.card I from rfl]
    rw [show n+B*(s+4)^F+M+4 = s+B*(s+4)^F+4 from by dsimp [s]; ac_rfl]
  obtain ⟨u,uo,ut,ud,ua⟩ := ShorModExp.logarithmic_expansion q 144 C E s dq size
  obtain ⟨z,hz,qe⟩ := qc
  exact ⟨S,q,u,dq,⟨z,hz,qe⟩,uo,ut,ud,⟨z,hz,fun ψ => (ua _).trans (qe ψ)⟩,size⟩

end
end DepthReduction.Exact.Select

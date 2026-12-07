module

public import DepthReduction.Exact.SumCosetPolynomial
public import DepthReduction.Uniform.ShorCountScale

/-! # Explicit workspace budgets for the recursive count preparation

The width bound can be fixed before constructing a child circuit. It
follows directly from the safe-scale inequality, so a layout needs no
search for a minimum feasible preparation width. -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountFixedWidth

open Circuit NativeBank Exact.SumCosetPrep ShorCountScale
open Manuscript.Assembly

set_option synthInstance.maxSize 2048

def widthExponent (F A E : ℕ) : ℕ := 2*F*(A+E)

theorem width_recurrence {F A E N child : ℕ} (positive : 0 < N)
    (shrink : child^(2*F) ≤ N) :
    (N^A * child^(widthExponent F A E))^F ≤ N^(widthExponent F A E) := by
  have childCost : child^(widthExponent F A E) ≤ N^(A+E) := by
    rw [widthExponent,pow_mul]
    exact Nat.pow_le_pow_left shrink _
  calc
    _ ≤ (N^A * N^(A+E))^F := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ childCost) _
    _ = N^((A+(A+E))*F) := by rw [← pow_add,← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right positive (by
      unfold widthExponent
      calc
        _ = F*(2*A+E) := by ring
        _ ≤ F*(2*(A+E)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring)

private theorem probe_at_scale (b : ℕ) :
    Exact.RadixColumn.Size b + 1 = (2^b)^2 :=
  Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))

/-- Strong induction can use the advertised polynomial directly as its
padded width. The compiler and base ingredients are those of the
existing exact result. -/
theorem prepared_at_explicit_width :
    ∃ F A E : ℕ, 0 < F ∧ ∀ N s k,
      s+1 ≤ N → 2^(k+1) ≤ N → Prepared s k (N^(widthExponent F A E)) := by
  obtain ⟨F,fpos,compiler⟩ := compilerWidth_pow secondDepth
  let L := cutoffExponent F
  let H := 2*L
  obtain ⟨A,step⟩ := radix_width_step compiler H H
  obtain ⟨E,base⟩ := finite_base (2^L)
  refine ⟨F,A,E,fpos,fun N => ?_⟩
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro s k hs hk
    have n2 : 2 ≤ N := (Nat.one_lt_two_pow (by omega : k+1 ≠ 0)).trans_le hk
    have npos : 0 < N := by omega
    by_cases small : N < 2^L
    · have e : E ≤ widthExponent F A E := by
        unfold widthExponent
        calc
          E ≤ A+E := Nat.le_add_left _ _
          _ = 1*(A+E) := (one_mul _).symm
          _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      exact (base N s k n2 small hs hk).mono (Nat.pow_le_pow_right npos e)
    · let b := radixDigits F N 0
      let child := levelScale F N 1
      have active : cutoffExponent F ≤ levelExponent F N 0 :=
        (Nat.le_log2 (by omega)).mpr (Nat.le_of_not_gt small)
      obtain ⟨b2,hchild,shrink,smaller,cap⟩ := levelScale_step fpos active
      change 2 ≤ 2^b at b2
      change child = (2^b)^2 at hchild
      change child^(2*F) ≤ N at shrink
      change child < N at smaller
      change N ≤ (2^b)^H at cap
      have bpos : 1 ≤ b := by
        by_contra! h
        have z : b = 0 := by omega
        simp [z] at b2
      have bfit : 2^b ≤ child := by
        rw [hchild]
        simpa only [pow_one] using Nat.pow_le_pow_right (by positivity : 0 < 2^b) (show 1 ≤ 2 by decide)
      let W := child^(widthExponent F A E)
      have wpos : 1 ≤ W := Nat.one_le_pow _ _ (by have := b2.trans bfit; omega)
      have leafFit : s ≤ (2^b)^H := (show s ≤ N by omega).trans cap
      have words : k+1 ≤ b*H := by
        have h := hk.trans cap
        rw [← pow_mul] at h
        exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
      apply Prepared.mono _ (width_recurrence npos shrink)
      refine step N b s k W n2 bpos (bfit.trans smaller.le) hs hk leafFit words wpos ?_
      intro j hj
      apply ih child smaller (Exact.RadixColumn.Size b) j
      · rw [probe_at_scale,hchild]
      · rw [hchild,← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)

/-- A preparation using the whole predetermined workspace, including
idle padding. The sum chart puts the logical wires first. -/
def FixedPrepared (s k W : ℕ) : Prop :=
  ∃ c : Program ((Fin (s+1) × Fin (k+1)) ⊕ Fin (W-(s+1)*(k+1))),
    depth c ≤ Manuscript.depthBound ∧
    ∃ z : ℂ, ‖z‖ = 1 ∧ run c (basis (fun _ => false)) =
      z • cleanInput (Exact.SumCoset.signed (s+1) k)

theorem fixed_workspace {s k W : ℕ} (h : Prepared s k W) : FixedPrepared s k W := by
  obtain ⟨a,p,dp,wp,z,hz,act⟩ := h
  let L := Fin (s+1) × Fin (k+1)
  let spare := W-(s+1)*(k+1)-Fintype.card a.Wire
  have wp' : (s+1)*(k+1)+Fintype.card a.Wire ≤ W := by
    simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using wp
  let e : a.Wire ⊕ Fin spare ≃ Fin (W-(s+1)*(k+1)) :=
    (Equiv.sumCongr (Fintype.equivFin _) (Equiv.refl _)).trans
      (finSumFinEquiv.trans (finCongr (by dsimp [spare]; omega)))
  let f := Equiv.sumCongr (Equiv.refl L) e
  let out := (appendWork (B := Fin spare) p).map (Layer.rename f.toEmbedding)
  have width (ψ : Ket L) :
      relabel f (cleanInput (A := a.Wire ⊕ Fin spare) ψ) = cleanInput ψ := by
    funext x
    have zeros : (∀ i : a.Wire ⊕ Fin spare, x (.inr (e i)) = false) ↔
        ∀ i : Fin (W-(s+1)*(k+1)), x (.inr i) = false :=
      ⟨fun h j => by simpa using h (e.symm j),fun h j => h (e j)⟩
    have sumZeros : ((∀ i : a.Wire, x (.inr (e (.inl i))) = false) ∧
        (∀ i : Fin spare, x (.inr (e (.inr i))) = false)) ↔
        ∀ i : Fin (W-(s+1)*(k+1)), x (.inr i) = false := by simpa using zeros
    simp [relabel,cleanInput,Function.comp_def,f,sumZeros]
  refine ⟨out,?_,z,hz,?_⟩
  · have hpad : depth (parallel p ([] : Program (Fin spare))) = depth p := by
      rw [parallel_depth]; simp [depth]
    simpa only [out,appendWork,depth,List.length_map] using
      (hpad.symm ▸ dp : depth (parallel p ([] : Program (Fin spare))) ≤ Manuscript.depthBound)
  · let v := Exact.SumCoset.signed (s+1) k
    have zero_p : cleanInput (A := a.Wire) (basis (fun _ : L => false)) =
        basis (fun _ => false) := by rw [clean_tensor,Exact.ParallelKetFamilies.tensor_zero_basis]
    have shift : run (appendWork (B := Fin spare) p) (cleanInput (basis (fun _ => false))) =
        z • cleanInput v := by
      rw [← nested_input,appendWork,rename_run,clean_tensor,parallel_run,run_nil,zero_p,act,
        ← Manuscript.cleanInput_smul,← clean_tensor,nested_input,Manuscript.cleanInput_smul]
    have zero_out : cleanInput (A := Fin (W-(s+1)*(k+1))) (basis (fun _ : L => false)) =
        basis (fun _ => false) := by rw [clean_tensor,Exact.ParallelKetFamilies.tensor_zero_basis]
    change run ((appendWork (B := Fin spare) p).map (Layer.rename f.toEmbedding))
      (basis (fun _ => false)) = _
    rw [← zero_out,← width,rename_run,shift,← Manuscript.cleanInput_smul,width,Manuscript.cleanInput_smul]

theorem fixed_preparation_at_explicit_width :
    ∃ F A E : ℕ, 0 < F ∧ ∀ N s k,
      s+1 ≤ N → 2^(k+1) ≤ N → FixedPrepared s k (N^(widthExponent F A E)) := by
  obtain ⟨F,A,E,hf,h⟩ := prepared_at_explicit_width
  exact ⟨F,A,E,hf,fun N s k hs hk => fixed_workspace (h N s k hs hk)⟩

private def queryPower (p : Query) : ℕ → Query
  | 0 => ShorProductCandidateTape.smallConstant 1
  | k+1 => .arithAt .mul (queryPower p k) p

private theorem queryPower_eval (p : Query) (k : ℕ) (t : Input) (i : ℕ) :
    (queryPower p k).eval t i = (p.eval t i)^k := by
  induction k with
  | zero => exact ShorProductCandidateTape.smallConstant_eval _ _ _ (by decide)
  | succ k ih =>
    change (queryPower p k).eval t i * p.eval t i = _
    rw [ih,pow_succ]

/-- The reserved child width follows from the original size and level.
The exponents are fixed for the compiled family. -/
@[no_expose] def childWorkspaceQuery (F A E : ℕ) : Query :=
  queryPower (childScaleQuery F) (widthExponent F A E)

theorem childWorkspaceQuery_eval (F A E : ℕ) (positive : 0 < F) (t : Input)
    (large : 2 ≤ t.length) (i : ℕ) (fit : i ≤ t.length.log2) :
    (childWorkspaceQuery F A E).eval t i = (levelScale F t.length (i+1))^(widthExponent F A E) := by
  rw [childWorkspaceQuery,queryPower_eval,childScaleQuery_eval F positive t large i fit]

theorem childWorkspaceQuery_workspace (F A E : ℕ) :
    ∃ C, ∀ n, (childWorkspaceQuery F A E).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(childWorkspaceQuery F A E).workspaceBits_le⟩

end DepthReduction.Uniform.ShorCountFixedWidth

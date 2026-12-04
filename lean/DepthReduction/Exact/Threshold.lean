module

public import DepthReduction.Exact.SumCosetPolynomial
public import DepthReduction.Exact.WeightBankResources

/-! # Exact counting and thresholds with zero ancillas -/

@[expose] public section

namespace DepthReduction.Exact

open Circuit NativeBank BigOperators

noncomputable section

set_option synthInstance.maxSize 2048

namespace WeightFlagBank

private theorem scale_modulus (u : ℕ) {j : ℕ} (hj : j < Nat.clog 2 (u+1)) :
    2^(j+1) ≤ 2*(u+1) := by
  have p := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hj
  rw [pow_succ]
  omega

/-- All signed cosets needed by a weight oracle can be prepared from
zero at the target depth, in parallel across all tests and probes. -/
theorem prepare_bank_from_zero :
    ∃ K : ℕ, ∀ {u : ℕ} (w : Work u),
      ∃ (A : Paper.Composition.Register) (q : Program (Bank w ⊕ A.Wire)) (z : ℂ),
        depth q ≤ Manuscript.depthBound ∧ Fintype.card A.Wire ≤ (u+4)^(2*K+2) ∧
        run q (basis (fun _ => false)) = tensor (z • bankResource w) (basis (fun _ => false)) := by
  obtain ⟨K,H⟩ := SumCosetPrep.sumCoset_prep_poly
  refine ⟨K,fun {u} w => ?_⟩
  let N := 2*(u+1)
  have size : u+1 ≤ N := by dsimp [N]; omega
  classical
  choose A p dep width z _ act using fun t : CosetSite u =>
    H N u t.2.val size (scale_modulus u t.2.isLt)
  have exactP (t : CosetSite u) :
      run (p t) (basis (fun _ => false)) =
        tensor (z t • SumCoset.signed (u+1) t.2.val) (basis (fun _ => false)) := by
    rw [act t, clean_tensor]
    funext x
    exact (mul_assoc _ _ _).symm
  obtain ⟨q,dq,eq⟩ := prepare_bank w A p z Manuscript.depthBound dep exactP
  let a : Paper.Composition.Register := ⟨Σ t : CosetSite u, (A t).Wire,inferInstance,inferInstance⟩
  refine ⟨a,q,∏ t,z t,dq,?_,eq⟩
  have extent (t : CosetSite u) : Fintype.card (A t).Wire ≤ N^K := by
    have wt := width t
    rw [Fintype.card_sum] at wt
    omega
  have sum := Finset.sum_le_sum (s := (Finset.univ : Finset (CosetSite u))) (fun t _ => extent t)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at sum
  change Fintype.card (Σ t : CosetSite u, (A t).Wire) ≤ _
  rw [Fintype.card_sigma]
  apply sum.trans
  have one : u+1 ≤ (u+4) := by omega
  have log : Nat.clog 2 (u+1) ≤ u+1 := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  have sites : Fintype.card (CosetSite u) ≤ (u+4)^2 := by
    simp only [CosetSite,Tests,WeightProbe.Probes,Fintype.card_prod,Fintype.card_fin,pow_two]
    exact Nat.mul_le_mul one (log.trans one)
  have comp : N ≤ (u+4)^2 := by
    dsimp [N]
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) one
  exact (Nat.mul_le_mul sites (Nat.pow_le_pow_left comp K)).trans_eq (by
    rw [← pow_mul,← pow_add]; congr 1; omega)

/-- Exact online action with zero ancillas before the final compiler.
The preparation phases cancel with the inverse bank preparation. -/
theorem oracle_from_zero :
    ∃ C E : ℕ, ∀ {u : ℕ} {B : Type} [DecidableEq B] [Fintype B] (f : Tests u → B → Bool),
      ∃ (A : Paper.Composition.Register) (p : Program ((Fin u ⊕ B) ⊕ A.Wire)),
        depth p ≤ 35*Manuscript.depthBound+117 ∧
        Fintype.card ((Fin u ⊕ B) ⊕ A.Wire) ≤ C*(u+Fintype.card B+4)^E ∧
        ∀ ψ, run p (cleanInput ψ) = cleanInput (oracle f ψ) := by
  obtain ⟨C,E,H⟩ := symmetric_polynomial
  obtain ⟨K,Prep⟩ := prepare_bank_from_zero
  refine ⟨C+1,E+2*K+2,fun {u B} _ _ f => ?_⟩
  obtain ⟨w,p,dp,wp,ep⟩ := H f
  obtain ⟨q,dq,eq⟩ := oracle_tensorize w f p ep
  obtain ⟨a,v,z,dv,wv,ev⟩ := Prep w
  have init : run ([] : Program (DecodeScratch f ⊕ Empty)) (basis (fun _ => false)) =
      tensor (basis (fun _ => false)) (basis (fun _ => false)) := by
    rw [run_nil,ParallelKetFamilies.tensor_zero_basis]
  obtain ⟨prep,dprep,eprep⟩ := ParallelKetFamilies.prepare_pair v [] _ _ ev init
  have exact_prep : run prep (basis (fun _ => false)) =
      tensor (z • oracleResource w f) (basis (fun _ => false)) := by
    rw [eprep]
    funext x
    change ((z * bankResource w _) * basis (fun _ => false) _) * basis (fun _ => false) _ =
      (z * (bankResource w _ * basis (fun _ => false) _)) * basis (fun _ => false) _
    rw [mul_assoc z]
  obtain ⟨out,dout,eout⟩ := RadixNode.prepare_use_erase q prep _ (oracle f) exact_prep
    (RadixNode.supplied_smul q (oracleResource w f) _ z eq)
  let A : Paper.Composition.Register := ⟨OracleResource w f ⊕ (a.Wire ⊕ Empty),
    inferInstance,inferInstance⟩
  refine ⟨A,out,?_,?_,fun ψ => ?_⟩
  · rw [dout,dq,dprep,show depth ([] : Program (DecodeScratch f ⊕ Empty)) = 0 from rfl,max_zero]
    omega
  · let n := u+Fintype.card B+4
    have wl := Fintype.card_congr (oracleLayout w f)
    have ow : Fintype.card ((Fin u ⊕ B) ⊕ OracleResource w f) ≤ C*n^E := wl.le.trans wp
    have sw : Fintype.card a.Wire ≤ n^(2*K+2) := wv.trans (Nat.pow_le_pow_left (by dsimp [n]; omega) _)
    change Fintype.card ((Fin u ⊕ B) ⊕ (OracleResource w f ⊕ (a.Wire ⊕ Empty))) ≤ (C+1)*n^(E+2*K+2)
    have prod : C*n^E+n^(2*K+2) ≤ (C+1)*n^(E+2*K+2) := by
      rw [Nat.add_mul,one_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by dsimp [n]; omega) (by omega)))
        (Nat.pow_le_pow_right (by dsimp [n]; omega) (by omega))
    apply LE.le.trans _ prod
    simp only [Fintype.card_sum,Fintype.card_empty,add_zero,Nat.add_assoc] at ow ⊢
    simpa only [Nat.add_assoc] using (Nat.add_le_add_right ow _).trans (Nat.add_le_add_left sw _)
  · simpa only [clean_tensor] using eout ψ

/-- The uniform symmetric XOR-table oracle at manuscript depth, from
zero ancillas, with the compiler's common global phase. -/
theorem exact_symmetric_table :
    ∃ C E : ℕ, ∀ {u : ℕ} {B : Type} [DecidableEq B] [Fintype B] (f : Tests u → B → Bool),
      ∃ (A : Paper.Composition.Register) (p : Program ((Fin u ⊕ B) ⊕ A.Wire)),
        Clean p (oracle f) ∧ depth p ≤ Manuscript.depthBound ∧
        Fintype.card ((Fin u ⊕ B) ⊕ A.Wire) ≤ C*(u+Fintype.card B+4)^E := by
  obtain ⟨C,E,H⟩ := oracle_from_zero
  let D := 35*Manuscript.depthBound+117
  obtain ⟨F,_,bound⟩ := SumCosetPrep.compilerWidth_pow D
  refine ⟨(C+2)^F,E*F,fun {u B} _ _ f => ?_⟩
  obtain ⟨a,p,dp,wp,ep⟩ := H f
  let n := u+Fintype.card B+4
  let M := (C+2)*n^E
  have npos : 1 ≤ n := by dsimp [n]; omega
  have ww : Fintype.card ((Fin u ⊕ B) ⊕ a.Wire) ≤ M :=
    wp.trans (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨A,q,clean,d,w⟩ := CleanCompression.compress_native a p (oracle f) M D ww dp ep
  refine ⟨A,q,clean,d,w.trans ?_⟩
  have m2 : 2 ≤ M := by
    have n1 : 1 ≤ n^E := Nat.one_le_pow _ _ npos
    exact (show 2 ≤ (C+2)*1 by omega).trans (Nat.mul_le_mul_left _ n1)
  exact (bound M M m2 le_rfl).trans_eq (by dsimp [M,n]; rw [mul_pow,← pow_mul])

end WeightFlagBank

open WeightFlagBank
open WeightFlagDecoder (binaryTable symmetricTable)

/-- Count into an arbitrary binary target via little-endian bitwise XOR. -/
theorem exact_hamming_weight :
    ∃ C E : ℕ, ∀ u,
      ∃ (A : Paper.Composition.Register)
        (p : Program ((Fin u ⊕ Fin (Nat.clog 2 (u+1))) ⊕ A.Wire)),
        Clean p (oracle (binaryTable (u := u))) ∧ depth p ≤ Manuscript.depthBound ∧
        Fintype.card ((Fin u ⊕ Fin (Nat.clog 2 (u+1))) ⊕ A.Wire) ≤ C*(u+4)^E := by
  obtain ⟨C,E,H⟩ := exact_symmetric_table
  refine ⟨C*2^E,E,fun u => ?_⟩
  obtain ⟨A,p,clean,d,w⟩ := H (binaryTable (u := u))
  refine ⟨A,p,clean,d,w.trans ?_⟩
  simp only [Fintype.card_fin]
  have log : Nat.clog 2 (u+1) ≤ u+1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  calc
    _ ≤ C*(2*(u+4))^E := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by rw [mul_pow,Nat.mul_assoc]

/-- Every symmetric Boolean output is a clean XOR oracle on one target. -/
theorem exact_symmetric_oracle :
    ∃ C E : ℕ, ∀ u (f : ℕ → Bool),
      ∃ (A : Paper.Composition.Register) (p : Program ((Fin u ⊕ Unit) ⊕ A.Wire)),
        Clean p (oracle (symmetricTable (fun w : Fin (u+1) => f w.val))) ∧
        depth p ≤ Manuscript.depthBound ∧
        Fintype.card ((Fin u ⊕ Unit) ⊕ A.Wire) ≤ C*(u+4)^E := by
  obtain ⟨C,E,H⟩ := exact_symmetric_table
  refine ⟨C*2^E,E,fun u f => ?_⟩
  obtain ⟨A,p,clean,d,w⟩ := H (symmetricTable (fun w : Fin (u+1) => f w.val))
  refine ⟨A,p,clean,d,w.trans ?_⟩
  simp only [Fintype.card_unit]
  calc
    _ ≤ C*(2*(u+4))^E := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by rw [mul_pow,Nat.mul_assoc]

/-- Thresholds include the constant cases at threshold zero and above
the input width. -/
theorem exact_threshold :
    ∃ C E : ℕ, ∀ u j,
      ∃ (A : Paper.Composition.Register) (p : Program ((Fin u ⊕ Unit) ⊕ A.Wire)),
        Clean p (oracle (symmetricTable (fun w : Fin (u+1) => decide (j ≤ w.val)))) ∧
        depth p ≤ Manuscript.depthBound ∧
        Fintype.card ((Fin u ⊕ Unit) ⊕ A.Wire) ≤ C*(u+4)^E := by
  obtain ⟨C,E,H⟩ := exact_symmetric_oracle
  exact ⟨C,E,fun u j => H u (fun w => decide (j ≤ w))⟩

theorem weight_full_iff {u : ℕ} (x : Fin u → Bool) :
    WeightProbe.weight x = u ↔ ∀ i, x i = true := by
  constructor
  · intro h i
    cases e : x i
    · have lt : WeightProbe.weight x < ∑ _ : Fin u, 1 := by
        apply Finset.sum_lt_sum
        · intro j _
          cases x j <;> decide
        · exact ⟨i,Finset.mem_univ _,by simp [e]⟩
      have unit_sum : (∑ _ : Fin u, (1:ℕ)) = u := by simp
      rw [unit_sum,h] at lt
      exact (Nat.lt_irrefl _ lt).elim
    · rfl
  · intro h
    simp [WeightProbe.weight,h]

/-- Flip the target precisely when all controls are set. -/
def mcx {u : ℕ} (ψ : Ket (Fin u ⊕ Unit)) : Ket (Fin u ⊕ Unit) := fun v =>
  ψ (Sum.elim (v ∘ Sum.inl) (fun _ => xor (v (.inr ())) (decide (∀ i, v (.inl i) = true))))

theorem oracle_full {u : ℕ} :
    oracle (symmetricTable (fun w : Fin (u+1) => decide (u ≤ w.val))) = mcx := by
  funext ψ v
  have full : u ≤ WeightProbe.weight (v ∘ Sum.inl) ↔ ∀ i, v (.inl i) = true := by
    change u ≤ WeightProbe.weight (v ∘ Sum.inl) ↔ ∀ i, (v ∘ Sum.inl) i = true
    rw [← weight_full_iff (v ∘ Sum.inl)]
    exact ⟨fun h => le_antisymm (WeightProbe.weight_le _) h,fun h => h.ge⟩
  simp [oracle,mcx,symmetricTable,full]

theorem exact_mcx :
    ∃ C E : ℕ, ∀ u,
      ∃ (A : Paper.Composition.Register) (p : Program ((Fin u ⊕ Unit) ⊕ A.Wire)),
        Clean p mcx ∧ depth p ≤ Manuscript.depthBound ∧
        Fintype.card ((Fin u ⊕ Unit) ⊕ A.Wire) ≤ C*(u+4)^E := by
  obtain ⟨C,E,H⟩ := exact_threshold
  refine ⟨C,E,fun u => ?_⟩
  simpa only [oracle_full] using H u u

/-- Apply a sign precisely when the controls and the target are set. -/
def cnz {u : ℕ} (ψ : Ket (Fin u ⊕ Unit)) : Ket (Fin u ⊕ Unit) := fun v =>
  Slots.phase (v (.inr ()) && decide (∀ i, v (.inl i) = true)) * ψ v

private theorem target_H_mcx {u : ℕ} (ψ : Ket (Fin u ⊕ Unit)) :
    (Gate.H (.inr ())).act (mcx ((Gate.H (.inr ())).act ψ)) = cnz ψ := by
  classical
  funext v
  let c := decide (∀ i : Fin u, v (.inl i) = true)
  let f (b : Bool) := ψ (Sum.elim (v ∘ Sum.inl) (fun _ => b))
  have update (x : Fin u ⊕ Unit → Bool) (b : Bool) :
      Function.update x (.inr ()) b = Sum.elim (x ∘ Sum.inl) (fun _ => b) := by
    funext j
    rcases j with j|⟨⟩
    · exact Function.update_of_ne (by simp) _ _
    · exact Function.update_self _ _ _
  have elem (b a : Bool) : Sum.elim (((Sum.elim (v ∘ Sum.inl) (fun _ : Unit => b)) :
        Fin u ⊕ Unit → Bool) ∘ Sum.inl) (fun _ : Unit => a) =
      Sum.elim (v ∘ Sum.inl) (fun _ : Unit => a) := rfl
  have action (b : Bool) :
      mcx ((Gate.H (.inr ())).act ψ) (Function.update v (.inr ()) b) =
        Slots.H f (xor b c) := by
    rw [update]
    unfold mcx
    change (Gate.H (.inr ())).act ψ (Sum.elim (v ∘ Sum.inl) (fun _ => xor b c)) = _
    change Slots.H (fun a => ψ (Function.update (Sum.elim (v ∘ Sum.inl)
        (fun _ => xor b c)) (.inr ()) a)) (xor b c) = _
    simp only [update,elem,f]
  have fv : f (v (.inr ())) = ψ v := by
    apply congrArg ψ
    funext i
    rcases i with i|⟨⟩ <;> rfl
  change Slots.H (fun b => mcx ((Gate.H (.inr ())).act ψ) (Function.update v (.inr ()) b))
      (v (.inr ())) = Slots.phase (v (.inr ()) && c) * ψ v
  rw [funext action,← fv]
  have square : Slots.scale^2 = (1:ℂ)/2 := by rw [pow_two,Slots.scale_sq]
  cases c <;> cases v (.inr ()) <;> simp [Slots.H,Slots.phase] <;> ring_nf <;>
    rw [square] <;> ring

/-- A controlled sign from zero workspace, compressed to manuscript
depth after conjugating the target by Hadamards. -/
theorem exact_cnz :
    ∃ C E : ℕ, ∀ u,
      ∃ (A : Paper.Composition.Register) (p : Program ((Fin u ⊕ Unit) ⊕ A.Wire)),
        Clean p cnz ∧ depth p ≤ Manuscript.depthBound ∧
        Fintype.card ((Fin u ⊕ Unit) ⊕ A.Wire) ≤ C*(u+4)^E := by
  obtain ⟨C,E,H⟩ := oracle_from_zero
  let D := 35*Manuscript.depthBound+119
  obtain ⟨F,_,bound⟩ := SumCosetPrep.compilerWidth_pow D
  refine ⟨(C+2)^F,(2*E)*F,fun u => ?_⟩
  obtain ⟨a,p,dp,wp,ep⟩ := H (symmetricTable (fun w : Fin (u+1) => decide (u ≤ w.val)))
  rw [oracle_full] at ep
  let l : Program (Fin u ⊕ Unit) := serial [Gate.H (.inr ())]
  let h := parallel l ([] : Program a.Wire)
  let q := h ++ p ++ h
  have eq (ψ : Ket (Fin u ⊕ Unit)) : run q (cleanInput ψ) = cleanInput (cnz ψ) := by
    dsimp only [q,h]
    rw [run_append,run_append,logical_action,ep,logical_action]
    simp only [l,run_serial,sweep_cons,sweep_nil,target_H_mcx]
  have dh : depth h = 1 := (parallel_depth l ([] : Program a.Wire)).trans
    ((max_zero _).trans rfl)
  have dq : depth q ≤ D := by
    have d : depth q = depth h + (depth p + depth h) := by simp [q,depth]
    rw [d,dh]
    dsimp [D]
    omega
  let n := u+4
  let M := (C+2)*n^(2*E)
  have n4 : 4 ≤ n := by dsimp [n]; omega
  have ww : Fintype.card ((Fin u ⊕ Unit) ⊕ a.Wire) ≤ M := by
    apply wp.trans
    simp only [Fintype.card_unit]
    calc
      _ ≤ C*(2*n)^E := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [n]; omega) _)
      _ ≤ M := by
        dsimp only [M]
        calc
          C*(2*n)^E ≤ C*(n*n)^E := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
            (Nat.mul_le_mul_right _ (by omega)) _)
          _ ≤ (C+2)*n^(2*E) := by
            rw [pow_mul,pow_two]
            exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨A,out,clean,d,w⟩ := CleanCompression.compress_native a q cnz M D ww dq eq
  refine ⟨A,out,clean,d,w.trans ?_⟩
  have m2 : 2 ≤ M := by
    have n1 : 1 ≤ n^(2*E) := Nat.one_le_pow _ _ (by omega)
    exact (show 2 ≤ (C+2)*1 by omega).trans (Nat.mul_le_mul_left _ n1)
  exact (bound M M m2 le_rfl).trans_eq (by dsimp [M,n]; rw [mul_pow,← pow_mul])

end
end DepthReduction.Exact

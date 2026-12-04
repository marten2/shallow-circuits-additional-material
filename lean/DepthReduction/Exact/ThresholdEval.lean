module

public import DepthReduction.Exact.ThresholdLayer
public import DepthReduction.Manuscript.ClassicalInputs

/-! # Reversible evaluation of layered Boolean threshold circuits -/

@[expose] public section

namespace DepthReduction.Exact.ThresholdLayer

open Circuit NativeBank

noncomputable section

set_option synthInstance.maxSize 2048

def writeMove {I O : Type} (f : (I → Bool) → O → Bool) (x : I ⊕ O → Bool) :
    I ⊕ O → Bool :=
  Sum.elim (x ∘ Sum.inl) fun o => xor (x (.inr o)) (f (x ∘ Sum.inl) o)

/-- Keep the intermediate layer only until its value has been consumed.
Replaying the first XOR write then returns the intermediate to zero. -/
theorem compose_write_phased {I M O : Type}
    [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
    (A B : Paper.Composition.Register) (p : Program ((I ⊕ M) ⊕ A.Wire))
    (q : Program ((M ⊕ O) ⊕ B.Wire)) (f : (I → Bool) → M → Bool) (g : (M → Bool) → O → Bool)
    (zp zq : ℂ)
    (hp : ∀ ψ, run p (cleanInput ψ) = zp • cleanInput (ψ ∘ writeMove f))
    (hq : ∀ ψ, run q (cleanInput ψ) = zq • cleanInput (ψ ∘ writeMove g)) :
    ∃ (R : Paper.Composition.Register) (r : Program ((I ⊕ O) ⊕ R.Wire)),
      depth r = 2*depth p+depth q ∧
      Fintype.card R.Wire = Fintype.card M + Fintype.card A.Wire + Fintype.card B.Wire ∧
      ∀ ψ, run r (cleanInput ψ) = (zp*zq*zp) • cleanInput (ψ ∘ writeMove (g ∘ f)) := by
  let W := (I ⊕ O) ⊕ M
  let j : I ⊕ M ↪ W := ⟨Sum.elim (fun i => .inl (.inl i)) Sum.inr, by
    intro a b h
    rcases a with a|a <;> rcases b with b|b
    · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (Sum.inr.inj h)⟩
  let k : M ⊕ O ↪ W := ⟨Sum.elim Sum.inr (fun o => .inl (.inr o)), by
    intro a b h
    rcases a with a|a <;> rcases b with b|b
    · exact congrArg Sum.inl (Sum.inr.inj h)
    · cases h
    · cases h
    · exact congrArg Sum.inr (Sum.inr.inj (Sum.inl.inj h))⟩
  obtain ⟨p',a,dp,ap,ap',ep⟩ := Manuscript.Classical.place_phased j p (writeMove f) zp hp
  obtain ⟨q',b,dq,bq,bq',eq⟩ := Manuscript.Classical.place_phased k q (writeMove g) zq hq
  have scalar {U V : Type} [Fintype V] (z : ℂ) (φ : Ket U) :
      cleanInput (A := V) (z • φ) = z • cleanInput φ := by
    funext x
    simp [cleanInput,Pi.smul_apply,smul_eq_mul,mul_ite]
  have ea (ψ : Ket W) : run p' (cleanInput ψ) = cleanInput (zp • (ψ ∘ a)) := by
    rw [scalar,ep]
  have eb (ψ : Ket W) : run q' (cleanInput ψ) = cleanInput (zq • (ψ ∘ b)) := by
    rw [scalar,eq]
  let first := onSharedData p' q'
  let last := onSharedData p' ([] : Program (((I ⊕ O) ⊕ M) ⊕ B.Wire))
  let core := first ++ last
  have ec (ψ : Ket W) : run core (cleanInput ψ) =
      (zp*zq*zp) • cleanInput (ψ ∘ a ∘ b ∘ a) := by
    dsimp only [core,first,last]
    rw [run_append,onSharedData_exact _ _ _ _ ea eb,
      onSharedData_exact _ _ _ id ea (fun _ => run_nil _)]
    change cleanInput (zp • (zq • (zp • (ψ ∘ a ∘ b ∘ a)))) = _
    rw [scalar,scalar,scalar,smul_smul,smul_smul]
  let e := Equiv.sumAssoc (I ⊕ O) M (A.Wire ⊕ B.Wire)
  let r := core.map (Layer.rename e.toEmbedding)
  let R : Paper.Composition.Register := ⟨M ⊕ (A.Wire ⊕ B.Wire),inferInstance,inferInstance⟩
  refine ⟨R,r,?_,?_,?_⟩
  · have d : depth r = depth first+depth last := by simp [r,core,depth]
    have dl : depth last = depth p' :=
      (onSharedData_depth p' ([] : Program (((I ⊕ O) ⊕ M) ⊕ B.Wire))).trans (Nat.add_zero _)
    rw [d,dl,show depth first = _ from onSharedData_depth p' q',dp,dq]
    omega
  · change Fintype.card (M ⊕ (A.Wire ⊕ B.Wire)) = _
    simp [Fintype.card_sum,Nat.add_assoc]
  · intro ψ
    have same_in (x : W → Bool) (i : I) : a x (.inl (.inl i)) = x (.inl (.inl i)) :=
      congrFun (ap x) (.inl i)
    have same_out (x : W → Bool) (o : O) : a x (.inl (.inr o)) = x (.inl (.inr o)) := by
      apply ap'
      rintro ⟨i|i,h⟩ <;> cases h
    have same_in' (x : W → Bool) (i : I) : b x (.inl (.inl i)) = x (.inl (.inl i)) := by
      apply bq'
      rintro ⟨i|i,h⟩ <;> cases h
    have same_mid (x : W → Bool) (i : M) : b x (.inr i) = x (.inr i) :=
      congrFun (bq x) (.inl i)
    have target (x : W → Bool) (o : O) :
        b x (.inl (.inr o)) = xor (x (.inl (.inr o))) (g (x ∘ Sum.inr) o) :=
      congrFun (bq x) (.inr o)
    have tmp (x : W → Bool) (i : M) :
        a x (.inr i) = xor (x (.inr i)) (f (fun j => x (.inl (.inl j))) i) :=
      congrFun (ap x) (.inr i)
    have kept (x : W → Bool) (i : M) : a (b (a x)) (.inr i) = x (.inr i) := by
      rw [tmp,same_mid,tmp]
      have h : (fun j => b (a x) (.inl (.inl j))) = (fun j => x (.inl (.inl j))) := by
        funext j
        rw [same_in',same_in]
      rw [h]
      cases x (.inr i) <;> cases f (fun j => x (.inl (.inl j))) i <;> rfl
    have eq (χ : Ket (I ⊕ O)) :
        cleanInput (A := M) χ ∘ a ∘ b ∘ a =
          cleanInput (A := M) (χ ∘ writeMove (g ∘ f)) := by
      funext x
      have guards : (∀ i : M, a (b (a x)) (.inr i) = false) ↔ ∀ i : M, x (.inr i) = false :=
        forall_congr' fun i => by rw [kept]
      unfold cleanInput
      by_cases good : ∀ i : M, x (.inr i) = false
      · change (if ∀ i : M, a (b (a x)) (.inr i) = false then χ _ else 0) = _
        rw [ite_eq_left (guards.mpr good),ite_eq_left good]
        apply congrArg χ
        funext i
        rcases i with i|o
        · change a (b (a x)) (.inl (.inl i)) = x (.inl (.inl i))
          rw [same_in,same_in',same_in]
        · change a (b (a x)) (.inl (.inr o)) =
            xor (x (.inl (.inr o))) (g (f (fun j => x (.inl (.inl j)))) o)
          rw [same_out,target,same_out]
          have h : a x ∘ Sum.inr = f (fun j => x (.inl (.inl j))) := by
            funext i
            rw [Function.comp_apply,tmp,good,Bool.false_xor]
          rw [h]
      · change (if ∀ i : M, a (b (a x)) (.inr i) = false then χ _ else 0) = _
        rw [ite_eq_right (fun k => good (guards.mp k)),ite_eq_right good]
    dsimp only [r]
    rw [← nested_input (A := M) (B := A.Wire ⊕ B.Wire) ψ,rename_run,ec,eq]
    change (zp*zq*zp) • relabel e (cleanInput (cleanInput (ψ ∘ writeMove (g ∘ f)))) = _
    rw [nested_input]

/-- The phase-free case of composing two exact XOR writes. -/
theorem compose_write {I M O : Type}
    [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
    (A B : Paper.Composition.Register) (p : Program ((I ⊕ M) ⊕ A.Wire))
    (q : Program ((M ⊕ O) ⊕ B.Wire)) (f : (I → Bool) → M → Bool) (g : (M → Bool) → O → Bool)
    (hp : ∀ ψ, run p (cleanInput ψ) = cleanInput (ψ ∘ writeMove f))
    (hq : ∀ ψ, run q (cleanInput ψ) = cleanInput (ψ ∘ writeMove g)) :
    ∃ (R : Paper.Composition.Register) (r : Program ((I ⊕ O) ⊕ R.Wire)),
      depth r = 2*depth p+depth q ∧
      Fintype.card R.Wire = Fintype.card M + Fintype.card A.Wire + Fintype.card B.Wire ∧
      ∀ ψ, run r (cleanInput ψ) = cleanInput (ψ ∘ writeMove (g ∘ f)) := by
  obtain ⟨R,r,d,w,act⟩ := compose_write_phased A B p q f g 1 1
    (fun ψ => by simpa only [one_smul] using hp ψ)
    (fun ψ => by simpa only [one_smul] using hq ψ)
  exact ⟨R,r,d,w,fun ψ => by simpa only [one_mul,one_smul] using act ψ⟩

/-- Layers all have the same padded width. Unused wires can carry
constants, and a negated threshold-one gate on one input is NOT. -/
def evaluate {n : ℕ} (stages : List (Layer (Fin n) (Fin n))) (x : Fin n → Bool) : Fin n → Bool :=
  stages.foldl (fun x l => l.value x) x

theorem serial_evaluator :
    ∃ C E, ∀ n m (stages : List (Layer (Fin n) (Fin n))),
      (∀ l ∈ stages, ∀ o, l.arity o ≤ m) →
      ∃ (R : Paper.Composition.Register) (p : Program ((Fin n ⊕ Fin n) ⊕ R.Wire)),
        depth p ≤ (2*stages.length+1)*(35*Manuscript.depthBound+119) ∧
        Fintype.card R.Wire ≤ (stages.length+1) * (n+n*(C*(m+6)^E)) ∧
        ∀ ψ, run p (cleanInput ψ) = cleanInput (ψ ∘ writeMove (evaluate stages)) := by
  obtain ⟨C,E,H⟩ := parallel_threshold
  refine ⟨C,E,fun n m stages => ?_⟩
  let D := 35*Manuscript.depthBound+119
  have local_step (l : Layer (Fin n) (Fin n)) (h : ∀ o, l.arity o ≤ m+1) :
      ∃ (R : Paper.Composition.Register) (p : Program ((Fin n ⊕ Fin n) ⊕ R.Wire)),
        depth p ≤ D ∧ Fintype.card R.Wire ≤ n*(C*(m+6)^E) ∧
        ∀ ψ, run p (cleanInput ψ) = cleanInput (ψ ∘ writeMove l.value) := by
    obtain ⟨R,p,d,w,e⟩ := H l (m+1) h
    refine ⟨R,p,d,?_,e⟩
    simp only [Fintype.card_sum,Fintype.card_fin] at w
    have costEq : m+1+5 = m+6 := by omega
    rw [costEq] at w
    omega
  induction stages with
  | nil =>
    intro _
    let l : Layer (Fin n) (Fin n) := ⟨fun _ => 1, fun o _ => o, fun _ => 1, fun _ => false⟩
    obtain ⟨R,p,d,w,e⟩ := local_step l (fun _ => by change 1 ≤ m+1; omega)
    have formula : l.value = evaluate ([] : List (Layer (Fin n) (Fin n))) := by
      funext x o
      change xor false (decide (1 ≤ WeightProbe.weight (fun _ : Fin 1 => x o))) = x o
      cases x o <;> simp [WeightProbe.weight]
    refine ⟨R,p,by simpa [D] using d,?_,fun ψ => by rw [e,formula]⟩
    simpa only [List.length_nil,zero_add,one_mul] using w.trans (Nat.le_add_left _ _)
  | cons l stages ih =>
    intro h
    obtain ⟨A,p,dp,wp,ep⟩ := local_step l (fun o => (h l (by simp) o).trans (Nat.le_succ _))
    obtain ⟨B,q,dq,wq,eq⟩ := ih (fun l hl => h l (List.mem_cons_of_mem _ hl))
    obtain ⟨R,r,dr,wr,er⟩ := compose_write A B p q l.value (evaluate stages) ep eq
    refine ⟨R,r,?_,?_,er⟩
    · rw [dr]
      have add := Nat.add_le_add (Nat.mul_le_mul_left 2 dp) dq
      refine add.trans_eq ?_
      dsimp only [D,List.length_cons]
      ring
    · rw [wr,Fintype.card_fin]
      have add := Nat.add_le_add (Nat.add_le_add_left wp n) wq
      refine add.trans_eq ?_
      simp only [List.length_cons]
      ring

/-- Constant-depth Boolean threshold networks compile to the manuscript
depth with polynomial width. The exponent is uniform for each fixed
Boolean depth bound. Input and XOR target may be entangled. -/
theorem exact_tc0_eval (d : ℕ) :
    ∃ C E, ∀ n m (stages : List (Layer (Fin n) (Fin n))),
      stages.length ≤ d → (∀ l ∈ stages, ∀ o, l.arity o ≤ m) →
      ∃ (R : Paper.Composition.Register) (p : Program ((Fin n ⊕ Fin n) ⊕ R.Wire)),
        depth p ≤ Manuscript.depthBound ∧
        Fintype.card ((Fin n ⊕ Fin n) ⊕ R.Wire) ≤ C*(n+m+6)^E ∧
        Clean p (· ∘ writeMove (evaluate stages)) := by
  obtain ⟨C,E,H⟩ := serial_evaluator
  let D := (2*d+1)*(35*Manuscript.depthBound+119)
  obtain ⟨F,_,poly⟩ := SumCosetPrep.compilerWidth_pow D
  let B := 2+(d+1)*(1+C)
  refine ⟨B^F,(E+1)*F,fun n m stages len fan => ?_⟩
  obtain ⟨A,p,depth_p,width,action⟩ := H n m stages fan
  let N := n+m+6
  let M := B*N^(E+1)
  have npos : 1 ≤ N := by dsimp [N]; omega
  have nE : n ≤ N^(E+1) := (show n ≤ N by dsimp [N]; omega).trans
    (by simpa only [pow_one] using Nat.pow_le_pow_right npos (show 1 ≤ E+1 by omega))
  have a : n*(C*(m+6)^E) ≤ C*N^(E+1) := by
    calc
      _ = C*(n*(m+6)^E) := by ring
      _ ≤ C*(N*N^E) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul (by dsimp [N]; omega) (Nat.pow_le_pow_left (by dsimp [N]; omega) _))
      _ = _ := by rw [pow_succ']
  have wp : Fintype.card ((Fin n ⊕ Fin n) ⊕ A.Wire) ≤ M := by
    have cs : n+n*(C*(m+6)^E) ≤ (1+C)*N^(E+1) := by
      rw [Nat.add_mul,one_mul]
      exact Nat.add_le_add nE a
    simp only [Fintype.card_sum,Fintype.card_fin]
    calc
      _ ≤ 2*N^(E+1) + (d+1)*((1+C)*N^(E+1)) :=
        Nat.add_le_add (by omega) (width.trans (Nat.mul_le_mul (by omega) cs))
      _ = M := by dsimp [M,B]; ring
  have dp : depth p ≤ D := depth_p.trans (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨R,q,eq,dq,wq⟩ :=
    CleanCompression.compress_native A p _ M D wp dp action
  have m2 : 2 ≤ M := by
    have np : 1 ≤ N^(E+1) := Nat.one_le_pow _ _ npos
    exact (show 2 ≤ B*1 by dsimp [B]; omega).trans (Nat.mul_le_mul_left _ np)
  refine ⟨R,q,dq,wq.trans ?_,eq⟩
  exact (poly M M m2 le_rfl).trans_eq (by dsimp only [M,N]; rw [mul_pow,← pow_mul])

end
end DepthReduction.Exact.ThresholdLayer

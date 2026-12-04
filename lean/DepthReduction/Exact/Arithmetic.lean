module

public import DepthReduction.Exact.ArithmeticBank
public import DepthReduction.Exact.Subtraction

/-! # Exact constant-T-depth arithmetic -/

@[expose] public section

namespace DepthReduction.Exact.Arithmetic

open Circuit FanoutExpansion Manuscript.Assembly
open SubtractionPreparation SubtractionWrite
open Paper.Composition (Register)

noncomputable section
set_option synthInstance.maxSize 2048

/-- Bounded-arity circuit with a common global phase and a clean workspace.
The ordinary depth bound is logarithmic in the specified wire bound. -/
theorem expand_clean {L : Type} [DecidableEq L] [Fintype L]
    (R : Register) (p : Program (L ⊕ R.Wire)) (f : Ket L → Ket L) (D M : ℕ)
    (h : Clean p f) (d : depth p ≤ D) (w : Fintype.card (L ⊕ R.Wire) ≤ M) :
    ∃ q : Program (L ⊕ R.Wire), Clean q f ∧ OrdinaryProgram q ∧
      tClocks q ≤ D ∧ depth q ≤ D*(2*Nat.clog 2 M+1) := by
  obtain ⟨q,dq,t,oq,eq⟩ := expand_program p M (fun _ _ g _ => (Finset.card_le_univ g.support).trans w)
  obtain ⟨z,hz,h⟩ := h
  exact ⟨q,⟨z,hz,fun ψ => (eq _).trans (h ψ)⟩,oq,t.trans d,dq.trans (Nat.mul_le_mul_right _ d)⟩

/-- The exact multi-controlled NOT after CNOT-only fanout expansion. -/
theorem mcx_ordinary :
    ∃ C E : ℕ, ∀ n : ℕ, ∃ (R : Register) (p : Program ((Fin n ⊕ Unit) ⊕ R.Wire)),
      Clean p mcx ∧ OrdinaryProgram p ∧ tClocks p ≤ Manuscript.depthBound ∧
      depth p ≤ Manuscript.depthBound*(2*Nat.clog 2 (C*(n+4)^E)+1) ∧
      Fintype.card ((Fin n ⊕ Unit) ⊕ R.Wire) ≤ C*(n+4)^E := by
  obtain ⟨C,E,H⟩ := exact_mcx
  refine ⟨C,E,fun n => ?_⟩
  obtain ⟨R,p,h,d,w⟩ := H n
  obtain ⟨q,a,o,t,dq⟩ := expand_clean R p _ _ _ h d w
  exact ⟨R,q,a,o,t,dq,w⟩

private theorem bank_terms {X Y : Type} [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]
    (ps : Y → Bank.Poly X) (m : ℕ) (h : ∀ j, (ps j).length ≤ m) :
    (CoherentWrite.polynomial ps CoherentWrite.controls).length ≤ Fintype.card Y*m := by
  rw [CoherentWrite.write_sites]
  have bound := List.sum_le_length_nsmul (CoherentWrite.controls.map (fun j => (ps j).length)) m
    (by simpa using fun a (_ : a ∈ CoherentWrite.controls) => h a)
  simpa [CoherentWrite.controls] using bound

/-- Cost envelope for one clean subtraction XOR write. -/
def writeWidth (C E k : ℕ) : ℕ :=
  (1+2*k) + (1+2*k)*3*(C*8^E) + (2*k)*(k+2)*(C*(k+7)^E)

def writeDepth : ℕ := 3*(70*Manuscript.depthBound+246)

/-- Constant-depth carry lookahead for the clean subtraction XOR write.
The two banks are the verified generate/propagate and result rows. -/
theorem subtraction_write :
    ∃ C E, ∀ k : ℕ, ∃ (R : Register) (p : Program ((Words k ⊕ Words k) ⊕ R.Wire)),
      depth p ≤ writeDepth ∧ Fintype.card R.Wire ≤ writeWidth C E k ∧
      ∀ ψ, run p (cleanInput ψ) =
        cleanInput (ψ ∘ CoherentWrite.move subtraction CoherentWrite.controls) := by
  obtain ⟨C,E,H⟩ := ArithmeticBank.xor_write
  refine ⟨C,E,fun k => ?_⟩
  obtain ⟨A,p,dp,wp,ep⟩ := H (rows k) 2 (rows_degree k)
  obtain ⟨B,s,ds,ws,es⟩ := H (resultRows k) (k+1) (result_degree k)
  let prep := carrySpectator (J := Words k) p
  let q : Program (Data k ⊕ (A.Wire ⊕ B.Wire)) := onSharedData prep s ++ appendWork prep
  have prefixExact (ψ : Ket (Data k)) :
      run prep (cleanInput ψ) = cleanInput (ψ ∘ toggleFlags) := by
    rw [SubtractionPreparation.rows_correct] at ep
    exact carrySpectator_exact _ _ ep ψ
  have exactQ (ψ : Ket (Data k)) :
      run q (cleanInput ψ) = cleanInput (ψ ∘ toggleFlags ∘ resultMove ∘ toggleFlags) := by
    change run (onSharedData prep s ++ appendWork prep) _ = _
    have finish (φ : Ket (Data k)) :
        run (appendWork (B := B.Wire) prep) (cleanInput φ) =
          cleanInput (φ ∘ toggleFlags) := by
      simpa [onSharedData,appendWork,parallel,run_nil] using
        onSharedData_exact prep ([] : Program (Data k ⊕ B.Wire))
          (fun ψ => ψ ∘ toggleFlags) id prefixExact (fun _ => rfl) φ
    rw [run_append,onSharedData_exact _ _ _ _ prefixExact es,finish]
    rfl
  let T := A.Wire ⊕ B.Wire
  let e := Equiv.sumCongr (regroup k) (Equiv.refl T)
  let a := Equiv.sumAssoc (Words k ⊕ Words k) (Flags k) T
  let out := (q.map (Layer.rename e.toEmbedding)).map (Layer.rename a.toEmbedding)
  refine ⟨⟨Flags k ⊕ T,inferInstance,inferInstance⟩,out,?_,?_,fun ψ => ?_⟩
  · have hd : depth prep = depth p := by
      simp only [prep,carrySpectator,depth,List.length_map]
      exact (parallel_depth p []).trans (max_zero _)
    have ha : depth (appendWork (B := B.Wire) prep) = depth prep := by
      simp only [appendWork,depth,List.length_map]
      exact (parallel_depth prep []).trans (max_zero _)
    have hq : depth q = depth (onSharedData prep s) + depth (appendWork (B := B.Wire) prep) :=
      List.length_append
    rw [onSharedData_depth,ha,hd] at hq
    have ho : depth out = depth q := by simp [out,depth]
    change depth out ≤ _
    rw [ho,hq]
    unfold writeDepth
    omega
  · have termsP := bank_terms (rows k) 3 (by
      intro j
      rcases j with u | (i | i) <;> simp [rows])
    have termsS := bank_terms (resultRows k) (k+2) (by
      intro j
      cases j with
      | inl i => simp [resultRows]
      | inr i =>
        simp only [resultRows,List.length_append,List.length_singleton,List.length_map,
          (CarryLookahead.polynomial_bounds (generateWire k) (propagateWire k) (.inl ()) i.val).1]
        have hi := i.isLt
        omega)
    have ap : Fintype.card A.Wire ≤ Fintype.card (Flags k)*3*(C*8^E) := by
      rw [Fintype.card_sum] at wp
      have m := Nat.mul_le_mul_right (C*8^E) termsP
      change Fintype.card _ + Fintype.card A.Wire ≤ Fintype.card _ + _ * (C*8^E) at wp
      omega
    have bp : Fintype.card B.Wire ≤ Fintype.card (Words k)*(k+2)*(C*(k+7)^E) := by
      rw [Fintype.card_sum] at ws
      have m := Nat.mul_le_mul_right (C*(k+7)^E) termsS
      change Fintype.card _ + Fintype.card B.Wire ≤
        Fintype.card _ + _ * (C*(k+7)^E) at ws
      omega
    change Fintype.card (Flags k ⊕ T) ≤ _
    simp only [T,Flags,Words,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit] at ap bp ⊢
    unfold writeWidth
    simp only [show k+k = 2*k by omega] at ap bp ⊢
    omega
  · have pack (φ : Ket ((Words k ⊕ Words k) ⊕ Flags k)) :
        relabel e (cleanInput (A := T) (relabel (regroup k).symm φ)) = cleanInput φ := by
      change cleanInput (relabel (regroup k) (relabel (regroup k).symm φ)) = _
      apply congrArg cleanInput
      funext x
      apply congrArg φ
      funext j
      simp [Function.comp_def]
    have relabel_input (φ : Ket (Data k)) :
        relabel e (cleanInput (A := T) φ) = cleanInput (relabel (regroup k) φ) := rfl
    change run out (cleanInput ψ) = _
    dsimp only [out]
    rw [← nested_input (A := Flags k) (B := T) ψ,rename_run,
      ← pack (cleanInput ψ),rename_run,exactQ,relabel_input,uncompute,nested_input]

def addDepth : ℕ := 2*writeDepth+21

def addWidth (C E k : ℕ) : ℕ := 4*k+2*writeWidth C E k

/-- Write the sum, swap the registers, and erase the old input by the
subtraction write. The ket action is exact without a phase adjustment. -/
theorem addition_native :
    ∃ C E, ∀ k : ℕ, ∃ (R : Register) (p : Program (Words k ⊕ R.Wire)),
      depth p ≤ addDepth ∧ Fintype.card (Words k ⊕ R.Wire) ≤ addWidth C E k ∧
      ∀ ψ, run p (cleanInput ψ) = cleanInput (ψ ∘ subtraction) := by
  obtain ⟨C,E,H⟩ := subtraction_write
  refine ⟨C,E,fun k => ?_⟩
  obtain ⟨R,p,dp,wp,ep⟩ := H k
  obtain ⟨q,dq,eq⟩ := Subtraction.addition_write_of p ep
  let sw := Reversible.swapRegisters (A := Words k)
  let out := ReversibleWrites.ofWrites q p sw
  refine ⟨⟨Words k ⊕ (R.Wire ⊕ R.Wire),inferInstance,inferInstance⟩,out,?_,?_,fun ψ => ?_⟩
  · change depth out ≤ _
    have d : depth out = depth (onSharedData (q ++ parallel sw ([] : Program R.Wire)) p) := by
      simp [out,ReversibleWrites.ofWrites,depth]
    rw [d,onSharedData_depth]
    have dt : depth (parallel sw ([] : Program R.Wire)) = 3 :=
      (parallel_depth sw []).trans ((max_zero _).trans rfl)
    simp only [depth,List.length_append] at dp dq dt ⊢
    unfold addDepth
    omega
  · change Fintype.card (Words k ⊕ (Words k ⊕ (R.Wire ⊕ R.Wire))) ≤ _
    simp only [Words,Fintype.card_sum,Fintype.card_fin]
    unfold addWidth
    omega
  · exact ReversibleWrites.ofWrites_exact q p sw Subtraction.addition subtraction
      (Subtraction.right_inverse k) (Subtraction.left_inverse k) eq ep
      (fun χ => funext (Reversible.swap_action χ)) ψ

/-- The pullback used by the exact ket theorem sends a computational
basis input to the forward modular sum. -/
theorem addition_basis (a b : BitVec k) :
    NativeBank.basis (encode a b) ∘ subtraction = NativeBank.basis (encode a (a+b)) := by
  funext x
  have inv : subtraction x = encode a b ↔ x = Subtraction.addition (encode a b) :=
    ⟨fun h => (Subtraction.left_inverse k x).symm.trans (congrArg Subtraction.addition h),
      fun h => (congrArg subtraction h).trans (Subtraction.right_inverse k _)⟩
  have he := Subtraction.addition_correct a b
  rw [BitVec.add_comm b a] at he
  simp only [Function.comp_apply,NativeBank.basis,inv,he]
  split <;> simp_all

/-- In-place addition, with bounded-arity gates, constant T-depth and
a logarithmic ordinary-depth bound at polynomial width. -/
theorem addition_ordinary :
    ∃ C E, ∀ k : ℕ, ∃ (R : Register) (p : Program (Words k ⊕ R.Wire)),
      OrdinaryProgram p ∧ tClocks p ≤ addDepth ∧
      depth p ≤ addDepth*(2*Nat.clog 2 (addWidth C E k)+1) ∧
      Fintype.card (Words k ⊕ R.Wire) ≤ addWidth C E k ∧
      ∀ ψ, run p (cleanInput ψ) = cleanInput (ψ ∘ subtraction) := by
  obtain ⟨C,E,H⟩ := addition_native
  refine ⟨C,E,fun k => ?_⟩
  obtain ⟨R,p,d,w,e⟩ := H k
  obtain ⟨q,dq,t,oq,eq⟩ := expand_program p (addWidth C E k)
    (fun _ _ g _ => (Finset.card_le_univ g.support).trans w)
  exact ⟨R,q,oq,t.trans d,dq.trans (Nat.mul_le_mul_right _ d),w,fun ψ => (eq _).trans (e ψ)⟩

/-- Optional final Clifford+T/fanout compression of in-place addition
to the universal manuscript depth. The bound is polynomial in the
word width since `addDepth` is an absolute constant. -/
theorem addition_fanout :
    ∃ C E, ∀ k : ℕ, ∃ (R : Register) (p : Program (Words k ⊕ R.Wire)),
      Clean p (fun ψ => ψ ∘ subtraction) ∧ depth p ≤ Manuscript.depthBound ∧
      Fintype.card (Words k ⊕ R.Wire) ≤ mainPolynomial (addWidth C E k) addDepth *
        (2*addWidth C E k+2)^(mainExponent*(addDepth+1)^2) := by
  obtain ⟨C,E,H⟩ := addition_native
  refine ⟨C,E,fun k => ?_⟩
  obtain ⟨R,p,d,w,e⟩ := H k
  exact CleanCompression.compress_native R p _ _ _ w d e

def incrementDepth : ℕ := 2*(70*Manuscript.depthBound+246)+21

def incrementWidth (C E k : ℕ) : ℕ :=
  2*(k+1)+2*((k+1)*(k+3)*(C*(k+7)^E))

/-- Controlled increment is the carry-lookahead specialization for
adding a single control bit. Its work is cleaned by the inverse write. -/
theorem increment_native :
    ∃ C E, ∀ k : ℕ, ∃ (R : Register) (p : Program (ControlledIncrement.Wire k ⊕ R.Wire)),
      depth p ≤ incrementDepth ∧
      Fintype.card (ControlledIncrement.Wire k ⊕ R.Wire) ≤ incrementWidth C E k ∧
      ∀ ψ, run p (cleanInput ψ) = cleanInput (ψ ∘ ControlledIncrement.backwards) := by
  obtain ⟨C,E,H⟩ := ArithmeticBank.xor_write
  refine ⟨C,E,fun k => ?_⟩
  obtain ⟨R,p,d,w,h⟩ := H (ControlledIncrement.rows k) (k+1) (ControlledIncrement.rows_degree k)
  obtain ⟨q,dq,eq⟩ := ControlledIncrement.inplace_of_write p h
  refine ⟨⟨ControlledIncrement.Wire k ⊕ (R.Wire ⊕ R.Wire),inferInstance,inferInstance⟩,q,?_,?_,eq⟩
  · rw [dq]
    unfold incrementDepth
    omega
  · have tl : (CoherentWrite.polynomial (ControlledIncrement.rows k) CoherentWrite.controls).length ≤
        Fintype.card (ControlledIncrement.Wire k)*(k+3) := by
      apply bank_terms
      intro j
      rcases j with u|i
      · simp [ControlledIncrement.rows]
      · simp [ControlledIncrement.rows]
    have tr := Nat.mul_le_mul_right (C*(k+7)^E) tl
    have wr : Fintype.card R.Wire ≤ Fintype.card (ControlledIncrement.Wire k)*(k+3)*(C*(k+7)^E) := by
      rw [Fintype.card_sum] at w
      change Fintype.card _ + Fintype.card R.Wire ≤
        Fintype.card _ + _ * (C*(k+7)^E) at w
      omega
    change Fintype.card (ControlledIncrement.Wire k ⊕ (ControlledIncrement.Wire k ⊕ (R.Wire ⊕ R.Wire))) ≤ _
    simp only [ControlledIncrement.Wire,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin] at wr ⊢
    unfold incrementWidth
    rw [show 1+k = k+1 by omega] at wr ⊢
    omega

end
end DepthReduction.Exact.Arithmetic

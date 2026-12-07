module

public import DepthReduction.Uniform.ShorCarryLookaheadLocalAction

/-! # Exact arbitrary-ket action of the numbered addition readout -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCarryLookahead

open Circuit NativeBank ShorParityEmit TerminalSource
open Manuscript.Pair (PlaceOut placeEquiv placeProg_eq placeProg_run)
open Exact.VasconcelosWideCircuit (relabel_basis)

noncomputable section

/-- Characterize a placed basis action by its values on the selected
ports and by leaving the complement unchanged. -/
private theorem placed_basis {A B : Type} [DecidableEq A] [DecidableEq B] (e : A ↪ B) (p : Program A)
    (x y : B → Bool) (inner : run p (basis (x ∘ e)) = basis (y ∘ e))
    (outer : ∀ i, i ∉ Set.range e → x i = y i) :
    run (p.map (Layer.rename e)) (basis x) = basis y := by
  classical
  have rejoin (x : B → Bool) :
      relabel (placeEquiv e) (tensor (basis (x ∘ e)) (basis (fun i : PlaceOut e => x i.val))) =
        basis x := by
    rw [← tensor_basis,relabel_basis]
    congr 1
    funext j
    obtain ⟨j,rfl⟩ := (placeEquiv e).surjective j
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    cases j <;> simp
  rw [← placeProg_eq,← rejoin x,placeProg_run,inner]
  have eq : (fun i : PlaceOut e => x i.val) = fun i => y i.val :=
    funext fun i => outer i.val i.property
  rw [eq,rejoin]

def readoutChart (n : ℕ) : (Fin n ⊕ Fin (n*n)) ⊕ Fin n ≃ Fin (readoutWidth n) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv

def readoutWord (n : ℕ) (p : Fin n → Bool) (v : Fin (n*n) → Bool) (o : Fin n → Bool) :
    Fin (readoutWidth n) → Bool :=
  Sum.elim (Sum.elim p v) o ∘ (readoutChart n).symm

theorem readoutWord_prop (n : ℕ) (p v o) (j : Fin n) :
    readoutWord n p v o ⟨j.val, by have := j.isLt; change _ < n+n*n+n; omega⟩ = p j := by
  change readoutWord n p v o (readoutChart n (.inl (.inl j))) = _
  simp [readoutWord]

theorem readoutWord_occurrence (n : ℕ) (p v o) (j : Fin (n*n)) :
    readoutWord n p v o ⟨n+j.val, by have := j.isLt; change _ < n+n*n+n; omega⟩ = v j := by
  change readoutWord n p v o (readoutChart n (.inl (.inr j))) = _
  simp [readoutWord]

theorem readoutWord_output (n : ℕ) (p v o) (j : Fin n) :
    readoutWord n p v o ⟨n+n*n+j.val, by have := j.isLt; change _ < n+n*n+n; omega⟩ = o j := by
  change readoutWord n p v o (readoutChart n (.inr j)) = _
  simp [readoutWord]

private theorem parityWord (n : ℕ) (p v o) :
    readoutWord n p v o ∘ parityPorts n =
      Sum.elim (fun e => Fin.elim0 e) (Sum.elim o v) ∘ (ShorParityEmit.layout 0 n n).symm := by
  funext j
  obtain ⟨i,rfl⟩ := (ShorParityEmit.layout 0 n n).surjective j
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  rcases i with e|(t|r)
  · exact Fin.elim0 e
  · have eq : (parityPorts n (ShorParityEmit.layout 0 n n (.inr (.inl t)))).val =
        n+n*n+t.val := by simp [parityPorts]; omega
    rw [show parityPorts n (ShorParityEmit.layout 0 n n (.inr (.inl t))) =
      ⟨n+n*n+t.val,by have := t.isLt; change _ < n+n*n+n; omega⟩ from Fin.ext eq,
      readoutWord_output]
    rfl
  · have eq : (parityPorts n (ShorParityEmit.layout 0 n n (.inr (.inr r)))).val =
        n+r.val := by simp [parityPorts]
    rw [show parityPorts n (ShorParityEmit.layout 0 n n (.inr (.inr r))) =
      ⟨n+r.val,by have := r.isLt; change _ < n+n*n+n; omega⟩ from Fin.ext eq,
      readoutWord_occurrence]
    rfl

private theorem parityPrefix_basis (n : ℕ) (p : Fin n → Bool) (v : Fin (n*n) → Bool)
    (o : Fin n → Bool) :
    run ((nativeProgram 0 n n).map (Layer.rename (parityPorts n))) (basis (readoutWord n p v o)) =
      basis (readoutWord n p v (fun j => xor (o j) (LinearWriteFast.parityAt (target n n) v j))) := by
  let next := fun j => xor (o j) (LinearWriteFast.parityAt (target n n) v j)
  apply placed_basis
  · rw [parityWord,parityWord]
    let x := Sum.elim (fun e : Fin 0 => Fin.elim0 e) (Sum.elim o v)
    let e := ShorParityEmit.layout 0 n n
    change run (nativeProgram 0 n n) (basis (x ∘ e.symm)) =
      basis (Sum.elim (fun e : Fin 0 => Fin.elim0 e) (Sum.elim next v) ∘ e.symm)
    rw [← relabel_basis,nativeProgram_action]
    let move := fun y : SourceWires 0 n n → Bool =>
      Sum.elim (y ∘ Sum.inl) (LinearWriteFast.faninWord (target n n) (y ∘ Sum.inr))
    have inv : Function.Involutive move := by
      intro y
      funext i
      rcases i with h|i
      · exact Fin.elim0 h
      · change LinearWriteFast.faninWord (target n n)
          (LinearWriteFast.faninWord (target n n) (y ∘ Sum.inr)) i = y (.inr i)
        rw [LinearWriteFast.faninWord_involutive]
        rfl
    have acts : (basis x ∘ move) = basis (move x) := by
      funext y
      have eq : move y = x ↔ y = move x :=
        ⟨fun h => by rw [← h,inv],fun h => by rw [h,inv]⟩
      simp [basis,eq,Function.comp_apply]
    change relabel e (basis x ∘ move) = _
    rw [acts]
    have form : move x = Sum.elim (fun e : Fin 0 => Fin.elim0 e) (Sum.elim next v) := by
      funext i
      rcases i with h|(j|j)
      · exact Fin.elim0 h
      · rfl
      · rfl
    rw [form,relabel_basis]
  · intro j out
    obtain ⟨i,rfl⟩ := (readoutChart n).surjective j
    rcases i with (i|i)|i
    · simp [readoutWord]
    · exfalso
      apply out
      refine ⟨ShorParityEmit.layout 0 n n (.inr (.inr i)),Fin.ext ?_⟩
      simp [parityPorts,readoutChart]
    · exfalso
      apply out
      refine ⟨ShorParityEmit.layout 0 n n (.inr (.inl i)),Fin.ext ?_⟩
      simp [parityPorts,readoutChart,Nat.add_assoc]

private theorem propCopy_basis (n : ℕ) (p : Fin n → Bool) (v : Fin (n*n) → Bool)
    (o : Fin n → Bool) :
    run (propCopyProgram n) (basis (readoutWord n p v o)) =
      basis (readoutWord n p v (fun j => xor (o j) (p j))) := by
  let x := Sum.elim (Sum.elim p v ∘ (finSumFinEquiv : Fin n ⊕ Fin (n*n) ≃ Fin (n+n*n)).symm) o
  have glue (a : Fin n → Bool) :
      readoutWord n p v a =
        Sum.elim (Sum.elim p v ∘ (finSumFinEquiv : Fin n ⊕ Fin (n*n) ≃ Fin (n+n*n)).symm) a ∘
          (finSumFinEquiv : Fin (n+n*n) ⊕ Fin n ≃ Fin (readoutWidth n)).symm := by
    funext j
    obtain ⟨j,rfl⟩ := (readoutChart n).surjective j
    change Sum.elim (Sum.elim p v) a ((readoutChart n).symm ((readoutChart n) j)) =
      Sum.elim (Sum.elim p v ∘ (finSumFinEquiv : Fin n ⊕ Fin (n*n) ≃ Fin (n+n*n)).symm) a
        ((finSumFinEquiv : Fin (n+n*n) ⊕ Fin n ≃ Fin (readoutWidth n)).symm
          (finSumFinEquiv ((Equiv.sumCongr
            (finSumFinEquiv : Fin n ⊕ Fin (n*n) ≃ Fin (n+n*n)) (Equiv.refl (Fin n))) j)))
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    rcases j with j|j
    · simp
    · rfl
  rw [glue,← relabel_basis,propCopyProgram_action]
  have act : basis x ∘ Scatter.copyWord (propCopyOrigin n) = basis (Scatter.copyWord (propCopyOrigin n) x) := by
    funext y
    have eq : Scatter.copyWord (propCopyOrigin n) y = x ↔ y = Scatter.copyWord (propCopyOrigin n) x :=
      ⟨fun h => by rw [← h,Scatter.copy_twice],fun h => by rw [h,Scatter.copy_twice]⟩
    simp [basis,eq,Function.comp_apply]
  change relabel _ (basis x ∘ Scatter.copyWord _) = _
  rw [act,relabel_basis,glue]
  congr 2
  funext j
  rcases j with j|j
  · rfl
  · have e : (finSumFinEquiv : Fin n ⊕ Fin (n*n) ≃ Fin (n+n*n)).symm
        (j.castLE (Nat.le_add_right n (n*n))) = .inl j := by
      apply (finSumFinEquiv : Fin n ⊕ Fin (n*n) ≃ Fin (n+n*n)).injective
      rw [Equiv.apply_symm_apply]
      rfl
    simp [Scatter.copyWord,propCopyOrigin,x,e]

theorem addReadoutProgram_basis (n : ℕ) (p : Fin n → Bool) (v : Fin (n*n) → Bool)
    (o : Fin n → Bool) :
    run (addReadoutProgram n) (basis (readoutWord n p v o)) =
      basis (readoutWord n p v (fun j =>
        xor (xor (o j) (LinearWriteFast.parityAt (target n n) v j)) (p j))) := by
  rw [addReadoutProgram,run_append,parityPrefix_basis,propCopy_basis]

theorem addReadoutProgram_sum_basis (a b : BitVec n) (v : Fin (n*n) → Bool)
    (hv : ∀ j i : Fin n,
      v (finProdFinEquiv (j,i)) = term n
        (fun k => a.getLsbD k.val && b.getLsbD k.val)
        (fun k => xor (a.getLsbD k.val) (b.getLsbD k.val)) (j,i)) (o : Fin n → Bool) :
    run (addReadoutProgram n)
      (basis (readoutWord n (fun k => xor (a.getLsbD k.val) (b.getLsbD k.val)) v o)) =
        basis (readoutWord n (fun k => xor (a.getLsbD k.val) (b.getLsbD k.val)) v
          (fun k => xor (o k) ((a+b).getLsbD k.val))) := by
  rw [addReadoutProgram_basis]
  congr 2
  funext j
  rw [Bool.xor_assoc, Bool.xor_comm (LinearWriteFast.parityAt (target n n) v j),
    readout_sum_bit a b v hv]

/-- The basis permutation of the whole readout, keeping both source
banks unchanged and XORing the sum contribution into the output bank. -/
def addReadoutWord (n : ℕ) (x : Fin (readoutWidth n) → Bool) : Fin (readoutWidth n) → Bool :=
  let p := fun j => x (readoutChart n (.inl (.inl j)))
  let v := fun j => x (readoutChart n (.inl (.inr j)))
  let o := fun j => x (readoutChart n (.inr j))
  readoutWord n p v (fun j => xor (xor (o j) (LinearWriteFast.parityAt (target n n) v j)) (p j))

theorem addReadoutWord_involutive (n : ℕ) : Function.Involutive (addReadoutWord n) := by
  intro x
  funext j
  obtain ⟨j,rfl⟩ := (readoutChart n).surjective j
  simp only [addReadoutWord,readoutWord,Function.comp_apply,Equiv.symm_apply_apply]
  rcases j with (j|j)|j
  · rfl
  · rfl
  · simp only [Sum.elim_inr,Sum.elim_inl]
    cases h₁ : x (readoutChart n (.inl (.inl j))) <;> cases h₂ :
      LinearWriteFast.parityAt (target n n) (fun j => x (readoutChart n (.inl (.inr j)))) j <;> simp

private theorem readout_basis (n : ℕ) (x : Fin (readoutWidth n) → Bool) :
    run (addReadoutProgram n) (basis x) = basis (addReadoutWord n x) := by
  let p := fun j => x (readoutChart n (.inl (.inl j)))
  let v := fun j => x (readoutChart n (.inl (.inr j)))
  let o := fun j => x (readoutChart n (.inr j))
  have chart : readoutWord n p v o = x := by
    funext j
    obtain ⟨j,rfl⟩ := (readoutChart n).surjective j
    simp only [readoutWord,Function.comp_apply,Equiv.symm_apply_apply]
    rcases j with (j|j)|j <;> rfl
  conv_lhs => rw [← chart]
  exact addReadoutProgram_basis n p v o

/-- The actual four-clock readout implements the computed XOR on arbitrary
joint amplitudes and potentially dirty output wires. -/
theorem addReadoutProgram_action (n : ℕ) (ψ : Ket (Fin (readoutWidth n))) :
    run (addReadoutProgram n) ψ = ψ ∘ addReadoutWord n := by
  classical
  have sum : ψ = ∑ x, ψ x • basis x := by
    funext y
    simp [basis,Finset.sum_apply,mul_ite]
  funext y
  change run (addReadoutProgram n) ψ y = ψ (addReadoutWord n y)
  rw [← linearRun_apply]
  conv_lhs => rw [sum,map_sum]
  simp only [Finset.sum_apply,map_smul,linearRun_apply,readout_basis,Pi.smul_apply,smul_eq_mul]
  have commute (x : Fin (readoutWidth n) → Bool) : y = addReadoutWord n x ↔ addReadoutWord n y = x :=
    ⟨fun h => by rw [h,addReadoutWord_involutive],fun h => by rw [← h,addReadoutWord_involutive]⟩
  simp [basis,commute,mul_ite]

end
end DepthReduction.Uniform.ShorCarryLookahead

module

public import DepthReduction.Uniform.ShorCRTEqualityComparisonTreeAction

/-! # Phase-one clean action of the source-emitted CRT comparison -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTEqualityComparisonEmit

open Circuit NativeBank ShorCountingReadout ShorCRTEqualityFlags
open ShorCRTEqualityLeavesEmit (leafClock localWidth)
open ShorResidueSource (residueScatter_basis residuePlaced_basis)
open Exact.VasconcelosWideCircuit (relabel_basis)
open Exact.PlacedReversibleRows
open Exact.DyadicCatalysis
open Manuscript.Pair (placeProg_eq)

set_option backward.isDefEq.respectTransparency false

private theorem cast_run {a b : ℕ} (h : a = b) (p : Program (Fin a)) (ψ : Ket (Fin a)) :
    run (h ▸ p : Program (Fin b)) (relabel (finCongr h) ψ) =
      relabel (finCongr h) (run p ψ) := by
  subst b
  rfl

private theorem typedCopy {n : ℕ} (x : Address n → Bool) (f : Candidate n → Bool)
    (u : RowInput n → Bool) (v : Candidate n → (tree n).Wires → Bool) :
    run (ShorCRTEqualityFlags.copy n) (basis (workState x f u v)) =
      basis (workState x f (fun p => xor (u p) (padded x p.2)) v) := by
  unfold ShorCRTEqualityFlags.copy
  apply residuePlaced_basis
  · rw [residueScatter_basis]
    congr 1
    funext j
    rcases j with i|i
    · rfl
    · by_cases h : i.2.val < n <;>
        simp [Scatter.copyWord,copyOrigin,padded,copyPorts,workState,Function.comp_def,h]
  · intro j off
    rcases j with (i|i)|(i|i)
    · rfl
    · rfl
    · exact (off ⟨.inr i,rfl⟩).elim
    · rfl

private theorem copyClock_basis {n : ℕ} (x : Address n → Bool) (f : Candidate n → Bool)
    (u : RowInput n → Bool) (v : Candidate n → (tree n).Wires → Bool) :
    run (copy n) (basis (numberedState x f u v)) =
      basis (numberedState x f (fun p => xor (u p) (padded x p.2)) v) := by
  rw [← numberedState_relabeled,← numberedState_relabeled]
  change run (width_eq n ▸ ShorCRTEqualityCopyEmit.flatCopy n : Program (Fin (localWidth n)))
    (relabel (finCongr (width_eq n)) (relabel (ShorCRTEqualityCopyEmit.scatterChart n) (basis _))) =
      relabel (finCongr (width_eq n)) (relabel (ShorCRTEqualityCopyEmit.scatterChart n) (basis _))
  rw [cast_run,ShorCRTEqualityCopyEmit.flatCopy_basis,typedCopy]

private theorem flip_basis {w : ℕ} (m u : Fin w → Bool) :
    run (NativePauli.program m (fun _ => false)) (basis u) =
      basis (fun i => xor (u i) (m i)) := by
  rw [NativePauli.exact_action]
  funext v
  have inv (z : Fin w → Bool) : PauliRigidity.shift m (PauliRigidity.shift m z) = z := by
    funext i
    simp [PauliRigidity.shift]
  have e : PauliRigidity.shift m v = u ↔ v = PauliRigidity.shift m u :=
    ⟨fun h => by rw [← h, inv], fun h => by rw [h, inv]⟩
  have q : PauliRigidity.shift m u = fun i => xor (u i) (m i) := rfl
  simp [PauliRigidity.pauli,PauliRigidity.weight,Slots.phase,basis,e,q]

private theorem typedMask {n : ℕ} (x : Address n → Bool) (f : Candidate n → Bool)
    (u : RowInput n → Bool) (v : Candidate n → (tree n).Wires → Bool) :
    run (ShorCRTEqualityFlags.mask n) (basis (workState x f u v)) =
      basis (workState x f (fun p => xor (u p) (pattern p.1 p.2)) v) := by
  unfold ShorCRTEqualityFlags.mask
  apply residuePlaced_basis
  · exact flip_basis _ _
  · intro j off
    rcases j with (i|i)|(i|i)
    · rfl
    · rfl
    · exact (off ⟨finProdFinEquiv i,by
        change Sum.inr (Sum.inl (finProdFinEquiv.symm (finProdFinEquiv i))) = _
        rw [Equiv.symm_apply_apply]⟩).elim
    · rfl

private theorem maskClock_basis {n : ℕ} (x : Address n → Bool) (f : Candidate n → Bool)
    (u : RowInput n → Bool) (v : Candidate n → (tree n).Wires → Bool) :
    run (mask n) (basis (numberedState x f u v)) =
      basis (numberedState x f (fun p => xor (u p) (pattern p.1 p.2)) v) := by
  rw [← numberedState_relabeled,← numberedState_relabeled]
  change run (width_eq n ▸ ShorCRTEqualityMaskEmit.flatMask n : Program (Fin (localWidth n)))
    (relabel (finCongr (width_eq n)) (relabel (ShorCRTEqualityCopyEmit.scatterChart n) (basis _))) =
      relabel (finCongr (width_eq n)) (relabel (ShorCRTEqualityCopyEmit.scatterChart n) (basis _))
  rw [cast_run,ShorCRTEqualityMaskEmit.flatMask,rename_run,typedMask]

private theorem literalPort_eq (n : ℕ) (j : Fin (2^n*(n+1))) :
    literalPorts n j = comparisonChart n (.inr (.inl (finProdFinEquiv.symm j))) := by
  apply Fin.ext
  exact literalPorts_chart n j

private theorem negateClock_basis {n : ℕ} (x : Address n → Bool) (f : Candidate n → Bool)
    (u : RowInput n → Bool) (v : Candidate n → (tree n).Wires → Bool) :
    run (negateProgram n) (basis (numberedState x f u v)) =
      basis (numberedState x f (fun p => !u p) v) := by
  rw [negateProgram,← placeProg_eq]
  apply residuePlaced_basis
  · have restrict (a : RowInput n → Bool) :
        numberedState x f a v ∘ literalPorts n = a ∘ finProdFinEquiv.symm := by
      funext j
      rw [Function.comp_apply,literalPort_eq]
      change workState x f a v ((comparisonChart n).symm (comparisonChart n _)) = _
      rw [Equiv.symm_apply_apply]
      rfl
    rw [restrict,restrict,literals,flip_basis]
    congr 1
  · intro j off
    obtain ⟨j,rfl⟩ := (comparisonChart n).surjective j
    simp only [numberedState, Function.comp_apply, Equiv.symm_apply_apply]
    rcases j with (i|i)|(i|i)
    · rfl
    · rfl
    · exact (off ⟨finProdFinEquiv i,by rw [literalPort_eq, Equiv.symm_apply_apply]⟩).elim
    · rfl

private theorem flag_bits {n : ℕ} (x : Address n → Bool) (r : Candidate n) :
    (decide (∀ j, xor (padded x j) (pattern r j) = false)) = flag x r := by
  unfold flag
  apply Bool.decide_congr
  rw [show (wordValue x).toNat = r.val ↔ wordValue x = BitVec.ofNat n r.val by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt r.isLt]]
  rw [← (wordEquiv n).injective.eq_iff,wordValue,Equiv.apply_symm_apply]
  change (∀ j, xor (padded x j) (pattern r j) = false) ↔ x = (wordEquiv n) (BitVec.ofNat n r.val)
  constructor
  · intro h
    funext k
    have t := h k.castSucc
    have s : k.val<n := k.isLt
    have e : x k = r.val.testBit k.val := by
      simp only [padded,pattern,Fin.val_castSucc,dite_eq_left s,ite_eq_left s] at t
      cases h₁ : x k <;> cases h₂ : r.val.testBit k.val <;> simp_all
    rw [e]
    change r.val.testBit k.val = (BitVec.ofNat n r.val).getLsbD k.val
    simp [k.isLt]
  · intro eq j
    by_cases h : j.val<n
    · have e := congrFun eq ⟨j.val,h⟩
      change x ⟨j.val,h⟩ = (BitVec.ofNat n r.val).getLsbD j.val at e
      rw [BitVec.getLsbD_ofNat] at e
      simp [padded,pattern,h,e]
    · simp [padded,pattern,h]

/-- Phase-one basis action on an address with arbitrary dirty equality flags.
All copied literals and tree workspace return to zero. -/
theorem comparisonProgram_basis {n : ℕ} (x : Address n → Bool) (f : Candidate n → Bool) :
    run (comparisonProgram n) (basis (numberedState x f (fun _ => false) (fun _ _ => false))) =
      basis (numberedState x (fun r => xor (f r) (flag x r)) (fun _ => false) (fun _ _ => false)) := by
  rw [comparisonProgram_eq]
  simp only [run_append]
  rw [copyClock_basis,maskClock_basis,negateClock_basis,leafClock_basis]
  simp only [Bool.false_xor]
  rw [up_basis,rootClock_basis,down_basis,leafClock_basis]
  simp only [Bool.xor_self]
  rw [negateClock_basis,maskClock_basis,copyClock_basis]
  simp only [Bool.not_not, Bool.xor_right_comm, Bool.xor_self]
  congr 2
  · funext r
    rw [AndTree.raised_root,tree_all]
    rw [← flag_bits x r]
    simp
  · funext p
    simp

/-- The parsed single-site comparator has exact action on arbitrary logical
kets in the numbered clean-scratch slice. -/
theorem comparisonProgram_clean {n : ℕ} (ψ : Ket (Data n)) :
    run (comparisonProgram n) (relabel (comparisonChart n) (cleanInput (A := Scratch n) ψ)) =
      relabel (comparisonChart n) (cleanInput (ψ ∘ ShorCRTEqualityFlags.move)) := by
  let e := comparisonChart n
  let p := (comparisonProgram n).map (Layer.rename e.symm.toEmbedding)
  have cancel {A B : Type} (eq : A ≃ B) (φ : Ket A) : relabel eq.symm (relabel eq φ) = φ := by
    funext u
    simp [relabel, Function.comp_def]
  have model (φ : Ket (Wires n)) :
      run p φ = relabel e.symm (run (comparisonProgram n) (relabel e φ)) := by
    have h := rename_run e.symm (comparisonProgram n) (relabel e φ)
    rw [cancel] at h
    exact h
  have act : run p (cleanInput (A := Scratch n) ψ) =
      cleanInput (ψ ∘ ShorCRTEqualityFlags.move) := by
    refine of_basis p (move_involutive n).toPerm (fun b => ?_) ψ
    rw [model,clean_basis,clean_basis]
    have state_eq (q : Data n → Bool) :
        zeroExtend (A := Scratch n) q =
          workState (q ∘ Sum.inl) (q ∘ Sum.inr) (fun _ => false) (fun _ _ => false) := by
      funext j
      rcases j with (i|i)|(i|i) <;> rfl
    rw [state_eq,state_eq,numberedState_relabeled,comparisonProgram_basis,← numberedState_relabeled,cancel]
    rfl
  rw [model] at act
  have lift := congrArg (relabel e) act
  simpa only [show ∀ φ, relabel e (relabel e.symm φ) = φ from
    fun φ => cancel e.symm φ] using lift

/-- The same comparison schedule uncomputes its flags on this slice. -/
theorem comparisonProgram_unprepare {n : ℕ} (ψ : Ket (Data n)) :
    run (comparisonProgram n ++ comparisonProgram n)
        (relabel (comparisonChart n) (cleanInput (A := Scratch n) ψ)) =
      relabel (comparisonChart n) (cleanInput ψ) := by
  rw [run_append, comparisonProgram_clean, comparisonProgram_clean]
  exact congrArg (relabel (comparisonChart n) ∘ cleanInput)
    (funext fun x => congrArg ψ (move_involutive n x))

private theorem cast_depth {a b : ℕ} (h : a = b) (p : Program (Fin a)) :
    depth (h ▸ p : Program (Fin b)) = depth p := by
  subst b
  rfl

/-- The actual parsed comparison clock count, including both cleanup passes. -/
theorem comparisonProgram_depth (n : ℕ) :
    depth (comparisonProgram n) = 20 * height n + 29 := by
  have cp : depth (copy n) = 1 := by
    rw [copy,cast_depth]
    rfl
  have ms : depth (mask n) = 6 := by
    rw [mask,cast_depth]
    simp [ShorCRTEqualityMaskEmit.flatMask, ShorCRTEqualityFlags.mask,
      Manuscript.Pair.placeProg_eq, depth, NativePauli.program]
  have neg : depth (negateProgram n) = 6 := by
    simp [negateProgram, literals, depth, NativePauli.program]
  have lf : depth (leafClock n) = 1 := rfl
  have app {A : Type} [DecidableEq A] (p q : Program A) : depth (p ++ q) = depth p + depth q :=
    List.length_append
  simp only [comparisonProgram_eq,app,cp,ms,neg,lf,ShorCRTEqualityTreeCode.program_depth]
  change 1 + 6 + 6 + 1 + 10 * height n + 1 + 10 * height n + 1 + 6 + 6 + 1 = _
  omega

end DepthReduction.Uniform.ShorCRTEqualityComparisonEmit

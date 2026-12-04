module

public import DepthReduction.RoundWriteKernel
public import DepthReduction.FiniteExit

/-! # Matrix of one full pairing schedule in its finite physical layout -/

@[expose] public section
namespace DepthReduction.Pairing.NamedWriteMatrix
open Slots Bank Circuit TerminalChain CutKernel NativeBank Paper.Composition RoundWriteKernel
noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W]

def seen (cut : ℕ → W → Bool) (n : ℕ) : Finset W := by
  classical
  exact Finset.univ.filter fun w => ∃ k, 0 < k ∧ k ≤ n ∧ cut k w

omit [DecidableEq W] in
private theorem seen_zero (cut : ℕ → W → Bool) : seen cut 0 = ∅ := by
  classical
  ext w; simp [seen]

private theorem clock_walk (cut : ℕ → W → Bool) (unique : ∀ w i j, cut i w → cut j w → i = j)
    (x : W → Bool) (k n : ℕ) :
    run (HiddenCuts.ticks cut (k+1) n) (entries (seen cut k) x) = entries (seen cut (k+n)) x := by
  classical
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    let q := Finset.univ.filter (fun w => cut (k+1) w)
    have disj (w) (h : w ∈ q.toList) : w ∉ seen cut k := by
      have hq : cut (k+1) w := by simpa [q] using h
      intro hs
      obtain ⟨j,_,jle,hj⟩ : ∃ j, 0 < j ∧ j ≤ k ∧ cut j w := by simpa [seen] using hs
      have := unique w (k+1) j hq hj
      omega
    have append : seen cut k ∪ q = seen cut (k+1) := by
      ext w; simp only [seen,q,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro (⟨j,lo,hi,h⟩|h)
        · exact ⟨j,lo,by omega,h⟩
        · exact ⟨k+1,by omega,le_rfl,h⟩
      · rintro ⟨j,lo,hi,h⟩
        by_cases eq : j = k+1
        · exact .inr (eq ▸ h)
        · exact .inl ⟨j,lo,by omega,h⟩
    have step := on_cuts (seen cut k) q.toList (Finset.nodup_toList q) disj (fun _ => 1) x
    simp only [one_mul,Finset.toList_toFinset,append] at step
    change run (HiddenCuts.ticks cut (k+1+1) n) (sweep (q.toList.map Gate.H) (entries (seen cut k) x)) = _
    rw [step,ih]; congr 2; omega

theorem hidden_matrix (cut : ℕ → W → Bool) (unique : ∀ w i j, cut i w → cut j w → i = j)
    (n : ℕ) (x y : W → Bool) :
    run (HiddenCuts.ticks cut 1 n) (basis x) y = entries (seen cut n) x y := by
  classical
  have init : entries (seen cut 0) x = basis x := by
    rw [seen_zero]; funext z
    by_cases h : z = x
    · simp [h,entries,basis]
    · obtain ⟨i,hi⟩ : ∃ i, z i ≠ x i := by simpa [funext_iff] using h
      simp only [basis,ite_eq_right h]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simpa only [init,Nat.zero_add] using congrFun (clock_walk cut unique x 0 n) y

abbrev Reg (s : RoundState) := (s.old.sum s.fresh).Wire
abbrev banks (s : RoundState) := stages s.chain.cut s.chain.banks

def raw (s : RoundState) (v : Reg s → Bool) : Basis := fun w =>
  if h : w ∈ RoundLayout.names s.chain.banks s.chain.cut then v (.inr (.inl ⟨w,h⟩)) else false

private theorem raw_active (s : RoundState) (x : Reg s → Bool) (w : s.advance.chain.Register) :
    raw s x w.val = x (s.layout (.inl w)) := by
  have h : w.val ∈ RoundLayout.names s.chain.banks s.chain.cut := by
    obtain ⟨p,hp,ht⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp w.property)
    obtain ⟨t,ht,hw⟩ := List.mem_flatten.mp ht
    exact (RoundLayout.active s.chain.banks s.chain.cut hp ht hw).property
  unfold raw
  split
  · rfl
  · contradiction

private theorem count (s : RoundState) : s.advance.chain.steps.length = (banks s).length := by
  rw [ActiveChain.steps_length]
  change (rewrite s.chain.cut s.chain.banks).length = _
  rw [← (JointWrites.rewrite_writes s.chain.cut s.chain.banks).1,List.length_map]; rfl

def diagonal (s : RoundState) (x y : Reg s → Bool) :=
  ∏ i : Clock (banks s), phase (eval ((banks s).get i).bank (mixed i.val (raw s x) (raw s y)))

set_option maxHeartbeats 900000 in
/-- All kept spectator qubits, scratch wires, and active wires are included
in this matrix product on the actual named register. -/
theorem matrix (s : RoundState) (x y : Reg s → Bool) :
    execute s.scheduledSteps (basis x) y =
      diagonal s x y * entries (seen s.cutAt (banks s).length) x y := by
  classical
  let bs := banks s
  let n := bs.length
  let a (z : Reg s → Bool) := raw s z ∘ Subtype.val (p := fun w => w ∈ s.advance.chain.wires)
  let b (z : Reg s → Bool) := z ∘ s.layout ∘ Sum.inr
  have back (z : Reg s → Bool) : Sum.elim (a z) (b z) ∘ s.layout.symm = z := by
    funext i; obtain ⟨w,rfl⟩ := s.layout.surjective i
    change Sum.elim (a z) (b z) (s.layout.symm (s.layout w)) = _
    rw [Equiv.symm_apply_apply]; cases w with
    | inl w => exact raw_active s z w
    | inr w => rfl
  have state : relabel s.layout (tensor (basis (a x)) (basis (b x))) = basis x := by
    rw [←tensor_basis]
    funext z
    have eq : z ∘ s.layout = Sum.elim (a x) (b x) ↔ z = x := by
      constructor
      · intro e; rw [←back x,←e]; funext i; simp [Function.comp_def]
      · intro e; subst z; funext i; cases i with
        | inl w => exact (raw_active s x w).symm
        | inr w => rfl
    by_cases h : z = x
    · have hz := eq.mpr h; simp only [relabel,basis,ite_eq_left h,ite_eq_left hz]
    · have hz := mt eq.mp h; simp only [relabel,basis,ite_eq_right h,ite_eq_right hz]
  have eq := physical_matrix s (raw s x) (raw s y) (basis (b x)) (b y)
  let tested (w : Wire) := nextCut ((owner w).bank / 2 + 1) w && decide ((owner w).bank / 2 + 1 ≤ n)
  let hval (w : Wire) : ℂ := if tested w then scale * phase (raw s x w && raw s y w)
    else if raw s y w = raw s x w then 1 else 0
  let factor (polys : List (Poly Wire)) := ∏ w : (⟨Wire,polys,nextCut⟩ : ActiveChain).Register, hval w.val
  have actEq : entries (before bs n) (raw s x ∘ Subtype.val) (raw s y ∘ Subtype.val) =
      ∏ w : s.advance.chain.Register, hval w.val := by
    have t := congrArg factor (JointWrites.rewrite_writes s.chain.cut s.chain.banks).1
    apply Eq.trans _ t
    apply Finset.prod_congr rfl; intro w _
    simp [before,hval,tested]
  change execute _ (relabel _ (tensor (basis (a x)) _)) (Sum.elim (a y) (b y) ∘ _) =
    (diagonal s x y * entries (before bs n) (raw s x ∘ Subtype.val) (raw s y ∘ Subtype.val)) * _ at eq
  rw [state,back,hidden_matrix _ s.hiddenCut_unique,count,actEq] at eq
  rw [eq,mul_assoc]; congr 1
  let S := seen s.cutAt n
  let f (q : Reg s) := if q ∈ S then scale * phase (x q && y q) else if y q = x q then 1 else (0 : ℂ)
  change _ = ∏ q, f q
  rw [←s.layout.prod_comp f,Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro w _
    have hits : s.layout (.inl w) ∈ S ↔ tested w.val := by
      simp only [S,seen,tested,Finset.mem_filter,Finset.mem_univ,true_and,Bool.and_eq_true,decide_eq_true_eq]
      change (∃ k, 0 < k ∧ k ≤ n ∧ nextCut k w.val) ↔ _
      rcases w with ⟨w,hw⟩; cases w <;> simp [nextCut,owner]
    simp only [f,hval,hits,raw_active]
  · apply Finset.prod_congr rfl
    intro w _
    have hits : s.layout (.inr w) ∈ S ↔ w ∈ seen s.hiddenCut n := by
      simp only [S,seen,Finset.mem_filter,Finset.mem_univ,true_and]
      rfl
    simp only [f,hits,b,Function.comp_apply]; rfl
end
end DepthReduction.Pairing.NamedWriteMatrix

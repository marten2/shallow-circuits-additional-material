module

public import DepthReduction.Manuscript.ClassicalConsequences

/-! # The formula-width bound, conditional on Boolean formula balancing -/

@[expose] public section

namespace DepthReduction.Exact.FormulaBarrier

open Circuit NativeBank Manuscript.Classical
open Manuscript.Assembly (ordinaryExponent ordinaryPolynomial mainPolynomial widthConstant)
open Paper.Composition (Register)

noncomputable section

/-- Binary De Morgan formulas, with negation on literals. -/
inductive Formula (I : Type)
  | const (b : Bool)
  | lit (i : I) (negated : Bool)
  | and (left right : Formula I)
  | or (left right : Formula I)

def Formula.size {I : Type} : Formula I → ℕ
  | .const _ | .lit .. => 1
  | .and l r | .or l r => l.size+r.size+1

def Formula.eval {I : Type} (x : I → Bool) : Formula I → Bool
  | .const b => b
  | .lit i s => xor (x i) s
  | .and l r => l.eval x && r.eval x
  | .or l r => l.eval x || r.eval x

/-- The only external input is a uniform Boolean balancing bound.
The padded tree can have (2^d) leaves. The depth bound alone
controls that size, and the constant case covers zero inputs. -/
structure FormulaBalancing where
  factor : ℕ
  balance : ∀ {I : Type} [Fintype I] [DecidableEq I] (f : Formula I),
    (∃ b : Bool, ∀ x, f.eval x = b) ∨
    ∃ (d : ℕ) (t : Tree I d),
      d ≤ factor*Nat.clog 2 (f.size+2) ∧ ∀ x, evalTrees (fun _ : Unit => t) x () = f.eval x

private def restrictTree {I : Type} (P : I → Prop) :
    {d : ℕ} → (t : Tree I d) → (∀ i, P (labels t i)) → Tree {i // P i} d
  | _, .leaf i, h => .leaf ⟨i,h ()⟩
  | _, .branch f l r, h =>
    .branch f (restrictTree P l (fun i => h (.inl i))) (restrictTree P r (fun i => h (.inr i)))

private theorem restrictTree_eval {I : Type} (P : I → Prop) {d : ℕ} (t : Tree I d)
    (h : ∀ i, P (labels t i)) (x : I → Bool) :
    evalTrees (fun _ : Unit => restrictTree P t h) (fun i => x i.1) () =
      evalTrees (fun _ : Unit => t) x () := by
  induction t with
  | leaf => rfl
  | branch f l r ihL ihR =>
    exact congrArg₂ f (ihL (fun i => h (.inl i))) (ihR (fun i => h (.inr i)))

private theorem ordinary_bound (c e d M D : ℕ)
    (hm : M ≤ 3*2^d) (hd : D ≤ 219*d+15) :
    c*((M+1)*(D+1))^8*2^(e*(D+1)^2) ≤ 2^((c+8*221+e*219^2)*(d+1)^2) := by
  have pm : M+1 ≤ 2^(2*(d+1)) := by
    calc
      _ ≤ 4*2^d := by
        have h : 0 < 2^d := Nat.pow_pos (by decide)
        omega
      _ = 2^(d+2) := by rw [pow_add]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have pd : D+1 ≤ 2^(219*(d+1)) := by
    apply (Nat.lt_two_pow_self (n := D+1)).le.trans
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hD : D+1 ≤ 219*(d+1) := by omega
  have hmD : (M+1)*(D+1) ≤ 2^(221*(d+1)) := by
    have q := Nat.mul_le_mul pm pd
    rw [← pow_add,← Nat.add_mul] at q
    exact q
  have hsq : d+1 ≤ (d+1)^2 := by rw [pow_two]; exact Nat.le_mul_self _
  have s1 : c ≤ c*(d+1)^2 :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
  have s2 := Nat.mul_le_mul_left (8*221) hsq
  calc
    _ ≤ 2^c*(2^(221*(d+1)))^8*2^(e*(219*(d+1))^2) :=
      Nat.mul_le_mul (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hmD _))
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left e (Nat.pow_le_pow_left hD _)))
    _ ≤ _ := by
      rw [← pow_mul,← pow_add,← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      rw [mul_pow,Nat.add_mul (c+8*221),Nat.add_mul c,← Nat.mul_assoc e]
      have middle : 221*(d+1)*8 ≤ (8*221)*(d+1)^2 :=
        (show 221*(d+1)*8 = (8*221)*(d+1) by ring).le.trans s2
      exact Nat.add_le_add_right (Nat.add_le_add s1 middle) _

def coreExponent : ℕ := widthConstant+8*221+ordinaryExponent*219^2

/-- Only the image of the leaf labels enters the compression. The
original input coordinates are restored with no extra depth and the
unused wires contribute just their own width. -/
theorem balanced_oracle {I : Type} [Fintype I] [DecidableEq I] {d : ℕ} (t : Tree I d) :
    ∃ (a : Register) (p : Program ((I ⊕ Unit) ⊕ a.Wire)),
      Clean p (· ∘ xorWrite (evalTrees (fun _ : Unit => t))) ∧ depth p ≤ Manuscript.depthBound ∧
      Fintype.card ((I ⊕ Unit) ⊕ a.Wire) ≤ Fintype.card I+2^(coreExponent*(d+1)^2) := by
  classical
  let J := {i : I // i ∈ Set.range (labels t)}
  let j : J ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
  let t' : Tree J d := restrictTree _ t (fun i => ⟨i,rfl⟩)
  have hj : Fintype.card J ≤ 2^d := by
    rw [← leaves_card d]
    exact Fintype.card_le_of_surjective (fun i : Leaves d => (⟨labels t i,⟨i,rfl⟩⟩ : J))
      (fun ⟨i,⟨x,h⟩⟩ => ⟨x,Subtype.ext h⟩)
  obtain ⟨a,p,⟨z,hz,act⟩,dp,wp⟩ := nc_oracle_unrolled (fun _ : Unit => t')
  let M := Fintype.card J+1*(2*2^d)
  let D := 215*d+5+2*(2*Nat.clog 2 (Fintype.card J+1*2^d)+1)
  have bound : Fintype.card ((J ⊕ Unit) ⊕ a.Wire) ≤ 2^(coreExponent*(d+1)^2) := by
    have hM : M ≤ 3*2^d := by dsimp [M]; omega
    have hlog : Nat.clog 2 (Fintype.card J+1*2^d) ≤ d+2 := by
      apply (Nat.clog_le_iff_le_pow (by decide)).2
      rw [pow_add]
      omega
    have hD : D ≤ 219*d+15 := by dsimp [D]; omega
    apply wp.trans
    change ordinaryPolynomial M D*2^(ordinaryExponent*(D+1)^2) ≤ _
    exact ordinary_bound _ _ _ _ _ hM hD
  let j' := j.sumMap (Function.Embedding.refl Unit)
  obtain ⟨q,G,dq,on,off,eq⟩ := place_phased j' p (xorWrite (evalTrees (fun _ : Unit => t'))) z act
  have maps : G = xorWrite (evalTrees (fun _ : Unit => t)) := by
    funext x i
    rcases i with i|u
    · by_cases hi : i ∈ Set.range (labels t)
      · exact congrFun (on x) (.inl ⟨i,hi⟩)
      · exact off x _ (by
          rintro ⟨k,h⟩
          rcases k with k|k
          · have e : k.val = i := Sum.inl.inj h
            exact hi (e ▸ k.2)
          · cases h)
    · have h := congrFun (on x) (.inr u)
      cases u
      change G x (.inr ()) = xor (x (.inr ())) (evalTrees (fun _ : Unit => t')
        (fun i => x (.inl i.1)) ()) at h
      have same : evalTrees (fun _ : Unit => t') (fun i => x (.inl i.1)) () =
          evalTrees (fun _ : Unit => t) (fun i => x (.inl i)) () :=
        restrictTree_eval _ t (fun i => ⟨i,rfl⟩) (fun i => x (.inl i))
      rw [same] at h
      exact h
  refine ⟨a,q,⟨z,hz,fun ψ => by rw [eq,maps]⟩,dq.trans_le dp,?_⟩
  simp only [Fintype.card_sum,Fintype.card_unit] at bound ⊢
  omega


private theorem constant_oracle {I : Type} [Fintype I] [DecidableEq I] (b : Bool) :
    ∃ (a : Register) (p : Program ((I ⊕ Unit) ⊕ a.Wire)),
      Clean p (· ∘ xorWrite (fun _ _ => b)) ∧ depth p ≤ Manuscript.depthBound ∧
      Fintype.card ((I ⊕ Unit) ⊕ a.Wire) ≤ Fintype.card I+1 := by
  let a : Register := ⟨Empty,inferInstance,inferInstance⟩
  let target : (I ⊕ Unit) ⊕ a.Wire := .inl (.inr ())
  let p := if b then serial (xGate target) else []
  refine ⟨a,p,⟨1,by simp,fun ψ => ?_⟩,?_,?_⟩
  · cases b
    · simp only [p,Bool.false_eq_true,ite_false,run_nil,one_smul]
      congr 1
      funext x
      apply congrArg ψ
      funext i
      cases i <;> simp [xorWrite]
    · simp only [p,ite_true,run_serial,one_smul]
      funext x
      rw [xGate_act]
      unfold cleanInput
      have hw : (∀ a : Empty, x (.inr a) = false) := by rintro ⟨⟩
      simp only [hw,Function.comp_apply]
      apply congrArg ψ
      funext i
      cases i with
      | inl i => simp [target,xorWrite,Function.comp_def]
      | inr i => cases i; simp [target,xorWrite,Function.comp_def]
  · have h : depth p ≤ 4 := by cases b <;> simp [p,depth,serial,xGate,zGate]
    exact h.trans (by rw [Manuscript.depthBound_eq]; decide)
  · simp [a,Fintype.card_sum]

/-- Proposition 4.3(1), upper bound. The constant depends only on
the supplied uniform balancing factor. In total width the original
input size appears additively. -/
theorem formula_oracle (bal : FormulaBalancing) :
    ∃ C : ℕ, ∀ {I : Type} [Fintype I] [DecidableEq I] (f : Formula I),
      ∃ (a : Register) (p : Program ((I ⊕ Unit) ⊕ a.Wire)),
        Clean p (· ∘ xorWrite (fun x _ => f.eval x)) ∧ depth p ≤ Manuscript.depthBound ∧
        Fintype.card ((I ⊕ Unit) ⊕ a.Wire) ≤
          Fintype.card I+2^(C*(Nat.clog 2 (f.size+2)+1)^2) := by
  let C := coreExponent*(bal.factor+1)^2
  refine ⟨C,fun {I} _ _ f => ?_⟩
  rcases bal.balance f with ⟨b,hb⟩ | ⟨d,t,hd,act⟩
  · obtain ⟨a,p,cl,dep,w⟩ := constant_oracle (I := I) b
    have eq : (fun x (_ : Unit) => f.eval x) = fun _ _ => b := funext fun x => funext fun _ => hb x
    exact ⟨a,p,eq.symm ▸ cl,dep,w.trans
      (Nat.add_le_add_left (Nat.pow_pos (by decide : 0 < 2)) _)⟩
  · obtain ⟨a,p,cl,dep,w⟩ := balanced_oracle t
    have eq : evalTrees (fun _ : Unit => t) = fun x _ => f.eval x :=
      funext fun x => funext fun u => by cases u; exact act x
    refine ⟨a,p,eq ▸ cl,dep,w.trans (Nat.add_le_add_left ?_ _)⟩
    apply Nat.pow_le_pow_right (by decide)
    have h : d+1 ≤ (bal.factor+1)*(Nat.clog 2 (f.size+2)+1) := by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
      omega
    exact (Nat.mul_le_mul_left coreExponent (Nat.pow_le_pow_left h 2)).trans_eq
      (by rw [mul_pow,← Nat.mul_assoc])


private theorem polynomial_size_bound (n L k C : ℕ) (size : L ≤ (n+2)^k) :
    n+2^(C*(Nat.clog 2 (L+2)+1)^2) ≤
      2^((C*(k+3)^2+2)*(Nat.clog 2 (n+2)+1)^2) := by
  let d := Nat.clog 2 (n+2)
  let B := d+1
  have two : 2 ≤ n+2 := by omega
  have hp : n+2 ≤ 2^d := (Nat.clog_le_iff_le_pow (by decide)).1 le_rfl
  have size' : L+2 ≤ (n+2)^(k+2) := by
    have pos : 0 < (n+2)^k := by positivity
    have four : 4 ≤ (n+2)^2 := Nat.pow_le_pow_left two 2
    rw [pow_add]
    exact (show L+2 ≤ (n+2)^k*4 by omega).trans (Nat.mul_le_mul_left _ four)
  have hlog : Nat.clog 2 (L+2) ≤ (k+2)*d := by
    apply (Nat.clog_le_iff_le_pow (by decide)).2
    rw [Nat.mul_comm (k+2),pow_mul]
    exact size'.trans (Nat.pow_le_pow_left hp _)
  have hB : Nat.clog 2 (L+2)+1 ≤ (k+3)*B := by
    change _ ≤ (k+3)*(d+1)
    rw [Nat.mul_add,Nat.add_mul (k+2) 1,Nat.one_mul,Nat.mul_one]
    omega
  let K := C*(k+3)^2
  have hle : C*(Nat.clog 2 (L+2)+1)^2 ≤ K*B^2 :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB 2)).trans_eq (by rw [mul_pow,← Nat.mul_assoc])
  have dsmall : d ≤ (K+1)*B^2 := by
    have p : d ≤ B^2 := (Nat.le_succ _).trans (by rw [pow_two]; exact Nat.le_mul_self _)
    exact p.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have p1 : n ≤ 2^((K+1)*B^2) := by
    exact (Nat.le_add_right n 2).trans (hp.trans (Nat.pow_le_pow_right (by decide) dsmall))
  have p2 : 2^(C*(Nat.clog 2 (L+2)+1)^2) ≤ 2^((K+1)*B^2) :=
    Nat.pow_le_pow_right (by decide) (hle.trans (Nat.mul_le_mul_right _ (Nat.le_succ K)))
  calc
    _ ≤ 2^((K+1)*B^2)+2^((K+1)*B^2) := Nat.add_le_add p1 p2
    _ = 2^((K+1)*B^2+1) := by rw [pow_succ (2 : ℕ) ((K+1)*B^2),Nat.mul_two]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      change (K+1)*B^2+1 ≤ (K+2)*B^2
      rw [show K+2 = (K+1)+1 by omega,Nat.add_mul (K+1) 1,Nat.one_mul]
      exact Nat.add_le_add_left (Nat.pow_pos (Nat.succ_pos _)) _

/-- Proposition 4.3(1), the family implication. The premise states
the oracle-width lower bound for arbitrarily large input sizes.
The conclusion rules out every eventual polynomial formula-size
bound, allowing a different formula at each input size. -/
theorem superpolynomial_formula_lower_bound (bal : FormulaBalancing)
    (f : ∀ n : ℕ, (Fin n → Bool) → Bool)
    (wide : ∀ C n₀ : ℕ, ∃ n ≥ n₀, ∀ (a : Register) (p : Program ((Fin n ⊕ Unit) ⊕ a.Wire)),
      Clean p (· ∘ xorWrite (fun x _ => f n x)) → depth p ≤ Manuscript.depthBound →
      2^(C*(Nat.clog 2 (n+2)+1)^2) < Fintype.card ((Fin n ⊕ Unit) ⊕ a.Wire)) :
    ∀ k n₀ : ℕ, ∃ n ≥ n₀, ∀ g : Formula (Fin n), (∀ x, g.eval x = f n x) → (n+2)^k < g.size := by
  obtain ⟨C,build⟩ := formula_oracle bal
  intro k n₀
  obtain ⟨n,hn,big⟩ := wide (C*(k+3)^2+2) n₀
  refine ⟨n,hn,fun g eq => ?_⟩
  apply lt_of_not_ge
  intro size
  obtain ⟨a,p,cl,dep,w⟩ := build g
  have hg : (fun x (_ : Unit) => g.eval x) = fun x _ => f n x :=
    funext fun x => funext fun _ => eq x
  have tooSmall := w.trans (by simpa only [Fintype.card_fin] using polynomial_size_bound n g.size k C size)
  exact (not_lt_of_ge tooSmall) (big a p (hg ▸ cl) dep)

end

end DepthReduction.Exact.FormulaBarrier

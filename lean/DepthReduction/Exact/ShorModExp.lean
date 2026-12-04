module

public import DepthReduction.Exact.ThresholdEval
public import DepthReduction.Exact.PhaseGradientPreparation
public import DepthReduction.Exact.CatalyticQFTSector

/-! # Exact modular exponentiation from a Boolean modular-product network -/

@[expose] public section

namespace DepthReduction.Exact.ShorModExp

open Circuit ThresholdLayer DyadicCatalysis
open Paper.Composition (Register)

noncomputable section

/-- Select either the precomputed square or 1 at each exponent bit. -/
def selectedProduct {r : ℕ} (a : Fin r → ℕ) (x : Fin r → Bool) : ℕ :=
  ∏ i, if x i then a i else 1

def modularBits (n N v : ℕ) (j : Fin n) : Bool := (v % N).testBit j.val

theorem selected_squares (r a N : ℕ) (x : Fin r → Bool) :
    selectedProduct (fun j => a^(2^j.val) % N) x % N = a^(wordValue x).toNat % N := by
  have value : (wordValue x).toNat = ∑ j : Fin r, if x j then 2^j.val else 0 := by
    rw [PhaseGradientBlock.bitvec_toNat_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [show (wordValue x).getLsbD j.val = x j from
      congrFun ((wordEquiv r).apply_symm_apply x) j]
  have congruent (s : Finset (Fin r)) :
      (∏ j ∈ s, if x j then a^(2^j.val) % N else 1) ≡
      (∏ j ∈ s, a^(if x j then 2^j.val else 0)) [MOD N] := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (Nat.ModEq.refl (n := N) (a := 1))
    | insert j s hj ih =>
      rw [Finset.prod_insert hj,Finset.prod_insert hj]
      apply Nat.ModEq.mul _ ih
      cases h : x j
      · exact Nat.ModEq.refl _
      · simpa only [h,ite_true] using (Nat.mod_modEq (a^(2^j.val)) N)
  have last := congruent Finset.univ
  rw [Finset.prod_pow_eq_pow_sum,← value] at last
  exact last

/-- The arithmetic hypothesis concerns Boolean threshold networks only.
The width and fan-in exponent and the depth are independent of all
factor values. A factor slot contains a constant residue or 1. Inputs
and output bits occupy initial segments of the padded network word. -/
structure ModularProductNetworks where
  layerBound : ℕ
  resourceExponent : ℕ
  realizes : ∀ (r n N : ℕ) (a : Fin r → ℕ), 2 ≤ N → N ≤ 2^n → (∀ j, a j < N) →
    ∃ (m fan : ℕ) (_hr : r ≤ m) (hn : n ≤ m) (p : List (Layer (Fin m) (Fin m))),
      m ≤ (r+n+4)^resourceExponent ∧ fan ≤ (r+n+4)^resourceExponent ∧
      p.length ≤ layerBound ∧ (∀ l ∈ p, ∀ o, l.arity o ≤ fan) ∧
      ∀ (x : Fin r → Bool) (j : Fin n),
        evaluate p (fun i => if h : i.val < r then x ⟨i.val,h⟩ else false) (Fin.castLE hn j) =
          modularBits n N (selectedProduct a x) j

private def inputPad (r m : ℕ) : Layer (Fin r) (Fin m) where
  arity i := if i.val < r then 1 else 0
  source i j := if h : i.val < r then ⟨i.val,h⟩ else Fin.elim0 (Fin.cast (ite_eq_right h) j)
  cutoff _ := 1
  negate _ := false

private theorem inputPad_value (r m : ℕ) (x : Fin r → Bool) (i : Fin m) :
    (inputPad r m).value x i = if h : i.val < r then x ⟨i.val,h⟩ else false := by
  classical
  by_cases h : i.val < r
  · have word :
        (x ∘ (inputPad r m).source i) = fun _ => x ⟨i.val,h⟩ := by
      funext j
      simp [Function.comp_def,inputPad,h]
    have e : (inputPad r m).arity i = 1 := ite_eq_left h
    have w : WeightProbe.weight (x ∘ (inputPad r m).source i) = (x ⟨i.val,h⟩).toNat := by
      rw [word,WeightProbe.weight,Finset.sum_const,Finset.card_univ,Fintype.card_fin,e,one_nsmul]
    unfold Layer.value
    rw [w,dite_eq_left h]
    cases x ⟨i.val,h⟩ <;> simp [inputPad]
  · have e : (inputPad r m).arity i = 0 := ite_eq_right h
    have hz : WeightProbe.weight (x ∘ (inputPad r m).source i) = 0 := by
      unfold WeightProbe.weight
      apply Finset.sum_eq_zero
      intro j _
      exact Fin.elim0 (Fin.cast e j)
    unfold Layer.value
    rw [hz,dite_eq_right h]
    rfl

private def outputRead {n m : ℕ} (h : n ≤ m) : Layer (Fin m) (Fin n) :=
  ⟨fun _ => 1, fun j _ => Fin.castLE h j, fun _ => 1, fun _ => false⟩

private theorem outputRead_value {n m : ℕ} (h : n ≤ m) (x : Fin m → Bool) (j : Fin n) :
    (outputRead h).value x j = x (Fin.castLE h j) := by
  change xor false (decide (1 ≤ ∑ _ : Fin 1, (x (Fin.castLE h j)).toNat)) = x (Fin.castLE h j)
  cases x (Fin.castLE h j) <;> simp

def modExpBits {r : ℕ} (n N a : ℕ) (x : Fin r → Bool) (j : Fin n) : Bool :=
  modularBits n N (a^(wordValue x).toNat) j

/-- Catalyst-free, exact modular exponentiation into a binary XOR target.
This native intermediate has constant depth and polynomial width. -/
theorem native_mod_exp (H : ModularProductNetworks) :
    ∃ D C E : ℕ, ∀ r n N a : ℕ, 2 ≤ N → N ≤ 2^n →
      ∃ (R : Register) (p : Program ((Fin r ⊕ Fin n) ⊕ R.Wire)),
        Clean p (· ∘ writeMove (modExpBits n N a)) ∧ depth p ≤ D ∧
        Fintype.card ((Fin r ⊕ Fin n) ⊕ R.Wire) ≤ C*(r+n+4)^E := by
  obtain ⟨C,E,B⟩ := parallel_threshold
  obtain ⟨A,F,G⟩ := exact_tc0_eval H.layerBound
  let d := 35*Manuscript.depthBound+119
  let c := C*6^E
  let K := H.resourceExponent+1
  refine ⟨5*d+2*Manuscript.depthBound,5+2*c+A*8^F,K*(F+1),?_⟩
  intro r n N a hp hn
  obtain ⟨m,fan,hr,hnm,net,hm,hfan,len,arity,sem⟩ :=
    H.realizes r n N (fun j => a^(2^j.val)%N) hp hn (fun _ => Nat.mod_lt _ (by omega))
  let p := inputPad r m
  let q := outputRead hnm
  obtain ⟨R,p',dp,wp,ep⟩ := B p 1 (fun i => by simp [p,inputPad]; split <;> decide)
  obtain ⟨S,mid,dm,wm,⟨z,hz,em⟩⟩ := G m fan net len arity
  obtain ⟨T,q',dq,wq,eq⟩ := B q 1 (fun _ => le_rfl)
  obtain ⟨V,u,du,wu,eu⟩ := compose_write_phased R S p' mid p.value (evaluate net)
    1 z (fun ψ => by rw [one_smul]; exact ep ψ) em
  obtain ⟨W,v,dv,wv,ev⟩ := compose_write_phased V T u q' ((evaluate net) ∘ p.value) q.value
    (1*z*1) 1 eu (fun ψ => by rw [one_smul]; exact eq ψ)
  have action : q.value ∘ evaluate net ∘ p.value = modExpBits n N a := by
    funext x j
    rw [Function.comp_apply,outputRead_value]
    have pad : p.value x = fun i => if h : i.val < r then x ⟨i.val,h⟩ else false :=
      funext (inputPad_value r m x)
    rw [Function.comp_apply,pad,sem]
    exact congrArg (·.testBit j.val) (selected_squares r a N x)
  refine ⟨W,v,⟨(1*z*1)*1*(1*z*1),by simp [hz],fun ψ => by
    rw [ev,show q.value ∘ (evaluate net ∘ p.value) = _ from action]⟩,?_,?_⟩
  · rw [dv,du]
    change depth p' ≤ d at dp
    change depth q' ≤ d at dq
    omega
  · let U := (r+n+4)^K
    have pos : 1 ≤ U := Nat.pow_pos (by omega)
    have base : r+n+4 ≤ U := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < r+n+4) (Nat.succ_pos H.resourceExponent)
    have mU : m ≤ U := hm.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
    have fanU : fan ≤ U := hfan.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
    have rU : r ≤ U := (by omega : r ≤ r+n+4).trans base
    have nU : n ≤ U := (by omega : n ≤ r+n+4).trans base
    have Rp : Fintype.card R.Wire ≤ (1+c)*U := by
      simp only [Fintype.card_sum,Fintype.card_fin] at wp
      change r+m+Fintype.card R.Wire ≤ r+m*c at wp
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm c]
      have rw : Fintype.card R.Wire ≤ r+m*c := (Nat.le_add_left _ _).trans wp
      exact rw.trans (Nat.add_le_add rU (Nat.mul_le_mul_right _ mU))
    have Tq : Fintype.card T.Wire ≤ (1+c)*U := by
      simp only [Fintype.card_sum,Fintype.card_fin] at wq
      have rw : Fintype.card T.Wire ≤ m+n*c := (Nat.le_add_left _ _).trans wq
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm c]
      exact rw.trans (Nat.add_le_add mU (Nat.mul_le_mul_right _ nU))
    have Sm : Fintype.card S.Wire ≤ (A*8^F)*U^F := by
      have hcap : m+fan+6 ≤ 8*U := by omega
      simp only [Fintype.card_sum,Fintype.card_fin] at wm
      exact ((Nat.le_add_left _ _).trans wm).trans
        ((Nat.mul_le_mul_left A (Nat.pow_le_pow_left hcap _)).trans_eq (by rw [mul_pow,Nat.mul_assoc]))
    have Umono : U ≤ U^(F+1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right pos (by omega : 1 ≤ F+1)
    have Fmono : U^F ≤ U^(F+1) := Nat.pow_le_pow_right pos (Nat.le_succ _)
    have logical : r+n ≤ U^(F+1) := (by omega : r+n ≤ U).trans Umono
    simp only [Fintype.card_sum,Fintype.card_fin,wv,wu]
    change (r+n)+((m+(m+Fintype.card R.Wire+Fintype.card S.Wire))+Fintype.card T.Wire) ≤ _
    calc
      _ ≤ U^(F+1)+U^(F+1)+(U^(F+1)+(1+c)*U^(F+1)+(A*8^F)*U^(F+1))+(1+c)*U^(F+1) := by
        have m' := mU.trans Umono
        have r' := Rp.trans (Nat.mul_le_mul_left _ Umono)
        have s' := Sm.trans (Nat.mul_le_mul_left _ Fmono)
        have t' := Tq.trans (Nat.mul_le_mul_left _ Umono)
        omega
      _ = _ := by dsimp only [U]; rw [← pow_mul]; ring

/-- Expand fanout while retaining the original register layout and
counting native T-containing clocks separately. -/
theorem logarithmic_expansion {W : Type} [Fintype W] [DecidableEq W]
    (p : Program W) (D C E s : ℕ) (dp : depth p ≤ D)
    (wp : Fintype.card W ≤ C*(s+4)^E) :
    ∃ q : Program W, FanoutExpansion.OrdinaryProgram q ∧
      FanoutExpansion.tClocks q ≤ D ∧
      depth q ≤ (D*(2*(Nat.clog 2 C+E)+1))*Nat.clog 2 (s+4) ∧ ∀ ψ, run q ψ = run p ψ := by
  let w := Fintype.card W
  obtain ⟨q,d,t,ord,eq⟩ := FanoutExpansion.expand_program p w (fun l hl g hg => Finset.card_le_univ _)
  let L := Nat.clog 2 (s+4)
  have Lpos : 1 ≤ L := (Nat.lt_clog_iff_pow_lt (by decide)).2 (by omega)
  have cap : Nat.clog 2 w ≤ Nat.clog 2 C+E*L := by
    apply (Nat.clog_le_iff_le_pow (by decide)).2
    rw [pow_add,Nat.mul_comm E L,pow_mul]
    exact wp.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) C)
      (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _))
  refine ⟨q,ord,t.trans dp,?_,eq⟩
  have times : 2*Nat.clog 2 w+1 ≤ (2*(Nat.clog 2 C+E)+1)*L := by
    have c := Nat.mul_le_mul_left (Nat.clog 2 C) Lpos
    rw [Nat.mul_one] at c
    have hclog : Nat.clog 2 w ≤ (Nat.clog 2 C+E)*L := by
      rw [Nat.add_mul]
      exact cap.trans (Nat.add_le_add_right c _)
    calc
      _ ≤ 2*((Nat.clog 2 C+E)*L)+L := Nat.add_le_add (Nat.mul_le_mul_left _ hclog) Lpos
      _ = _ := by ring
  exact (d.trans (Nat.mul_le_mul dp times)).trans_eq (Nat.mul_assoc _ _ _).symm

/-- Catalyst-free ordinary modular exponentiation, with constant
T-depth and logarithmic depth. -/
theorem exact_mod_exp (H : ModularProductNetworks) :
    ∃ D K C E : ℕ, ∀ r n N a : ℕ, 2 ≤ N → N ≤ 2^n →
      ∃ (R : Register) (p : Program ((Fin r ⊕ Fin n) ⊕ R.Wire)),
        FanoutExpansion.OrdinaryProgram p ∧ Clean p (· ∘ writeMove (modExpBits n N a)) ∧
        FanoutExpansion.tClocks p ≤ D ∧ depth p ≤ K*Nat.clog 2 (r+n+4) ∧
        Fintype.card ((Fin r ⊕ Fin n) ⊕ R.Wire) ≤ C*(r+n+4)^E := by
  obtain ⟨D,C,E,h⟩ := native_mod_exp H
  refine ⟨D,D*(2*(Nat.clog 2 C+E)+1),C,E,?_⟩
  intro r n N a hp hn
  obtain ⟨R,p,⟨z,hz,act⟩,dp,wp⟩ := h r n N a hp hn
  obtain ⟨q,ord,t,d,eq⟩ := logarithmic_expansion p D C E (r+n) dp wp
  exact ⟨R,q,ord,⟨z,hz,fun ψ => (eq _).trans (act ψ)⟩,t,d,wp⟩

end
end DepthReduction.Exact.ShorModExp

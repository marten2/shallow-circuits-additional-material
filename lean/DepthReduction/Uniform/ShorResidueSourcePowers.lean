module

public import DepthReduction.Uniform.ShorResidueWeights

/-! # Bounded searches among powers modulo a short CRT modulus -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open CircuitCode SerializedScan
open DepthReduction.Exact.ShorModExp

/-- Keep the latest matching exponent plus one, leaving zero for no
match. The exponent and power counters advance in lockstep. -/
def powerMatchStep : Code 7 :=
  .seq (.branch (.arith .sub (.reg 5) (.reg 2)) .skip
    (.branch (.arith .sub (.reg 2) (.reg 5)) .skip
      (.set 6 (.arith .add (.reg 4) (.const 1)))))
    (.seq (bump 4) (.set 5 (.arith .mod (.arith .mul (.reg 5) (.reg 1)) (.reg 3))))

private theorem powerMatchStep_run {cap : ℕ} (input : Input) (pos g a q j : ℕ)
    (qpos : 0 < q) (sq : q*q ≤ cap) (small : q < cap)
    (large : 1 < cap) (fit : j+1 < cap) (gsmall : g < q)
    (s : Fin 7 → Fin cap) (gen : (s 1).val = g) (target : (s 2).val = a)
    (modulus : (s 3).val = q) (idx : (s 4).val = j) (power : (s 5).val = g^j%q) :
    let t := powerMatchStep.run (by omega : 0 < cap) input pos s
    t 1 = s 1 ∧ t 2 = s 2 ∧ t 3 = s 3 ∧ (t 4).val = j+1 ∧
      (t 5).val = g^(j+1)%q ∧ (t 6).val = if g^j%q = a then j+1 else (s 6).val := by
  have sub₁ : g^j%q-a < cap := (Nat.sub_le ..).trans_lt ((Nat.mod_lt _ qpos).trans small)
  have aBound : a < cap := target ▸ (s 2).isLt
  have sub₂ : a-g^j%q < cap := (Nat.sub_le ..).trans_lt aBound
  have prod : (g^j%q)*g < cap :=
    (Nat.mul_lt_mul_of_lt_of_le (Nat.mod_lt _ qpos) gsmall.le qpos).trans_le sq
  have nextEq : ((g^j%q)*g)%q = g^(j+1)%q := by
    rw [pow_succ]
    exact (Nat.mod_modEq (g^j) q).mul Nat.ModEq.rfl
  have next : g^(j+1)%q < cap := (Nat.mod_lt _ qpos).trans small
  by_cases h₁ : g^j%q-a = 0
  · by_cases h₂ : a-g^j%q = 0
    · have z : g^j%q = a := by omega
      simp [powerMatchStep,bump,Code.run,Expr.eval,Arith.eval,gen,target,modulus,idx,power,
        Nat.mod_eq_of_lt large,Nat.mod_eq_of_lt fit,z]
      rw [← z,Nat.mod_eq_of_lt prod,nextEq,Nat.mod_eq_of_lt next]
    · have z : g^j%q ≠ a := by omega
      simp [powerMatchStep,bump,Code.run,Expr.eval,Arith.eval,gen,target,modulus,idx,power,
        Nat.mod_eq_of_lt sub₂,Nat.mod_eq_of_lt prod,
        Nat.mod_eq_of_lt large,Nat.mod_eq_of_lt fit,h₁,h₂,nextEq,Nat.mod_eq_of_lt next,z]
  · have z : g^j%q ≠ a := by omega
    simp [powerMatchStep,bump,Code.run,Expr.eval,Arith.eval,gen,target,modulus,idx,power,
      Nat.mod_eq_of_lt sub₁,Nat.mod_eq_of_lt prod,
      Nat.mod_eq_of_lt large,Nat.mod_eq_of_lt fit,h₁,nextEq,Nat.mod_eq_of_lt next,z]

/-- Search precisely the interval of exponents from start inclusive to
start plus len exclusive. The last register encodes a match plus one. -/
theorem powerMatchLoop_run {cap : ℕ} (input : Input) (pos g a q start len : ℕ)
    (qpos : 0 < q) (sq : q*q ≤ cap) (small : q < cap)
    (large : 1 < cap) (fit : start+len < cap) (gsmall : g < q)
    (s : Fin 7 → Fin cap) (gen : (s 1).val = g) (target : (s 2).val = a)
    (modulus : (s 3).val = q) (idx : (s 4).val = start)
    (power : (s 5).val = g^start%q) (init : (s 6).val = 0) :
    let t := (powerMatchStep.run (by omega : 0 < cap) input pos)^[len] s
    ((t 6).val = 0 ↔ ¬ ∃ j, start ≤ j ∧ j < start+len ∧ g^j%q = a) ∧
      ((t 6).val ≠ 0 → start ≤ (t 6).val-1 ∧ (t 6).val-1 < start+len ∧
        g^((t 6).val-1)%q = a) := by
  let f := powerMatchStep.run (by omega : 0 < cap) input pos
  have loop : ∀ k ≤ len, let t := f^[k] s
      (t 1).val = g ∧ (t 2).val = a ∧ (t 3).val = q ∧
      (t 4).val = start+k ∧ (t 5).val = g^(start+k)%q ∧
      ((t 6).val = 0 ↔ ¬ ∃ j, start ≤ j ∧ j < start+k ∧ g^j%q = a) ∧
      ((t 6).val ≠ 0 → start ≤ (t 6).val-1 ∧ (t 6).val-1 < start+k ∧
        g^((t 6).val-1)%q = a) := by
    intro k
    induction k with
    | zero => intro _; simp [gen,target,modulus,idx,power,init]; omega
    | succ k ih =>
      intro hk
      let t := f^[k] s
      obtain ⟨h1,h2,h3,h4,h5,empty,matched⟩ := ih (by omega)
      obtain ⟨u1,u2,u3,u4,u5,u6⟩ := powerMatchStep_run input pos g a q (start+k)
        qpos sq small large (by omega) gsmall t h1 h2 h3 h4 h5
      rw [Function.iterate_succ_apply']
      change (f t 1).val = g ∧ _
      refine ⟨(congrArg Fin.val u1).trans h1,(congrArg Fin.val u2).trans h2,
        (congrArg Fin.val u3).trans h3,u4,u5,?_⟩
      change (f t 6).val = _ at u6
      rw [u6]
      by_cases hit : g^(start+k)%q = a
      · simp only [hit,ite_true,Nat.add_sub_cancel]
        refine ⟨?_,fun _ => ⟨by omega,by omega,True.intro⟩⟩
        have found : ∃ j, start ≤ j ∧ j < start+(k+1) ∧ g^j%q = a :=
          ⟨start+k,by omega,by omega,hit⟩
        simp [found]
      · simp only [hit,ite_false]
        refine ⟨?_,fun h => ?_⟩
        · rw [empty]
          apply not_congr
          constructor
          · rintro ⟨j,j₁,j₂,j₃⟩
            exact ⟨j,j₁,by omega,j₃⟩
          · rintro ⟨j,j₁,j₂,j₃⟩
            have ne : j ≠ start + k := fun z => hit (z ▸ j₃)
            exact ⟨j,j₁,by omega,j₃⟩
        · obtain ⟨l,r,v⟩ := matched h
          exact ⟨l,r.trans_le (Nat.le_succ _),v⟩
  exact (loop len le_rfl).2.2.2.2.2

/-- The input is a record containing the base, target residue and
modulus in unary. Only these bounded fields are stored. -/
def powerMatchTape (g a q : ℕ) : Input :=
  Input.ofList (putNat g ++ putNat a ++ putNat q)

def powerMatchHeader : Code 7 :=
  .seq (unary 0 1) (.seq (unary 0 2) (unary 0 3))

theorem powerMatchHeader_run {cap : ℕ} (g a q pos : ℕ) (hcap : 1 < cap)
    (fit : (powerMatchTape g a q).length < cap)
    (s : Fin 7 → Fin cap) (start : (s 0).val = 0) :
    let t := powerMatchHeader.run (by omega : 0 < cap) (powerMatchTape g a q) pos s
    (t 1).val = g ∧ (t 2).val = a ∧ (t 3).val = q ∧
      ∀ i, 3 < i.val → t i = s i := by
  let input := powerMatchTape g a q
  let u := (unary 0 1).run (by omega : 0 < cap) input pos s
  let v := (unary 0 2).run (by omega : 0 < cap) input pos u
  obtain ⟨u0,u1,uf⟩ := unary_correct input pos hcap s 0 1 (by decide) []
    (putNat a ++ putNat q) g (by simp [input,powerMatchTape,List.append_assoc]) fit start
  obtain ⟨v0,v2,vf⟩ := unary_correct input pos hcap u 0 2 (by decide) (putNat g)
    (putNat q) a (by simp [input,powerMatchTape,List.append_assoc]) fit
    (by simpa only [List.length_nil,Nat.zero_add] using u0)
  obtain ⟨_,w3,wf⟩ := unary_correct input pos hcap v 0 3 (by decide) (putNat g ++ putNat a)
    [] q (by simp [input,powerMatchTape]) fit (by simpa only [List.length_append] using v0)
  change (((unary 0 3).run _ input pos v) 1).val = g ∧
    (((unary 0 3).run _ input pos v) 2).val = a ∧
    (((unary 0 3).run _ input pos v) 3).val = q ∧ _
  have v1 : v 1 = u 1 := vf 1 (by decide) (by decide)
  rw [wf 1 (by decide) (by decide),wf 2 (by decide) (by decide),v1]
  refine ⟨u1,v2,w3,fun i h => ?_⟩
  change ((unary 0 3).run _ input pos v) i = _
  have nea (j : Fin 7) (b : j.val ≤ 3) : i ≠ j :=
    fun e => (by omega : ¬ i.val ≤ 3) (e ▸ b)
  exact (wf i (nea 0 (by decide)) (nea 3 (by decide))).trans
    ((vf i (nea 0 (by decide)) (nea 2 (by decide))).trans
      (uf i (nea 0 (by decide)) (nea 1 (by decide))))

/-- Return zero if no power matches, or a matching exponent plus one.
The fixed query scans at most the short modulus many exponents. -/
def powerMatchQuery : Query :=
  .counter ⟨6,1,.seq powerMatchHeader
    (.seq (.set 5 (.arith .mod (.const 1) (.reg 3)))
      (.seq (.repeat (.reg 3) powerMatchStep) (.set 0 (.reg 6))))⟩

theorem powerMatchQuery_eval (g a q : ℕ) (qpos : 0 < q) (gsmall : g < q) :
    let r := powerMatchQuery.eval (powerMatchTape g a q) 0
    (r = 0 ↔ ¬ ∃ j < q, g^j%q = a) ∧ (r ≠ 0 → r-1 < q ∧ g^(r-1)%q = a) := by
  let t := powerMatchTape g a q
  let cap := (t.length+2)^2
  have len : q ≤ t.length := by simp [t,powerMatchTape,Input.ofList,putNat]; omega
  have fit : t.length < cap := by dsimp [cap]; nlinarith
  have large : 1 < cap := by dsimp [cap]; nlinarith
  have qc : q < cap := by omega
  have sq : q*q ≤ cap := by
    rw [show cap = (t.length+2)*(t.length+2) by simp [cap,pow_two]]
    exact Nat.mul_le_mul (by omega) (by omega)
  let zero : Fin 7 → Fin cap := fun _ => ⟨0,by omega⟩
  let h := powerMatchHeader.run (by omega : 0 < cap) t 0 zero
  obtain ⟨h1,h2,h3,other⟩ := powerMatchHeader_run g a q 0 large fit zero rfl
  let init := (.set 5 (.arith .mod (.const 1) (.reg 3)) : Code 7).run
    (by omega : 0 < cap) t 0 h
  have frame (i : Fin 7) (ne : i ≠ 5) : init i = h i := Function.update_of_ne ne _ _
  have initPower : (init 5).val = g^0%q := by
    change ((1%cap) % (h 3).val) % cap = _
    have b : 1 % q < cap := (Nat.mod_lt _ qpos).trans qc
    rw [show (h 3).val = q from h3,Nat.mod_eq_of_lt large,Nat.mod_eq_of_lt b,pow_zero]
  have v := powerMatchLoop_run t 0 g a q 0 q qpos sq qc large (by omega) gsmall init
    ((congrArg Fin.val (frame 1 (by decide))).trans h1)
    ((congrArg Fin.val (frame 2 (by decide))).trans h2)
    ((congrArg Fin.val (frame 3 (by decide))).trans h3)
    (congrArg Fin.val ((frame 4 (by decide)).trans (other 4 (by decide))))
    initPower (congrArg Fin.val ((frame 6 (by decide)).trans (other 6 (by decide))))
  let u := (powerMatchStep.run (by omega : 0 < cap) t 0)^[q] init
  have out : powerMatchQuery.eval t 0 = (u 6).val := by
    change (((powerMatchStep.run _ t 0)^[(init 3).val] init) 6).val = _
    rw [frame 3 (by decide),show (h 3).val = q from h3]
  dsimp only
  rw [show powerMatchQuery.eval (powerMatchTape g a q) 0 = _ from out]
  simpa using v

end DepthReduction.Uniform.ShorResidueSource

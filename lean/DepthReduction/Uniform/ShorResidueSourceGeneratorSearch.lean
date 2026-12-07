module

public import DepthReduction.Uniform.ShorResidueSourceGenerator
public import DepthReduction.Uniform.ShorResidueSourcePowers
public import DepthReduction.Uniform.CounterLayout

/-! # Finding the CRT generator in bounded counters without advice -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open CircuitCode SerializedScan
open scoped Classical

private def prefixRegs : Fin 7 ↪ Fin 8 := Fin.castLEEmb (by decide)

private def matchInit : Code 8 :=
  .seq (.set 4 (.const 1)) (.seq (.set 5 (.reg 1)) (.set 6 (.const 0)))

private def positivePowerScan : Code 8 :=
  .repeat (.arith .sub (.arith .sub (.reg 3) (.arith .div (.reg 3) (.reg 7))) (.const 1))
    (powerMatchStep.place prefixRegs)

private def keepGenerator : Code 8 :=
  .branch (.reg 6) .skip
    (.branch (.arith .mod (.reg 1) (.reg 7)) (.set 0 (.reg 1)) .skip)

private def generatorStep : Code 8 :=
  .seq matchInit (.seq positivePowerScan (.seq keepGenerator (bump 1)))

private theorem powerMatch_keep {cap : ℕ} (hp : 0 < cap) (t : Input) (pos : ℕ)
    (s : Fin 7 → Fin cap) (k : Fin 7) (small : k.val < 4) :
    (powerMatchStep.run hp t pos s) k = s k := by
  have n4 : k ≠ 4 := fun h => by subst k; simp at small
  have n5 : k ≠ 5 := fun h => by subst k; simp at small
  have n6 : k ≠ 6 := fun h => by subst k; simp at small
  simp only [powerMatchStep,bump,Code.run]
  split
  · split <;> simp only [Function.update_of_ne n4,Function.update_of_ne n5,Function.update_of_ne n6]
  · simp only [Function.update_of_ne n4,Function.update_of_ne n5]

private theorem placedScan_run {cap : ℕ} (hp : 0 < cap) (t : Input) (pos n : ℕ)
    (s : Fin 8 → Fin cap) :
    let a := ((powerMatchStep.place prefixRegs).run hp t pos)^[n] s
    a ∘ prefixRegs = (powerMatchStep.run hp t pos)^[n] (s ∘ prefixRegs) ∧
      a 7 = s 7 ∧ ∀ k : Fin 8, k.val < 4 → a k = s k := by
  have off : (7 : Fin 8) ∉ Set.range prefixRegs := by
    rintro ⟨j,e⟩
    have impossible : j.val = 7 := congrArg Fin.val e
    exact (Nat.ne_of_lt j.isLt) impossible
  induction n with
  | zero => exact ⟨rfl,rfl,fun _ _ => rfl⟩
  | succ n ih =>
    let a := ((powerMatchStep.place prefixRegs).run hp t pos)^[n] s
    obtain ⟨place,fr⟩ := Code.run_place prefixRegs hp t pos a powerMatchStep
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    refine ⟨place.trans (congrArg (powerMatchStep.run hp t pos) ih.1),
      (fr 7 off).trans ih.2.1,fun k small => ?_⟩
    let j : Fin 7 := ⟨k.val,by omega⟩
    have e : prefixRegs j = k := Fin.ext rfl
    rw [← e,show ((powerMatchStep.place prefixRegs).run hp t pos a) (prefixRegs j) =
      (powerMatchStep.run hp t pos (a ∘ prefixRegs)) j from congrFun place j,
      powerMatch_keep hp t pos _ j small,e]
    exact ih.2.2 k small

private theorem generatorStep_run {cap : ℕ} (input : Input) (pos p q g : ℕ)
    (qpos : 0 < q) (phipos : 0 < q-q/p) (sq : q*q ≤ cap)
    (qc : q < cap) (large : 1 < cap) (gq : g < q)
    (s : Fin 8 → Fin cap) (prime : (s 7).val = p) (modulus : (s 3).val = q)
    (target : (s 2).val = 1) (candidate : (s 1).val = g) :
    let out := generatorStep.run (by omega : 0 < cap) input pos s
    out 7 = s 7 ∧ out 3 = s 3 ∧ out 2 = s 2 ∧ (out 1).val = g+1 ∧
      (out 0).val = if GeneratorTest p q g then g else (s 0).val := by
  let hp : 0 < cap := by omega
  let a := matchInit.run hp input pos s
  have keep (k : Fin 8) (small : k.val < 4 ∨ k = 7) : a k = s k := by
    have n4 : k ≠ 4 := fun h => by subst k; simp at small
    have n5 : k ≠ 5 := fun h => by subst k; simp at small
    have n6 : k ≠ 6 := fun h => by subst k; simp at small
    simp [a,matchInit,Code.run,Function.update_of_ne,n4,n5,n6]
  have a1 : (a 1).val = g := (congrArg Fin.val (keep 1 (by decide))).trans candidate
  have a2 : (a 2).val = 1 := (congrArg Fin.val (keep 2 (by decide))).trans target
  have a3 : (a 3).val = q := (congrArg Fin.val (keep 3 (by decide))).trans modulus
  have a7 : (a 7).val = p := (congrArg Fin.val (keep 7 (by decide))).trans prime
  have a4 : (a 4).val = 1 := by simp [a,matchInit,Code.run,Expr.eval,Nat.mod_eq_of_lt large]
  have a5 : (a 5).val = g^1%q := by
    simp [a,matchInit,Code.run,Expr.eval,candidate,Nat.mod_eq_of_lt gq]
  have a6 : (a 6).val = 0 := by simp [a,matchInit,Code.run,Expr.eval]
  let n := q-q/p-1
  have hdiv : q/p < cap := (Nat.div_le_self ..).trans_lt qc
  have hsub : q-q/p < cap := (Nat.sub_le ..).trans_lt qc
  have hn : n < cap := (Nat.sub_le ..).trans_lt hsub
  have size : 1+n = q-q/p := by dsimp [n]; omega
  let b := ((powerMatchStep.place prefixRegs).run hp input pos)^[n] a
  have scan : positivePowerScan.run hp input pos a = b := by
    change ((powerMatchStep.place prefixRegs).run hp input pos)^[
      ((((a 3).val-((a 3).val/(a 7).val)%cap)%cap-1%cap)%cap)] a = b
    rw [a3,a7,Nat.mod_eq_of_lt hdiv,Nat.mod_eq_of_lt hsub,
      Nat.mod_eq_of_lt large,Nat.mod_eq_of_lt hn]
  obtain ⟨bv,b7,bkeep⟩ := placedScan_run hp input pos n a
  have spec := (powerMatchLoop_run input pos g 1 q 1 n qpos sq qc large (by omega) gq
    (a ∘ prefixRegs) a1 a2 a3 a4 a5 a6).1
  change ((powerMatchStep.run hp input pos)^[n] (a ∘ prefixRegs) 6).val = 0 ↔ _ at spec
  rw [← bv,size] at spec
  change (b 6).val = 0 ↔ _ at spec
  have b1 : (b 1).val = g := (congrArg Fin.val (bkeep 1 (by decide))).trans a1
  have bprime : (b 7).val = p := (congrArg Fin.val b7).trans a7
  have b0 : b 0 = s 0 := (bkeep 0 (by decide)).trans (keep 0 (by decide))
  have rem : g%p < cap := (Nat.mod_le ..).trans_lt (gq.trans qc)
  let c := keepGenerator.run hp input pos b
  have new (i : Fin 8) (ne : i ≠ 0) : c i = b i := by
    simp only [c,keepGenerator,Code.run]
    split
    · split
      · rfl
      · exact Function.update_of_ne ne _ _
    · rfl
  have acceptable : GeneratorTest p q g ↔ (b 6).val = 0 ∧ g%p ≠ 0 := by
    unfold GeneratorTest
    rw [spec]
    simp only [gq,true_and,Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero, and_comm]
  have chosen : (c 0).val = if GeneratorTest p q g then g else (s 0).val := by
    by_cases none : (b 6).val = 0 <;> by_cases div : g%p = 0 <;>
      simp [c,keepGenerator,Code.run,Expr.eval,Arith.eval,b1,bprime,b0,
        Nat.mod_eq_of_lt rem,acceptable,none,div]
  have outEq : generatorStep.run hp input pos s = (bump 1).run hp input pos c := by
    change (bump 1).run hp input pos
      (keepGenerator.run hp input pos (positivePowerScan.run hp input pos a)) = _
    rw [scan]
  dsimp only
  rw [outEq]
  have c1 : (c 1).val = g := (congrArg Fin.val (new 1 (by decide))).trans b1
  have idxfit : g+1 < cap := by omega
  simp only [bump,Code.run,Expr.eval,Arith.eval,Function.update_self,
    Function.update_of_ne (show (7 : Fin 8) ≠ 1 by decide),
    Function.update_of_ne (show (3 : Fin 8) ≠ 1 by decide),
    Function.update_of_ne (show (2 : Fin 8) ≠ 1 by decide),
    Function.update_of_ne (show (0 : Fin 8) ≠ 1 by decide),c1,
    Nat.mod_eq_of_lt large,Nat.mod_eq_of_lt idxfit]
  exact ⟨(new 7 (by decide)).trans (b7.trans (keep 7 (by decide))),
    (new 3 (by decide)).trans ((bkeep 3 (by decide)).trans (keep 3 (by decide))),
    (new 2 (by decide)).trans ((bkeep 2 (by decide)).trans (keep 2 (by decide))),True.intro,chosen⟩

private def generatorSetup : Code 8 :=
  .seq (powerMatchHeader.place prefixRegs)
    (.seq (.set 7 (.reg 2)) (.seq (.set 2 (.const 1)) (.set 0 (.const 0))))

/-- Fixed bounded scan of candidate generators. Each candidate is tested
by a modular-power scan shorter than the modulus itself. -/
@[no_expose] def generatorQuery : Query :=
  .counter ⟨7,1,.seq generatorSetup (.repeat (.reg 3) generatorStep)⟩

theorem generatorQuery_eval {p e : ℕ} (hp : p.Prime) (odd : p ≠ 2) (ep : 0 < e) :
    let q := p^e
    GeneratorTest p q (generatorQuery.eval (powerMatchTape 0 p q) 0) := by
  let q := p^e
  let t := powerMatchTape 0 p q
  let cap := (t.length+2)^2
  have qpos : 0 < q := Nat.pow_pos hp.pos
  have phipos : 0 < q-q/p := Nat.sub_pos_of_lt (Nat.div_lt_self qpos hp.one_lt)
  have len : q ≤ t.length := by simp [t,powerMatchTape,Input.ofList,putNat]; omega
  have fit : t.length < cap := by dsimp [cap]; nlinarith
  have large : 1 < cap :=
    (by decide : 1 < 2^2).trans_le (Nat.pow_le_pow_left (by omega) _)
  have qc : q < cap := by omega
  have sq : q*q ≤ cap := by
    rw [show cap = (t.length+2)*(t.length+2) by simp [cap,pow_two]]
    exact Nat.mul_le_mul (by omega) (by omega)
  let posCap : 0 < cap := by omega
  let zero : Fin 8 → Fin cap := fun _ => ⟨0,posCap⟩
  let h := (powerMatchHeader.place prefixRegs).run posCap t 0 zero
  obtain ⟨hx,_⟩ := Code.run_place prefixRegs posCap t 0 zero powerMatchHeader
  have hz := powerMatchHeader_run 0 p q 0 large fit (zero ∘ prefixRegs) rfl
  rw [← hx] at hz
  obtain ⟨h1,h2,h3,_⟩ := hz
  change (h 1).val = 0 at h1
  change (h 2).val = p at h2
  change (h 3).val = q at h3
  let a := generatorSetup.run posCap t 0 zero
  have a1 : (a 1).val = 0 := by simpa [a,generatorSetup,Code.run,Expr.eval,h] using h1
  have a2 : (a 2).val = 1 := by
    simp [a,generatorSetup,Code.run,Expr.eval,Nat.mod_eq_of_lt large]
  have a3 : (a 3).val = q := by simpa [a,generatorSetup,Code.run,Expr.eval,h] using h3
  have a7 : (a 7).val = p := by simpa [a,generatorSetup,Code.run,Expr.eval,h] using h2
  let f := generatorStep.run posCap t 0
  have loop : ∀ n ≤ q, let u := f^[n] a
      (u 1).val = n ∧ (u 2).val = 1 ∧ (u 3).val = q ∧ (u 7).val = p ∧
      (GeneratorTest p q (u 0).val ∨ ∀ g < n, ¬ GeneratorTest p q g) := by
    intro n
    induction n with
    | zero => intro _; simp [a1,a2,a3,a7]
    | succ n ih =>
      intro hn
      let u := f^[n] a
      obtain ⟨u1,u2,u3,u7,seen⟩ := ih (by omega)
      obtain ⟨v7,v3,v2,v1,v0⟩ := generatorStep_run t 0 p q n qpos phipos sq qc large
        (by omega) u u7 u3 u2 u1
      rw [Function.iterate_succ_apply']
      change (f u 1).val = n+1 ∧ _
      refine ⟨v1,(congrArg Fin.val v2).trans u2,(congrArg Fin.val v3).trans u3,
        (congrArg Fin.val v7).trans u7,?_⟩
      change GeneratorTest p q (f u 0).val ∨ _
      change (f u 0).val = _ at v0
      rw [v0]
      by_cases pass : GeneratorTest p q n
      · exact Or.inl (by simp [pass])
      · rw [ite_eq_right pass]
        exact seen.imp_right (fun no g hg h => by
          rcases lt_or_eq_of_le (show g ≤ n by omega) with l | eq
          · exact no g l h
          · exact pass (eq ▸ h))
  have witness := (loop q le_rfl).2.2.2.2
  obtain ⟨g,good⟩ := generatorTest_exists hp odd ep
  have done := witness.resolve_right (fun none => none g good.1 good)
  have result : generatorQuery.eval t 0 = ((f^[q] a) 0).val := by
    change ((f^[(a 3).val] a) 0).val = _
    rw [a3]
  change GeneratorTest p q (generatorQuery.eval t 0)
  rw [result]
  exact done

end DepthReduction.Uniform.ShorResidueSource

module

public import DepthReduction.Uniform.ShorResidueSource

/-! # Computing truncated valuations of the CRT factor residues -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open CircuitCode SerializedScan ShorUniform ShorCRTBankRank ShorProductCoefficientStream
open DepthReduction.Exact.ShorModExp

private def valuationTape (p e a : ℕ) : Input :=
  Input.ofList (putNat p ++ putNat e ++ putNat a)

private def valuationHeader : Code 5 :=
  .seq (unary 0 1) (.seq (unary 0 2) (unary 0 3))

private theorem valuationHeader_run {cap : ℕ} (p e a pos : ℕ) (hcap : 1 < cap)
    (fit : (valuationTape p e a).length < cap)
    (s : Fin 5 → Fin cap) (start : (s 0).val = 0) :
    let t := valuationHeader.run (by omega : 0 < cap) (valuationTape p e a) pos s
    (t 1).val = p ∧ (t 2).val = e ∧ (t 3).val = a ∧ t 4 = s 4 := by
  let input := valuationTape p e a
  let u := (unary 0 1).run (by omega : 0 < cap) input pos s
  let v := (unary 0 2).run (by omega : 0 < cap) input pos u
  obtain ⟨u0,u1,uf⟩ := unary_correct input pos hcap s 0 1 (by decide) []
    (putNat e ++ putNat a) p (by simp [input,valuationTape,List.append_assoc]) fit start
  obtain ⟨v0,v2,vf⟩ := unary_correct input pos hcap u 0 2 (by decide) (putNat p)
    (putNat a) e (by simp [input,valuationTape,List.append_assoc]) fit
    (by simpa only [List.length_nil,Nat.zero_add] using u0)
  obtain ⟨_,w3,wf⟩ := unary_correct input pos hcap v 0 3 (by decide) (putNat p ++ putNat e)
    [] a (by simp [input,valuationTape]) fit (by simpa only [List.length_append] using v0)
  change (((unary 0 3).run _ input pos v) 1).val = p ∧
    (((unary 0 3).run _ input pos v) 2).val = e ∧
    (((unary 0 3).run _ input pos v) 3).val = a ∧
    ((unary 0 3).run _ input pos v) 4 = s 4
  have v1 : v 1 = u 1 := vf 1 (by decide) (by decide)
  rw [wf 1 (by decide) (by decide),wf 2 (by decide) (by decide),v1]
  exact ⟨u1,v2,w3,(wf 4 (by decide) (by decide)).trans
    ((vf 4 (by decide) (by decide)).trans (uf 4 (by decide) (by decide)))⟩

private def valuationStep : Code 5 :=
  .branch (.arith .mod (.reg 3) (.reg 1))
    .skip (.seq (.set 3 (.arith .div (.reg 3) (.reg 1))) (bump 4))

private theorem valuationStep_run {cap : ℕ} (input : Input) (pos : ℕ)
    (large : 1 < cap) (s : Fin 5 → Fin cap) (fit : (s 4).val+1 < cap) :
    let t := valuationStep.run (by omega : 0 < cap) input pos s
    t 1 = s 1 ∧
      (if (s 3).val % (s 1).val = 0 then
        (t 3).val = (s 3).val / (s 1).val ∧ (t 4).val = (s 4).val+1
      else t 3 = s 3 ∧ t 4 = s 4) := by
  have r : (s 3).val % (s 1).val < cap :=
    (Nat.mod_le ..).trans_lt (s 3).isLt
  have d : (s 3).val / (s 1).val < cap :=
    (Nat.div_le_self ..).trans_lt (s 3).isLt
  by_cases h : (s 3).val % (s 1).val = 0
  · simp [valuationStep,bump,Code.run,Expr.eval,Arith.eval,Nat.mod_eq_of_lt r,
      Nat.mod_eq_of_lt d,Nat.mod_eq_of_lt large,Nat.mod_eq_of_lt fit,h]
  · simp [valuationStep,Code.run,Expr.eval,Arith.eval,Nat.mod_eq_of_lt r,h]

private theorem valuationLoop_run {cap : ℕ} (input : Input) (pos : ℕ) (large : 1 < cap)
    (s : Fin 5 → Fin cap) (e : ℕ) (eb : e < cap) (init : (s 4).val = 0) :
    let t := (valuationStep.run (by omega : 0 < cap) input pos)^[e] s
    (t 4).val ≤ e ∧ (s 3).val = (s 1).val^(t 4).val * (t 3).val ∧
      ((t 4).val = e ∨ ¬ (s 1).val ∣ (t 3).val) := by
  let f := valuationStep.run (by omega : 0 < cap) input pos
  have loop : ∀ k ≤ e, let t := f^[k] s
      t 1 = s 1 ∧ (t 4).val ≤ k ∧ (s 3).val = (s 1).val^(t 4).val * (t 3).val ∧
        ((t 4).val = k ∨ ¬ (s 1).val ∣ (t 3).val) := by
    intro k
    induction k with
    | zero => intro _; simp [init]
    | succ k ih =>
      intro hk
      let t := f^[k] s
      obtain ⟨tp,tv,fac,stop⟩ := ih (by omega)
      change t 1 = s 1 at tp
      change (t 4).val ≤ k at tv
      change (s 3).val = (s 1).val^(t 4).val * (t 3).val at fac
      change ((t 4).val = k ∨ ¬ (s 1).val ∣ (t 3).val) at stop
      obtain ⟨up,step⟩ := valuationStep_run input pos large t (by omega)
      rw [Function.iterate_succ_apply']
      change f t 1 = s 1 ∧ _
      refine ⟨up.trans tp,?_⟩
      by_cases d : (t 3).val % (s 1).val = 0
      · rw [tp,ite_eq_left d] at step
        obtain ⟨u3,u4⟩ := step
        change (f t 3).val = _ at u3
        change (f t 4).val = _ at u4
        have hk' : (t 4).val = k := stop.resolve_right (not_not_intro (Nat.dvd_of_mod_eq_zero d))
        rw [u3,u4]
        refine ⟨by omega,?_ ,Or.inl (by omega)⟩
        rw [fac,pow_succ,mul_assoc,Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero d)]
      · rw [tp,ite_eq_right d] at step
        obtain ⟨u3,u4⟩ := step
        change f t 3 = _ at u3
        change f t 4 = _ at u4
        rw [u3,u4]
        exact ⟨by omega,fac,Or.inr (fun h => d (Nat.mod_eq_zero_of_dvd h))⟩
  exact (loop e le_rfl).2

private def valuationOutput (output : Fin 5) : Query :=
  .counter ⟨4,1,.seq valuationHeader (.seq (.repeat (.reg 2) valuationStep) (.set 0 (.reg output)))⟩

private theorem valuationOutput_eval (p e a : ℕ) :
    let v := (valuationOutput 4).eval (valuationTape p e a) 0
    let u := (valuationOutput 3).eval (valuationTape p e a) 0
    v ≤ e ∧ a = p^v*u ∧ (v = e ∨ ¬ p ∣ u) := by
  let t := valuationTape p e a
  let cap := (t.length+2)^2
  have large : 1 < cap := by
    exact (by decide : 1 < 2^2).trans_le (Nat.pow_le_pow_left (by omega) _)
  have fit : t.length < cap := by dsimp [cap]; nlinarith
  have elen : e ≤ t.length := by simp [t,valuationTape,Input.ofList,putNat]; omega
  let s : Fin 5 → Fin cap := fun _ => ⟨0,by omega⟩
  let h := valuationHeader.run (by omega : 0 < cap) t 0 s
  obtain ⟨hp,he,ha,hz⟩ := valuationHeader_run p e a 0 large fit s rfl
  have val : (h 4).val = 0 := congrArg Fin.val hz
  let u := (valuationStep.run (by omega : 0 < cap) t 0)^[e] h
  have out (i : Fin 5) : (valuationOutput i).eval t 0 = (u i).val := by
    change (((valuationStep.run _ t 0)^[(h 2).val] h) i).val = _
    rw [show (h 2).val = e from he]
  dsimp only
  rw [show (valuationOutput 4).eval (valuationTape p e a) 0 = _ from out 4,
    show (valuationOutput 3).eval (valuationTape p e a) 0 = _ from out 3]
  have spec := valuationLoop_run t 0 large h e (by omega) val
  rwa [show (h 1).val = p from hp,show (h 3).val = a from ha] at spec

/-- The valuation and unit part are generated from the source by dividing
the factor residue by the actual CRT prime at most its bank exponent. -/
@[no_expose] def valuationAt : Query :=
  readRecordAt 2 (valuationOutput 4) [primeAt,exponentAt,residueAt]

@[no_expose] def unitPartAt : Query :=
  readRecordAt 2 (valuationOutput 3) [primeAt,exponentAt,residueAt]

theorem valuationAt_eval (src : Source) (i : Fin (oddBankSize src.crtBound))
    (row : Fin src.exponentWidth) :
    let j := sortedPermutation src.crtBound i
    let k := position src.tape i.val row.val
    let p := oddBankPrime src.crtBound j
    let e := oddBankExponent src.crtBound j
    let q := oddBankModulus src.crtBound j
    let v := valuationAt.eval src.tape k
    let u := unitPartAt.eval src.tape k
    v ≤ e ∧ src.factor row % q = p^v*u ∧ (v = e ∨ ¬ p ∣ u) := by
  let j := sortedPermutation src.crtBound i
  let k := position src.tape i.val row.val
  let p := oddBankPrime src.crtBound j
  let e := oddBankExponent src.crtBound j
  let q := oddBankModulus src.crtBound j
  obtain ⟨hp,he,_,ha⟩ := fields_eval src i row
  have out (s : Fin 5) :
      (readRecordAt 2 (valuationOutput s) [primeAt,exponentAt,residueAt]).eval src.tape k =
        (valuationOutput s).eval (valuationTape p e (src.factor row % q)) 0 := by
    rw [readRecordAt_eval _ _ _ _ _ (position_lt src i row)]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,hp,he,ha,
      valuationTape,List.append_assoc,p,e,q,j]
  have spec := valuationOutput_eval p e (src.factor row % q)
  change valuationAt.eval src.tape k ≤ e ∧
    src.factor row % q =
      p^(valuationAt.eval src.tape k)*(unitPartAt.eval src.tape k) ∧
    (valuationAt.eval src.tape k = e ∨ ¬ p ∣ unitPartAt.eval src.tape k)
  rw [valuationAt,unitPartAt,out 4,out 3]
  exact spec

end DepthReduction.Uniform.ShorResidueSource

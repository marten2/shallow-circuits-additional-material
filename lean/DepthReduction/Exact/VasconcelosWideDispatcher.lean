module

public import DepthReduction.Exact.VasconcelosWideCircuit
public import DepthReduction.Exact.VasconcelosWideAddressAmplification
public import DepthReduction.Exact.VasconcelosLCU
public import DepthReduction.Manuscript.ClassicalReadout

/-! # Wide phase-exact interval dispatch

A clean comparison can be used both to set and erase its flag, even on
superpositions. Three nested comparisons and fixed Clifford phases give
the four diagonal branches of Vasconcelos's block encoding.
-/

@[expose] public section

namespace DepthReduction.Exact.VasconcelosWideDispatcher

open Circuit Manuscript Manuscript.Classical LocalParallel VasconcelosWideCircuit
open Vasconcelos SmallRegister SmallRegister.IntervalSelect
open ObliviousAA (RegisterKet cleanEmbedding cleanEmbedding_apply)
open Paper.Composition (Register)
open scoped ComplexConjugate

noncomputable section

/-- A local comparison family on one fixed-size address with shared
private work. The target is an arbitrary XOR target and the asserted
operator acts on the entire logical ket with phase one. -/
structure ThresholdCertificate (m : ℕ) (fan cap : ℝ)
    (depthBound gateBound widthBound : ℕ) where
  work : Register
  workBound : Fintype.card work.Wire ≤ widthBound
  compare : ∀ M : ℕ, ∃ p : CProgram ((Fin m ⊕ Unit) ⊕ work.Wire),
    Allowed fan cap p ∧ cdepth p ≤ depthBound ∧ cgateCount p ≤ gateBound ∧
    ∀ ψ, crun p (cleanInput ψ) = cleanInput (ψ ∘ xorWrite (fun x (_ : Unit) =>
      decide (IntervalFlags.addressValue m x < M)))

/-- Put the threshold comparator next to arbitrary data by slicing
over all spectator words. -/
theorem ThresholdCertificate.with_data {m D G E : ℕ} {fan cap : ℝ}
    (cert : ThresholdCertificate m fan cap D G E) {L : Type} [Fintype L] [DecidableEq L]
    (M : ℕ) :
    ∃ p : CProgram (((L ⊕ Fin m) ⊕ Unit) ⊕ cert.work.Wire),
      Allowed fan cap p ∧ cdepth p ≤ D ∧ cgateCount p ≤ G ∧
      ∀ ψ, crun p (cleanInput ψ) = cleanInput (ψ ∘ xorWrite (fun x (_ : Unit) =>
        decide (IntervalFlags.addressValue m (x ∘ Sum.inr) < M))) := by
  obtain ⟨p, op, dp, cp, ap⟩ := cert.compare M
  let A := Fin m
  let B := cert.work.Wire
  let e₁ := (Equiv.sumAssoc L (A ⊕ Unit) B).symm
  let e₂ := Equiv.sumCongr (Equiv.sumAssoc L A Unit).symm (Equiv.refl B)
  let e := (Equiv.sumComm _ L).trans (e₁.trans e₂)
  let raw := cplace (Function.Embedding.inl : ((A ⊕ Unit) ⊕ B) ↪ (((A ⊕ Unit) ⊕ B) ⊕ L)) p
  let q := cplace e.toEmbedding raw
  refine ⟨q, allowed_place _ (allowed_place _ op), by simpa [q,raw,cplace_depth] using dp,
    by simpa [q,raw] using cp, ?_⟩
  intro ψ
  have rel (φ : Ket ((L ⊕ A) ⊕ Unit)) :
      relabel e (relabel e.symm (cleanInput (A := B) φ)) = cleanInput φ := by
    funext y
    apply congrArg (cleanInput φ)
    funext j
    exact congrArg y (e.apply_symm_apply j)
  nth_rw 1 [← rel ψ]
  rw [show q = _ from rfl, place_equiv, ← rel
    (ψ ∘ xorWrite (fun (v : L ⊕ A → Bool) (_ : Unit) =>
      decide (IntervalFlags.addressValue m (v ∘ Sum.inr) < M)))]
  apply congrArg (relabel e)
  funext x
  let a := x ∘ Sum.inr
  let b := x ∘ Sum.inl
  have cfg : Sum.elim b a = x := by funext j; cases j <;> rfl
  let packWord (y : A ⊕ Unit → Bool) : (L ⊕ A) ⊕ Unit → Bool :=
    Sum.elim (Sum.elim a (y ∘ Sum.inl)) (y ∘ Sum.inr)
  have pack (φ : Ket ((L ⊕ A) ⊕ Unit)) (v : (A ⊕ Unit) ⊕ B → Bool) :
      relabel e.symm (cleanInput φ) (Sum.elim v a) =
        cleanInput (fun y => φ (packWord y)) v := by
    have data : ((Sum.elim v a) ∘ e.symm) ∘ Sum.inl = packWord (v ∘ Sum.inl) := by
      funext i
      rcases i with (i|i)|i <;> rfl
    simp only [relabel, cleanInput, data]
    rfl
  have sl := congrFun (place_slice p (relabel e.symm (cleanInput ψ)) a) b
  rw [Spectator.slice,cfg] at sl
  change crun raw (relabel e.symm (cleanInput ψ)) x = _
  rw [show crun raw _ x = _ from sl]
  have inp : Spectator.slice (relabel e.symm (cleanInput ψ)) a =
      cleanInput (fun y => ψ (packWord y)) := funext (pack ψ)
  rw [inp, ap]
  have result := pack (ψ ∘ xorWrite (fun (y : L ⊕ A → Bool) (_ : Unit) =>
    decide (IntervalFlags.addressValue m (y ∘ Sum.inr) < M))) b
  rw [cfg] at result
  rw [result]
  apply congrArg (fun f => cleanInput (A := B) f b)
  funext y
  apply congrArg ψ
  funext i
  rcases i with (i|i)|i <;> rfl

/-- Promote an exact XOR predicate to a diagonal phase. The same
physical comparator is used twice because its clean XOR action is its
own inverse. -/
theorem apply_flag_phase {L R : Type} [Fintype R] [DecidableEq L] [DecidableEq R]
    {fan cap : ℝ} (p : CProgram ((L ⊕ Unit) ⊕ R)) (d : CProgram (L ⊕ Unit))
    (op : Allowed fan cap p) (od : Allowed fan cap d)
    (pred : (L → Bool) → Bool) (phase : (L ⊕ Unit → Bool) → ℂ)
    (eval : ∀ ψ, crun p (cleanInput ψ) = cleanInput (ψ ∘ xorWrite (fun x (_ : Unit) => pred x)))
    (diag : ∀ (ψ : Ket (L ⊕ Unit)) x, crun d ψ x = phase x * ψ x) :
    ∃ q : CProgram (L ⊕ (Unit ⊕ R)),
      Allowed fan cap q ∧ cdepth q = 2*cdepth p+cdepth d ∧
      cgateCount q = 2*cgateCount p+cgateCount d ∧
      ∀ ψ, crun q (cleanInput ψ) = cleanInput
        (fun x => phase (Sum.elim x (fun _ => pred x)) * ψ x) := by
  let shift := xorWrite (fun x (_ : Unit) => pred x)
  let e := Equiv.sumAssoc L Unit R
  let gate := cplace (Function.Embedding.inl : (L ⊕ Unit) ↪ (L ⊕ Unit) ⊕ R) d
  let q := cplace e.toEmbedding (p++gate++p)
  refine ⟨q, allowed_place _ (allowed_append (allowed_append op (allowed_place _ od)) op), ?_, ?_, ?_⟩
  · rw [show q = _ from rfl,cplace_depth]
    have dv : cdepth gate = cdepth d := cplace_depth _ _
    simp only [cdepth,List.length_append] at dv ⊢
    omega
  · rw [show q = _ from rfl,count_place]
    have cv : cgateCount gate = cgateCount d := count_place _ _
    simp only [cgateCount,List.map_append,List.sum_append] at cv ⊢
    omega
  · intro ψ
    rw [show q = _ from rfl, ←nested_input (A := Unit) (B := R) ψ, place_equiv]
    simp only [crun_append, eval, gate, idle_clean]
    let action (x : L ⊕ Unit → Bool) := phase x * cleanInput (A := Unit) ψ (shift x)
    have calcDiag : crun d (cleanInput (A := Unit) ψ ∘ shift) = action := by
      funext x
      exact diag _ _
    change relabel e (cleanInput (crun d (cleanInput ψ ∘ shift) ∘ shift)) = _
    rw [calcDiag, ←nested_input (A := Unit) (B := R)]
    apply congrArg (relabel e)
    apply congrArg cleanInput
    funext x
    have invol : shift (shift x) = x := by
      funext i
      rcases i with i | ⟨⟩
      · rfl
      · change xor (xor (x (.inr ())) (pred (x ∘ Sum.inl))) (pred (x ∘ Sum.inl)) = _
        cases x (.inr ()) <;> cases pred (x ∘ Sum.inl) <;> rfl
    change phase (shift x) * cleanInput ψ (shift (shift x)) =
      cleanInput (fun w => phase (Sum.elim w (fun _ => pred w)) * ψ w) x
    rw [invol]
    by_cases h : x (.inr ()) = false
    · have hz : ∀ a : Unit, x (.inr a) = false := fun ⟨⟩ => h
      have shift_on : shift x = Sum.elim (x ∘ Sum.inl) (fun _ => pred (x ∘ Sum.inl)) := by
        funext i
        rcases i with i | ⟨⟩
        · rfl
        · change xor (x (.inr ())) _ = _
          rw [h, Bool.false_xor]
          rfl
      simp [cleanInput, hz, shift_on]
    · have hz : ¬ ∀ a : Unit, x (.inr a) = false := fun h' => h (h' ())
      simp [cleanInput, hz]

private def clock {W : Type} [DecidableEq W] (g : CGate W) : CLayer W :=
  ⟨[g], by simp⟩

private def flip {W : Type} [DecidableEq W] (w : W) : CGate W :=
  .mcx ∅ w (by simp)

private def zPhase {W : Type} [DecidableEq W] (w : W) : CProgram W :=
  [clock (.phase w Real.pi)]

private def negIControlled {W : Type} [DecidableEq W] (f s : W) (ne : f ≠ s) : CProgram W :=
  [clock (.phase f (-(Real.pi/2))),clock (.cnz {f} s (by simpa [eq_comm] using ne))]

private def baseline {W : Type} [DecidableEq W] (w : W) : CProgram W :=
  [clock (.native (.S w)), clock (flip w), clock (.native (.S w)), clock (flip w)] ++ zPhase w

private theorem z_allowed {W : Type} [DecidableEq W] (w : W) (fan cap : ℝ) :
    Allowed fan cap (zPhase w) := by
  intro l hl g hg
  obtain rfl := List.mem_singleton.mp hl
  obtain rfl := List.mem_singleton.mp hg
  exact Or.inl rfl

private theorem control_allowed {W : Type} [DecidableEq W] (f s : W) (ne : f ≠ s)
    (fan cap : ℝ) : Allowed fan cap (negIControlled f s ne) := by
  intro l hl g hg
  simp only [negIControlled,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl
  · obtain rfl := List.mem_singleton.mp hg
    exact Or.inr rfl
  · obtain rfl := List.mem_singleton.mp hg
    simp [WideAllowed]

private theorem baseline_allowed {W : Type} [DecidableEq W] (w : W) (fan cap : ℝ)
    (cap1 : 1 ≤ cap) : Allowed fan cap (baseline w) := by
  apply allowed_append _ (z_allowed w fan cap)
  intro l hl g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl <;> obtain rfl := List.mem_singleton.mp hg
  · trivial
  · simpa [WideAllowed,flip] using cap1
  · trivial
  · simpa [WideAllowed,flip] using cap1

private theorem z_action {W : Type} [DecidableEq W] (w : W) (ψ : Ket W) (x : W → Bool) :
    crun (zPhase w) ψ x = Slots.phase (x w) * ψ x := by
  change (if x w then Complex.exp (Complex.I * (Real.pi : ℂ)) else 1) * ψ x = _
  rw [mul_comm Complex.I,Complex.exp_pi_mul_I]
  cases x w <;> rfl

private def conditionPhase (b c : Bool) : ℂ :=
  if b then (-Complex.I)*Slots.phase c else 1

private theorem control_action {W : Type} [DecidableEq W] (f s : W) (ne : f ≠ s)
    (ψ : Ket W) (x : W → Bool) :
    crun (negIControlled f s ne) ψ x = conditionPhase (x f) (x s) * ψ x := by
  classical
  change Slots.phase (x s && decide (∀ j ∈ ({f} : Finset W), x j = true)) *
    ((if x f then Complex.exp (Complex.I * ((-(Real.pi/2) : ℝ) : ℂ)) else 1) * ψ x) = _
  have hh : Complex.exp (Complex.I * ((-(Real.pi/2) : ℝ) : ℂ)) = -Complex.I := by
    push_cast
    rw [mul_neg,Complex.exp_neg,mul_comm Complex.I,Complex.exp_pi_div_two_mul_I,Complex.inv_I]
  rw [hh]
  have ctl : (∀ j ∈ ({f} : Finset W), x j = true) ↔ x f = true := by simp
  by_cases xf : x f = true
  · have ok := ctl.mpr xf
    by_cases xs : x s = true <;> simp [conditionPhase,Slots.phase,ok,xs,←mul_assoc]
  · simp [conditionPhase,Slots.phase,xf]

private theorem baseline_action {W : Type} [DecidableEq W] (w : W)
    (ψ : Ket W) (x : W → Bool) :
    crun (baseline w) ψ x = Complex.I * Slots.phase (x w) * ψ x := by
  let pre : CProgram W :=
    [clock (.native (.S w)), clock (flip w), clock (.native (.S w)), clock (flip w)]
  rw [show baseline w = pre++zPhase w from rfl,crun_append,z_action]
  let x' := Function.update x w (!x w)
  have n (v : W → Bool) : xor (v w) (decide (∀ j ∈ (∅ : Finset W), v j = true)) = !v w := by
    simp
  have hxx : Function.update x' w (!x' w) = x := by
    simp only [x',Function.update_self,Bool.not_not,Function.update_idem,Function.update_eq_self]
  change Slots.phase (x w) *
    ((if x' w then Complex.I else 1) *
      ((if Function.update x' w (!x' w) w then Complex.I else 1) *
        ψ (Function.update x' w (!x' w)))) = _
  rw [hxx,show x' w = !x w from Function.update_self _ _ _]
  cases x w <;> simp [Slots.phase]

private theorem select_phases (a b c d n : ℕ) (range : n < a+b+c+d)
    (ψ : Ket (Fin 1)) (x : Fin 1 → Bool) :
    select (diagonalMap 1) (diagonalBank a b c d) n ψ x =
      Slots.phase (decide (n<a)) *
        (conditionPhase (decide (n<a+b)) (x 0) *
          (Slots.phase (decide (n<a+b+c)) * (Complex.I * Slots.phase (x 0) * ψ x))) := by
  by_cases h₀ : n < a
  · have h₁ : n < a+b := by omega
    have h₂ : n < a+b+c := by omega
    cases hx : x 0 <;>
      simp [diagonalBank,select,diagonalMap,diagonalCoefficient,conditionPhase,Slots.phase,
        h₀,h₁,h₂,← mul_assoc,← pow_two,Complex.I_sq]
  · by_cases h₁ : n < a+b
    · have h₁' : n-a < b := by omega
      have h₂ : n < a+b+c := by omega
      cases hx : x 0 <;>
        simp [diagonalBank,select,diagonalMap,diagonalCoefficient,conditionPhase,Slots.phase,
          h₀,h₁,h₁',h₂,← mul_assoc,← pow_two,Complex.I_sq]
    · have h₁' : ¬ n-a < b := by omega
      by_cases h₂ : n < a+b+c
      · have h₂' : n-a-b < c := by omega
        cases hx : x 0 <;>
          simp [diagonalBank,select,diagonalMap,diagonalCoefficient,conditionPhase,Slots.phase,
            h₀,h₁,h₁',h₂,h₂',hx,← mul_assoc]
      · have h₂' : ¬ n-a-b < c := by omega
        have h₃' : n-a-b-c < d := by omega
        cases hx : x 0 <;>
          simp [diagonalBank,select,diagonalMap,diagonalCoefficient,conditionPhase,Slots.phase,
            h₀,h₁,h₁',h₂,h₂',h₃',hx]

/-- Three nested thresholds and fixed phase clocks implement the four
signed diagonal branches with exact relative phases. The comparison
scratch and flag are shared and returned to zero. -/
theorem interval_dispatch {m D G E : ℕ} {fan cap : ℝ} (cap1 : 1 ≤ cap)
    (cert : ThresholdCertificate m fan cap D G E) (a b c d : ℕ) (tot : a+b+c+d = 2^m) :
    let W := Fin 1 ⊕ Fin m
    ∃ q : CProgram (W ⊕ (Unit ⊕ cert.work.Wire)),
      Allowed fan cap q ∧ cdepth q ≤ 6*D+9 ∧ cgateCount q ≤ 6*G+9 ∧
      Fintype.card (Unit ⊕ cert.work.Wire) ≤ E+1 ∧
      ∀ ψ, crun q (cleanInput ψ) = cleanInput (dispatch (fun x =>
        select (diagonalMap 1) (diagonalBank a b c d) (IntervalFlags.addressValue m x)) ψ) := by
  let W := Fin 1 ⊕ Fin m
  let R := cert.work.Wire
  let f : W ⊕ Unit := .inr ()
  let data : W := .inl 0
  let s : W ⊕ Unit := .inl data
  have ne : f ≠ s := by simp [f,s]
  let z := zPhase f
  let tz := negIControlled f s ne
  obtain ⟨p0, op0, dp0, cp0, ap0⟩ := cert.with_data (L := Fin 1) a
  obtain ⟨p1, op1, dp1, cp1, ap1⟩ := cert.with_data (L := Fin 1) (a+b)
  obtain ⟨p2, op2, dp2, cp2, ap2⟩ := cert.with_data (L := Fin 1) (a+b+c)
  obtain ⟨q0, oq0, dq0, cq0, aq0⟩ := apply_flag_phase p0 z op0 (z_allowed f fan cap) _ _ ap0
    (z_action f)
  obtain ⟨q1, oq1, dq1, cq1, aq1⟩ := apply_flag_phase p1 tz op1 (control_allowed f s ne fan cap)
    _ _ ap1 (control_action f s ne)
  obtain ⟨q2, oq2, dq2, cq2, aq2⟩ := apply_flag_phase p2 z op2 (z_allowed f fan cap) _ _ ap2
    (z_action f)
  let pre := cplace (Function.Embedding.inl : W ↪ W ⊕ (Unit ⊕ R)) (baseline data)
  let q := pre ++ q2 ++ q1 ++ q0
  have dp : cdepth pre = 5 := rfl
  have cp : cgateCount pre = 5 := rfl
  have dz : cdepth z = 1 := rfl
  have cz : cgateCount z = 1 := rfl
  have dt : cdepth tz = 2 := rfl
  have ct : cgateCount tz = 2 := rfl
  refine ⟨q,allowed_append (allowed_append (allowed_append
    (allowed_place _ (baseline_allowed data fan cap cap1)) oq2) oq1) oq0, ?_, ?_, ?_, ?_⟩
  · simp only [q,cdepth,List.length_append] at dp dp0 dp1 dp2 dq0 dq1 dq2 dz dt ⊢
    omega
  · have app (u v : CProgram (W ⊕ (Unit ⊕ R))) :
        cgateCount (u++v) = cgateCount u+cgateCount v := by simp [cgateCount]
    rw [show q = pre++q2++q1++q0 from rfl,app,app,app,cp,cq0,cq1,cq2,cz,ct]
    omega
  · have w := cert.workBound
    simp only [Fintype.card_sum,Fintype.card_unit]
    omega
  · intro ψ
    simp only [q,crun_append,pre,idle_clean,aq2,aq1,aq0]
    apply congrArg cleanInput
    funext x
    let n := IntervalFlags.addressValue m (x ∘ Sum.inr)
    have hn : n < a+b+c+d := tot ▸ IntervalFlags.addressValue_lt m _
    have hx : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
      funext j
      cases j <;> rfl
    rw [baseline_action]
    change _ = select (diagonalMap 1) (diagonalBank a b c d) n
      (Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl)
    rw [select_phases a b c d n hn]
    simp only [Spectator.slice,hx]
    rfl

def addressNative (m : ℕ) : Program (Fin 1 ⊕ Fin m) :=
  parallel [] [SignedCube.uniformLayer]

def addressH (m : ℕ) : CProgram (Fin 1 ⊕ Fin m) :=
  ofNative (addressNative m)

theorem addressH_allowed (m : ℕ) (fan cap : ℝ) : Allowed fan cap (addressH m) := by
  intro l hl g hg
  obtain rfl := List.mem_singleton.mp hl
  change g ∈ ((((Finset.univ : Finset (Fin m)).toList.map Gate.H).map
    (Gate.rename Function.Embedding.inr)).map CGate.native) at hg
  obtain ⟨g₁,h₁,rfl⟩ := List.mem_map.mp hg
  obtain ⟨g₀,h₀,rfl⟩ := List.mem_map.mp h₁
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h₀
  trivial

/-- Place the preparation and unpreparation around a wide dispatcher.
Only the address register is transformed at those two clocks. -/
def projectedRaw {m : ℕ} {R : Type} [DecidableEq R]
    (p : CProgram ((Fin 1 ⊕ Fin m) ⊕ R)) : CProgram ((Fin 1 ⊕ Fin m) ⊕ R) :=
  let h := cplace (Function.Embedding.inl : Fin 1 ⊕ Fin m ↪ (Fin 1 ⊕ Fin m) ⊕ R) (addressH m)
  h++p++h

/-- Collect the address and scratch on the right for zero-block
compression of the logical data. -/
def projected {m : ℕ} {R : Type} [DecidableEq R]
    (p : CProgram ((Fin 1 ⊕ Fin m) ⊕ R)) : CProgram (Fin 1 ⊕ (Fin m ⊕ R)) :=
  cplace (Equiv.sumAssoc (Fin 1) (Fin m) R).toEmbedding (projectedRaw p)

theorem projectedRaw_resources {m : ℕ} {R : Type} [DecidableEq R] {fan cap : ℝ}
    (p : CProgram ((Fin 1 ⊕ Fin m) ⊕ R)) (op : Allowed fan cap p) :
    Allowed fan cap (projectedRaw p) ∧ cdepth (projectedRaw p) = cdepth p+2 ∧
      cgateCount (projectedRaw p) = cgateCount p+2*m := by
  have hh : cgateCount (addressH m) = m := by
    simp [cgateCount,addressH,addressNative,ofNative,parallel,parallelLayer,Layer.rename,
      CLayer.ofNative,idle,SignedCube.uniformLayer]
  have hd : cdepth (addressH m) = 1 := rfl
  refine ⟨allowed_append
    (allowed_append (allowed_place _ (addressH_allowed m fan cap)) op)
    (allowed_place _ (addressH_allowed m fan cap)), ?_, ?_⟩
  · dsimp only [projectedRaw]
    have app (u v : CProgram ((Fin 1 ⊕ Fin m) ⊕ R)) : cdepth (u++v) = cdepth u+cdepth v :=
      List.length_append
    rw [app,app,cplace_depth,hd]
    omega
  · have app (u v : CProgram ((Fin 1 ⊕ Fin m) ⊕ R)) :
        cgateCount (u++v) = cgateCount u+cgateCount v := by simp [cgateCount]
    dsimp only [projectedRaw]
    rw [app,app,count_place,hh]
    omega

theorem projected_resources {m : ℕ} {R : Type} [DecidableEq R] {fan cap : ℝ}
    (p : CProgram ((Fin 1 ⊕ Fin m) ⊕ R)) (op : Allowed fan cap p) :
    Allowed fan cap (projected p) ∧ cdepth (projected p) = cdepth p+2 ∧
      cgateCount (projected p) = cgateCount p+2*m := by
  obtain ⟨al,d,g⟩ := projectedRaw_resources p op
  exact ⟨allowed_place _ al,(cplace_depth _ _).trans d,(count_place _ _).trans g⟩

theorem projectedRaw_action {m : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (p : CProgram ((Fin 1 ⊕ Fin m) ⊕ R))
    (f : Ket (Fin 1 ⊕ Fin m) → Ket (Fin 1 ⊕ Fin m))
    (action : ∀ ψ, crun p (cleanInput ψ) = cleanInput (f ψ)) (ψ : Ket (Fin 1 ⊕ Fin m)) :
    crun (projectedRaw p) (cleanInput ψ) =
      cleanInput (crun (addressH m) (f (crun (addressH m) ψ))) := by
  dsimp only [projectedRaw]
  rw [crun_append,crun_append,idle_clean,action,idle_clean]

/-- Comparison work remains zero even when the input address is in an
arbitrary superposition. Only the two address Hadamards and the selected
data operations act inside that sector. -/
theorem projected_sector {m : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (p : CProgram ((Fin 1 ⊕ Fin m) ⊕ R))
    (f : Ket (Fin 1 ⊕ Fin m) → Ket (Fin 1 ⊕ Fin m))
    (action : ∀ ψ, crun p (cleanInput ψ) = cleanInput (f ψ)) (ψ : Ket (Fin 1 ⊕ Fin m)) :
    let e := Equiv.sumAssoc (Fin 1) (Fin m) R
    crun (projected p) (relabel e (cleanInput ψ)) =
      relabel e (cleanInput (crun (addressH m) (f (crun (addressH m) ψ)))) := by
  dsimp only [projected]
  rw [place_equiv,projectedRaw_action p f action]

private theorem address_average {m : ℕ}
    (branches : (Fin m → Bool) → (Ket (Fin 1) →ₗ[ℂ] Ket (Fin 1)))
    (ψ : Ket (Fin 1)) (x : Fin 1 → Bool) :
    crun (addressH m) (dispatch branches (crun (addressH m) (cleanInput ψ)))
      (Sum.elim x fun _ => false) = ((2 : ℂ)^m)⁻¹ * ∑ w : Fin m → Bool, branches w ψ x := by
  simp only [addressH,crun_ofNative]
  let s := Slots.scale^m
  let start : Ket (Fin 1 ⊕ Fin m) := run (addressNative m) (cleanInput ψ)
  have init (v : Fin 1 ⊕ Fin m → Bool) : start v = s*ψ (v ∘ Sum.inl) := by
    change run (addressNative m) (cleanInput ψ) v = _
    rw [clean_tensor]
    simp only [addressNative,parallel_run,run_nil,tensor,SignedCube.uniform_action,Fintype.card_fin,s]
    ring
  have act (w : Fin m → Bool) : dispatch branches start (Sum.elim x w) = s*branches w ψ x := by
    have e : Spectator.slice start w = s • ψ := by funext y; exact init (Sum.elim y w)
    change branches w (Spectator.slice start w) x = _
    rw [e,map_smul]
    rfl
  have exit : run (addressNative m) (dispatch branches start) (Sum.elim x fun _ => false) =
      s*s * ∑ w : Fin m → Bool, branches w ψ x := by
    have hh := congrFun (Spectator.parallel_right_slice [SignedCube.uniformLayer]
      (dispatch branches start) x) (fun _ => false)
    change run (addressNative m) (dispatch branches start) (Sum.elim x (fun _ => false)) = _ at hh
    rw [hh]
    change Pairing.Preparation.SlotSupport.transform (Spectator.rightSlice (dispatch branches start) x)
      (fun _ => false) = _
    rw [Pairing.Preparation.SlotSupport.transform_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    have coeff : Pairing.Preparation.SlotSupport.coefficient w (fun _ => false) = s := by
      simp [Pairing.Preparation.SlotSupport.coefficient,Slots.phase,s]
    change dispatch branches start (Sum.elim x w) * _ = _
    rw [act,coeff]
    ring
  change _ = _
  rw [exit]
  have hs : s*s = ((2 : ℂ)^m)⁻¹ := by
    dsimp [s]
    rw [←mul_pow,Slots.scale_sq,one_div,inv_pow]
  rw [hs]

/-- The physical wide Hadamard sandwich has the exact mean of the
phase-exact selected branches as its zero block. -/
theorem projected_block {m : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (p : CProgram ((Fin 1 ⊕ Fin m) ⊕ R))
    (branches : (Fin m → Bool) → (Ket (Fin 1) →ₗ[ℂ] Ket (Fin 1)))
    (action : ∀ ψ, crun p (cleanInput ψ) = cleanInput (dispatch branches ψ))
    (ψ : Ket (Fin 1)) (x : Fin 1 → Bool) :
    FreshBlocks.block (crun (projected p)) ψ x =
      ((2 : ℂ)^m)⁻¹ * ∑ w : Fin m → Bool, branches w ψ x := by
  let e := Equiv.sumAssoc (Fin 1) (Fin m) R
  change crun (projected p) (cleanInput ψ) (Sum.elim x fun _ => false) = _
  rw [←nested_input (A := Fin m) (B := R) ψ]
  rw [projected_sector p _ action]
  have coord : (Sum.elim x (fun _ => false)) ∘ e =
      Sum.elim (Sum.elim x (fun _ => false)) (fun _ => false) := by
    funext j
    rcases j with (l|a)|r <;> rfl
  simp only [relabel]
  rw [show (Sum.elim x (fun _ => false)) ∘ Equiv.sumAssoc (Fin 1) (Fin m) R = _ from coord]
  change cleanInput (A := R) _ (Sum.elim (Sum.elim x fun _ => false) (fun _ => false)) = _
  simp only [cleanInput,Sum.elim_inr,Sum.elim_comp_inl]
  rw [ite_eq_left (fun _ => trivial)]
  exact address_average branches ψ x

private theorem dyadicCoefficient_formula (a b c d : ℕ) (m : ℕ) :
    dyadicCoefficient a b c d (2^m) =
      ((2 : ℂ)^m)⁻¹ * ((a : ℂ)-b + ((c : ℂ)-d)*Complex.I) := by
  rw [←Complex.re_add_im (dyadicCoefficient a b c d (2^m))]
  simp only [dyadicCoefficient, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_natCast,
    Nat.cast_pow, Nat.cast_ofNat]
  push_cast
  ring

private theorem diagonal_average (m a b c d : ℕ) (tot : a+b+c+d = 2^m)
    (ψ : Ket (Fin 1)) (x : Fin 1 → Bool) :
    ((2 : ℂ)^m)⁻¹ * (∑ w : Fin m → Bool,
      select (diagonalMap 1) (diagonalBank a b c d) (IntervalFlags.addressValue m w) ψ x) =
      diagonalCoefficient (dyadicCoefficient a b c d (2^m)) x * ψ x := by
  let e := IntervalFlags.addressEquiv m
  let f := fun i : ℕ => select (diagonalMap 1) (diagonalBank a b c d) i
  have s : ∑ w : Fin m → Bool, f (IntervalFlags.addressValue m w) =
      ∑ i ∈ Finset.range (2^m), f i := by
    rw [←Fin.sum_univ_eq_sum_range]
    exact e.sum_comp (fun i => f i.val)
  have data : ∑ w : Fin m → Bool, f (IntervalFlags.addressValue m w) ψ x =
      (∑ w : Fin m → Bool, f (IntervalFlags.addressValue m w)) ψ x := by
    simp
  change ((2 : ℂ)^m)⁻¹*(∑ w : Fin m → Bool, f (IntervalFlags.addressValue m w) ψ x) = _
  have avg : (∑ i ∈ Finset.range (2^m), f i) =
      ((diagonalBank a b c d).map (fun entry => entry.1 • entry.2)).sum := by
    rw [←tot, ←diagonalBank_length, sum_select]
  rw [data, s, avg, dyadicCoefficient_formula]
  cases hv : x 0 <;>
    simp [diagonalBank, diagonalMap, diagonalCoefficient, hv, map_sub, map_add, map_mul,
      map_inv₀, map_pow, map_ofNat] <;> ring

/-- The arithmetic comparison tags and Hadamards yield the exact
Vasconcelos block, including its conjugate first diagonal entry. -/
theorem projected_diagonal_block {m : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (p : CProgram ((Fin 1 ⊕ Fin m) ⊕ R)) (a b c d : ℕ) (tot : a+b+c+d = 2^m)
    (action : ∀ ψ, crun p (cleanInput ψ) = cleanInput (dispatch (fun w =>
      select (diagonalMap 1) (diagonalBank a b c d) (IntervalFlags.addressValue m w)) ψ))
    (ψ : Ket (Fin 1)) (x : Fin 1 → Bool) :
    FreshBlocks.block (crun (projected p)) ψ x =
      diagonalCoefficient (dyadicCoefficient a b c d (2^m)) x * ψ x := by
  rw [projected_block p _ action]
  exact diagonal_average m a b c d tot ψ x

private def intervalScalar {m : ℕ} (a b c : ℕ) (x : Fin 1 ⊕ Fin m → Bool) : ℂ :=
  let n := IntervalFlags.addressValue m (x ∘ Sum.inr)
  Slots.phase (decide (n<a)) *
    (conditionPhase (decide (n<a+b)) (x (.inl 0)) *
      (Slots.phase (decide (n<a+b+c)) * (Complex.I * Slots.phase (x (.inl 0)))))

private theorem intervalScalar_norm {m : ℕ} (a b c : ℕ) (x : Fin 1 ⊕ Fin m → Bool) :
    ‖intervalScalar a b c x‖ = 1 := by
  have p (y : Bool) : ‖Slots.phase y‖ = 1 := by cases y <;> simp [Slots.phase]
  have cp (s t : Bool) : ‖conditionPhase s t‖ = 1 := by
    cases s <;> simp [conditionPhase,p]
  simp [intervalScalar,p,cp]

private def dispatchUnitary (m a b c : ℕ) :
    RegisterKet (Fin 1 ⊕ Fin m) ≃ₗᵢ[ℂ] RegisterKet (Fin 1 ⊕ Fin m) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun x =>
    let v := intervalScalar a b c x
    have hv : ‖v‖ = 1 := intervalScalar_norm a b c x
    { toLinearEquiv := LinearEquiv.smulOfNeZero ℂ ℂ v (by
        intro h
        simp [h] at hv)
      norm_map' y := by change ‖v*y‖ = _; rw [norm_mul,hv,one_mul] }

private theorem dispatchUnitary_action (m a b c d : ℕ) (tot : a+b+c+d = 2^m)
    (ψ : RegisterKet (Fin 1 ⊕ Fin m)) :
    (dispatchUnitary m a b c ψ).ofLp = dispatch (fun w =>
      select (diagonalMap 1) (diagonalBank a b c d) (IntervalFlags.addressValue m w)) ψ.ofLp := by
  funext x
  let n := IntervalFlags.addressValue m (x ∘ Sum.inr)
  have hn : n < a+b+c+d := tot ▸ IntervalFlags.addressValue_lt m _
  change intervalScalar a b c x * ψ.ofLp x =
    select (diagonalMap 1) (diagonalBank a b c d) n (Spectator.slice ψ.ofLp (x ∘ Sum.inr))
      (x ∘ Sum.inl)
  rw [select_phases a b c d n hn]
  have h : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext j; cases j <;> rfl
  simp only [intervalScalar,n,Spectator.slice,h,Function.comp_apply]
  ring

/-- The exact logical data/address signal, before projecting onto the
zero address. Physical comparison scratch is kept outside this unitary.
The three cumulative cutoffs determine the diagonal branch completely. -/
@[no_expose] def signal (m a b c : ℕ) :
    RegisterKet (Fin 1 ⊕ Fin m) ≃ₗᵢ[ℂ] RegisterKet (Fin 1 ⊕ Fin m) :=
  let h := continuousUnitary (addressH m) (nativePhase_ofNative (addressNative m))
  (h.trans (dispatchUnitary m a b c)).trans h

theorem signal_action (m a b c d : ℕ) (tot : a+b+c+d = 2^m)
    (ψ : RegisterKet (Fin 1 ⊕ Fin m)) :
    (signal m a b c ψ).ofLp = crun (addressH m) (dispatch (fun w =>
      select (diagonalMap 1) (diagonalBank a b c d) (IntervalFlags.addressValue m w))
      (crun (addressH m) ψ.ofLp)) := by
  let h := continuousUnitary (addressH m) (nativePhase_ofNative (addressNative m))
  have ha (v : RegisterKet (Fin 1 ⊕ Fin m)) :
      (h v).ofLp = crun (addressH m) v.ofLp := continuousUnitary_apply _ _ _
  change (h (dispatchUnitary m a b c (h ψ))).ofLp = _
  rw [ha,dispatchUnitary_action m a b c d tot,ha]

/-- The full raw register with zero comparison scratch realizes the
exact signal. Its adjoint therefore also preserves this sector. -/
theorem projectedRaw_signal_sector {m : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (p : CProgram ((Fin 1 ⊕ Fin m) ⊕ R)) (a b c d : ℕ) (tot : a+b+c+d = 2^m)
    (action : ∀ ψ, crun p (cleanInput ψ) = cleanInput (dispatch (fun w =>
      select (diagonalMap 1) (diagonalBank a b c d) (IntervalFlags.addressValue m w)) ψ)) :
    VasconcelosWideAddressAmplification.CleanSector (projectedRaw p) (signal m a b c) := by
  intro ψ
  rw [projectedRaw_action p _ action,signal_action m a b c d tot]

/-- The unitary signal's zero-address block is the exact dyadic
weighted diagonal needed for address-only amplification. -/
theorem signal_diagonal_block (m a b c d : ℕ) (tot : a+b+c+d = 2^m)
    (ψ : RegisterKet (Fin 1)) (x : Fin 1 → Bool) :
    signal m a b c (cleanEmbedding (Fin 1) (Fin m) ψ) (Sum.elim x fun _ => false) =
      diagonalCoefficient (dyadicCoefficient a b c d (2^m)) x * ψ x := by
  have ein : (cleanEmbedding (Fin 1) (Fin m) ψ).ofLp = cleanInput ψ.ofLp :=
    funext (cleanEmbedding_apply ψ)
  change (signal m a b c (cleanEmbedding (Fin 1) (Fin m) ψ)).ofLp
    (Sum.elim x fun _ => false) = _
  rw [signal_action m a b c d tot,ein,address_average]
  exact diagonal_average m a b c d tot ψ.ofLp x

end
end DepthReduction.Exact.VasconcelosWideDispatcher

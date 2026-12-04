module

public import DepthReduction.Exact.SelectContinuous

/-! # Theorem 2.3: physical depth and magic presentations of one action -/

@[expose] public section

namespace DepthReduction.Exact.FastCollapse

open Circuit LocalParallel GeneralizedParallel
open Paper.Composition (Register)
open AbsoluteCollapse (PolynomialWidth)

noncomputable section

/-- Keep the physical schedule and a separated presentation of its action
on the same wires. A private scalar phase on a disjoint wire fixes the
clean action exactly while running in parallel with the physical schedule. -/
theorem phase_one_presentation_736 {W A : Type} [Fintype W] [DecidableEq W]
    [Fintype A] [DecidableEq A] (p : CProgram (W ⊕ A))
    (ok : NativePhase p) (d : cdepth p ≤ 736) (U : Ket W → Ket W) (h : CClean p U) :
    ∃ q r : CProgram (W ⊕ (A ⊕ Unit)),
      NativePhase q ∧ cdepth q ≤ 736 ∧
      NativePhase r ∧ MagicLevel r 736 ∧ cdepth r ≤ 1472 ∧
      (∀ ψ, crun q (cleanInput ψ) = cleanInput (U ψ)) ∧ crun r = crun q := by
  obtain ⟨q, qo, qd, action⟩ := Select.remove_common_phase p ok U h
  have dep : cdepth q ≤ 736 := qd.trans (max_le d (by decide))
  obtain ⟨r, ro, magic, rd, same⟩ := separated_magic_736 q qo dep
  exact ⟨q, r, qo, dep, ro, magic, rd, action, funext same⟩

private theorem with_presentation
    (Source : ∀ {W : Type} [DecidableEq W], CProgram W → Prop)
    (build : ∃ P Q : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (p : CProgram W),
      Source p → ∃ (R : Register) (q : CProgram (W ⊕ R.Wire)),
        NativePhase q ∧ CClean q (crun p) ∧ cdepth q ≤ 736 ∧
        MagicNormalization.nativeTDepth q ≤ 736 ∧
        Fintype.card (W ⊕ R.Wire) ≤ P*(Fintype.card W+4)^Q) :
    ∃ P Q : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (p : CProgram W),
      Source p → ∃ (R : Register) (q r : CProgram (W ⊕ R.Wire)),
        NativePhase q ∧ cdepth q ≤ 736 ∧
        NativePhase r ∧ MagicLevel r 736 ∧ cdepth r ≤ 1472 ∧
        Fintype.card (W ⊕ R.Wire) ≤ P*(Fintype.card W+4)^Q ∧
        (∀ ψ, crun q (cleanInput ψ) = cleanInput (crun p ψ)) ∧ crun r = crun q := by
  obtain ⟨P, Q, build⟩ := build
  have pol : PolynomialWidth (fun n => P*(n+4)^Q+1) :=
    (show PolynomialWidth (fun n => P*(n+4)^Q) from ⟨P, Q, fun _ => le_rfl⟩).add
      (PolynomialWidth.constant 1)
  obtain ⟨B, E, bound⟩ := pol
  refine ⟨B, E, fun p hp => ?_⟩
  obtain ⟨A, a, ao, ac, ad, _, aw⟩ := build p hp
  obtain ⟨q, r, qo, qd, ro, rm, rd, action, same⟩ := phase_one_presentation_736 a ao ad _ ac
  let unit : Register := ⟨Unit, inferInstance, inferInstance⟩
  refine ⟨A.sum unit, q, r, qo, qd, ro, rm, rd, ?_, action, same⟩
  simp only [Register.sum, Fintype.card_sum, Fintype.card_unit, unit] at aw ⊢
  rw [← Nat.add_assoc]
  exact (Nat.add_le_add_right aw 1).trans (bound _)

/-- The fixed-depth generalized-gate clause of Theorem 2.3. The 736
physical clocks and the 736 local magic stages bound two presentations
with identical full-space action on the same polynomial-width register. -/
theorem generalized_phase_one_magic_736 (d : ℕ) :
    ∃ P Q : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (p : CProgram W),
      Generalized p → cdepth p ≤ d → ∃ (R : Register) (q r : CProgram (W ⊕ R.Wire)),
        NativePhase q ∧ cdepth q ≤ 736 ∧
        NativePhase r ∧ MagicLevel r 736 ∧ cdepth r ≤ 1472 ∧
        Fintype.card (W ⊕ R.Wire) ≤ P*(Fintype.card W+4)^Q ∧
        (∀ ψ, crun q (cleanInput ψ) = cleanInput (crun p ψ)) ∧ crun r = crun q := by
  have build := generalized_736 d
  obtain ⟨P, Q, theoremFor⟩ := build
  obtain ⟨B, E, bound⟩ := with_presentation (fun p => Generalized p ∧ cdepth p ≤ d)
    ⟨P, Q, fun p h => theoremFor p h.1 h.2⟩
  exact ⟨B, E, fun p ok dep => bound p ⟨ok, dep⟩⟩

/-- The fixed input magic level clause, including arbitrarily long
Clifford separators. The output uses the same absolute bounds. -/
theorem magic_phase_one_magic_736 (k : ℕ) :
    ∃ P Q : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (p : CProgram W),
      MagicLevel p k → ∃ (R : Register) (q r : CProgram (W ⊕ R.Wire)),
        NativePhase q ∧ cdepth q ≤ 736 ∧
        NativePhase r ∧ MagicLevel r 736 ∧ cdepth r ≤ 1472 ∧
        Fintype.card (W ⊕ R.Wire) ≤ P*(Fintype.card W+4)^Q ∧
        (∀ ψ, crun q (cleanInput ψ) = cleanInput (crun p ψ)) ∧ crun r = crun q :=
  with_presentation (fun p => MagicLevel p k) (magic_736 k)

/-- Parham's local blocks may have any fixed depth. Insert an empty local
clock after a Clifford separator and use empty separators between the
local clocks. This preserves the action, including for empty blocks. -/
theorem magicLevel_of_bounded_blocks {W : Type} [DecidableEq W]
    (ss : List (Program W × CProgram W)) (tail : Program W) (d : ℕ)
    (cliff : ∀ s ∈ ss, GeneralClifford.IsClifford s.1)
    (localOk : ∀ s ∈ ss, ∀ l ∈ s.2, l.Local 2)
    (dep : ∀ s ∈ ss, cdepth s.2 ≤ d) (tailCliff : GeneralClifford.IsClifford tail) :
    ∃ p : CProgram W, MagicLevel p ((d+1)*ss.length) ∧
      crun p = crun (ss.flatMap (fun s => ofNative s.1 ++ s.2) ++ ofNative tail) := by
  let idle : CLayer W := ⟨[], by simp⟩
  let stages (s : Program W × CProgram W) : List (Program W × CLayer W) :=
    (s.1, idle) :: s.2.map (fun l => ([], l))
  let m : MagicPresentation W := ⟨ss.flatMap stages, tail, by
      intro s hs
      obtain ⟨block, hb, hs⟩ := List.mem_flatMap.mp hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact cliff _ hb
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs
        simp [GeneralClifford.IsClifford],
    by
      intro s hs
      obtain ⟨block, hb, hs⟩ := List.mem_flatMap.mp hs
      rcases List.mem_cons.mp hs with rfl | hs
      · simp [idle, CLayer.Local]
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
        exact localOk _ hb l hl,
    tailCliff⟩
  have count : (ss.flatMap stages).length ≤ (d+1)*ss.length := by
    induction ss with
    | nil => simp
    | cons s ss ih =>
      have hs := dep s List.mem_cons_self
      have ih := ih (fun s h => cliff s (List.mem_cons_of_mem _ h))
        (fun s h => localOk s (List.mem_cons_of_mem _ h))
        (fun s h => dep s (List.mem_cons_of_mem _ h))
      simp only [cdepth] at hs
      have ls : (stages s).length = s.2.length + 1 := by simp [stages]
      simp only [List.flatMap_cons, List.length_append, ls, List.length_cons,
        Nat.mul_add, Nat.mul_one]
      omega
  have flatten (s : Program W × CProgram W) :
      (stages s).flatMap (fun t => ofNative t.1 ++ [t.2]) = ofNative s.1 ++ [idle] ++ s.2 := by
    simp [stages, ofNative, List.flatMap_map, List.append_assoc]
  have action : ∀ (bs : List (Program W × CProgram W)) (ψ : Ket W),
      crun ((bs.flatMap stages).flatMap (fun t => ofNative t.1 ++ [t.2])) ψ =
        crun (bs.flatMap (fun s => ofNative s.1 ++ s.2)) ψ := by
    intro bs
    induction bs with
    | nil => simp
    | cons s bs ih =>
      intro ψ
      rw [List.flatMap_cons, List.flatMap_append, flatten, List.flatMap_cons,
        crun_append, crun_append, ih]
      simp only [crun_append]
      rfl
  refine ⟨m.flatten, ⟨m, count, rfl⟩, funext (fun ψ => ?_)⟩
  rw [MagicPresentation.flatten, crun_append, crun_append]
  exact congrArg (crun (ofNative tail)) (action ss ψ)

/-- Allow the fixed input level to use fixed-depth local blocks, as in
Parham's definition, and keep the same absolute output bounds. -/
theorem magic_blocks_phase_one_736 (k d : ℕ) :
    ∃ P Q : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (ss : List (Program W × CProgram W)) (tail : Program W), ss.length ≤ k →
      (∀ s ∈ ss, GeneralClifford.IsClifford s.1) →
      (∀ s ∈ ss, ∀ l ∈ s.2, l.Local 2) →
      (∀ s ∈ ss, cdepth s.2 ≤ d) → GeneralClifford.IsClifford tail →
      ∃ (R : Register) (q r : CProgram (W ⊕ R.Wire)),
        NativePhase q ∧ cdepth q ≤ 736 ∧
        NativePhase r ∧ MagicLevel r 736 ∧ cdepth r ≤ 1472 ∧
        Fintype.card (W ⊕ R.Wire) ≤ P*(Fintype.card W+4)^Q ∧
        (∀ ψ, crun q (cleanInput ψ) =
          cleanInput (crun (ss.flatMap (fun s => ofNative s.1 ++ s.2) ++ ofNative tail) ψ)) ∧
        crun r = crun q := by
  obtain ⟨P, Q, build⟩ := magic_phase_one_magic_736 ((d+1)*k)
  refine ⟨P, Q, fun ss tail hk hc hl hd ht => ?_⟩
  obtain ⟨p, ⟨m, hm, eq⟩, action⟩ := magicLevel_of_bounded_blocks ss tail d hc hl hd ht
  have magic : MagicLevel p ((d+1)*k) :=
    ⟨m, hm.trans (Nat.mul_le_mul_left (d+1) hk), eq⟩
  obtain ⟨R, q, r, qo, qd, ro, rm, rd, w, act, same⟩ := build p magic
  exact ⟨R, q, r, qo, qd, ro, rm, rd, w, fun ψ => by rw [act, action], same⟩

/-- Theorem 2.3's serial coefficient also suffices for literal phase-one
action. One correction applies to the entire output schedule. -/
theorem serial_phase_one_736 (c : ℕ) :
    ∃ P Q : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (p : CProgram W),
      Generalized p → ∀ f : ℕ, cdepth p ≤ c*f →
      ∃ q : CProgram (W ⊕ (Fin (P*(Fintype.card W+4)^Q) ⊕ Unit)),
        NativePhase q ∧ cdepth q ≤ 736*f ∧
        ∀ ψ, crun q (cleanInput ψ) = cleanInput (crun p ψ) := by
  obtain ⟨P, Q, build⟩ := serial_736 c
  refine ⟨P, Q, fun p ok f len => ?_⟩
  cases f with
  | zero =>
    have eq : p = [] := List.length_eq_zero_iff.mp (by simpa [cdepth] using len)
    subst p
    exact ⟨[], nativePhase_ofNative [], Nat.zero_le _, fun _ => rfl⟩
  | succ f =>
    obtain ⟨a, ao, ac, ad⟩ := build p ok (f+1) len
    obtain ⟨q, qo, qd, action⟩ := Select.remove_common_phase a ao _ ac
    exact ⟨q, qo, qd.trans (max_le ad (by omega)), action⟩

end
end DepthReduction.Exact.FastCollapse

module

public import DepthReduction.Manuscript.MergePassAuxInit

/-! # The final block and the output swaps of the merge pass

Helper for `Manuscript.MergePass` (arXiv v1, counting.tex,
`lem:general-merge`(b), `lem:count`, `lem:pass-compose`(d)
steps 3–4).

* `write_fam`: the label write `K10` (`Kernels.label_write`) on a family of
  `|+⟩` targets: `H_t (-1)^{Σ_i f_i t_i}` on `scale^{#t} · A` gives
  `A · ∏_i [t_i = f_i]`;
* `run_outSwaps`: the output swaps permute the wires (`swapsMap`);
* ownership: the output owner of a wire (`outOwner`) is the last pair holding
  it (`outOwner_last`), it exists for every wire of a pair
  (`outOwner_isSome`), and the live positions and frames after the last
  stage are read at the output owner (`live_last`, `frameAt_last`).
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace DepthReduction.Manuscript.Merge

open Circuit Bank Pair PairData TerminalChain Paper.Composition

noncomputable section

/-! ## The label write on a family of targets -/

section WriteFam

variable {W ι : Type*} [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]

theorem label_write' (v w : Bool) :
    ∑ b : Bool, hFactor true w b * (Slots.scale * Slots.phase (v && b)) =
      if w = v then 1 else 0 := by
  have h := Kernels.label_write v w
  rw [← h]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [hFactor, ite_true]
  rw [Bool.and_comm w b]
  ring

/-- **K10 on a family** (`sec:full-merge`, terminal targets): Hadamards on
the targets `t i` after the phase `(-1)^{Σ_i f_i t_i}`, applied to
`|+⟩^{⊗ι} ⊗ A` (`A` and the `f_i` reading no target), leave the indicator
`∏_i [t_i = f_i]`. -/
theorem write_fam (t : ι → W) (ht : Function.Injective t) (s : W → Bool)
    (hs : ∀ w, s w = true → ∃ i, t i = w) (hst : ∀ i, s (t i) = true)
    (f : ι → (W → Bool) → Bool)
    (hf : ∀ i z z', (∀ w, (∀ j, t j ≠ w) → z w = z' w) → f i z = f i z')
    (A : (W → Bool) → ℂ) (hA : ∀ z z', (∀ w, (∀ j, t j ≠ w) → z w = z' w) → A z = A z')
    (z : W → Bool) :
    ∑ y, hKernel s z y * ((∏ i, (Slots.scale * Slots.phase (f i y && y (t i)))) * A y) =
      A z * ∏ i, (if z (t i) = f i z then 1 else 0) := by
  rw [sum_hKernel_fam ht s hs]
  have hm : ∀ v : ι → Bool, ∀ w, (∀ j, t j ≠ w) → mergeE t z v w = z w :=
    fun v w hw => mergeE_out t z v w hw
  have e : ∀ v : ι → Bool,
      (∏ i, hFactor (s (t i)) (z (t i)) (v i)) *
        ((∏ i, (Slots.scale * Slots.phase (f i (mergeE t z v) && mergeE t z v (t i)))) *
          A (mergeE t z v)) =
      A z * ∏ i, (hFactor true (z (t i)) (v i) * (Slots.scale * Slots.phase (f i z && v i))) := by
    intro v
    rw [hA _ z (hm v)]
    simp only [hst, mergeE_e ht, fun i => hf i (mergeE t z v) z (hm v), Finset.prod_mul_distrib]
    ring
  simp only [e, ← Finset.mul_sum]
  congr 1
  rw [← Fintype.prod_sum (fun i b => hFactor true (z (t i)) b * (Slots.scale * Slots.phase (f i z && b)))]
  exact Finset.prod_congr rfl fun i _ => label_write' _ _

end WriteFam

/-! ## The output swaps -/

/-- Three CNOTs swap two wires (the output relabeling `Y → W_out` of
`C_out`). -/
theorem run_swapProg {W : Type} [DecidableEq W] (u v : W) (h : u ≠ v) (ψ : Ket W) :
    run (swapProg u v h) ψ = fun z => ψ (z ∘ Equiv.swap u v) := by
  funext z
  simp only [swapProg, serial, List.map_cons, List.map_nil, run_cons, run_nil, sweep_cons,
    sweep_nil, Gate.act]
  congr 1
  funext w
  simp only [Function.comp_apply, flipTargets, Finset.mem_singleton]
  by_cases hw : w = u
  · subst hw; simp [h, Equiv.swap_apply_left]; cases z w <;> cases z v <;> rfl
  · by_cases hv : w = v
    · subst hv
      simp [Ne.symm h, Equiv.swap_apply_right]
      cases z u <;> cases z w <;> simp [h]
    · simp [hw, hv, Equiv.swap_apply_of_ne_of_ne hw hv]

section Swaps

variable {c : ActiveChain} {V : Type} [Fintype V] [DecidableEq V]

variable (c V) in
/-- The swap of the old wire `a` with its output wire (identity if `a` has
no output). -/
def swapOf (a : c.Register) : Wl c V → Wl c V :=
  match outRes c a with
  | none => id
  | some r => Equiv.swap (.inl (.inl a)) (.inr r)

variable (c V) in
/-- The wire permutation of a list of output swaps, as a map of positions:
the word after the swaps is `z`, before them `z ∘ swapsMap l`. -/
def swapsMap : List c.Register → Wl c V → Wl c V
  | [] => id
  | a :: l => swapsMap l ∘ swapOf c V a

theorem run_swapOf (a : c.Register) (ψ : Ket (Wl c V)) :
    run ((outRes c a).elim [] fun r => swapProg (.inl (.inl a)) (.inr r) (by simp)) ψ =
      fun z => ψ (z ∘ swapOf c V a) := by
  unfold swapOf
  cases outRes c a with
  | none => rfl
  | some r => exact run_swapProg _ _ _ ψ

theorem run_swaps (l : List c.Register) (ψ : Ket (Wl c V)) :
    run (l.flatMap fun a => (outRes c a).elim [] fun r =>
        swapProg (.inl (.inl a)) (.inr r) (by simp)) ψ =
      fun z => ψ (z ∘ swapsMap c V l) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, run_append, run_swapOf, ih]
    rfl

theorem run_outSwaps (ψ : Ket (Wl c V)) :
    run (outSwaps c V) ψ = fun z => ψ (z ∘ swapsMap c V (Finset.univ : Finset c.Register).toList) :=
  run_swaps _ ψ

/-- The wires moved by the swap of `a`. -/
def Moved (a : c.Register) (w : Wl c V) : Prop :=
  ∃ r, outRes c a = some r ∧ (w = .inl (.inl a) ∨ w = .inr r)

theorem swapOf_fix {a : c.Register} {w : Wl c V} (h : ¬ Moved a w) : swapOf c V a w = w := by
  unfold swapOf
  cases hr : outRes c a with
  | none => rfl
  | some r =>
    exact Equiv.swap_apply_of_ne_of_ne (fun e => h ⟨r, hr, Or.inl e⟩) (fun e => h ⟨r, hr, Or.inr e⟩)

theorem swapsMap_fix {l : List c.Register} {w : Wl c V} (h : ∀ a ∈ l, ¬ Moved a w) :
    swapsMap c V l w = w := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [swapsMap, Function.comp_apply]
    rw [swapOf_fix (h a (by simp)), ih fun b hb => h b (by simp [hb])]

theorem swapsMap_one {l : List c.Register} (hl : l.Nodup) {a : c.Register} (ha : a ∈ l)
    {w : Wl c V} (h1 : ∀ b ∈ l, b ≠ a → ¬ Moved b w)
    (h2 : ∀ b ∈ l, b ≠ a → ¬ Moved b (swapOf c V a w)) :
    swapsMap c V l w = swapOf c V a w := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [swapsMap, Function.comp_apply]
    rcases List.nodup_cons.mp hl with ⟨hb, hl⟩
    by_cases e : b = a
    · subst e
      exact swapsMap_fix fun d hd => h2 d (by simp [hd]) (fun e => hb (e ▸ hd))
    · rw [swapOf_fix (h1 b (by simp) e)]
      exact ih hl (by simpa [Ne.symm e] using ha) (fun d hd => h1 d (by simp [hd]))
        (fun d hd => h2 d (by simp [hd]))

end Swaps

/-! ## Output ownership -/

section Owner

variable {c : ActiveChain}

theorem uses_lt {i : ℕ} {a : c.Name} (h : uses c i a = true) : i < c.banks.length := by
  obtain ⟨t, ht, _⟩ := (uses_iff i a).mp h
  exact lt_of_mem_bankAt ht

/-- A wire of pair `J` lies in the range of the pairs. -/
theorem inPair_lt (h : IsHD c) {J : ℕ} {a : c.Name} (hJ : inPair c J a = true) : J < nPairs c := by
  unfold nPairs
  simp only [inPair, Bool.or_eq_true, Bool.and_eq_true] at hJ
  rcases hJ with (⟨_, hu⟩ | hc) | ⟨_, hu⟩
  · have := uses_lt hu; omega
  · have := (h.inRange _ _ hc).2; omega
  · have := uses_lt hu; omega

/-- A wire of the two adjacent pairs `K`, `K+1` is a `Y_2` wire of pair `K`
read by bank `2K+2`. -/
theorem inPair_succ (h : IsHD c) {K : ℕ} {a : c.Name} (hK : inPair c K a = true)
    (hK1 : inPair c (K + 1) a = true) :
    c.cut (2 * K) a = false ∧ c.cut (2 * K + 1) a = false ∧ uses c (2 * K + 2) a = true := by
  obtain ⟨-, ht⟩ := inPair_adj h hK hK1 (by omega)
  obtain ⟨hc, hb⟩ := (isTwoSided_iff K a).mp ht
  have hu := ((route_both_iff K a).mp hb).2
  refine ⟨?_, ?_, hu⟩
  · cases e : c.cut (2 * K) a
    · rfl
    · have := h.unique _ _ _ e hc; omega
  · cases e : c.cut (2 * K + 1) a
    · rfl
    · have := h.unique _ _ _ e hc; omega

theorem outAt_spec {J : Fin (nPairs c)} {a : c.Register} {y : ActiveY c J}
    (hy : outAt c J a = some y) : y.1 = a := by
  unfold outAt at hy
  split_ifs at hy; cases hy; rfl

/-- The output owner is the last pair holding the wire. -/
theorem outAt_last (h : IsHD c) {J : Fin (nPairs c)} {a : c.Register} {y : ActiveY c J}
    (hy : outAt c J a = some y) {K : ℕ} (hK : J.1 < K) : inPair c K a.1 = false := by
  cases e : inPair c K a.1
  · rfl
  · exfalso
    unfold outAt at hy
    split_ifs at hy with h1 h2
    obtain ⟨rfl, -⟩ := inPair_adj h h1 e hK
    obtain ⟨c0, c1, hu⟩ := inPair_succ h h1 e
    apply h2
    refine ⟨?_, hu⟩
    simp [ySide, c0, c1]

theorem outAt_some (_h : IsHD c) {J : Fin (nPairs c)} {a : c.Register} (hJ : inPair c J a.1 = true)
    (hlast : inPair c (J.1 + 1) a.1 = false) : outAt c J a = some ⟨a, hJ⟩ := by
  unfold outAt
  rw [dite_eq_left hJ, ite_eq_right]
  rintro ⟨h2, hu⟩
  have hc : c.cut (2 * J.1 + 2) a.1 = true := by
    simp only [ySide] at h2
    split_ifs at h2 with e0 e1
    simp only [inPair, Bool.or_eq_true, Bool.and_eq_true] at hJ
    rcases hJ with (⟨e, _⟩ | e) | ⟨e, _⟩
    · exact absurd e (by simpa using e0)
    · exact absurd e (by simpa using e1)
    · exact e
  have : inPair c (J.1 + 1) a.1 = true := by
    simp only [inPair, show 2 * (J.1 + 1) = 2 * J.1 + 2 by ring, hc, hu, Bool.and_self,
      Bool.true_or]
  rw [this] at hlast; cases hlast

theorem outOwner_spec {a : c.Register} {x : Σ J : Fin (nPairs c), ActiveY c J}
    (hx : outOwner c a = some x) : outAt c x.1 a = some x.2 := by
  obtain ⟨J, -, hJ⟩ := List.exists_of_findSome?_eq_some hx
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hJ
  exact hy

/-- The output owner of a wire of the last pair `K` holding it is `K`. -/
theorem outOwner_eq (h : IsHD c) {K : Fin (nPairs c)} {a : c.Register} (hK : inPair c K a.1 = true)
    (hlast : inPair c (K.1 + 1) a.1 = false) : outOwner c a = some ⟨K, ⟨a, hK⟩⟩ := by
  have hs := outAt_some h hK hlast
  cases e : outOwner c a with
  | none =>
    exfalso
    have := List.findSome?_eq_none_iff.mp e K (List.mem_finRange K)
    rw [hs] at this; cases this
  | some x =>
    obtain ⟨J, y⟩ := x
    have hy := outOwner_spec e
    have hya := outAt_spec hy
    have hJK : J = K := by
      rcases lt_trichotomy J.1 K.1 with hl | hl | hl
      · have := outAt_last h hy hl; rw [this] at hK; cases hK
      · exact Fin.ext hl
      · have h3 := outAt_last h hs hl
        change outAt c J a = some y at hy
        unfold outAt at hy; rw [dite_eq_right (by simp [h3])] at hy; cases hy
    subst hJK
    have : y = ⟨a, hK⟩ := Subtype.ext hya
    subst this
    rfl

theorem outOwner_none {a : c.Register} (h : ∀ J : Fin (nPairs c), inPair c J a.1 = false) :
    outOwner c a = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro J _
  unfold outAt
  rw [dite_eq_right (by simp [h J])]
  rfl

theorem outRes_spec {a : c.Register} {r : Res c} (hr : outRes c a = some r) :
    ∃ x : Σ J : Fin (nPairs c), ActiveY c J, outAt c x.1 a = some x.2 ∧
      r = .inl ⟨x.1, ⟨PairWire.work (P := pairData c x.1) x.2, rfl⟩⟩ := by
  unfold outRes at hr
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hr
  exact ⟨x, outOwner_spec hx, rfl⟩

theorem outRes_injective {a b : c.Register} {r : Res c} (ha : outRes c a = some r)
    (hb : outRes c b = some r) : a = b := by
  obtain ⟨⟨J, y⟩, hy, rfl⟩ := outRes_spec ha
  obtain ⟨⟨J', y'⟩, hy', e⟩ := outRes_spec hb
  simp only [Sum.inl.injEq, Sigma.mk.injEq] at e
  obtain ⟨rfl, e⟩ := e
  have e' := congrArg Subtype.val (eq_of_heq e)
  simp only [PairWire.work.injEq] at e'
  subst e'
  rw [← outAt_spec hy, outAt_spec hy']

end Owner

/-! ## Live positions and frames read at the output owner -/

section Live

variable {c : ActiveChain} {V : Type} [Fintype V] [DecidableEq V]

theorem live_inr (J : ℕ) (v : V) : live (c := c) V J (.inr v) = .inl (.inr v) := by
  induction J with
  | zero => rfl
  | succ J ih => exact ih

theorem live_last {J K : ℕ} (hKJ : K < J) (hK : K < nPairs c) {a : c.Register}
    (hin : inPair c K a.1 = true) (hlast : ∀ K', K < K' → K' < J → inPair c K' a.1 = false) :
    live (c := c) V J (.inl a) =
      headW ⟨⟨K, hK⟩, ⟨PairWire.work (P := pairData c K) ⟨a, hin⟩, rfl⟩⟩ := by
  induction J with
  | zero => omega
  | succ J ih =>
    simp only [live]
    rcases Nat.lt_or_ge K J with hl | hl
    · rw [dite_eq_right (by rw [hlast J hl (by omega)]; simp), ih hl fun K' h1 h2 => hlast K' h1 (by omega)]
    · have : K = J := by omega
      subst this
      rw [dite_eq_left ⟨hK, hin⟩]

theorem live_none {J : ℕ} {a : c.Register} (h : ∀ K < J, K < nPairs c → inPair c K a.1 = false) :
    live (c := c) V J (.inl a) = .inl (.inl a) := by
  induction J with
  | zero => rfl
  | succ J ih =>
    simp only [live]
    rw [dite_eq_right (fun hh => by rw [h J (by omega) hh.1] at hh; exact absurd hh.2 (by simp)),
      ih fun K hK => h K (by omega)]

theorem frameAt_inr (J : ℕ) (z : Wl c V → Bool) (v : V) :
    (frameAt V J z).x (.inr v) = false ∧ (frameAt V J z).z (.inr v) = false := by
  cases J <;> exact ⟨rfl, rfl⟩

theorem frameAt_last {J K : ℕ} (hKJ : K < J) (hK : K < nPairs c) {a : c.Register}
    (hin : inPair c K a.1 = true) (hlast : ∀ K', K < K' → K' < J → inPair c K' a.1 = false)
    (z : Wl c V → Bool) :
    (frameAt V J z).x (.inl a) = pairFrameX ⟨K, hK⟩ z ⟨a, hin⟩ ∧
      (frameAt V J z).z (.inl a) = pairFrameZ ⟨K, hK⟩ z ⟨a, hin⟩ := by
  induction J with
  | zero => omega
  | succ J ih =>
    simp only [frameAt]
    rcases Nat.lt_or_ge K J with hl | hl
    · have hn : ¬ (J < nPairs c ∧ inPair c J a.1 = true) := by
        rw [hlast J hl (by omega)]; simp
      rw [dite_eq_right hn, dite_eq_right hn]
      exact ih hl fun K' h1 h2 => hlast K' h1 (by omega)
    · have : K = J := by omega
      subst this
      rw [dite_eq_left ⟨hK, hin⟩, dite_eq_left ⟨hK, hin⟩]
      exact ⟨rfl, rfl⟩

theorem frameAt_none {J : ℕ} {a : c.Register} (h : ∀ K < J, K < nPairs c → inPair c K a.1 = false)
    (z : Wl c V → Bool) :
    (frameAt V J z).x (.inl a) = false ∧ (frameAt V J z).z (.inl a) = false := by
  induction J with
  | zero => exact ⟨rfl, rfl⟩
  | succ J ih =>
    simp only [frameAt]
    have hn : ¬ (J < nPairs c ∧ inPair c J a.1 = true) :=
      fun hh => by rw [h J (by omega) hh.1] at hh; exact absurd hh.2 (by simp)
    rw [dite_eq_right hn, dite_eq_right hn]
    exact ih fun K hK => h K (by omega)

end Live

/-! ## The transcript wires -/

section Proc

variable {c : ActiveChain} {V : Type} [Fintype V] [DecidableEq V]

theorem dataPosN_cases (K : ℕ) (hK : K < nPairs c) (a : ActiveY c K) :
    (∃ b, dataPosN c K hK a = .old b) ∨ ∃ w, dataPosN c K hK a = .wire w := by
  cases K with
  | zero => exact Or.inl ⟨_, rfl⟩
  | succ K =>
    simp only [dataPosN]
    split
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩

theorem pairPos_cases (K : Fin (nPairs c)) (w : PairWire (pairData c K)) :
    (∃ b, pairPos c K w = .old b) ∨ ∃ r, pairPos c K w = .wire r := by
  unfold pairPos
  rcases (pairData c K).dataSplit w with a | r
  · exact dataPosN_cases K.1 K.2 a
  · exact Or.inr ⟨_, rfl⟩

/-- A wire of a pair sits on an old wire or on a fresh head. -/
theorem pw_cases (K : Fin (nPairs c)) (w : PairWire (pairData c K)) :
    (∃ a, pw (V := V) K w = .inl (.inl a)) ∨ ∃ r, pw (V := V) K w = headW r := by
  unfold pw pairPosP pairPos
  rcases (pairData c K).dataSplit w with a | r
  · rcases dataPosN_cases K.1 K.2 a with ⟨b, hb⟩ | ⟨r, hr⟩
    · left; refine ⟨b, ?_⟩; simp only [Sum.elim_inl]; rw [hb]; rfl
    · right; refine ⟨r, ?_⟩; simp only [Sum.elim_inl]; rw [hr]; rfl
  · right; exact ⟨_, rfl⟩

theorem processed_iff {J : ℕ} {w : Wl c V} :
    Processed J w ↔ ∃ K < J, ∃ hK : K < nPairs c, NewProc ⟨K, hK⟩ w := by
  induction J with
  | zero => simp [Processed]
  | succ J ih =>
    simp only [Processed, ih]
    constructor
    · rintro (⟨K, hK, hKn, hw⟩ | ⟨hJ, hw⟩)
      · exact ⟨K, by omega, hKn, hw⟩
      · exact ⟨J, by omega, hJ, hw⟩
    · rintro ⟨K, hK, hKn, hw⟩
      rcases Nat.lt_or_ge K J with hl | hl
      · exact Or.inl ⟨K, hl, hKn, hw⟩
      · obtain rfl : K = J := by omega
        exact Or.inr ⟨hKn, hw⟩

theorem processed_of_newProc {J K : ℕ} (hKJ : K < J) (hK : K < nPairs c) {w : Wl c V}
    (hw : NewProc ⟨K, hK⟩ w) : Processed J w :=
  processed_iff.mpr ⟨K, hKJ, hK, hw⟩

theorem processed_mono {J J' : ℕ} (hJ : J ≤ J') {w : Wl c V} (hw : Processed J w) :
    Processed J' w := by
  obtain ⟨K, hK, hKn, h⟩ := processed_iff.mp hw
  exact processed_of_newProc (by omega) hKn h

theorem processed_recView {J : ℕ} {K : Fin (nPairs c)} (hK : K.1 < J) (v : (pairData c K).Rec) :
    Processed J (pw (V := V) K v.1) :=
  processed_of_newProc hK K.2 (Or.inl ⟨v, rfl⟩)

theorem processed_copy {J : ℕ} (u : Copy c) (hu : u.1.1.1 < J) : Processed J (copyW (V := V) u) :=
  processed_of_newProc hu u.1.1.2 (Or.inr (Or.inl ⟨u, rfl, rfl⟩))

theorem processed_ret {J : ℕ} (x : RetT c) (hx : x.1.1 + 1 < J) (hn : x.1.1 + 1 < nPairs c) :
    Processed J (retW (V := V) x) :=
  processed_of_newProc hx hn (Or.inr (Or.inr ⟨x, rfl, rfl⟩))

/-- The terminal targets written before stage `J`. -/
theorem processed_ret_lt {J : ℕ} {x : RetT c} (h : Processed J (retW (V := V) x)) :
    x.1.1 + 1 < J := by
  obtain ⟨K, hK, hKn, hw⟩ := processed_iff.mp h
  rcases hw with ⟨v, hv⟩ | ⟨u, -, hu⟩ | ⟨x', hx', hx⟩
  · rcases pw_cases (V := V) ⟨K, hKn⟩ v.1 with ⟨a, ha⟩ | ⟨r, hr⟩
    · rw [ha] at hv; cases hv
    · rw [hr] at hv; cases hv
  · simp [retW, copyW] at hu
  · simp only [retW, Sum.inr.injEq, Sum.inl.injEq] at hx
    subst hx
    simp at hx'; omega

theorem recView_congr {K : Fin (nPairs c)} {z z' : Wl c V → Bool}
    (h : ∀ w, Processed (K.1 + 1) w → z w = z' w) : recView K z = recView K z' := by
  funext v
  exact h _ (processed_recView (by omega) v)

theorem prevRec_congr {K : ℕ} (hK : K < nPairs c) {z z' : Wl c V → Bool}
    (h : ∀ w, Processed K w → z w = z' w) : prevRec K hK z = prevRec K hK z' := by
  cases K with
  | zero => funext e; exact e.elim
  | succ K =>
    simp only [prevRec]
    rw [recView_congr (K := ⟨K, by omega⟩) h]

theorem frameAt_congr {J : ℕ} {z z' : Wl c V → Bool} (h : ∀ w, Processed J w → z w = z' w) :
    frameAt V J z = frameAt V J z' := by
  induction J with
  | zero => rfl
  | succ J ih =>
    have ih' := ih fun w hw => h w (Or.inl hw)
    by_cases hJ : J < nPairs c
    · have e1 := recView_congr (K := ⟨J, hJ⟩) h
      have e2 := prevRec_congr hJ fun w hw => h w (Or.inl hw)
      simp only [frameAt, pairFrameX, pairFrameZ, e1, e2, ih']
    · simp only [frameAt, hJ, false_and, dite_false, ih']

theorem live_cases (J : ℕ) (a : c.Register ⊕ V) :
    live V J a = .inl a ∨ ∃ w, live (c := c) V J a = headW w := by
  induction J generalizing a with
  | zero => exact Or.inl rfl
  | succ J ih =>
    rcases a with a | v
    · simp only [live]
      split
      · exact Or.inr ⟨_, rfl⟩
      · exact ih _
    · exact ih _

/-- **The positions read by merged block `j`** are transcript wires of the
stages `≤ j`. -/
theorem posRd_processed {j : ℕ} (hj : j < nPairs c) {p : Pos c} (hp : PosRd j p) :
    Processed (j + 1) (wl (V := V) p) := by
  rcases p with a | w | u | x | q
  · obtain ⟨K, hKj, hK, a', h⟩ := hp
    refine processed_of_newProc (by omega) hK (Or.inl ⟨⟨.data a', rfl⟩, ?_⟩)
    show wl (.inl a) = wl (symHead (dataPosN c K hK a'))
    rw [h]; rfl
  · rcases hp with ⟨hw, hnw⟩ | ⟨K, hKj, hK, a', h⟩
    · obtain ⟨K, ⟨v, hv⟩⟩ := w
      refine processed_of_newProc (by simp at hw; omega) K.2 (Or.inl ⟨⟨v, hnw⟩, ?_⟩)
      show wl (headPos _) = wl (symHead (pairPos c K v))
      rw [pairPos_of_isData_false K hv]; rfl
    · refine processed_of_newProc (by omega) hK (Or.inl ⟨⟨.data a', rfl⟩, ?_⟩)
      show wl (.inr (.inl w)) = wl (symHead (dataPosN c K hK a'))
      rw [h]; rfl
  · exact processed_copy u (by have := hp.1; omega)
  · exact processed_ret x (by have : x.1.1 < j := hp; omega) (by have : x.1.1 < j := hp; omega)
  · exact hp.elim

end Proc

/-! ## The final block -/

section Final

variable {c : ActiveChain} {V : Type} [Fintype V] [DecidableEq V]

theorem run_boundary_none {W : Type} [Fintype W] [DecidableEq W] (s : W → Bool)
    (hs : ∀ w, s w = false) (ψ : Ket W) : run [boundary s] ψ = ψ := by
  rw [boundary_sweep]
  funext z
  rw [sum_hKernel_fam (e := (Empty.elim : Empty → W)) (fun a => a.elim) s
    (fun w h => by rw [hs w] at h; cases h)]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  rw [Fintype.sum_unique]
  congr 1

theorem phase_foldr_xor' {α : Type*} (L : List α) (g : α → Bool) :
    Slots.phase (L.foldr (fun i acc => xor (g i) acc) false) = (L.map fun i => Slots.phase (g i)).prod := by
  induction L with
  | nil => simp [Slots.phase]
  | cons i L ih => simp [Manuscript.phase_xor, ih]

theorem eval_blockPoly_last (y : Wl c V → Bool) :
    eval (blockPoly c V (nPairs c)) y = eval (symLast c) (symEval (y ∘ wl)) := by
  unfold blockPoly
  rw [eval_rename, List.getD_eq_getElem?_getD, mergeBanks_getElem, symBanks_getElem_last]
  exact eval_mergeBank _ _

theorem retFrame_reads (K : Fin (nPairs c)) (x) : Reads (retFrame c K x) (SymRd K.1) := by
  unfold retFrame
  split
  · exact reads_sum_map fun _ _ =>
      reads_rename_of _ (fun w hw => symRd_recvOr le_rfl _ w hw) (noWork_m1 _ _)
  · exact reads_sum_map fun _ _ =>
      reads_rename_of _ (fun w hw => symRd_recvOr le_rfl _ w hw) (noWork_m1 _ _)
  · exact symRd_m2AtR c K le_rfl _ _
  · exact symRd_m2AtR c K le_rfl _ _

/-- The frame component of a terminal target of pair `K`, read on the named
register through its copies. -/
def retF (K : Fin (nPairs c)) (x : {x : Ret × ActiveY c K // retActive c K x.1 x.2 = true})
    (y : Wl c V → Bool) : Bool :=
  eval (retFrame c K x) (symEval (y ∘ wl))

theorem retF_congr (K : Fin (nPairs c)) (x) {y y' : Wl c V → Bool}
    (h : ∀ p, PosRd K.1 p → y (wl p) = y' (wl p)) : retF K x y = retF K x y' := by
  unfold retF
  rw [← eval_mergeBank, ← eval_mergeBank]
  apply eval_congr
  intro t ht p hp
  exact h p (reads_subst (retFrame_reads K x) (fun s hs => posRd_toPos hs) t ht p hp)

theorem phase_retWriter (K : Fin (nPairs c)) (s : Sym c → Bool) :
    Slots.phase (eval (retWriter c K) s) =
      ∏ x, Slots.phase (eval (retFrame c K x) s && s (.ret ⟨K, x⟩)) := by
  unfold retWriter
  rw [Junction.eval_sum]
  simp only [Junction.parity, List.map_map]
  rw [← Finset.prod_map_toList, List.foldr_map]
  have := phase_foldr_xor' (Finset.univ : Finset {x : Ret × ActiveY c K // retActive c K x.1 x.2 = true}).toList
    (fun x => eval (retFrame c K x) s && s (.ret ⟨K, x⟩))
  rw [← this]
  congr 1
  apply List.foldr_ext
  intro x _ b
  simp [Function.comp, eval_mul, eval_lit]

/-- On a nonzero branch with the copies of pair `K` agreeing with their heads,
the written frame components are the retired-frame polynomials of the
transcript of pair `K` (`RetOK`). -/
theorem retF_eq (K : Fin (nPairs c)) {y : Wl c V → Bool} (hy : CopiesOK K.1 y) (x) :
    retF K x y = eval (retFramePoly K x) ((pairData c K).recEval (recView K y)) := by
  have hca : CopiesAgree (y ∘ wl) K.1 := fun w hw k => hy ⟨w, k⟩ hw
  unfold retF
  rw [eval_retFrame (recvAgree_of_copiesAgree hca)]
  apply eval_congr
  intro t ht w hw
  have hnw : w.workY = none := by
    unfold retFramePoly at ht
    split at ht
    · exact noWork_m1At _ t ht w hw
    · exact noWork_m1At _ t ht w hw
    · exact noWork_m2At _ t ht w hw
    · exact noWork_m2At _ t ht w hw
  have e1 : (pairData c K).recEval (recView K y) w = y (pw K w) := by
    unfold PairData.recEval PairData.assemble
    cases w <;> first | rfl | simp [PairWire.workY] at hnw
  rw [e1]
  unfold pairView symEval pw pairPosP
  rcases pairPos_cases K w with ⟨b, hb⟩ | ⟨r, hr⟩
  · rw [hb]; simp only [toPos, eval_lit]; rfl
  · rw [hr]; simp only [toPos, eval_lit]; rfl

end Final

/-! ## The amplitude after the final block -/

section FinalAmp

variable {c : ActiveChain} {V : Type} [Fintype V] [DecidableEq V]

variable (c V) in
/-- The wires the coefficient reads after the final block: the transcript
wires, the terminal targets of the last pair, and the scratch. -/
def FinRd (w : Wl c V) : Prop :=
  Processed (nPairs c) w ∨ (∃ x : RetT c, x.1.1 + 1 = nPairs c ∧ w = retW x) ∨
    ∃ q, w = scrW q

theorem pend_last (z : Wl c V → Bool) :
    pend (nPairs c) z = (∏ x : RetT c, if nPairs c ≤ x.1.1 + 1 then Slots.scale else 1) *
      (if ∀ q : PassScratch c, z (scrW q) = false then 1 else 0) := by
  unfold pend
  rw [Finset.prod_eq_one (fun (K : Fin (nPairs c)) _ => ite_eq_right (by omega)), one_mul]

theorem prod_ret_last {K : ℕ} (hK : K + 1 = nPairs c) :
    (∏ x : RetT c, if nPairs c ≤ x.1.1 + 1 then Slots.scale else 1) =
      ∏ _x : {x : Ret × ActiveY c K // retActive c K x.1 x.2 = true}, Slots.scale := by
  rw [Fintype.prod_sigma]
  rw [Finset.prod_eq_single (⟨K, by omega⟩ : Fin (nPairs c))]
  · exact Finset.prod_congr rfl fun x _ => ite_eq_left (by simp; omega)
  · intro J _ hJ
    refine Finset.prod_eq_one fun x _ => ite_eq_right ?_
    have : J.1 ≠ K := fun e => hJ (Fin.ext e)
    have := J.2
    show ¬ (nPairs c ≤ J.1 + 1)
    omega
  · simp

theorem processed_live {J : ℕ} {a : c.Register ⊕ V} {x : RetT c} :
    live V J a ≠ retW (c := c) x := by
  rcases live_cases (c := c) (V := V) J a with h | ⟨w, h⟩ <;> rw [h] <;> simp [retW, headW]

theorem scr_congr {z z' : Wl c V → Bool} (h : ∀ q, z (scrW q) = z' (scrW q)) :
    (if ∀ q : PassScratch c, z (scrW q) = false then (1 : ℂ) else 0) =
      if ∀ q : PassScratch c, z' (scrW q) = false then 1 else 0 := by
  simp only [h]

/-- **The final block and its cut** (`lem:general-merge`(b), `K10`): the
retired-frame writer of the last pair and `H` on its terminal targets turn
the pending `|+⟩` targets into the indicator of the written frame. -/
theorem final_amp {X : Type} {Φ : X → Ket (Wl c V)} (Λ : X → Ket (c.Register ⊕ V))
    (γ : (Wl c V → Bool) → ℂ)
    (hreads : ∀ z z', (∀ w, Processed (nPairs c) w → z w = z' w) → γ z = γ z')
    (hsupp : ∀ z, γ z ≠ 0 → Supp (nPairs c) z)
    (hamp : ∀ x z, Φ x z = γ z * pend (nPairs c) z *
      (frameAt V (nPairs c) z).act (Λ x) (fun a => z (live V (nPairs c) a))) :
    ∃ G : (Wl c V → Bool) → ℂ, (∀ z z', (∀ w, FinRd c V w → z w = z' w) → G z = G z') ∧
      (∀ z, G z ≠ 0 → Supp (nPairs c) z ∧
        ∀ hn : 0 < nPairs c, RetOK (⟨nPairs c - 1, by omega⟩ : Fin (nPairs c)) z) ∧
      ∀ x z, finalOp c V (Φ x) z =
        G z * (frameAt V (nPairs c) z).act (Λ x) (fun a => z (live V (nPairs c) a)) := by
  by_cases hn : nPairs c = 0
  · -- no pairs: the final block is empty
    refine ⟨fun z => γ z * pend (nPairs c) z, ?_, ?_, ?_⟩
    · intro z z' h
      simp only
      rw [hreads z z' fun w hw => h w (Or.inl hw), pend_last, pend_last,
        scr_congr fun q => h _ (Or.inr (Or.inr ⟨q, rfl⟩))]
    · intro z hz
      exact ⟨hsupp z (left_ne_zero_of_mul hz), fun h0 => absurd hn (by omega)⟩
    · intro x z
      have hb : ∀ y, eval (blockPoly c V (nPairs c)) y = false := by
        intro y
        rw [eval_blockPoly_last]
        unfold symLast
        rw [dite_eq_right (by omega)]
        rfl
      have hc : ∀ w, cutSet c V (nPairs c) w = false := by
        intro w
        rcases w with (a | v) | (w | u | x | q)
        · rfl
        · rfl
        · exact absurd w.1.2 (by omega)
        · exact absurd u.1.1.2 (by omega)
        · exact absurd x.1.2 (by omega)
        · rfl
      unfold finalOp
      rw [run_boundary_none _ hc]
      simp only [NativeBank.action, hb, hamp]
      simp [Slots.phase]
  · obtain ⟨K, hK⟩ : ∃ K, K + 1 = nPairs c := ⟨nPairs c - 1, by omega⟩
    have hKe : nPairs c - 1 = K := by omega
    set Kf : Fin (nPairs c) := ⟨K, by omega⟩ with hKf
    let t : {x : Ret × ActiveY c K // retActive c K x.1 x.2 = true} → Wl c V :=
      fun x => retW ⟨Kf, x⟩
    have ht : Function.Injective t := by
      intro x x' e
      simp only [t, retW, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at e
      exact e
    have hrange : ∀ w, (∃ i, t i = w) ↔ ∃ x : RetT c, x.1.1 + 1 = nPairs c ∧ w = retW x := by
      intro w
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨⟨Kf, i⟩, hK, rfl⟩
      · rintro ⟨⟨J, i⟩, hJ, rfl⟩
        have hJ' : J.1 + 1 = nPairs c := hJ
        obtain rfl : J = Kf := Fin.ext (by simp only [hKf]; omega)
        exact ⟨i, rfl⟩
    have hs : ∀ w, cutSet c V (nPairs c) w = true → ∃ i, t i = w := by
      intro w hw
      rcases w with (a | v) | (w | u | x | q)
      · cases hw
      · cases hw
      · simp only [cutSet, mergeCut, Bool.and_eq_true, decide_eq_true_eq] at hw
        exact absurd w.1.2 (by omega)
      · simp only [cutSet, mergeCut, decide_eq_true_eq] at hw
        exact absurd u.1.1.2 (by omega)
      · simp only [cutSet, mergeCut, decide_eq_true_eq] at hw
        exact (hrange _).mpr ⟨x, by omega, rfl⟩
      · cases hw
    have hst : ∀ i, cutSet c V (nPairs c) (t i) = true := by
      intro i
      simp only [t, retW, cutSet, mergeCut, decide_eq_true_eq]
      simp [hKf]; omega
    have hf : ∀ i z z', (∀ w, (∀ j, t j ≠ w) → z w = z' w) → retF Kf i z = retF Kf i z' := by
      intro i z z' h
      apply retF_congr
      intro p hp
      apply h
      intro j hj
      simp only [t, retW] at hj
      rcases p with a | r
      · cases hj
      · simp only [wl, Sum.inr.injEq] at hj
        subst hj
        exact absurd (show K < K from hp) (lt_irrefl K)
    -- the amplitude factor besides the terminal targets
    let A : X → (Wl c V → Bool) → ℂ := fun x z =>
      γ z * (if ∀ q : PassScratch c, z (scrW q) = false then 1 else 0) *
        (frameAt V (nPairs c) z).act (Λ x) (fun a => z (live V (nPairs c) a))
    have hAo : ∀ x z z', (∀ w, (∀ j, t j ≠ w) → z w = z' w) → A x z = A x z' := by
      intro x z z' h
      have hp : ∀ w, Processed (nPairs c) w → z w = z' w := by
        intro w hw
        apply h w
        rintro j rfl
        have := processed_ret_lt hw
        simp [hKf] at this; omega
      simp only [A]
      rw [hreads z z' hp, frameAt_congr hp,
        scr_congr fun q => h (scrW q) (fun j e => by simp [t, retW, scrW] at e)]
      congr 2
      funext a
      exact h _ fun j e => processed_live e.symm
    refine ⟨fun z => γ z * (if ∀ q : PassScratch c, z (scrW q) = false then 1 else 0) *
      ∏ i, (if z (t i) = retF Kf i z then 1 else 0), ?_, ?_, ?_⟩
    · intro z z' h
      have hp : ∀ w, Processed (nPairs c) w → z w = z' w := fun w hw => h w (Or.inl hw)
      simp only
      rw [hreads z z' hp, scr_congr fun q => h _ (Or.inr (Or.inr ⟨q, rfl⟩))]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [h (t i) (Or.inr (Or.inl ((hrange _).mp ⟨i, rfl⟩))),
        retF_congr Kf i (fun p hpr => hp _ (by rw [← hK]; exact posRd_processed (by omega) hpr))]
    · intro z hz
      have hγ : γ z ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hz)
      have hS := hsupp z hγ
      refine ⟨hS, fun _ => ?_⟩
      rw [show (⟨nPairs c - 1, by omega⟩ : Fin (nPairs c)) = Kf from Fin.ext hKe]
      have hS' : Supp (K + 1) z := hK ▸ hS
      have hC : CopiesOK K z := (hS'.2 (by omega)).1
      have hall : ∀ i, z (t i) = retF Kf i z := by
        intro i
        by_contra hne
        apply hz
        simp only
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hne), mul_zero]
      intro x
      have e1 := hall x
      rw [retF_eq Kf hC x] at e1
      exact e1
    · intro x z
      unfold finalOp
      rw [boundary_sweep]
      simp only [NativeBank.action]
      have hph : ∀ y, Slots.phase (eval (blockPoly c V (nPairs c)) y) =
          ∏ i, Slots.phase (retF Kf i y && y (t i)) := by
        intro y
        rw [eval_blockPoly_last]
        unfold symLast
        rw [dite_eq_left (by omega)]
        simp only [hKe]
        rw [phase_retWriter]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [retF, symEval, toPos, eval_lit]
        rfl
      have hΦ : ∀ y, Slots.phase (eval (blockPoly c V (nPairs c)) y) * Φ x y =
          (∏ i, (Slots.scale * Slots.phase (retF Kf i y && y (t i)))) * A x y := by
        intro y
        rw [hph, hamp, pend_last, prod_ret_last hK, Finset.prod_mul_distrib]
        simp only [A]
        ring
      simp only [hΦ]
      rw [write_fam t ht _ hs hst (fun i => retF Kf i) hf (A x) (hAo x)]
      simp only [A]
      ring

end FinalAmp

/-! ## The output permutation -/

section Perm

variable {c : ActiveChain} {V : Type} [Fintype V] [DecidableEq V]

variable (c V) in
/-- The output swaps as a map of positions (word after the swaps `z`, before
them `z ∘ outPerm`). -/
def outPerm : Wl c V → Wl c V := swapsMap c V (Finset.univ : Finset c.Register).toList

theorem outPerm_fix {w : Wl c V} (hw : ∀ a, ¬ Moved a w) : outPerm c V w = w :=
  swapsMap_fix fun a _ => hw a

theorem outPerm_old {a : c.Register} {r : Res c} (hr : outRes c a = some r) :
    outPerm c V (.inl (.inl a)) = .inr r := by
  have hs : swapOf c V a (.inl (.inl a)) = .inr r := by
    unfold swapOf; rw [hr]; exact Equiv.swap_apply_left _ _
  unfold outPerm
  rw [swapsMap_one (Finset.nodup_toList _) (Finset.mem_toList.mpr (Finset.mem_univ a)) ?_ ?_, hs]
  · rintro b - hb ⟨r', -, e | e⟩
    · simp only [Sum.inl.injEq] at e; exact hb e.symm
    · cases e
  · rw [hs]
    rintro b - hb ⟨r', hr', e | e⟩
    · cases e
    · simp only [Sum.inr.injEq] at e; subst e; exact hb (outRes_injective hr' hr)

theorem outPerm_res {a : c.Register} {r : Res c} (hr : outRes c a = some r) :
    outPerm c V (.inr r) = .inl (.inl a) := by
  have hs : swapOf c V a (.inr r) = .inl (.inl a) := by
    unfold swapOf; rw [hr]; exact Equiv.swap_apply_right _ _
  unfold outPerm
  rw [swapsMap_one (Finset.nodup_toList _) (Finset.mem_toList.mpr (Finset.mem_univ a)) ?_ ?_, hs]
  · rintro b - hb ⟨r', hr', e | e⟩
    · cases e
    · simp only [Sum.inr.injEq] at e; subst e; exact hb (outRes_injective hr' hr)
  · rw [hs]
    rintro b - hb ⟨r', -, e | e⟩
    · simp only [Sum.inl.injEq] at e; exact hb e.symm
    · cases e

/-- Every wire of a pair has an output owner. -/
theorem outOwner_exists (h : IsHD c) {J : ℕ} {a : c.Register} (hJ : inPair c J a.1 = true) :
    ∃ x, outOwner c a = some x := by
  have hJn := inPair_lt h hJ
  cases e : inPair c (J + 1) a.1
  · exact ⟨_, outOwner_eq (K := ⟨J, hJn⟩) h hJ e⟩
  · have hJn' := inPair_lt h e
    have e2 : inPair c (J + 1 + 1) a.1 = false := by
      cases e3 : inPair c (J + 1 + 1) a.1
      · rfl
      · obtain ⟨h1, -⟩ := inPair_adj h hJ e3 (by omega); omega
    exact ⟨_, outOwner_eq (K := ⟨J + 1, hJn'⟩) h e e2⟩

theorem outRes_of_owner {a : c.Register} {J : Fin (nPairs c)} {y : ActiveY c J}
    (hx : outOwner c a = some ⟨J, y⟩) :
    outRes c a = some (.inl ⟨J, ⟨PairWire.work (P := pairData c J) y, rfl⟩⟩) := by
  unfold outRes; rw [hx]; rfl

theorem outRes_exists (h : IsHD c) {J : ℕ} {a : c.Register} (hJ : inPair c J a.1 = true) :
    ∃ r, outRes c a = some r := by
  obtain ⟨⟨K, y⟩, hx⟩ := outOwner_exists h hJ
  exact ⟨_, outRes_of_owner hx⟩

/-- **The output swaps bring the live wires back to the old register.** -/
theorem outPerm_live (h : IsHD c) (a : c.Register ⊕ V) :
    outPerm c V (live V (nPairs c) a) = .inl a := by
  rcases a with a | v
  · by_cases ha : ∃ J : Fin (nPairs c), inPair c J a.1 = true
    · obtain ⟨J₀, hJ₀⟩ := ha
      obtain ⟨⟨J, ⟨a', hin⟩⟩, hx⟩ := outOwner_exists h hJ₀
      have hy := outOwner_spec hx
      have hya : a' = a := outAt_spec hy
      subst hya
      rw [live_last J.2 J.2 hin fun K' hK' _ => outAt_last h hy hK']
      exact outPerm_res (outRes_of_owner hx)
    · push Not at ha
      have hn : ∀ J : Fin (nPairs c), inPair c J a.1 = false := fun J => by simpa using ha J
      rw [live_none fun K _ hK => hn ⟨K, hK⟩]
      have ho : outRes c a = none := by unfold outRes; rw [outOwner_none hn]; rfl
      refine outPerm_fix fun b ⟨r, hr, e⟩ => ?_
      rcases e with e | e
      · simp only [Sum.inl.injEq] at e; subst e; rw [ho] at hr; cases hr
      · cases e
  · rw [live_inr]
    exact outPerm_fix fun b ⟨r, _, e⟩ => by rcases e with e | e <;> cases e

theorem pw_old_inPair {K : Fin (nPairs c)} {v : PairWire (pairData c K)} {a : c.Register}
    (hv : pw (V := V) K v = .inl (.inl a)) : inPair c K a.1 = true := by
  unfold pw pairPosP pairPos at hv
  rcases hs : (pairData c K).dataSplit v with y | r
  · rw [hs] at hv
    simp only [Sum.elim_inl] at hv
    rcases dataPosN_cases K.1 K.2 y with ⟨b, hb⟩ | ⟨w, hw⟩
    · rw [hb] at hv
      simp only [symHead, wl, Sum.inl.injEq] at hv
      subst hv
      rw [(dataPosN_old hb).1]; exact y.2
    · rw [hw] at hv; cases hv
  · rw [hs] at hv; cases hv

/-- A transcript wire of a pair is never the output wire of an old wire. -/
theorem pw_ne_out (h : IsHD c) {K : Fin (nPairs c)} {v : PairWire (pairData c K)}
    (hv : v.workY = none) {b : c.Register} {r : Res c} (hb : outRes c b = some r) :
    pw (V := V) K v ≠ .inr r := by
  obtain ⟨⟨J, y⟩, hy, rfl⟩ := outRes_spec hb
  intro e
  unfold pw pairPosP pairPos at e
  rcases hs : (pairData c K).dataSplit v with y' | r'
  · rw [hs] at e
    simp only [Sum.elim_inl] at e
    obtain ⟨K, hK⟩ := K
    cases K with
    | zero => simp [dataPosN, symHead, wl] at e
    | succ K =>
      simp only [dataPosN] at e
      split at e
      · next ht =>
        simp only [symHead, headPos, wl, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq] at e
        obtain ⟨rfl, e⟩ := e
        have e' := congrArg Subtype.val (eq_of_heq e)
        simp only [PairWire.work.injEq] at e'
        have h1 := outAt_last h hy (K := K + 1) (by simp)
        have h2 : y.1 = b := outAt_spec hy
        have h3 : y'.1 = b := by rw [← h2, ← e']; rfl
        have := y'.2
        rw [h3, h1] at this
        cases this
      · simp [symHead, wl] at e
  · rw [hs] at e
    simp only [Sum.elim_inr, symHead, headPos, wl, Sum.inr.injEq, Sum.inl.injEq,
      Sigma.mk.injEq] at e
    obtain ⟨rfl, e⟩ := e
    have e' := congrArg Subtype.val (eq_of_heq e)
    have hv' : v = r'.1 := by
      have := (pairData c K).dataSplit.symm_apply_apply v
      rw [hs] at this; exact this.symm
    rw [hv', e'] at hv
    simp [PairWire.workY] at hv

/-- **The coefficient's wires end on the fresh register** after the output
swaps. -/
theorem outPerm_finRd (h : IsHD c) {w : Wl c V} (hw : FinRd c V w) : ∃ r, outPerm c V w = .inr r := by
  have hfix : ∀ r : Res c, (∀ b r', outRes c b = some r' → r ≠ r') → outPerm c V (.inr r) = .inr r :=
    fun r hr => outPerm_fix fun b ⟨r', hr', e⟩ => by
      rcases e with e | e
      · cases e
      · simp only [Sum.inr.injEq] at e; exact hr b r' hr' e
  have hwork : ∀ {b r'}, outRes c b = some r' → ∃ J y, r' = .inl ⟨J, ⟨PairWire.work (P := pairData c J) y, rfl⟩⟩ :=
    fun hb => let ⟨x, _, e⟩ := outRes_spec hb; ⟨x.1, x.2, e⟩
  rcases hw with hw | ⟨x, -, rfl⟩ | ⟨q, rfl⟩
  · obtain ⟨K, -, hKn, hw⟩ := processed_iff.mp hw
    rcases hw with ⟨v, rfl⟩ | ⟨u, -, rfl⟩ | ⟨x, -, rfl⟩
    · rcases pw_cases (V := V) ⟨K, hKn⟩ v.1 with ⟨a, ha⟩ | ⟨r, hr⟩
      · rw [ha]
        obtain ⟨r, hr⟩ := outRes_exists h (pw_old_inPair ha)
        exact ⟨r, outPerm_old hr⟩
      · refine ⟨.inl r, ?_⟩
        rw [hr]
        exact hfix (.inl r) fun b r' hb e => pw_ne_out h v.2 hb (by rw [hr, ← e]; rfl)
    · exact ⟨_, hfix _ fun b r' hb e => by obtain ⟨J, y, rfl⟩ := hwork hb; cases e⟩
    · exact ⟨_, hfix _ fun b r' hb e => by obtain ⟨J, y, rfl⟩ := hwork hb; cases e⟩
  · exact ⟨_, hfix _ fun b r' hb e => by obtain ⟨J, y, rfl⟩ := hwork hb; cases e⟩
  · exact ⟨_, hfix _ fun b r' hb e => by obtain ⟨J, y, rfl⟩ := hwork hb; cases e⟩

end Perm

/-! ## The frame read as the ordered word of the axes -/

section Axes

open ExtractionClifford

variable {A R : Type*} [DecidableEq A] [DecidableEq R] [Fintype A]

theorem axisFrame_x (u : Axis A R) (r : R → Bool) (w : A) :
    (axisFrame u r).x w = (u.x && decide (w = u.data) && r u.port) := by
  unfold axisFrame; cases u.x <;> simp

theorem axisFrame_z (u : Axis A R) (r : R → Bool) (w : A) :
    (axisFrame u r).z w = (!u.x && decide (w = u.data) && r u.port) := by
  unfold axisFrame; cases u.x <;> simp

theorem axesFrame_cons (u : Axis A R) (us : List (Axis A R)) (r : R → Bool) (w : A) :
    (axesFrame (u :: us) r).x w = xor ((axisFrame u r).x w) ((axesFrame us r).x w) ∧
      (axesFrame (u :: us) r).z w = xor ((axisFrame u r).z w) ((axesFrame us r).z w) := by
  simp only [axesFrame, Frame.mul]
  exact ⟨Bool.xor_comm _ _, Bool.xor_comm _ _⟩

theorem axesFrame_nil (r : R → Bool) (w : A) :
    (axesFrame ([] : List (Axis A R)) r).x w = false ∧ (axesFrame ([] : List (Axis A R)) r).z w = false :=
  ⟨rfl, rfl⟩

theorem axesFrame_append (l₁ l₂ : List (Axis A R)) (r : R → Bool) (w : A) :
    (axesFrame (l₁ ++ l₂) r).x w = xor ((axesFrame l₁ r).x w) ((axesFrame l₂ r).x w) ∧
      (axesFrame (l₁ ++ l₂) r).z w = xor ((axesFrame l₁ r).z w) ((axesFrame l₂ r).z w) := by
  induction l₁ with
  | nil => simp [axesFrame_nil]
  | cons u l ih =>
    rw [List.cons_append, (axesFrame_cons u _ r w).1, (axesFrame_cons u _ r w).2,
      (axesFrame_cons u l r w).1, (axesFrame_cons u l r w).2, ih.1, ih.2]
    simp only [Bool.xor_assoc, and_self]

theorem axesFrame_other {l : List (Axis A R)} {w : A} (h : ∀ u ∈ l, u.data ≠ w) (r : R → Bool) :
    (axesFrame l r).x w = false ∧ (axesFrame l r).z w = false := by
  induction l with
  | nil => exact axesFrame_nil r w
  | cons u l ih =>
    have hu : decide (w = u.data) = false := by simpa using fun e => h u (by simp) e.symm
    rw [(axesFrame_cons u l r w).1, (axesFrame_cons u l r w).2, axisFrame_x, axisFrame_z, hu,
      (ih fun v hv => h v (by simp [hv])).1, (ih fun v hv => h v (by simp [hv])).2]
    simp

theorem axesFrame_flatMap {ι : Type*} [DecidableEq ι] (L : List ι) (hL : L.Nodup) (f : ι → List (Axis A R))
    (r : R → Bool) (w : A) (i : ι) (hi : i ∈ L) (hf : ∀ j ∈ L, j ≠ i → ∀ u ∈ f j, u.data ≠ w) :
    (axesFrame (L.flatMap f) r).x w = (axesFrame (f i) r).x w ∧
      (axesFrame (L.flatMap f) r).z w = (axesFrame (f i) r).z w := by
  induction L with
  | nil => simp at hi
  | cons j L ih =>
    rcases List.nodup_cons.mp hL with ⟨hj, hL⟩
    rw [List.flatMap_cons, (axesFrame_append _ _ r w).1, (axesFrame_append _ _ r w).2]
    by_cases e : j = i
    · subst e
      have := axesFrame_other (l := L.flatMap f) (w := w) (fun u hu => by
        obtain ⟨k, hk, hu⟩ := List.mem_flatMap.mp hu
        exact hf k (by simp [hk]) (fun e => hj (e ▸ hk)) u hu) r
      rw [this.1, this.2]; simp
    · have hi' : i ∈ L := by simpa [Ne.symm e] using hi
      rw [(axesFrame_other (hf j (by simp) e) r).1, (axesFrame_other (hf j (by simp) e) r).2,
        (ih hL hi' fun k hk => hf k (by simp [hk])).1, (ih hL hi' fun k hk => hf k (by simp [hk])).2]
      simp

end Axes

section AxesLists

open ExtractionClifford

variable {A R : Type*} [DecidableEq A] [DecidableEq R] [Fintype A]

theorem axesFrame_mapX (ps : List R) (d : A) (r : R → Bool) :
    (axesFrame (ps.map fun p => (⟨d, p, true⟩ : Axis A R)) r).x d = (ps.map r).foldr xor false ∧
      (axesFrame (ps.map fun p => (⟨d, p, true⟩ : Axis A R)) r).z d = false := by
  induction ps with
  | nil => exact axesFrame_nil r d
  | cons p ps ih =>
    rw [List.map_cons, (axesFrame_cons _ _ r d).1, (axesFrame_cons _ _ r d).2, axisFrame_x, axisFrame_z,
      ih.1, ih.2]
    simp

theorem axesFrame_mapZ (ps : List R) (d : A) (r : R → Bool) :
    (axesFrame (ps.map fun p => (⟨d, p, false⟩ : Axis A R)) r).x d = false ∧
      (axesFrame (ps.map fun p => (⟨d, p, false⟩ : Axis A R)) r).z d = (ps.map r).foldr xor false := by
  induction ps with
  | nil => exact axesFrame_nil r d
  | cons p ps ih =>
    rw [List.map_cons, (axesFrame_cons _ _ r d).1, (axesFrame_cons _ _ r d).2, axisFrame_x, axisFrame_z,
      ih.1, ih.2]
    simp

end AxesLists

section FrameOut

variable (P : PairData) (σ : P.Prev → Bool) (τ : P.Rec → Bool)

theorem frameOutX_y0 {a : P.Y} (h : P.side a = .y0) :
    P.frameOutX σ τ a = xor (P.recEval τ (.port a)) (eval (P.aIn a) σ) := by
  unfold PairData.frameOutX; split <;> simp_all

theorem frameOutZ_y0 {a : P.Y} (h : P.side a = .y0) :
    P.frameOutZ σ τ a = xor (P.recEval τ (.data a)) (xor (eval (P.cIn a) σ) (eval (P.m1W0 a) (P.recEval τ))) := by
  unfold PairData.frameOutZ; split <;> simp_all

theorem frameOutX_y1 {a : P.Y} (h : P.side a = .y1) :
    P.frameOutX σ τ a = xor (P.recEval τ (.data a)) (xor (P.recEval τ (.pre ⟨a, h⟩))
      (eval (P.m1W1 a) (P.recEval τ))) := by
  unfold PairData.frameOutX; split <;> simp_all

theorem frameOutZ_y1 {a : P.Y} (h : P.side a = .y1) :
    P.frameOutZ σ τ a = xor (P.recEval τ (.port a)) (eval (P.m2W1 a) (P.recEval τ)) := by
  unfold PairData.frameOutZ; split <;> simp_all

theorem frameOutX_y2 {a : P.Y} (h : P.side a = .y2) :
    P.frameOutX σ τ a = P.recEval τ (.port a) := by
  unfold PairData.frameOutX; split <;> simp_all

theorem frameOutZ_y2 {a : P.Y} (h : P.side a = .y2) :
    P.frameOutZ σ τ a = xor (P.recEval τ (.data a)) (eval (P.m2W2 a) (P.recEval τ)) := by
  unfold PairData.frameOutZ; split <;> simp_all

end FrameOut

section AxesOf

open ExtractionClifford

variable {c : ActiveChain} (V : Type) [Fintype V] [DecidableEq V]

theorem axesOf_data (a : c.Register) (J : Fin (nPairs c)) (y : ActiveY c J) :
    ∀ u ∈ axesOf V a J y, u.data = .inl a := by
  intro u hu
  unfold axesOf at hu
  split at hu <;> simp only [List.mem_append, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hu
  all_goals first
    | (rcases hu with rfl | ⟨_, _, rfl⟩ <;> rfl)
    | (rcases hu with ⟨_, _, rfl⟩ | rfl <;> rfl)
    | (rcases hu with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)

theorem axesOf_y0 (a : c.Register) (J : Fin (nPairs c)) (y : ActiveY c J) (hs : ySide c J y = .y0)
    (r : Res c → Bool) :
    (axesFrame (axesOf V a J y) r).x (.inl a) = r (headRes J (.lab ⟨y, hs⟩) rfl) ∧
      (axesFrame (axesOf V a J y) r).z (.inl a) =
        ((betaRes J y :: cInPorts J J.2 y ++ [retRes J .w0Z y (by simp [retActive, hs])]).map r).foldr
          xor false := by
  unfold axesOf
  split
  · rw [(axesFrame_append _ _ r _).1, (axesFrame_append _ _ r _).2, (axesFrame_mapZ _ _ r).1,
      (axesFrame_mapZ _ _ r).2, (axesFrame_cons _ _ r _).1, (axesFrame_cons _ _ r _).2,
      axisFrame_x, axisFrame_z, (axesFrame_nil r _).1, (axesFrame_nil r _).2]
    simp
  · rename_i he; rw [hs] at he; cases he
  · rename_i he; rw [hs] at he; cases he

theorem axesOf_y1 (a : c.Register) (J : Fin (nPairs c)) (y : ActiveY c J) (hs : ySide c J y = .y1)
    (r : Res c → Bool) :
    (axesFrame (axesOf V a J y) r).x (.inl a) =
        ([betaRes J y, headRes J (.pre ⟨y, hs⟩) rfl, retRes J .w1X y (by simp [retActive, hs])].map r).foldr
          xor false ∧
      (axesFrame (axesOf V a J y) r).z (.inl a) =
        ([headRes J (.port y) rfl, retRes J .w1Z y (by simp [retActive, hs])].map r).foldr xor false := by
  unfold axesOf
  split
  · rename_i he; rw [hs] at he; cases he
  · rw [(axesFrame_append _ _ r _).1, (axesFrame_append _ _ r _).2, (axesFrame_mapZ _ _ r).1,
      (axesFrame_mapZ _ _ r).2, (axesFrame_mapX _ _ r).1, (axesFrame_mapX _ _ r).2]
    simp
  · rename_i he; rw [hs] at he; cases he

theorem axesOf_y2 (a : c.Register) (J : Fin (nPairs c)) (y : ActiveY c J) (hs : ySide c J y = .y2)
    (h2 : retActive c J .w2X y = true) (r : Res c → Bool) :
    (axesFrame (axesOf V a J y) r).x (.inl a) = xor (r (betaRes J y)) (r (retRes J .w2X y h2)) ∧
      (axesFrame (axesOf V a J y) r).z (.inl a) = r (headRes J (.port y) rfl) := by
  unfold axesOf
  split
  · rename_i he; rw [hs] at he; cases he
  · rename_i he; rw [hs] at he; cases he
  · rw [(axesFrame_append _ _ r _).1, (axesFrame_append _ _ r _).2, (axesFrame_mapX _ _ r).1,
      (axesFrame_mapX _ _ r).2, (axesFrame_cons _ _ r _).1, (axesFrame_cons _ _ r _).2,
      axisFrame_x, axisFrame_z, (axesFrame_nil r _).1, (axesFrame_nil r _).2, dite_eq_left h2]
    simp

end AxesOf

/-! ## The frame of an output wire -/

section OwnerFrame

variable {c : ActiveChain} {V : Type} [Fintype V] [DecidableEq V]

theorem recEval_recView (J : Fin (nPairs c)) (u : Wl c V → Bool) (w : PairWire (pairData c J))
    (hw : w.workY = none) : (pairData c J).recEval (recView J u) w = u (pw J w) := by
  unfold PairData.recEval PairData.assemble
  cases w <;> first | rfl | simp [PairWire.workY] at hw

theorem outPerm_fixRes {r : Res c} (hr : ∀ b r', outRes c b = some r' → r ≠ r') :
    outPerm c V (.inr r) = .inr r :=
  outPerm_fix fun b ⟨r', hr', e⟩ => by
    rcases e with e | e
    · cases e
    · simp only [Sum.inr.injEq] at e; exact hr b r' hr' e

theorem pw_head (J : Fin (nPairs c)) (w : PairWire (pairData c J)) (hd : w.isData = false) :
    pw (V := V) J w = .inr (.inl ⟨J, ⟨w, hd⟩⟩) := by
  unfold pw pairPosP
  rw [pairPos_of_isData_false J hd]
  rfl

theorem outPerm_pw_head (h : IsHD c) (J : Fin (nPairs c)) (w : PairWire (pairData c J))
    (hd : w.isData = false) (hw : w.workY = none) :
    outPerm c V (pw J w) = .inr (.inl ⟨J, ⟨w, hd⟩⟩) := by
  rw [pw_head J w hd]
  exact outPerm_fixRes fun b r' hb e => pw_ne_out (V := V) h hw hb (by rw [pw_head J w hd, e])

theorem outPerm_retW (x : RetT c) : outPerm c V (retW x) = retW x :=
  outPerm_fixRes fun b r' hb e => by
    obtain ⟨y, -, rfl⟩ := outRes_spec hb
    cases e

theorem outPerm_data (h : IsHD c) {J : Fin (nPairs c)} {a : c.Register} {y : ActiveY c J}
    (hy : outAt c J a = some y) : outPerm c V (pw J (.data y)) = .inr (betaRes J y) := by
  have hya : y.1 = a := outAt_spec hy
  have hx : outOwner c a = some ⟨J, y⟩ := by
    obtain ⟨y', hin⟩ := y
    simp only at hya
    subst hya
    exact outOwner_eq h hin (outAt_last h hy (by simp))
  have e : pw (V := V) J (.data y) = wl (symHead (dataPosN c J J.2 y)) := rfl
  unfold betaRes
  rcases dataPosN_cases J.1 J.2 y with ⟨b, hb⟩ | ⟨w, hw⟩
  · rw [e, hb]
    have hb' : b = a := (dataPosN_old hb).1.trans hya
    subst hb'
    exact outPerm_old (outRes_of_owner hx)
  · rw [hw]
    have e2 : pw (V := V) J (.data y) = .inr (.inl w) := by rw [e, hw]; rfl
    rw [e2]
    exact outPerm_fixRes fun b r' hb e3 =>
      pw_ne_out (V := V) h (v := .data y) rfl hb (by rw [e2, e3])

theorem foldr_xor_init (L : List Bool) (b : Bool) : L.foldr xor b = xor (L.foldr xor false) b := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.foldr_cons, ih, Bool.xor_assoc]

theorem cIn_eval (h : IsHD c) (J : Fin (nPairs c)) (y : ActiveY c J) (z : Wl c V → Bool) :
    eval ((pairData c J).cIn y) (prevRec J J.2 (z ∘ outPerm c V)) =
      ((cInPorts J J.2 y).map (z ∘ Sum.inr)).foldr xor false := by
  obtain ⟨j, hj⟩ := J
  cases j with
  | zero => rfl
  | succ K =>
    show eval ((pairData c (K + 1)).cIn y) (prevRec (K + 1) hj (z ∘ outPerm c V)) =
      ((cInPorts (K + 1) hj y).map (z ∘ Sum.inr)).foldr xor false
    rw [pairData_cIn_succ]
    simp only [cInPorts]
    split_ifs with ht
    · show eval (α := PairWire (pairData c K)) (lit (PairWire.port (prevY y ht)))
        ((pairData c K).recEval (recView ⟨K, by omega⟩ (z ∘ outPerm c V))) = _
      rw [eval_lit, recEval_recView (J := ⟨K, by omega⟩) _ (PairWire.port (prevY y ht)) rfl]
      simp only [Function.comp_apply]
      rw [outPerm_pw_head h (⟨K, by omega⟩ : Fin (nPairs c)) (PairWire.port (prevY y ht)) rfl rfl]
      simp
    · rfl

theorem owner_frame (h : IsHD c) {a : c.Register} {J : Fin (nPairs c)} {y : ActiveY c J}
    (hy : outAt c J a = some y) (z : Wl c V → Bool)
    (hLab : LabOK J (z ∘ outPerm c V)) (hRet : RetOK J (z ∘ outPerm c V)) :
    pairFrameX J (z ∘ outPerm c V) y = (axesFrame (axesOf V a J y) (z ∘ Sum.inr)).x (.inl a) ∧
      pairFrameZ J (z ∘ outPerm c V) y = (axesFrame (axesOf V a J y) (z ∘ Sum.inr)).z (.inl a) := by
  set u := z ∘ outPerm c V with hu_def
  have hd : u (pw J (.data y)) = z (.inr (betaRes J y)) := by
    simp only [hu_def, Function.comp_apply, outPerm_data h hy]
  have hhead : ∀ (w : PairWire (pairData c J)) (hd : w.isData = false), w.workY = none →
      u (pw J w) = z (.inr (.inl ⟨J, ⟨w, hd⟩⟩)) := by
    intro w hd hw
    simp only [hu_def, Function.comp_apply, outPerm_pw_head h J w hd hw]
  have hret : ∀ x, u (retW x) = z (retW x) := by
    intro x
    simp only [hu_def, Function.comp_apply, outPerm_retW]
  rcases hs : ySide c J y with _ | _ | _
  · have hp := hRet ⟨(.w0Z, y), by simp [retActive, hs]⟩
    rw [(axesOf_y0 V a J y hs _).1, (axesOf_y0 V a J y hs _).2]
    unfold pairFrameX pairFrameZ
    rw [ite_eq_right (by rw [hs]; simp), ite_eq_right (by rw [hs]; simp)]
    rw [frameOutX_y0 _ _ _ hs, frameOutZ_y0 _ _ _ hs, recEval_recView J u _ rfl,
      recEval_recView J u _ rfl]
    constructor
    · rw [← hLab y hs, hhead _ rfl rfl]
      rfl
    · rw [hd, cIn_eval h, show eval ((pairData c J).m1W0 y) ((pairData c J).recEval (recView J u)) =
        u (retW ⟨J, ⟨(.w0Z, y), by simp [retActive, hs]⟩⟩) from hp.symm, hret]
      simp only [List.map_cons, List.map_append, List.foldr_cons, List.foldr_append,
        List.map_nil, List.foldr_nil, Function.comp_apply]
      simp only [Bool.xor_false]
      rw [foldr_xor_init (b := z (Sum.inr (retRes J Ret.w0Z y _)))]
      rfl
  · have hp1 := hRet ⟨(.w1X, y), by simp [retActive, hs]⟩
    have hp2 := hRet ⟨(.w1Z, y), by simp [retActive, hs]⟩
    rw [(axesOf_y1 V a J y hs _).1, (axesOf_y1 V a J y hs _).2]
    unfold pairFrameX pairFrameZ
    rw [ite_eq_right (by rw [hs]; simp), ite_eq_right (by rw [hs]; simp)]
    rw [frameOutX_y1 _ _ _ hs, frameOutZ_y1 _ _ _ hs, recEval_recView J u (.data y) rfl,
      recEval_recView J u (.pre ⟨y, hs⟩) rfl, recEval_recView J u (.port y) rfl]
    constructor
    · rw [hd, hhead _ rfl rfl, show eval ((pairData c J).m1W1 y) ((pairData c J).recEval (recView J u)) =
        u (retW ⟨J, ⟨(.w1X, y), by simp [retActive, hs]⟩⟩) from hp1.symm, hret]
      simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Bool.xor_false,
        Function.comp_apply]
      rfl
    · rw [hhead _ rfl rfl, show eval ((pairData c J).m2W1 y) ((pairData c J).recEval (recView J u)) =
        u (retW ⟨J, ⟨(.w1Z, y), by simp [retActive, hs]⟩⟩) from hp2.symm, hret]
      simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Bool.xor_false,
        Function.comp_apply]
      rfl
  · have h2 : retActive c J .w2X y = true := by
      have hya := outAt_spec hy
      unfold outAt at hy
      split_ifs at hy with h1 h3
      cases hy
      simp only [retActive, hs, decide_true, Bool.true_and, Bool.not_eq_eq_eq_not, Bool.not_true]
      cases e : uses c (2 * J.1 + 2) a.1
      · rfl
      · exact absurd ⟨hs, e⟩ h3
    have hp := hRet ⟨(.w2X, y), h2⟩
    rw [(axesOf_y2 V a J y hs h2 _).1, (axesOf_y2 V a J y hs h2 _).2]
    unfold pairFrameX pairFrameZ
    rw [ite_eq_left hs, ite_eq_left hs]
    rw [frameOutZ_y2 _ _ _ hs, frameOutX_y2 _ _ _ hs, recEval_recView J u (.data y) rfl,
      recEval_recView J u (.port y) rfl]
    constructor
    · rw [hd, show eval ((pairData c J).m2W2 y) ((pairData c J).recEval (recView J u)) =
        u (retW ⟨J, ⟨(.w2X, y), h2⟩⟩) from hp.symm, hret]
      rfl
    · rw [hhead _ rfl rfl]
      rfl

theorem supp_mono {u : Wl c V → Bool} {n m : ℕ} (hS : Supp n u) (hmn : m ≤ n) : Supp m u := by
  induction n with
  | zero => obtain rfl : m = 0 := by omega
            exact hS
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with hl | hl
    · exact ih hS.1 (by omega)
    · obtain rfl : m = n + 1 := by omega
      exact hS

theorem supp_lab {u : Wl c V → Bool} {n : ℕ} (hS : Supp n u) (J : Fin (nPairs c)) (hJ : J.1 < n) :
    LabOK J u :=
  ((supp_mono (m := J.1 + 1) hS (by omega)).2 J.2).2.1

theorem supp_ret {u : Wl c V → Bool} {n : ℕ} (hS : Supp n u) (J : Fin (nPairs c)) (hJ : J.1 + 1 < n)
    (hJn : J.1 + 1 < nPairs c) : RetOK J u := by
  have := ((supp_mono (m := J.1 + 1 + 1) hS (by omega)).2 hJn).2.2 (by omega)
  have e : (⟨J.1 + 1 - 1, by omega⟩ : Fin (nPairs c)) = J := Fin.ext (by simp)
  rw [e] at this
  exact this

/-- **The frame after the last stage is the frame of the axes** read off the
transcript (on the support of the coefficient). -/
theorem frame_eq (h : IsHD c) (z : Wl c V → Bool) (hS : Supp (nPairs c) (z ∘ outPerm c V))
    (hR : ∀ hn : 0 < nPairs c, RetOK (⟨nPairs c - 1, by omega⟩ : Fin (nPairs c)) (z ∘ outPerm c V)) :
    frameAt V (nPairs c) (z ∘ outPerm c V) = axesFrame (mergeAxes c V) (z ∘ Sum.inr) := by
  have hdata : ∀ b (u : ExtractionClifford.Axis (c.Register ⊕ V) (Res c)),
      u ∈ (outOwner c b).elim [] (fun x => axesOf V b x.1 x.2) → u.data = .inl b := by
    intro b u hu
    cases hb : outOwner c b with
    | none => rw [hb] at hu; simp at hu
    | some x => rw [hb] at hu; exact axesOf_data V b x.1 x.2 u hu
  have hflat : ∀ a : c.Register,
      (axesFrame (mergeAxes c V) (z ∘ Sum.inr)).x (.inl a) =
          (axesFrame ((outOwner c a).elim [] (fun x => axesOf V a x.1 x.2)) (z ∘ Sum.inr)).x (.inl a) ∧
        (axesFrame (mergeAxes c V) (z ∘ Sum.inr)).z (.inl a) =
          (axesFrame ((outOwner c a).elim [] (fun x => axesOf V a x.1 x.2)) (z ∘ Sum.inr)).z (.inl a) :=
    fun a => axesFrame_flatMap _ (Finset.nodup_toList _) _ _ _ a
      (Finset.mem_toList.mpr (Finset.mem_univ a)) fun b _ hb u hu => by
        rw [hdata b u hu]; simpa using hb
  have hinr : ∀ v : V, (axesFrame (mergeAxes c V) (z ∘ Sum.inr)).x (.inr v) = false ∧
      (axesFrame (mergeAxes c V) (z ∘ Sum.inr)).z (.inr v) = false := fun v =>
    axesFrame_other (fun u hu => by
      obtain ⟨b, -, hu⟩ := List.mem_flatMap.mp hu
      rw [hdata b u hu]; simp) _
  have key : ∀ a : c.Register,
      (frameAt V (nPairs c) (z ∘ outPerm c V)).x (.inl a) =
          (axesFrame (mergeAxes c V) (z ∘ Sum.inr)).x (.inl a) ∧
        (frameAt V (nPairs c) (z ∘ outPerm c V)).z (.inl a) =
          (axesFrame (mergeAxes c V) (z ∘ Sum.inr)).z (.inl a) := by
    intro a
    rw [(hflat a).1, (hflat a).2]
    by_cases ha : ∃ J : Fin (nPairs c), inPair c J a.1 = true
    · obtain ⟨J₀, hJ₀⟩ := ha
      obtain ⟨⟨J, ⟨a', hin⟩⟩, hx⟩ := outOwner_exists h hJ₀
      have hy := outOwner_spec hx
      have hya : a' = a := outAt_spec hy
      subst hya
      rw [hx]
      have hfr := frameAt_last (V := V) J.2 J.2 hin (fun K' hK' _ => outAt_last h hy hK')
        (z ∘ outPerm c V)
      rw [hfr.1, hfr.2]
      have hRet : RetOK J (z ∘ outPerm c V) := by
        rcases Nat.lt_or_ge (J.1 + 1) (nPairs c) with hl | hl
        · exact supp_ret hS J hl hl
        · have e : (⟨nPairs c - 1, by omega⟩ : Fin (nPairs c)) = J := Fin.ext (by have := J.2; simp; omega)
          have := hR (by omega)
          rw [e] at this
          exact this
      exact owner_frame h hy z (supp_lab hS J J.2) hRet
    · push Not at ha
      have hn : ∀ J : Fin (nPairs c), inPair c J a.1 = false := fun J => by simpa using ha J
      rw [outOwner_none hn, (frameAt_none (fun K _ hK => hn ⟨K, hK⟩) _).1,
        (frameAt_none (fun K _ hK => hn ⟨K, hK⟩) _).2]
      exact ⟨rfl, rfl⟩
  ext w
  · rcases w with a | v
    · exact (key a).1
    · rw [(frameAt_inr _ _ v).1, (hinr v).1]
  · rcases w with a | v
    · exact (key a).2
    · rw [(frameAt_inr _ _ v).2, (hinr v).2]

end OwnerFrame

end

end DepthReduction.Manuscript.Merge

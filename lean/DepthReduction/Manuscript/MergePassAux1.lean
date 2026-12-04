module

public import DepthReduction.Manuscript.MergePassAuxR
public import DepthReduction.Manuscript.Relay.Commute

/-! # The merge pass in stage order (`lem:pass-compose`(d), reordering)

Helper for `Manuscript.MergePass` (arXiv v1, counting.tex,
`lem:general-merge`, `lem:pass-compose`
section 10, proof of `merge_branches`, step 1 "Reorder").

The physical circuit of the merge pass on the named register
`Wl c V = (old ⊕ spectators) ⊕ R` is, in time order,

`P` (pair preparations, copy encoders, `|+⟩` on the terminal targets),
`C_in` (routing Hadamards, then the Bell measurements of all pairs),
the merged chain (block `0`, its cut, block `1`, …, the final block and its
cut; the Hadamards of a cut act only on the wires the merged banks read),
`pre` (Hadamards on the cut wires no merged bank reads and on the retiring
`W_2` outputs, then the output swaps).

Every gate of `C_in` and of the Hadamard layer of `pre` commutes with all
the steps that do not belong to its pair, so the circuit equals the **stage
order** (`measured_eq`):

`P`, then for every pair `J` the stage `stageOp J` =
`𝓑^{(J)}` (`bellPair`), merged block `J` (`blockPoly`), all of its cut
`H_read^{(J)}` together with `H` on `t^{ret}_{J-1}` (`cutSet`, read or not),
and `H_{Y_{2J+2}}` (`y2Set`: pair `J`'s outputs `W_2^{(J)}` of its `Y_2`
wires, both two-sided and retiring, and the original wires of the
right-only wires of `Y_{2J+2}`); then the final block and its cut
(`finalOp`), then the output swaps.

In the stage order, stage `J` is the circuit of `lem:general-merge` for pair
`J` (Bell measurements, `D_comb`, `H_read`), followed by the hand-off
`H_{Y_{2J+2}}` of `sec:full-merge`; this is what the stage invariant of
`Manuscript.MergePassAux2` uses.
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace DepthReduction.Manuscript.Merge

open Circuit Bank Pair PairData TerminalChain Paper.Composition

noncomputable section

section Stages

variable (c : ActiveChain) (V : Type) [Fintype V] [DecidableEq V]

/-- The wires of the cut `Y'_{J+1}` after merged block `J` (`H_read^{(J)}`
with all copies, and the terminal targets `t^{ret}_{J-1}`), whether a merged
bank reads them or not. -/
def cutSet (J : ℕ) : Wl c V → Bool
  | .inr r => mergeCut c (J + 1) (.inr r)
  | _ => false

/-- The hand-off `H_{Y_{2J+2}}` at the positions after stage `J`: pair `J`'s
outputs `W_2^{(J)}(a)` of its `Y_2` wires (two-sided and retiring), and the
original wire of every right-only wire of `Y_{2J+2}` (not a wire of pair
`J`). -/
def y2Set (J : ℕ) : Wl c V → Bool
  | .inl (.inl a) => c.cut (2 * J + 2) a.1 && !inPair c J a.1
  | .inr (.inl ⟨K, ⟨.work a, _⟩⟩) => decide (K.1 = J) && decide (ySide c K a = .y2)
  | _ => false

/-- Merged block `J` on the named register (the final write-only block for
`J = nPairs c`). -/
def blockPoly (J : ℕ) : Poly (Wl c V) := rename (wl (c := c) (V := V)) ((mergeBanks c).getD J [])

/-- **Stage `J`** of the merge pass in stage order: the Bell measurements of
pair `J`, merged block `J`, the cut `H_read^{(J)}` (with `H` on
`t^{ret}_{J-1}`) and the hand-off `H_{Y_{2J+2}}`. -/
def stageOp (J : Fin (nPairs c)) (φ : Ket (Wl c V)) : Ket (Wl c V) :=
  run [boundary (y2Set c V J)] (run [boundary (cutSet c V J)]
    (NativeBank.action (blockPoly c V J) (run (bellPair c V J) φ)))

/-- The final write-only block (the retired-frame writer of the last pair)
and its cut (`H` on `t^{ret}_{n-1}`). -/
def finalOp (φ : Ket (Wl c V)) : Ket (Wl c V) :=
  run [boundary (cutSet c V (nPairs c))] (NativeBank.action (blockPoly c V (nPairs c)) φ)

/-- The stages `0, …, k-1`. -/
def stagesUpTo : ℕ → Ket (Wl c V) → Ket (Wl c V)
  | 0, φ => φ
  | J + 1, φ => if h : J < nPairs c then stageOp c V ⟨J, h⟩ (stagesUpTo J φ) else stagesUpTo J φ

/-- The input of the pass on an old basis state: `|x⟩ ⊗ P|0⟩_R`. -/
def initKet (x : c.Register ⊕ V → Bool) : Ket (Wl c V) :=
  tensor (NativeBank.basis x) (run (prepProgram c) (NativeBank.basis fun _ => false))

theorem stagesUpTo_succ (J : Fin (nPairs c)) (φ : Ket (Wl c V)) :
    stagesUpTo c V (J.1 + 1) φ = stageOp c V J (stagesUpTo c V J.1 φ) := by
  simp [stagesUpTo, J.2]

end Stages

/-! ## Generic composition tools -/

section Seq
variable {W : Type}
def seqOp (f : ℕ → Ket W → Ket W) : ℕ → Ket W → Ket W
  | 0, φ => φ
  | k + 1, φ => f k (seqOp f k φ)

/-- Time order `f_0, …, f_{k-1}` then `g_0, …, g_{k-1}` equals
`f_0, g_0, f_1, g_1, …` when every `g_J` commutes with every later `f_j`. -/
theorem seqOp_interleave_late (f g : ℕ → Ket W → Ket W)
    (h : ∀ J j, J < j → ∀ ψ, g J (f j ψ) = f j (g J ψ)) (k : ℕ) (φ : Ket W) :
    seqOp g k (seqOp f k φ) = seqOp (fun j ψ => g j (f j ψ)) k φ := by
  have past : ∀ k j, k ≤ j → ∀ ψ, seqOp g k (f j ψ) = f j (seqOp g k ψ) := by
    intro k j hkj ψ
    induction k generalizing ψ with
    | zero => rfl
    | succ k ih => simp only [seqOp]; rw [ih (by omega), h k j (by omega)]
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [seqOp]
    rw [past k k le_rfl, ih]

/-- Time order `f_0, …, f_{k-1}` then `g_0, …, g_{k-1}` equals
`g_0, f_0, g_1, f_1, …` when every `f_J` commutes with every `g_j`, `j ≤ J`. -/
theorem seqOp_interleave_early (f g : ℕ → Ket W → Ket W)
    (h : ∀ J j, j ≤ J → ∀ ψ, f J (g j ψ) = g j (f J ψ)) (k : ℕ) (φ : Ket W) :
    seqOp g k (seqOp f k φ) = seqOp (fun j ψ => f j (g j ψ)) k φ := by
  have past : ∀ k J, k ≤ J + 1 → ∀ ψ, seqOp g k (f J ψ) = f J (seqOp g k ψ) := by
    intro k J hkJ ψ
    induction k generalizing ψ with
    | zero => rfl
    | succ k ih => simp only [seqOp]; rw [ih (by omega), h J k (by omega)]
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [seqOp]
    rw [past k k (by omega), h k k le_rfl, ih]

theorem seqOp_congr {f g : ℕ → Ket W → Ket W} {k : ℕ} (h : ∀ j < k, ∀ ψ, f j ψ = g j ψ) (φ : Ket W) :
    seqOp f k φ = seqOp g k φ := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [seqOp]; rw [h k (by omega), ih fun j hj => h j (by omega)]
theorem foldl_zipIdx_eq_seqOp {α : Type*} (L : List α) (d : α) (F : α → ℕ → Ket W → Ket W) (φ : Ket W) :
    L.zipIdx.foldl (fun ψ pi => F pi.1 pi.2 ψ) φ = seqOp (fun j => F (L.getD j d) j) L.length φ := by
  induction L using List.reverseRecOn generalizing φ with
  | nil => rfl
  | append_singleton L a ih =>
    rw [List.zipIdx_append, List.foldl_append, ih]
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton, zero_add]
    change _ = F _ L.length (seqOp _ L.length φ)
    have e1 : (L ++ [a]).getD L.length d = a := by simp
    rw [e1]
    congr 1
    apply seqOp_congr
    intro j hj
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
end Seq

section Boundary
variable {W : Type} [Fintype W] [DecidableEq W]

theorem hFactor_or (s t a b : Bool) (hst : ¬ (s = true ∧ t = true)) :
    ∑ m : Bool, hFactor t a m * hFactor s m b = hFactor (s || t) a b := by
  cases s <;> cases t <;> cases a <;> cases b <;> simp_all [hFactor]

/-- Two Hadamard layers on disjoint wires are one layer. -/
theorem boundary_or (s t : W → Bool) (hst : ∀ w, ¬ (s w = true ∧ t w = true)) (ψ : Ket W) :
    run [boundary t] (run [boundary s] ψ) = run [boundary (fun w => s w || t w)] ψ := by
  rw [boundary_sweep, boundary_sweep, boundary_sweep]
  funext x
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [← mul_assoc, ← Finset.sum_mul]
  congr 1
  simp only [hKernel, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun w m => hFactor (t w) (x w) m * hFactor (s w) m (y w))]
  exact Finset.prod_congr rfl fun w _ => hFactor_or _ _ _ _ (hst w)

/-- The wires touched by a Hadamard layer. -/
theorem touches_boundary {s : W → Bool} {w : W} (h : Relay.Touches [boundary s] w) : s w = true := by
  obtain ⟨l, hl, g, hg, hw⟩ := h
  rw [List.mem_singleton] at hl
  subst hl
  obtain ⟨u, hu, rfl⟩ := mem_boundary_gates hg
  simp only [Gate.support, Finset.mem_singleton] at hw
  rwa [hw]

/-- A Hadamard layer on a union of pairwise disjoint sets `t 0, …, t (k-1)`. -/
theorem boundary_seqOp (t : ℕ → W → Bool) (k : ℕ)
    (hd : ∀ i j, i < j → j < k → ∀ w, ¬ (t i w = true ∧ t j w = true)) (ψ : Ket W) :
    run [boundary (fun w => (List.range k).any fun j => t j w)] ψ =
      seqOp (fun j => run [boundary (t j)]) k ψ := by
  induction k with
  | zero =>
    simp only [List.range_zero, List.any_nil, seqOp]
    rw [boundary_sweep]
    funext x
    rw [Finset.sum_eq_single x]
    · simp [hKernel, hFactor]
    · intro y _ hy
      obtain ⟨w, hw⟩ : ∃ w, y w ≠ x w := by by_contra! h; exact hy (funext h)
      simp only [hKernel]
      rw [Finset.prod_eq_zero (Finset.mem_univ w) (by simp [hFactor, hw])]
      ring
    · simp
  | succ k ih =>
    simp only [seqOp]
    rw [← ih (fun i j hij hjk => hd i j hij (by omega)), boundary_or]
    · congr 3
      funext w
      simp [List.range_succ, List.any_append]
    · intro w ⟨h1, h2⟩
      simp only [List.any_eq_true, List.mem_range] at h1
      obtain ⟨j, hj, hjw⟩ := h1
      exact hd j k hj (by omega) w ⟨hjw, h2⟩
end Boundary

/-! ## The merged chain on the named register -/

theorem layout_inl (s : RoundState) (w : (mergeChain s.chain).Register) :
    mergeEmitter.layout s (.inl w) = wl w.1 := by
  change (mergeEmitter.placeOver s) w = _
  rcases w with ⟨a | r, hw⟩ <;> rfl

section Named

variable (c : ActiveChain) (V : Type) [Fintype V] [DecidableEq V]

def regCut (b : ℕ) : Wl c V → Bool
  | .inr r => mergeCut c b (.inr r) && @decide ((Sum.inr r : (mergeChain c).Name) ∈ (mergeChain c).wires)
      (@Finset.decidableMem _ (mergeChain c).eqName _ _)
  | _ => false

def physStepOf (p : Poly (Pos c)) (j : ℕ) (φ : Ket (Wl c V)) : Ket (Wl c V) :=
  run [boundary (regCut c V (j + 1))] (NativeBank.action (rename (wl (c := c) (V := V)) p) φ)

theorem run_H_list {W : Type} [Fintype W] [DecidableEq W] (L : Layer W) (l : List W)
    (hl : L.gates = l.map Gate.H) (nd : l.Nodup) (s : W → Bool) (hs : ∀ w, w ∈ l ↔ s w = true)
    (ψ : Ket W) : run [L] ψ = run [boundary s] ψ := by
  rw [run_singleton, hl, sweep_hadamards _ nd, boundary_sweep]
  have : (fun w => decide (w ∈ l)) = s := by funext w; simp [hs]
  rw [this]

theorem action_named (s : RoundState) (p : {p // p ∈ (mergeChain s.chain).banks}) (i : ℕ)
    (φ : Ket (Wl s.chain s.spectators.Wire)) :
    action (renameStep (mergeEmitter.layout s) (retain (mergeEmitter.advance s).spectators
      ⟨(mergeChain s.chain).restrictBank p,
        boundary (fun a => (mergeChain s.chain).cut (i + 1) a.val)⟩)) φ =
      physStepOf s.chain s.spectators.Wire p.1 i φ := by
  unfold action physStepOf
  have hb : NativeBank.action (renameStep (mergeEmitter.layout s) (retain (mergeEmitter.advance s).spectators
      ⟨(mergeChain s.chain).restrictBank p,
        boundary (fun a => (mergeChain s.chain).cut (i + 1) a.val)⟩)).bank φ =
      NativeBank.action (rename (wl (c := s.chain) (V := s.spectators.Wire)) p.1) φ := by
    funext z
    simp only [NativeBank.action, renameStep, retain]
    congr 2
    have e1 := (mergeChain s.chain).restrict_eval p (z ∘ wl)
    have e2 := eval_rename (wl (c := s.chain) (V := s.spectators.Wire)) p.1 z
    have e3 := eval_rename (mergeEmitter.layout s) (rename Sum.inl ((mergeChain s.chain).restrictBank p)) z
    have e4 := eval_rename (Sum.inl (β := (mergeEmitter.advance s).spectators.Wire))
      ((mergeChain s.chain).restrictBank p) (z ∘ mergeEmitter.layout s)
    have e5 : (z ∘ mergeEmitter.layout s) ∘ Sum.inl = (z ∘ wl) ∘ Subtype.val := by
      funext w; exact congrArg z (layout_inl s w)
    exact e3.trans (e4.trans ((congrArg _ e5).trans (e1.trans e2.symm)))
  rw [hb]
  apply run_H_list _ (((Finset.univ.filter fun a : (mergeChain s.chain).Register =>
        (mergeChain s.chain).cut (i + 1) a.val)).toList.map fun a => wl a.1)
  · simp only [renameStep, retain, parallelLayer, idle, Layer.rename, boundary, List.map_nil,
      List.append_nil, List.map_map]
    apply List.map_congr_left
    intro a _
    simp only [Function.comp_apply, Gate.rename, Function.Embedding.inl_apply, Equiv.coe_toEmbedding]
    exact congrArg Gate.H (layout_inl s a)
  · exact (Finset.nodup_toList _).map fun a b h => Subtype.ext (wl_injective h)
  · intro w
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases a with ⟨p | r, hp⟩
      · simp [mergeChain, mergeCut] at ha
      · simp only [wl, regCut, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨ha, hp⟩
    · intro hw
      rcases w with (a | v) | r
      · simp [regCut] at hw
      · simp [regCut] at hw
      · simp only [regCut, Bool.and_eq_true, decide_eq_true_eq] at hw
        exact ⟨⟨.inr r, hw.2⟩, hw.1, rfl⟩

end Named



theorem foldl_congr_mem {α β : Type*} (L : List α) (f g : β → α → β)
    (h : ∀ a ∈ L, ∀ b, f b a = g b a) (b : β) : L.foldl f b = L.foldl g b := by
  induction L generalizing b with
  | nil => rfl
  | cons a L ih =>
    simp only [List.foldl_cons]
    rw [h a (by simp) b]
    exact ih (fun a' ha' => h a' (by simp [ha'])) _

theorem execute_map_congr {W A : Type} [DecidableEq W] (L : List A) (f : A → Step W)
    (g : A → Ket W → Ket W) (h : ∀ a ∈ L, ∀ ψ, action (f a) ψ = g a ψ) (φ : Ket W) :
    execute (L.map f) φ = L.foldl (fun ψ a => g a ψ) φ := by
  induction L generalizing φ with
  | nil => rfl
  | cons a L ih =>
    change execute (L.map f) (action (f a) φ) = _
    rw [h a (by simp) φ, ih (fun a' ha' => h a' (by simp [ha']))]
    rfl

theorem execute_map3_congr {W A B C : Type} [DecidableEq W] [DecidableEq B] [DecidableEq C]
    (L : List A) (f1 : A → Step B) (f2 : Step B → Step C) (f3 : Step C → Step W)
    (g : A → Ket W → Ket W) (h : ∀ a ∈ L, ∀ ψ, action (f3 (f2 (f1 a))) ψ = g a ψ) (φ : Ket W) :
    execute (((L.map f1).map f2).map f3) φ = L.foldl (fun ψ a => g a ψ) φ := by
  rw [List.map_map, List.map_map]
  exact execute_map_congr L _ g h φ

theorem namedSteps_execute (s : RoundState) (φ : Ket (Wl s.chain s.spectators.Wire)) :
    execute (mergeEmitter.namedSteps s) φ =
      seqOp (fun j => physStepOf s.chain s.spectators.Wire ((mergeBanks s.chain).getD j []) j)
        (nPairs s.chain + 1) φ := by
  have e0 : execute (mergeEmitter.namedSteps s) φ =
      (mergeChain s.chain).banks.attach.zipIdx.foldl
        (fun ψ pi => physStepOf s.chain s.spectators.Wire pi.1.1 pi.2 ψ) φ := by
    exact execute_map3_congr (W := Wl s.chain s.spectators.Wire) (mergeChain s.chain).banks.attach.zipIdx
      (fun x => ⟨(mergeChain s.chain).restrictBank x.1,
          boundary fun a => (mergeChain s.chain).cut (x.2 + 1) a.val⟩)
      (retain (mergeEmitter.advance s).spectators) (renameStep (mergeEmitter.layout s))
      (fun pi ψ => physStepOf s.chain s.spectators.Wire pi.1.1 pi.2 ψ)
      (fun pi _ ψ => action_named s pi.1 pi.2 ψ) φ
  rw [e0]
  have e1 : (mergeChain s.chain).banks.attach.zipIdx.foldl
      (fun ψ pi => physStepOf s.chain s.spectators.Wire pi.1.1 pi.2 ψ) φ =
      (mergeBanks s.chain).zipIdx.foldl
        (fun ψ pi => physStepOf s.chain s.spectators.Wire pi.1 pi.2 ψ) φ := by
    have := List.zipIdx_map (l := (mergeChain s.chain).banks.attach) (k := 0) (f := Subtype.val)
    rw [List.attach_map_subtype_val] at this
    change _ = (mergeChain s.chain).banks.zipIdx.foldl _ φ
    rw [this]
    exact (List.foldl_map (g := fun ψ (pi : Poly (Pos s.chain) × ℕ) =>
      physStepOf s.chain s.spectators.Wire pi.1 pi.2 ψ) (f := Prod.map Subtype.val id)).symm
  rw [e1, foldl_zipIdx_eq_seqOp _ [], mergeBanks, List.length_map, symBanks_length]

/-! ## The Hadamard sets of the stage order -/

section Sets

variable (c : ActiveChain) (V : Type) [Fintype V] [DecidableEq V]

/-- The routing Hadamards of `C_in` that the stage order applies at the end of
stage `J` (they prepare pair `J + 1`): the original wire of a right-only wire
of `Y_{2J+2}`, and the output `W_2^{(J)}` of a two-sided wire. -/
def inSetJ (J : ℕ) : Wl c V → Bool
  | .inl (.inl a) => c.cut (2 * J + 2) a.1 && !inPair c J a.1
  | .inr (.inl ⟨K, ⟨.work a, _⟩⟩) =>
    decide (K.1 = J) && decide (ySide c K a = .y2) && uses c (2 * K.1 + 2) a.1.1
  | _ => false

/-- The retiring outputs `W_2^{(J)}` (their `H_{Y_{2J+2}}` is in `C_out`). -/
def retSetJ (J : ℕ) : Wl c V → Bool
  | .inr (.inl ⟨K, ⟨.work a, _⟩⟩) => decide (K.1 = J) && retActive c K .w2X a
  | _ => false

/-- The Hadamards of `C_out` that the stage order applies in stage `J`: the
wires of the cut `Y'_{J+1}` no merged bank reads, and the retiring outputs
`W_2^{(J)}`. -/
def outJ (J : ℕ) (w : Wl c V) : Bool := (cutSet c V J w && !regCut c V (J + 1) w) || retSetJ c V J w

theorem y2Set_eq (J : ℕ) (w : Wl c V) : y2Set c V J w = (inSetJ c V J w || retSetJ c V J w) := by
  rcases w with (a | v) | (⟨K, ⟨v, hv⟩⟩ | u)
  · simp [y2Set, inSetJ, retSetJ]
  · rfl
  · cases v with
    | work a =>
      simp only [y2Set, inSetJ, retSetJ, retActive]
      by_cases e : K.1 = J <;> by_cases e2 : ySide c K a = .y2 <;> simp [e, e2]
    | _ => rfl
  · rfl

theorem regCut_le (J : ℕ) (w : Wl c V) (h : regCut c V (J + 1) w = true) : cutSet c V J w = true := by
  rcases w with (a | v) | r
  · simp [regCut] at h
  · simp [regCut] at h
  · simp only [regCut, Bool.and_eq_true] at h
    exact h.1


theorem cIn_old (h : IsHD c) (a : c.Register) :
    cInHadamard c (.inl a) = (List.range (nPairs c)).any fun J => c.cut (2 * J + 2) a.1 && !inPair c J a.1 := by
  apply Bool.eq_iff_iff.mpr
  simp only [cInHadamard, decide_eq_true_eq, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.not_eq_true']
  constructor
  · rintro ⟨J, hJ, hy, ht⟩
    have hc : c.cut (2 * J.1) a.1 = true := ySide_y0.mp hy
    have h1 := (h.inRange _ _ hc).1
    obtain ⟨J', hJ'⟩ : ∃ J', J.1 = J' + 1 := ⟨J.1 - 1, by omega⟩
    refine ⟨J', by have := J.2; omega, by rw [← two_mul_succ, ← hJ']; exact hc, ?_⟩
    by_contra hp
    rw [Bool.not_eq_false] at hp
    obtain ⟨-, ht'⟩ := inPair_adj h hp hJ (by omega)
    rw [ht] at ht'; cases ht'
  · rintro ⟨J', hJ', hc, hp⟩
    have hu : uses c (2 * J' + 1) a.1 = false := by
      by_contra hu; rw [Bool.not_eq_false] at hu
      simp [inPair, hc, hu] at hp
    have hr : route c J' a.1 = .rightOnly := (route_rightOnly_iff J' a.1).mpr hu
    obtain ⟨-, hin, hts⟩ := route_rightOnly_pair h a.2 hc hr
    have hu2 := route_rightOnly_uses h a.2 hc hr
    have hlt := lt_of_uses hu2
    have hn : J' + 1 < nPairs c := by unfold nPairs; omega
    exact ⟨⟨J' + 1, hn⟩, hin, ySide_y0.mpr (by rw [two_mul_succ]; exact hc), hts⟩

theorem cIn_set (h : IsHD c) (w : Wl c V) :
    (match w with
      | .inl (.inl a) => cInHadamard c (.inl a)
      | .inl (.inr _) => false
      | .inr r => cInHadamard c (.inr r)) = (List.range (nPairs c)).any fun J => inSetJ c V J w := by
  rcases w with (a | v) | (⟨K, ⟨v, hv⟩⟩ | u)
  · exact cIn_old c h a
  · simp [inSetJ]
  · cases v with
    | work a =>
      apply Bool.eq_iff_iff.mpr
      simp only [cInHadamard, inSetJ, List.any_eq_true, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨K.1, K.2, ⟨rfl, h1⟩, h2⟩
      · rintro ⟨J, -, ⟨-, h1⟩, h2⟩; exact ⟨h1, h2⟩
    | _ => simp [cInHadamard, inSetJ]
  · rcases u with u | x | q <;> simp [cInHadamard, inSetJ]

theorem isCutRes_any (r : Res c) :
    isCutRes c r = (List.range (nPairs c + 1)).any fun J => mergeCut c (J + 1) (.inr r) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  rcases r with ⟨K, ⟨v, hv⟩⟩ | u | x | q
  · simp only [isCutRes, mergeCut, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro h1; exact ⟨K.1, by omega, rfl, h1⟩
    · rintro ⟨J, -, -, h1⟩; exact h1
  · simp only [isCutRes, mergeCut, decide_eq_true_eq, true_iff]
    exact ⟨u.1.1.1, by omega, rfl⟩
  · simp only [isCutRes, mergeCut, decide_eq_true_eq, true_iff]
    exact ⟨x.1.1 + 1, by have := x.1.2; omega, rfl⟩
  · simp [isCutRes, mergeCut]

theorem retiring_any (r : Res c) :
    retiringW2 c (.inr r) = (List.range (nPairs c + 1)).any fun J => retSetJ c V J (.inr r) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  rcases r with ⟨K, ⟨v, hv⟩⟩ | u | x | q
  · cases v with
    | work a =>
      simp only [retiringW2, retSetJ, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro h1; exact ⟨K.1, by omega, rfl, h1⟩
      · rintro ⟨J, -, -, h1⟩; exact h1
    | _ => simp [retiringW2, retSetJ]
  · simp [retiringW2, retSetJ]
  · simp [retiringW2, retSetJ]
  · simp [retiringW2, retSetJ]

theorem out_set (w : Wl c V) :
    (match w with
      | .inr r => outHadamard c r
      | _ => false) = (List.range (nPairs c + 1)).any fun J => outJ c V J w := by
  rcases w with (a | v) | r
  · simp [outJ, cutSet, regCut, retSetJ]
  · simp [outJ, cutSet, regCut, retSetJ]
  · simp only [outHadamard]
    rw [isCutRes_any, retiring_any c V]
    apply Bool.eq_iff_iff.mpr
    simp only [outJ, cutSet, regCut, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      List.any_eq_true, List.mem_range, Bool.and_eq_false_iff]
    constructor
    · rintro (⟨⟨J, hJ, h1⟩, h2⟩ | ⟨J, hJ, h1⟩)
      · exact ⟨J, hJ, Or.inl ⟨h1, Or.inr h2⟩⟩
      · exact ⟨J, hJ, Or.inr h1⟩
    · rintro ⟨J, hJ, ⟨h1, h2⟩ | h1⟩
      · rcases h2 with h2 | h2
        · rw [h1] at h2; cases h2
        · exact Or.inl ⟨⟨J, hJ, h1⟩, h2⟩
      · exact Or.inr ⟨J, hJ, h1⟩

theorem finRange_map_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

theorem bellAll_seq (φ : Ket (Wl c V)) :
    run (bellAll c V) φ =
      seqOp (fun j ψ => if hj : j < nPairs c then run (bellPair c V ⟨j, hj⟩) ψ else ψ) (nPairs c) φ := by
  have e1 : ∀ (L : List (Fin (nPairs c))) (φ : Ket (Wl c V)),
      run (L.flatMap (bellPair c V)) φ = L.foldl (fun ψ J => run (bellPair c V J) ψ) φ := by
    intro L
    induction L with
    | nil => intro φ; rfl
    | cons J L ih => intro φ; rw [List.flatMap_cons, run_append, ih]; rfl
  have e2 : ∀ (k : ℕ) (f : ℕ → Ket (Wl c V) → Ket (Wl c V)) (φ : Ket (Wl c V)),
      (List.range k).foldl (fun ψ j => f j ψ) φ = seqOp f k φ := by
    intro k f φ
    induction k with
    | zero => rfl
    | succ k ih => rw [List.range_succ, List.foldl_append, ih]; rfl
  unfold bellAll
  rw [e1, ← e2, ← finRange_map_val, List.foldl_map]
  apply foldl_congr_mem
  intro J _ ψ
  simp [J.2]

end Sets

/-! ## Supports of the pieces -/

section Supports

variable (c : ActiveChain) (V : Type) [Fintype V] [DecidableEq V]

/-- Merged block `j` on the named register reads only positions of `PosRd j`
that are wires of the merged chain. -/
theorem blockPoly_reads (j : ℕ) :
    ∀ t ∈ blockPoly c V j, ∀ w ∈ t, ∃ p, w = wl p ∧ PosRd j p ∧ p ∈ (mergeChain c).wires := by
  intro t ht w hw
  simp only [blockPoly, rename, List.mem_map] at ht
  obtain ⟨t', ht', rfl⟩ := ht
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
  refine ⟨p, rfl, posRd_mergeBank c j t' ht' p hp, ?_⟩
  have hb : (mergeBanks c).getD j [] ∈ (mergeChain c).banks := by
    rcases Nat.lt_or_ge j (mergeBanks c).length with hj | hj
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj] at ht'; simp at ht'
  exact (mergeChain c).mem_wires hb ht' hp

theorem touches_bell {J : Fin (nPairs c)} {w : Wl c V} (h : Relay.Touches (bellPair c V J) w) :
    ∃ a, w = wl (dataPos J a) ∨ w = wl (portPos J a) := by
  obtain ⟨l, hl, g, hg, hw⟩ := h
  obtain ⟨a, _, hl⟩ := List.mem_flatMap.mp hl
  simp only [Teleport.bellMeasure, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> simp only [List.mem_singleton] at hg <;> subst hg <;>
    simp [Gate.support] at hw
  · rcases hw with rfl | rfl
    · exact ⟨a, Or.inl rfl⟩
    · exact ⟨a, Or.inr rfl⟩
  · exact ⟨a, Or.inl hw⟩

theorem cutSet_wl (J : ℕ) (p : Pos c) : cutSet c V J (wl p) = mergeCut c (J + 1) p := by
  rcases p with a | r <;> rfl

theorem regCut_wl (b : ℕ) (p : Pos c) :
    regCut c V b (wl p) = (mergeCut c b p && @decide (p ∈ (mergeChain c).wires)
      (@Finset.decidableMem _ (mergeChain c).eqName _ _)) := by
  rcases p with a | r
  · simp [regCut, wl, mergeCut]
  · rfl

theorem retSetJ_wl (J : ℕ) (p : Pos c) (h : retSetJ c V J (wl p) = true) : retiringW2 c p = true := by
  rcases p with a | (⟨K, ⟨v, hv⟩⟩ | u)
  · simp [retSetJ, wl] at h
  · cases v with
    | work a =>
      simp only [wl, retSetJ, Bool.and_eq_true] at h
      exact h.2
    | _ => simp [retSetJ, wl] at h
  · simp [retSetJ, wl] at h

/-- The cut sets of distinct stages are disjoint. -/
theorem cutSet_unique {i j : ℕ} {w : Wl c V} (hi : cutSet c V i w = true) (hj : cutSet c V j w = true) :
    i = j := by
  rcases w with (a | v) | r
  · simp [cutSet] at hi
  · simp [cutSet] at hi
  · have := mergeCut_unique (.inr r) _ _ hi hj; omega

theorem cutSet_retSetJ {i j : ℕ} {w : Wl c V} (hi : cutSet c V i w = true) :
    retSetJ c V j w = false := by
  rcases w with (a | v) | (⟨K, ⟨v, hv⟩⟩ | u)
  · rfl
  · rfl
  · cases v with
    | work a => simp [cutSet, mergeCut, PairWire.readSet] at hi
    | _ => rfl
  · rfl

theorem cutSet_inSetJ {i j : ℕ} {w : Wl c V} (hi : cutSet c V i w = true) :
    inSetJ c V j w = false := by
  rcases w with (a | v) | (⟨K, ⟨v, hv⟩⟩ | u)
  · simp [cutSet] at hi
  · rfl
  · cases v with
    | work a => simp [cutSet, mergeCut, PairWire.readSet] at hi
    | _ => rfl
  · rfl

theorem retSetJ_inSetJ {i j : ℕ} {w : Wl c V} (hi : retSetJ c V i w = true) :
    inSetJ c V j w = false := by
  rcases w with (a | v) | (⟨K, ⟨v, hv⟩⟩ | u)
  · simp [retSetJ] at hi
  · rfl
  · cases v with
    | work a =>
      simp only [retSetJ, retActive, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hi
      simp only [inSetJ, hi.2.2, Bool.and_false]
    | _ => rfl
  · rfl

theorem outJ_unique {i j : ℕ} {w : Wl c V} (hi : outJ c V i w = true) (hj : outJ c V j w = true) :
    i = j := by
  simp only [outJ, Bool.or_eq_true, Bool.and_eq_true] at hi hj
  rcases hi with ⟨hi, -⟩ | hi <;> rcases hj with ⟨hj, -⟩ | hj
  · exact cutSet_unique c V hi hj
  · rw [cutSet_retSetJ c V hi] at hj; cases hj
  · rw [cutSet_retSetJ c V hj] at hi; cases hi
  · rcases w with (a | v) | (⟨K, ⟨v, hv⟩⟩ | u)
    · simp [retSetJ] at hi
    · simp [retSetJ] at hi
    · cases v with
      | work a =>
        simp only [retSetJ, Bool.and_eq_true, decide_eq_true_eq] at hi hj
        omega
      | _ => simp [retSetJ] at hi
    · simp [retSetJ] at hi

theorem inSetJ_unique (h : IsHD c) {i j : ℕ} {w : Wl c V} (hi : inSetJ c V i w = true)
    (hj : inSetJ c V j w = true) : i = j := by
  rcases w with (a | v) | (⟨K, ⟨v, hv⟩⟩ | u)
  · simp only [inSetJ, Bool.and_eq_true] at hi hj
    have := h.unique _ _ _ hi.1 hj.1; omega
  · simp [inSetJ] at hi
  · cases v with
    | work a =>
      simp only [inSetJ, Bool.and_eq_true, decide_eq_true_eq] at hi hj
      omega
    | _ => simp [inSetJ] at hi
  · simp [inSetJ] at hi

/-- The Bell positions of pair `J` are never cut, retiring, or routed by an
earlier stage. -/
theorem bell_not_cut (J : Fin (nPairs c)) (a : ActiveY c J) (i : ℕ) :
    cutSet c V i (wl (dataPos J a)) = false ∧ cutSet c V i (wl (portPos J a)) = false ∧
      retSetJ c V i (wl (dataPos J a)) = false ∧ retSetJ c V i (wl (portPos J a)) = false := by
  refine ⟨?_, by simp [portPos, headPos, wl, cutSet, mergeCut, PairWire.readSet], ?_,
    by simp [portPos, headPos, wl, retSetJ]⟩
  · unfold dataPos
    rcases hd : dataPosN c J J.2 a with b | w | w | w | x
    · simp [symHead, wl, cutSet]
    · obtain ⟨-, e2, -⟩ := dataPosN_wire hd
      obtain ⟨K, ⟨v, hv⟩⟩ := w
      rw [symHead, cutSet_wl]
      cases v <;> simp_all [PairWire.readSet, PairWire.workY, headPos, mergeCut]
    all_goals
      exfalso
      obtain ⟨j, hj⟩ := J
      cases j with
      | zero => simp [dataPosN] at hd
      | succ j => simp only [dataPosN] at hd; split at hd <;> cases hd
  · unfold dataPos
    rcases hd : dataPosN c J J.2 a with b | w | w | w | x
    · simp [symHead, wl, retSetJ]
    · obtain ⟨-, -, e3⟩ := dataPosN_wire hd
      cases hr : retSetJ c V i (wl (symHead (Sym.wire w)))
      · rfl
      · have := retSetJ_wl c V i _ hr
        simp only [symHead, headPos] at this
        rw [this] at e3; cases e3
    all_goals
      exfalso
      obtain ⟨j, hj⟩ := J
      cases j with
      | zero => simp [dataPosN] at hd
      | succ j => simp only [dataPosN] at hd; split at hd <;> cases hd

/-- Merged block `j` reads no routing Hadamard wire of a stage `J ≥ j`. -/
theorem posRd_not_inSetJ (h : IsHD c) {j J : ℕ} (hjJ : j ≤ J) {p : Pos c} (hp : PosRd j p) :
    inSetJ c V J (wl p) = false := by
  rcases p with a | (⟨K, ⟨v, hv⟩⟩ | u)
  · simp only [wl, inSetJ]
    by_contra hc
    simp only [Bool.not_eq_false, Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨K, hKj, hK, a', h'⟩ := hp
    obtain ⟨e1, -⟩ := dataPosN_old h'
    subst e1
    have := inPair_cut_range h a'.2 hc.1
    have hKJ : K = J := by omega
    subst hKJ
    rw [a'.2] at hc; cases hc.2
  · cases v with
    | work a =>
      simp only [wl, inSetJ]
      rcases hp with ⟨_, hw⟩ | ⟨K', hKj, hK', a', h'⟩
      · simp [PairWire.workY] at hw
      · obtain ⟨e1, -, -⟩ := dataPosN_wire h'
        have : K.1 ≠ J := by simp at e1; omega
        simp [this]
    | _ => rfl
  · rcases u with u | x | q <;> rfl

theorem bell_not_inSetJ (h : IsHD c) {j J : ℕ} (hjJ : j ≤ J) (hj : j < nPairs c)
    (a : ActiveY c j) :
    inSetJ c V J (wl (dataPos ⟨j, hj⟩ a)) = false ∧ inSetJ c V J (wl (portPos ⟨j, hj⟩ a)) = false := by
  refine ⟨?_, by simp [portPos, headPos, wl, inSetJ]⟩
  unfold dataPos
  rcases hd : dataPosN c j hj a with b | w | w | w | x
  · obtain ⟨rfl, -⟩ := dataPosN_old hd
    simp only [symHead, wl, inSetJ]
    by_contra hc
    simp only [Bool.not_eq_false, Bool.and_eq_true, Bool.not_eq_true'] at hc
    have := inPair_cut_range h a.2 hc.1
    have hKJ : j = J := by omega
    subst hKJ
    rw [a.2] at hc; cases hc.2
  · obtain ⟨e1, -, -⟩ := dataPosN_wire hd
    obtain ⟨K, ⟨v, hv⟩⟩ := w
    cases v with
    | work a =>
      have : K.1 ≠ J := by simp at e1; omega
      simp [symHead, headPos, wl, inSetJ, this]
    | _ => rfl
  all_goals
    exfalso
    cases j with
    | zero => simp [dataPosN] at hd
    | succ j => simp only [dataPosN] at hd; split at hd <;> cases hd

end Supports

/-! ## The reordering -/

section Pieces

variable (c : ActiveChain) (V : Type) [Fintype V] [DecidableEq V]

/-- The routing Hadamards applied at the end of stage `J`. -/
def aOp (J : ℕ) (ψ : Ket (Wl c V)) : Ket (Wl c V) :=
  if J < nPairs c then run [boundary (inSetJ c V J)] ψ else ψ

/-- The Bell measurements of pair `J`. -/
def bOp (J : ℕ) (ψ : Ket (Wl c V)) : Ket (Wl c V) :=
  if hj : J < nPairs c then run (bellPair c V ⟨J, hj⟩) ψ else ψ

/-- Step `J` of the merged chain. -/
def fOp (J : ℕ) (ψ : Ket (Wl c V)) : Ket (Wl c V) :=
  physStepOf c V ((mergeBanks c).getD J []) J ψ

/-- The Hadamards of `C_out` applied in stage `J`. -/
def oOp (J : ℕ) (ψ : Ket (Wl c V)) : Ket (Wl c V) := run [boundary (outJ c V J)] ψ

theorem fOp_eq (J : ℕ) (ψ : Ket (Wl c V)) :
    fOp c V J ψ = run [boundary (regCut c V (J + 1))] (NativeBank.action (blockPoly c V J) ψ) := rfl

theorem H_comm {s t : Wl c V → Bool} (hst : ∀ w, s w = true → t w = false) (ψ : Ket (Wl c V)) :
    run [boundary s] (run [boundary t] ψ) = run [boundary t] (run [boundary s] ψ) :=
  Relay.run_comm _ _ (fun w h1 h2 => by
    have h2' := touches_boundary h2
    rw [hst w (touches_boundary h1)] at h2'
    cases h2') ψ

theorem H_block_comm {s : Wl c V → Bool} (j : ℕ)
    (hs : ∀ p, PosRd j p → p ∈ (mergeChain c).wires → s (wl p) = false) (ψ : Ket (Wl c V)) :
    run [boundary s] (NativeBank.action (blockPoly c V j) ψ) =
      NativeBank.action (blockPoly c V j) (run [boundary s] ψ) :=
  (Relay.action_run_comm _ _ (fun t ht w hw hT => by
    obtain ⟨p, rfl, hp, hpw⟩ := blockPoly_reads c V j t ht w hw
    have hT' := touches_boundary hT
    rw [hs p hp hpw] at hT'
    cases hT') ψ).symm

theorem outJ_block (J j : ℕ) (p : Pos c) (hp : PosRd j p)
    (hpw : (p : (mergeChain c).Name) ∈ (mergeChain c).wires) : outJ c V J (wl p) = false := by
  have hr : retSetJ c V J (wl p) = false := by
    cases hr : retSetJ c V J (wl p)
    · rfl
    · have := retSetJ_wl c V J p hr
      rw [posRd_not_retiring hp] at this; cases this
  rcases p with a | r
  · simp [outJ, cutSet, wl, retSetJ]
  · have hd : @decide ((Sum.inr r : (mergeChain c).Name) ∈ (mergeChain c).wires)
        (@Finset.decidableMem _ (mergeChain c).eqName _ _) = true :=
      @decide_eq_true _ (@Finset.decidableMem _ (mergeChain c).eqName _ _) hpw
    simp only [outJ, hr, Bool.or_false]
    simp [wl, cutSet, regCut, hd]

theorem regCut_outJ {J j : ℕ} (hJj : J ≠ j) (w : Wl c V) (h : outJ c V J w = true) :
    regCut c V (j + 1) w = false := by
  cases hr : regCut c V (j + 1) w
  · rfl
  · have hc := regCut_le c V j w hr
    simp only [outJ, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h, -⟩ | h
    · exact absurd (cutSet_unique c V h hc) hJj
    · rw [cutSet_retSetJ c V hc] at h; cases h

/-- (K1) The `C_out` Hadamards of stage `J` commute with every later step. -/
theorem oOp_fOp_comm {J j : ℕ} (hJj : J < j) (ψ : Ket (Wl c V)) :
    oOp c V J (fOp c V j ψ) = fOp c V j (oOp c V J ψ) := by
  rw [fOp_eq, fOp_eq, oOp, oOp, H_comm c V (fun w h => regCut_outJ c V (by omega) w h),
    H_block_comm c V j (fun p hp hpw => outJ_block c V J j p hp hpw)]

theorem bell_touch_not {j : Fin (nPairs c)} {s : Wl c V → Bool}
    (hs : ∀ a, s (wl (dataPos j a)) = false ∧ s (wl (portPos j a)) = false) (w : Wl c V)
    (h1 : Relay.Touches [boundary s] w) (h2 : Relay.Touches (bellPair c V j) w) : False := by
  have h1' := touches_boundary h1
  obtain ⟨a, rfl | rfl⟩ := touches_bell c V h2
  · rw [(hs a).1] at h1'; cases h1'
  · rw [(hs a).2] at h1'; cases h1'

/-- (K2) The Bell measurements of pair `j` commute with the earlier steps
(and their `C_out` Hadamards). -/
theorem bOp_comm (h : IsHD c) {J j : ℕ} (hJj : J < j) (ψ : Ket (Wl c V)) :
    oOp c V J (fOp c V J (bOp c V j ψ)) = bOp c V j (oOp c V J (fOp c V J ψ)) := by
  unfold bOp
  split
  · next hj =>
    have hcut : ∀ i a, cutSet c V i (wl (dataPos ⟨j, hj⟩ a)) = false ∧
        cutSet c V i (wl (portPos ⟨j, hj⟩ a)) = false := fun i a =>
      ⟨(bell_not_cut c V ⟨j, hj⟩ a i).1, (bell_not_cut c V ⟨j, hj⟩ a i).2.1⟩
    have hreg : ∀ a, regCut c V (J + 1) (wl (dataPos ⟨j, hj⟩ a)) = false ∧
        regCut c V (J + 1) (wl (portPos ⟨j, hj⟩ a)) = false := by
      intro a
      constructor
      · cases hr : regCut c V (J + 1) (wl (dataPos ⟨j, hj⟩ a))
        · rfl
        · have := regCut_le c V J _ hr
          rw [(hcut J a).1] at this; cases this
      · cases hr : regCut c V (J + 1) (wl (portPos ⟨j, hj⟩ a))
        · rfl
        · have := regCut_le c V J _ hr
          rw [(hcut J a).2] at this; cases this
    have hout : ∀ a, outJ c V J (wl (dataPos ⟨j, hj⟩ a)) = false ∧
        outJ c V J (wl (portPos ⟨j, hj⟩ a)) = false := fun a => by
      simp [outJ, (hcut J a).1, (hcut J a).2, (bell_not_cut c V ⟨j, hj⟩ a J).2.2.1,
        (bell_not_cut c V ⟨j, hj⟩ a J).2.2.2]
    rw [fOp_eq, fOp_eq, oOp, oOp]
    have e1 := Relay.action_run_comm (blockPoly c V J) (bellPair c V ⟨j, hj⟩) (fun t ht w hw hT => by
      obtain ⟨p, rfl, hp, -⟩ := blockPoly_reads c V J t ht w hw
      obtain ⟨a, ha | ha⟩ := touches_bell c V hT
      · exact (posRd_not_bell h hJj hj hp a).1 (wl_injective ha)
      · exact (posRd_not_bell h hJj hj hp a).2 (wl_injective ha)) ψ
    rw [e1, Relay.run_comm [boundary (regCut c V (J + 1))] (bellPair c V ⟨j, hj⟩)
        (fun w h1 h2 => bell_touch_not c V hreg w h1 h2),
      Relay.run_comm [boundary (outJ c V J)] (bellPair c V ⟨j, hj⟩)
        (fun w h1 h2 => bell_touch_not c V hout w h1 h2)]
  · rfl

/-- (K3) The routing Hadamards of stage `J` commute with the pieces of every
stage `j ≤ J`. -/
theorem aOp_comm (h : IsHD c) {J j : ℕ} (hjJ : j ≤ J) (ψ : Ket (Wl c V)) :
    aOp c V J (oOp c V j (fOp c V j (bOp c V j ψ))) = oOp c V j (fOp c V j (bOp c V j (aOp c V J ψ))) := by
  unfold aOp
  split
  · next hJ =>
    have hb : bOp c V j (run [boundary (inSetJ c V J)] ψ) = run [boundary (inSetJ c V J)] (bOp c V j ψ) := by
      unfold bOp
      split
      · next hj =>
        exact (Relay.run_comm [boundary (inSetJ c V J)] (bellPair c V ⟨j, hj⟩)
          (fun w h1 h2 => bell_touch_not c V (fun a => bell_not_inSetJ c V h hjJ hj a) w h1 h2) ψ).symm
      · rfl
    rw [hb, fOp_eq, fOp_eq, oOp, oOp,
      H_comm c V (s := inSetJ c V J) (t := outJ c V j) (fun w hw => by
        cases ho : outJ c V j w
        · rfl
        · simp only [outJ, Bool.or_eq_true, Bool.and_eq_true] at ho
          rcases ho with ⟨ho, -⟩ | ho
          · rw [cutSet_inSetJ c V ho] at hw; cases hw
          · rw [retSetJ_inSetJ c V ho] at hw; cases hw),
      H_comm c V (s := inSetJ c V J) (t := regCut c V (j + 1)) (fun w hw => by
        cases hr : regCut c V (j + 1) w
        · rfl
        · rw [cutSet_inSetJ c V (regCut_le c V j w hr)] at hw; cases hw),
      H_block_comm c V j (fun p hp _ => posRd_not_inSetJ c V h hjJ hp)]
  · rfl

theorem stage_eq (J : Fin (nPairs c)) (ψ : Ket (Wl c V)) :
    aOp c V J (oOp c V J (fOp c V J (bOp c V J ψ))) = stageOp c V J ψ := by
  simp only [aOp, bOp, J.2, ite_true, dite_true, fOp_eq, oOp, stageOp]
  have d1 : ∀ w, regCut c V (J.1 + 1) w = true → outJ c V J w = false := by
    intro w hw
    have hc := regCut_le c V J w hw
    simp [outJ, hw, cutSet_retSetJ c V hc]
  have d2 : ∀ w, (regCut c V (J.1 + 1) w || outJ c V J w) = true → inSetJ c V J w = false := by
    intro w hw
    simp only [Bool.or_eq_true, outJ, Bool.and_eq_true] at hw
    rcases hw with hw | ⟨hw, -⟩ | hw
    · exact cutSet_inSetJ c V (regCut_le c V J w hw)
    · exact cutSet_inSetJ c V hw
    · exact retSetJ_inSetJ c V hw
  have d3 : ∀ w, cutSet c V J w = true → y2Set c V J w = false := by
    intro w hw
    rw [y2Set_eq, cutSet_inSetJ c V hw, cutSet_retSetJ c V hw]; rfl
  rw [boundary_or (regCut c V (J.1 + 1)) (outJ c V J)
      (fun w h => by rw [d1 w h.1] at h; exact absurd h.2 (by simp)),
    boundary_or (fun w => regCut c V (J.1 + 1) w || outJ c V J w) (inSetJ c V J)
      (fun w h => by rw [d2 w h.1] at h; exact absurd h.2 (by simp)),
    boundary_or (cutSet c V J) (y2Set c V J)
      (fun w h => by rw [d3 w h.1] at h; exact absurd h.2 (by simp))]
  congr 3
  funext w
  rw [y2Set_eq]
  cases hr : regCut c V (J.1 + 1) w
  · simp [outJ, hr]
    cases cutSet c V J w <;> cases inSetJ c V J w <;> cases retSetJ c V J w <;> rfl
  · have hc := regCut_le c V J w hr
    simp [hc, outJ, cutSet_retSetJ c V hc, cutSet_inSetJ c V hc]

theorem final_eq (ψ : Ket (Wl c V)) :
    aOp c V (nPairs c) (oOp c V (nPairs c) (fOp c V (nPairs c) (bOp c V (nPairs c) ψ))) =
      finalOp c V ψ := by
  simp only [aOp, bOp, lt_irrefl, ite_false, dite_false, fOp_eq, oOp, finalOp]
  have hret : ∀ w, retSetJ c V (nPairs c) w = false := by
    intro w
    rcases w with (a | v) | (⟨K, ⟨v, hv⟩⟩ | u)
    · rfl
    · rfl
    · cases v with
      | work a =>
        simp only [retSetJ, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        left; have := K.2; omega
      | _ => rfl
    · rfl
  rw [boundary_or (regCut c V (nPairs c + 1)) (outJ c V (nPairs c)) (fun w h => by
    simp only [outJ, hret, Bool.or_false, Bool.and_eq_true, h.1] at h
    exact absurd h.2.2 (by simp))]
  congr 3
  funext w
  cases hr : regCut c V (nPairs c + 1) w
  · simp [outJ, hr, hret]
  · simp [regCut_le c V _ w hr]

end Pieces

section Reorder

variable (s : RoundState)
theorem seqOp_stages (c : ActiveChain) (V : Type) [Fintype V] [DecidableEq V] (k : ℕ)
    (hk : k ≤ nPairs c) (φ : Ket (Wl c V)) :
    seqOp (fun j ψ => aOp c V j (oOp c V j (fOp c V j (bOp c V j ψ)))) k φ = stagesUpTo c V k φ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [seqOp]
    rw [ih (by omega), stagesUpTo_succ c V ⟨k, by omega⟩]
    exact stage_eq c V ⟨k, by omega⟩ _

/-- **Reordering** (design §10, step 1): the measured state of the merge
gadget is the stage-order circuit followed by the output swaps. -/
theorem measured_eq (h : IsHD s.chain) (x : s.old.Wire → Bool) :
    (mergeGadget s).measured x =
      run (outSwaps s.chain s.spectators.Wire)
        (finalOp s.chain s.spectators.Wire
          (stagesUpTo s.chain s.spectators.Wire (nPairs s.chain)
            (initKet s.chain s.spectators.Wire x))) := by
  have hA : ∀ φ, run [cInLayer s.chain s.spectators.Wire] φ =
      seqOp (aOp s.chain s.spectators.Wire) (nPairs s.chain + 1) φ := by
    intro φ
    have e : cInLayer s.chain s.spectators.Wire = boundary fun w =>
        (List.range (nPairs s.chain)).any fun J => inSetJ s.chain s.spectators.Wire J w := by
      unfold cInLayer
      congr 1
      funext w
      exact cIn_set _ _ h w
    rw [e, boundary_seqOp _ _ (fun i j hij _ w hw => by
      have := inSetJ_unique _ _ h hw.1 hw.2; omega)]
    simp only [seqOp, aOp, lt_irrefl, ite_false]
    exact seqOp_congr (fun j hj ψ => by simp only [aOp, hj, ↓reduceIte]) φ
  have hB : ∀ φ, run (bellAll s.chain s.spectators.Wire) φ =
      seqOp (bOp s.chain s.spectators.Wire) (nPairs s.chain + 1) φ := by
    intro φ
    rw [bellAll_seq]
    simp only [seqOp, bOp, lt_irrefl, dite_false]
    rfl
  have hO : ∀ φ, run [outLayer s.chain s.spectators.Wire] φ =
      seqOp (oOp s.chain s.spectators.Wire) (nPairs s.chain + 1) φ := by
    intro φ
    have e : outLayer s.chain s.spectators.Wire = boundary fun w =>
        (List.range (nPairs s.chain + 1)).any fun J => outJ s.chain s.spectators.Wire J w := by
      unfold outLayer
      congr 1
      funext w
      exact out_set _ _ w
    rw [e, boundary_seqOp _ _ (fun i j hij _ w hw => by
      have := outJ_unique _ _ hw.1 hw.2; omega)]
    rfl
  change run (preProg s.chain s.spectators.Wire) (execute (mergeEmitter.namedSteps s)
    (run (enterProg s.chain s.spectators.Wire) (initKet s.chain s.spectators.Wire x))) = _
  rw [preProg, run_append, enterProg, run_append, hA, hB]
  erw [namedSteps_execute s]
  rw [show (fun j => physStepOf s.chain s.spectators.Wire ((mergeBanks s.chain).getD j []) j) =
    fOp s.chain s.spectators.Wire from rfl, hO,
    seqOp_interleave_late (fOp _ _) (oOp _ _) (fun J j hJj ψ => oOp_fOp_comm _ _ hJj ψ),
    seqOp_interleave_late (bOp _ _) (fun j ψ => oOp _ _ j (fOp _ _ j ψ))
      (fun J j hJj ψ => bOp_comm _ _ h hJj ψ),
    seqOp_interleave_early (aOp _ _) (fun j ψ => oOp _ _ j (fOp _ _ j (bOp _ _ j ψ)))
      (fun J j hjJ ψ => aOp_comm _ _ h hjJ ψ)]
  simp only [seqOp]
  rw [seqOp_stages _ _ _ le_rfl, final_eq]

end Reorder

end

end DepthReduction.Manuscript.Merge

module

public import DepthReduction.Manuscript.Relay.Programs
public import DepthReduction.SeedSemantics

/-! # Correctness of the relayed seed pass, stage by stage

The proof of the identity
`C_out H_{Y_m} D_m ⋯ H_{Y_1} D_1 C_in |ψ⟩|0⟩ = U|ψ⟩ ⊗ |η⟩` of `lem:relayed`
(`construction.tex`, `sec:compose`, `sec:relay`), organized as a per-stage amplitude
invariant.

**Reordering (P2, `reorder`).** `before` runs all Bell connections and all
native shift parities at once. The pieces of stage `j + 1` act only on `Aux`,
on the data wires and on the native shift wires `s_{j+2}`, which the steps
`H_{Y_1} D_1, …, H_{Y_{j+1}} D_{j+1}` never touch (`lem:relayed`(b)); so they
commute past those steps, and the chain after `before` is the sequence of
stages `stageGlob j = (H_{Y_{j+1}} D_{j+1}) ∘ beforeStage j`.

**The invariant (`Inv j`).** Before stage `j`, the amplitude of every
configuration `x` of all wires factors as
`γ(x) · pendingAmp j x · (P_{f_j(x)} T_j C_j ⋯ T_1 C_1 ψ)(x on entry j)`:
* `γ` depends only on the processed wires (`Processed j`: the records of the
  stages before `j`) and not on `ψ` (the branch amplitudes `β_{R,r}`, Bell
  normalizations, record signs and dummy indicators of
  `lem:coherent-gadget`(b),(d));
* `pendingAmp j` is the untouched prepared state of every resource of the
  stages `≥ j` (Choi states, `T`-Choi states with their gadget preparations,
  `|+⟩` label targets, `|0⟩` native shift wires and ports);
* the live register `entry j` carries the source prefix
  `prefixRun j ψ = T_j C_j ⋯ T_1 C_1 ψ` under the Pauli frame
  `f_j(x) = frameAt j x`, the outgoing frame polynomials of block `j - 1`
  (`Seed.frame`, `lem:coherent-gadget`(b)) evaluated on the records.

**Kernels** (for P3, P4): `placed_rows` (the native shift parities on the
full register, `LinearWriteFast.rows_action`) and `placed_bell` (one placed
Bell measurement contracts a Bell bra, `Teleport.bellMeasure_branch`).

**Steps** (`stage_step` and `final_step` are in `Relay/StageStep.lean` and
`Relay/Final.lean`). `init` (P1: `prep_amp`); `stage_step` (P3: gate teleportation into
`Choi(C_{j+1})` (`Teleport.gate_teleport`, `Spread.transport`), the
`T`-teleport, the native shift `s_{j+1}` (`rows_action`), the bank with the
label write `bank_write` and the gadgets `frame_update_rot`); `final_step`
(P4: write-only block `D_{d+1}`, `C_out` cancels the final frame
(`pauli_product`), the swap moves `U ψ` to the data wires).
-/

@[expose] public section

noncomputable section

namespace DepthReduction.Manuscript.Relay

open Circuit Bank

variable {N : ℕ} (S : Source N)

/-! ## The source, stage by stage -/

/-- The first `j` stages of the source: `T_j C_j ⋯ T_1 C_1 ψ`. -/
def prefixRun (j : ℕ) (ψ : Ket (Fin N)) : Ket (Fin N) :=
  (S.stages.take j).foldl (fun φ st => Source.rotate st.rot (Circuit.run st.clifford φ)) ψ

theorem prefixRun_zero (ψ : Ket (Fin N)) : prefixRun S 0 ψ = ψ := by
  simp [prefixRun]

theorem prefixRun_succ (j : Fin S.tDepth) (ψ : Ket (Fin N)) :
    prefixRun S (j.val + 1) ψ =
      Source.rotate (S.stage j).rot (Circuit.run (S.stage j).clifford (prefixRun S j ψ)) := by
  simp only [prefixRun]
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem j.isLt]
  rfl

theorem run_eq_prefixRun (ψ : Ket (Fin N)) :
    S.run ψ = Circuit.run S.last (prefixRun S S.tDepth ψ) := by
  simp [prefixRun, Source.run, Source.tDepth]

/-! ## The chain steps on the explicit names -/

/-- The retained step `j` of the chain (`H_{Y_{j+1}} D_{j+1}`) on `G`. -/
def stepG (j : ℕ) (Φ : Ket (G S)) : Ket (G S) :=
  match ((relayChain S).steps.map (Paper.Composition.retain (spectators S)))[j]? with
  | some st => TerminalChain.action st Φ
  | none => Φ

/-- The step `j` on the explicit names. -/
def stepGlob (j : ℕ) (Φ : Ket (Glob S)) : Ket (Glob S) :=
  relabel (globEquiv S).symm (stepG S j (relabel (globEquiv S) Φ))

theorem foldl_range_getElem? {α β : Type*} (f : β → α → β) (L : List α) (b : β) :
    L.foldl f b = (List.range L.length).foldl (fun b j => match L[j]? with
      | some a => f b a
      | none => b) b := by
  induction L generalizing b with
  | nil => rfl
  | cons a L ih =>
    rw [List.foldl_cons, ih, List.length_cons, List.range_succ_eq_map, List.foldl_cons,
      List.foldl_map]
    rfl


/-- The chain operator is its `d + 1` steps in order. -/
theorem op_eq (Φ : Ket (G S)) :
    (activeOf (relayChain S) (spectators S)).op Φ =
      (List.range (S.tDepth + 1)).foldl (fun Φ j => stepG S j Φ) Φ := by
  change TerminalChain.execute _ Φ = _
  unfold TerminalChain.execute
  rw [foldl_range_getElem?]
  have hl : ((relayChain S).steps.map (Paper.Composition.retain (spectators S))).length = S.tDepth + 1 := by
    rw [List.length_map, ActiveChain.steps_length, relayed_blocks]
  rw [hl]
  congr 1
  funext b j
  unfold stepG
  split <;> rename_i h <;> simp [h]

/-- Stage `j`: the Bell connections and native shift parities of stage `j`,
then `H_{Y_{j+1}} D_{j+1}`. -/
def stageGlob (j : Fin (S.tDepth + 1)) (Φ : Ket (Glob S)) : Ket (Glob S) :=
  stepGlob S j (run (beforeStage S j) Φ)

/-- The first `k` stages. -/
def stagesUpTo (k : ℕ) (Φ : Ket (Glob S)) : Ket (Glob S) :=
  ((List.finRange (S.tDepth + 1)).take k).foldl (fun Φ j => stageGlob S j Φ) Φ

/-! ## P2: reordering -/

section Reorder

theorem foldl_comm_past {α X : Type*} (f : X → X) (g : α → X → X) (L : List α)
    (h : ∀ b ∈ L, ∀ y, f (g b y) = g b (f y)) (y : X) :
    L.foldl (fun y b => g b y) (f y) = f (L.foldl (fun y b => g b y) y) := by
  induction L generalizing y with
  | nil => rfl
  | cons b L ih =>
    simp only [List.foldl_cons]
    rw [← h b (List.mem_cons_self ..), ih (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))]

/-- Two sequences of operations interleave stage by stage when the operation
`f a` of a later stage commutes with the operations `g b` of the earlier ones. -/
theorem foldl_interleave {α X : Type*} (r : α → α → Prop) (f g : α → X → X) (L : List α)
    (hL : L.Pairwise r) (hc : ∀ a ∈ L, ∀ b ∈ L, r b a → ∀ y, f a (g b y) = g b (f a y))
    (x : X) :
    L.foldl (fun y a => g a y) (L.foldl (fun y a => f a y) x) =
      L.foldl (fun y a => g a (f a y)) x := by
  induction L using List.reverseRecOn generalizing x with
  | nil => rfl
  | append_singleton L a ih =>
    rw [List.pairwise_append] at hL
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [foldl_comm_past (f a) g L (fun b hb y => hc a (by simp) b (by simp [hb])
      (hL.2.2 b hb a (by simp)) y)]
    rw [ih hL.1 (fun a' ha' b hb hr y => hc a' (by simp [ha']) b (by simp [hb]) hr y)]

section FamilyPerm

open FamilyPreparation

variable {I : Type} (Wf : I → Type) [∀ i, DecidableEq (Wf i)] {B : Type} [DecidableEq B]

theorem member_comm (place : ((i : I) × Wf i) ↪ B) (p : (i : I) → Program (Wf i)) (x y : I)
    (ψ : Ket B) :
    run (Seed.Native.Spatial.placed (member Wf place x) (p x))
      (run (Seed.Native.Spatial.placed (member Wf place y) (p y)) ψ) =
    run (Seed.Native.Spatial.placed (member Wf place y) (p y))
      (run (Seed.Native.Spatial.placed (member Wf place x) (p x)) ψ) := by
  classical
  by_cases hxy : x = y
  · subst hxy; rfl
  · apply run_comm
    intro w h1 h2
    obtain ⟨a, rfl⟩ := touches_placed _ _ h1
    obtain ⟨b, hb⟩ := touches_placed _ _ h2
    have h3 : place ⟨y, b⟩ = place ⟨x, a⟩ := hb
    exact hxy (congrArg Sigma.fst (place.injective h3)).symm

/-- A parallel family runs as its members in any order. -/
theorem family_perm (place : ((i : I) × Wf i) ↪ B) (is : List I) (nd : is.Nodup)
    (p : (i : I) → Program (Wf i)) (L : List I) (hL : is.Perm L) (ψ : Ket B) :
    run (program Wf place is nd p) ψ =
      L.foldl (fun φ i => run (Seed.Native.Spatial.placed (member Wf place i) (p i)) φ) ψ := by
  rw [family_seq]
  exact hL.foldl_eq' (fun x _ y _ z => member_comm Wf place p y x z) ψ

end FamilyPerm

theorem rowsAll_seq (ψ : Ket (Glob S)) :
    run (rowsAll S) ψ =
      (List.finRange (S.tDepth + 1)).foldl (fun φ j => run (rowsStage S j) φ) ψ :=
  family_perm _ _ _ _ _ _ ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
    (List.nodup_finRange _)).mpr (fun a => by simp)) ψ

theorem bellAll_seq (ψ : Ket (Glob S)) :
    run (bellAll S) ψ =
      (List.finRange (S.tDepth + 1)).foldl (fun φ j => run (bellStage S j) φ) ψ := by
  classical
  let L : List (BellJob S) := (List.finRange (S.tDepth + 1)).flatMap
    (fun j => (Finset.univ.toList : List (BellPair S j)).map (fun p => ⟨j, p⟩))
  have hnd : L.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun j _ => (Finset.nodup_toList _).map (fun a b h => by simpa using h), ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange _)
    intro j j' _ _ hne x hx hx'
    simp only [List.mem_map] at hx hx'
    obtain ⟨p, _, rfl⟩ := hx
    obtain ⟨p', _, h⟩ := hx'
    exact hne (congrArg Sigma.fst h).symm
  have hL : (Finset.univ.toList : List (BellJob S)).Perm L := by
    rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnd]
    rintro ⟨j, p⟩
    simp only [Finset.mem_toList, Finset.mem_univ, true_iff]
    exact List.mem_flatMap.mpr ⟨j, List.mem_finRange _, List.mem_map.mpr ⟨p, by simp, rfl⟩⟩
  rw [bellAll, family_perm _ _ _ _ _ _ hL, List.foldl_flatMap]
  congr 1
  funext φ j
  rw [List.foldl_map]
  unfold bellStage
  rw [family_seq]
  rfl

theorem beforeGlob_seq (ψ : Ket (Glob S)) :
    run (beforeGlob S) ψ =
      (List.finRange (S.tDepth + 1)).foldl (fun φ j => run (beforeStage S j) φ) ψ := by
  rw [beforeGlob, run_append, bellAll_seq, rowsAll_seq]
  refine (foldl_interleave (· < ·) (fun j φ => run (bellStage S j) φ)
    (fun j φ => run (rowsStage S j) φ) _ (List.pairwise_lt_finRange _) ?_ ψ).trans ?_
  · intro a _ b _ hba y
    apply run_comm
    intro w h1 h2
    obtain ⟨p, _, ⟨x, hx⟩⟩ := touches_family _ _ _ _ _ h1
    subst hx
    obtain ⟨r, hr⟩ := touches_placed _ _ h2
    change rowsPlaceFun S ⟨b, r⟩ = bitPlace S ⟨a, pairBit S p x⟩ at hr
    rcases r with (r | i) | e
    · have := congrArg Sigma.fst ((bitPlace S).injective hr)
      simp only at this
      exact absurd this (ne_of_lt hba)
    · exact bitWire_ne_source S _ _ _ _ hr.symm
    · exact bitWire_ne_port S _ _ _ _ hr.symm
  · simp only [beforeStage, run_append]

theorem bitWire_inr (j : Fin (S.tDepth + 1)) (b : StageBit S j) : ∃ v, bitWire S j b = .inr v := by
  rcases b with ⟨q, _ | _⟩ | ⟨q, _ | _⟩ <;>
    simp only [bitWire, entry, gChoiIn, gChoiOut, gTIn, gCol4, gData, sChoiIn, sChoiOut, sChoi,
      sTIn, sCol4, siteToGlob, Function.Embedding.coeFn_mk, Sum.elim_inr] <;>
    (try split_ifs) <;> exact ⟨_, rfl⟩

/-- Stage `a` of `before` touches only data and `Aux` wires and its own native
shift wires `s_{a+1}`. -/
theorem touch_before (a : Fin (S.tDepth + 1)) {u : Glob S} (h : Touches (beforeStage S a) u) :
    (∃ v, u = .inr v) ∨ ∃ i, u = gSource S a i := by
  rcases touches_append.mp h with h | h
  · obtain ⟨p, _, ⟨x, rfl⟩⟩ := touches_family _ _ _ _ _ h
    exact Or.inl (bitWire_inr S a _)
  · obtain ⟨r, rfl⟩ := touches_placed _ _ h
    rcases r with (r | i) | e
    · exact Or.inl (bitWire_inr S a r)
    · exact Or.inr ⟨i, rfl⟩
    · exact Or.inl ⟨_, rfl⟩

theorem steps_get (b : ℕ) (st : TerminalChain.Step (relayChain S).Register)
    (h : (relayChain S).steps[b]? = some st) :
    (∀ t ∈ st.bank, ∀ w ∈ t, ∃ p, (relayChain S).banks[b]? = some p ∧ ∃ t' ∈ p, w.val ∈ t') ∧
    st.boundary = TerminalChain.boundary (fun a => (relayChain S).cut (b + 1) a.val) := by
  unfold ActiveChain.steps at h
  rw [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_attach] at h
  rcases hb : (relayChain S).banks[b]? with _ | p
  · simp [hb] at h
  · simp only [hb, Option.pmap_some, Option.map_some, Option.some.injEq, Nat.zero_add] at h
    subst h
    refine ⟨?_, rfl⟩
    intro t ht w hw
    simp only [ActiveChain.restrictBank, List.mem_map, List.mem_attach, true_and] at ht
    obtain ⟨s, rfl⟩ := ht
    simp only [List.mem_map, List.mem_attach, true_and] at hw
    obtain ⟨a, rfl⟩ := hw
    exact ⟨p, rfl, s.val, s.property, a.property⟩

theorem globEquiv_source (a : Fin (S.tDepth + 1)) (i : Seed.Coord N) :
    globEquiv S (gSource S a i) = .inl (chainEquiv S (.inl (a, i))) := rfl

theorem touch_before_G (a : Fin (S.tDepth + 1)) {w : G S}
    (h : Touches ((beforeStage S a).map (Layer.rename (globEquiv S).toEmbedding)) w)
    {c : (relayChain S).Register} (hc : w = .inl c) : ∃ i, c.val = .source a i := by
  obtain ⟨u, hu, rfl⟩ := touches_rename _ _ h
  rcases touch_before S a hu with ⟨v, rfl⟩ | ⟨i, rfl⟩
  · have : globEquiv S (.inr v) = .inr v := rfl
    rw [Equiv.coe_toEmbedding, this] at hc
    cases hc
  · rw [Equiv.coe_toEmbedding, globEquiv_source] at hc
    cases hc
    exact ⟨i, rfl⟩

/-- The step `b` of the chain commutes with stage `a > b` of `before`. -/
theorem stepG_comm (a : Fin (S.tDepth + 1)) (b : ℕ) (hb : b < a.val) (Z : Ket (G S)) :
    stepG S b (run ((beforeStage S a).map (Layer.rename (globEquiv S).toEmbedding)) Z) =
      run ((beforeStage S a).map (Layer.rename (globEquiv S).toEmbedding)) (stepG S b Z) := by
  unfold stepG
  split
  · rename_i st hst
    rw [List.getElem?_map] at hst
    rcases h0 : (relayChain S).steps[b]? with _ | st0
    · simp [h0] at hst
    simp only [h0, Option.map_some, Option.some.injEq] at hst
    subst hst
    obtain ⟨hbank, hbd⟩ := steps_get S b st0 h0
    apply step_run_comm
    · intro t ht w hw hT
      simp only [Paper.Composition.retain, List.mem_map] at ht
      obtain ⟨t0, ht0, rfl⟩ := ht
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
      obtain ⟨i, hi⟩ := touch_before_G S a hT rfl
      obtain ⟨p, hp, t', ht', hct⟩ := hbank t0 ht0 c hc
      rw [hi] at hct
      rcases relayed_uses S b p hp t' ht' _ hct with ⟨i', hi'⟩ | h' | h'
      · simp only [Seed.Wire.source.injEq] at hi'
        omega
      · simp [relayCut, Seed.cut] at h'
      · simp [relayCut, Seed.cut] at h'
    · intro w hT hT'
      obtain ⟨l, hl, g, hg, hw⟩ := hT
      simp only [List.mem_singleton] at hl
      subst hl
      simp only [Paper.Composition.retain, parallelLayer, idle, Layer.rename, List.map_nil,
        List.append_nil, List.mem_map] at hg
      obtain ⟨g0, hg0, rfl⟩ := hg
      rw [hbd] at hg0
      simp only [TerminalChain.boundary, List.mem_map, Finset.mem_toList, Finset.mem_filter,
        Finset.mem_univ, true_and] at hg0
      obtain ⟨c, hc, rfl⟩ := hg0
      simp only [Gate.rename, Gate.support, Finset.mem_singleton,
        Function.Embedding.inl_apply] at hw
      subst hw
      obtain ⟨i, hi⟩ := touch_before_G S a hT' rfl
      rw [hi] at hc
      simp [relayChain, relayCut, Seed.cut] at hc
  · rfl

theorem relabel_symm_relabel {A B : Type} (e : A ≃ B) (ψ : Ket B) :
    relabel e (relabel e.symm ψ) = ψ := by
  funext x; simp [relabel, Function.comp_def]

theorem stepGlob_comm (a : Fin (S.tDepth + 1)) (b : ℕ) (hb : b < a.val) (y : Ket (Glob S)) :
    run (beforeStage S a) (stepGlob S b y) = stepGlob S b (run (beforeStage S a) y) := by
  have inj : ∀ φ φ' : Ket (Glob S), relabel (globEquiv S) φ = relabel (globEquiv S) φ' → φ = φ' := by
    intro φ φ' h
    have := congrArg (relabel (globEquiv S).symm) h
    simpa only [show ∀ ψ : Ket (Glob S), relabel (globEquiv S).symm (relabel (globEquiv S) ψ) = ψ from
      fun ψ => by simpa using relabel_symm_relabel (globEquiv S).symm ψ] using this
  apply inj
  rw [← rename_run, stepGlob, relabel_symm_relabel, stepGlob, relabel_symm_relabel, ← rename_run,
    stepG_comm S a b hb]

theorem stepG_relabel (L : List ℕ) (φ : Ket (Glob S)) :
    L.foldl (fun Φ j => stepG S j Φ) (relabel (globEquiv S) φ) =
      relabel (globEquiv S) (L.foldl (fun Φ j => stepGlob S j Φ) φ) := by
  induction L generalizing φ with
  | nil => rfl
  | cons j L ih =>
    simp only [List.foldl_cons]
    rw [← ih, stepGlob, relabel_symm_relabel]

end Reorder

/-- P2: the chain after `before` is the sequence of stages (the pieces of
`before` of stage `j + 1` commute past the steps `≤ j`). -/
theorem reorder (Ψ : Ket (Glob S)) :
    (activeOf (relayChain S) (spectators S)).op (run (before S) (relabel (globEquiv S) Ψ)) =
      relabel (globEquiv S) (stagesUpTo S (S.tDepth + 1) Ψ) := by
  rw [before, rename_run, op_eq, stepG_relabel, ← List.map_coe_finRange_eq_range, List.foldl_map,
    beforeGlob_seq]
  congr 1
  rw [foldl_interleave (· < ·) (fun j φ => run (beforeStage S j) φ) (fun j φ => stepGlob S j φ) _
    (List.pairwise_lt_finRange _) (fun a _ b _ hba y => stepGlob_comm S a b hba y)]
  simp only [stagesUpTo, List.take_of_length_le (le_of_eq (List.length_finRange ..).symm.symm),
    stageGlob]

theorem after_eq (Φ : Ket (Glob S)) :
    run (after S) (relabel (globEquiv S) Φ) = relabel (globEquiv S) (run (afterGlob S) Φ) :=
  rename_run _ _ _

/-! ## Kernels of the stage pieces (for P3, P4) -/

section Kernels

/-- The configuration reading `a` on the image of `e` and `y` elsewhere. -/
def glue {A B : Type} [DecidableEq A] [DecidableEq B] (e : A ↪ B) (y : B → Bool) (a : A → Bool) :
    B → Bool :=
  fun b => Sum.elim a (fun o : Seed.Native.Spatial.Outside e => y o.val)
    ((Seed.Native.Spatial.complete e).symm b)

theorem glue_apply {A B : Type} [DecidableEq A] [DecidableEq B] (e : A ↪ B) (y : B → Bool)
    (a : A → Bool) (u : A) : glue e y a (e u) = a u := by
  classical
  have : (Seed.Native.Spatial.complete e).symm (e u) = .inl u := by
    rw [Equiv.symm_apply_eq]; simp [Seed.Native.Spatial.complete]
  simp [glue, this]

/-- The native shift parities of `rem:fanout-parity`, placed on a larger
register in an arbitrary state whose ports are clean: the targets receive the
row parities of the sources (`LinearWriteFast.rows_action`) and the ports stay
clean. -/
theorem placed_rows {A B' G : Type} [Fintype A] [Fintype B'] [DecidableEq A] [DecidableEq B']
    [Fintype G] [DecidableEq G] (rs : B' → List A)
    (e : ((A ⊕ B') ⊕ LinearWriteFast.Ports rs) ↪ G) (Φ : Ket G)
    (hΦ : ∀ y : G → Bool, (∃ p, y (e (.inr p)) = true) → Φ y = 0) (y : G → Bool) :
    run (Seed.Native.Spatial.placed e (LinearWriteFast.compileRows rs)) Φ y =
      cleanInput (fun x => Φ (glue e y (Sum.elim
        (CoherentWrite.move (LinearWriteFast.rowValues rs) CoherentWrite.controls x)
        (fun _ => false)))) (y ∘ e) := by
  classical
  rw [placed_apply]
  have hχ : (fun a => Φ (fun b => Sum.elim a (fun o : Seed.Native.Spatial.Outside e => y o.val)
      ((Seed.Native.Spatial.complete e).symm b))) =
      cleanInput (fun u => Φ (glue e y (Sum.elim u (fun _ => false)))) := by
    funext z
    unfold cleanInput
    split
    · rename_i h
      have hz : Sum.elim (z ∘ Sum.inl) (fun _ => false) = z := by
        funext w; rcases w with u | p
        · rfl
        · exact (h p).symm
      show _ = Φ (glue e y (Sum.elim (z ∘ Sum.inl) fun _ => false))
      rw [hz]; rfl
    · rename_i h
      obtain ⟨p, hp⟩ := not_forall.mp h
      apply hΦ
      refine ⟨p, ?_⟩
      have := glue_apply e y z (.inr p)
      simp only [glue] at this
      rw [this]
      simpa using hp
  rw [hχ, LinearWriteFast.rows_action]

theorem glue_comp {A B : Type} [DecidableEq A] [DecidableEq B] (e : A ↪ B) (y : B → Bool) :
    glue e y (y ∘ e) = y := by
  classical
  funext b
  by_cases hb : b ∈ Set.range e
  · obtain ⟨u, rfl⟩ := hb
    rw [glue_apply]; rfl
  · have : (Seed.Native.Spatial.complete e).symm b = .inr ⟨b, hb⟩ := by
      rw [Equiv.symm_apply_eq]; simp [Seed.Native.Spatial.complete]
    simp [glue, this]

theorem glue_update {A B : Type} [DecidableEq A] [DecidableEq B] (e : A ↪ B) (y : B → Bool)
    (a : A → Bool) (u : A) (v : Bool) :
    glue e y (Function.update a u v) = Function.update (glue e y a) (e u) v := by
  classical
  funext b
  by_cases hb : b ∈ Set.range e
  · obtain ⟨w, rfl⟩ := hb
    rw [glue_apply]
    by_cases hw : w = u
    · subst hw; simp
    · rw [Function.update_of_ne hw, Function.update_of_ne (e.injective.ne hw), glue_apply]
  · have hne : b ≠ e u := fun h => hb ⟨u, h.symm⟩
    rw [Function.update_of_ne hne]
    have : (Seed.Native.Spatial.complete e).symm b = .inr ⟨b, hb⟩ := by
      rw [Equiv.symm_apply_eq]; simp [Seed.Native.Spatial.complete]
    simp [glue, this]

/-- One coherent Bell measurement (`bellProg`: CNOT `false → true`, `H` on
`false`) placed on a larger register in an arbitrary state: the branch at `y`
contracts the Bell bra `⟨Φ_{αβ}|` (`Teleport.bellMeasure_branch`). -/
theorem placed_bell {G : Type} [Fintype G] [DecidableEq G] (e : Bool ↪ G) (Φ : Ket G)
    (y : G → Bool) :
    run (Seed.Native.Spatial.placed e bellProg) Φ y = ∑ x : Bool, ∑ a : Bool,
      Teleportation.bra (y (e true)) (y (e false)) x a *
        Φ (Function.update (Function.update y (e false) x) (e true) a) := by
  rw [placed_apply, bellProg, Teleport.bellMeasure_branch]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
  congr 1
  change Φ (glue e y _) = _
  rw [glue_update, glue_update, glue_comp]

end Kernels

/-! ## The invariant -/

/-- The stage a non-data wire belongs to (`none` for the data wires). -/
def stageOf : Glob S → Option ℕ
  | .inl (.inl (j, _)) => some j
  | .inl (.inr (.inl (j, _))) => some j
  | .inl (.inr (.inr (g, _, _))) => some g.1
  | .inr (.inl _) => none
  | .inr (.inr (.inl ⟨j, _⟩)) => some j
  | .inr (.inr (.inr (.inl g))) => some g.1
  | .inr (.inr (.inr (.inr (.inl (g, _))))) => some g.1
  | .inr (.inr (.inr (.inr (.inr ⟨j, _⟩)))) => some j

/-- `w` belongs to a resource of a stage `≥ j` (not yet consumed). -/
def Pending (j : ℕ) (w : Glob S) : Prop := ∃ k, stageOf S w = some k ∧ j ≤ k

/-- `w` holds a record before stage `j`: consumed and not a live wire. -/
def Processed (j : Fin (S.tDepth + 1)) (w : Glob S) : Prop :=
  ¬ Pending S j w ∧ ∀ q, w ≠ entry S j q

open Classical in
/-- The amplitude of the untouched resources of the stages `≥ j`: the Choi
states of `C_{k+1}`, the `T`-Choi states with their gadget preparations, the
label targets in `|+⟩`, and the native shift wires and ports in `|0⟩`. -/
def pendingAmp (j : Fin (S.tDepth + 1)) (x : Glob S → Bool) : ℂ :=
  (∏ k : Fin (S.tDepth + 1), if j ≤ k then
      run (Seed.Native.Spread.prepare (S.cliff k) (S.cliff_ok k)) (NativeBank.basis fun _ => false)
        (fun w => x (gChoi S k w)) else 1) *
  (∏ g : S.TSite, if j.val ≤ g.1.val then
      run (gadgetPrep (siteRotation S g)) (NativeBank.basis fun _ => false)
        (fun w => x (siteToGlob S (sGadget S g w))) else 1) *
  (∏ k : Fin (S.tDepth + 1), ∏ _i : Seed.Coord N, if j ≤ k then Slots.scale else 1) *
  (if ∀ k : Fin (S.tDepth + 1), j ≤ k →
      (∀ i, x (gSource S k i) = false) ∧ ∀ e, x (gPort S k e) = false then 1 else 0)

/-- The Pauli frame on the live wires entering stage `j`: the outgoing frame
polynomials of block `j - 1` on the records (`0` for `j = 0`). -/
def frameAt (j : Fin (S.tDepth + 1)) (x : Glob S → Bool) : Seed.PauliBits N :=
  fun i => eval (prevAt (fun _ => []) 0 S.blocks j i) (seedVal S x)

/-- The invariant before stage `j` (design §5.4). -/
def Inv (j : Fin (S.tDepth + 1)) (Φ : Ket (Fin N) → Ket (Glob S)) : Prop :=
  ∃ γ : (Glob S → Bool) → ℂ,
    (∀ x x' : Glob S → Bool, (∀ w, Processed S j w → x w = x' w) → γ x = γ x') ∧
    ∀ ψ x, Φ ψ x = γ x * pendingAmp S j x *
      Seed.pauliAct (frameAt S j x) (prefixRun S j ψ) (fun q => x (entry S j q))

/-! ## The four steps -/

/-- The input of the chain on the explicit names: data `ψ`, prepared resource. -/
def initGlob (ψ : Ket (Fin N)) : Ket (Glob S) :=
  relabel (dataSite S) (tensor ψ (run (prepSite S) (NativeBank.basis fun _ => false)))

theorem init_eq (ψ : Ket (Fin N)) :
    relabel (layout S) (tensor ψ (run (prep S) (NativeBank.basis fun _ => false))) =
      relabel (globEquiv S) (initGlob S ψ) := by
  have hb : (NativeBank.basis fun _ => false : Ket (resource S).Wire) =
      relabel (siteEquiv S) (NativeBank.basis fun _ => false) := by
    funext x
    simp only [relabel, NativeBank.basis]
    congr 1
    simp only [eq_iff_iff]
    constructor
    · intro h; funext w; exact congrFun h _
    · intro h; funext w; simpa using congrFun h ((siteEquiv S).symm w)
  rw [prep, hb, rename_run]
  have hx := congrFun (layout_dataSite S)
  funext x
  simp only [initGlob, relabel, tensor]
  have h1 : ((x ∘ ⇑(globEquiv S)) ∘ ⇑(dataSite S)) ∘ Sum.inl = (x ∘ ⇑(layout S)) ∘ Sum.inl := by
    funext q; exact congrArg x (hx (.inl q)).symm
  have h2 : ((x ∘ ⇑(globEquiv S)) ∘ ⇑(dataSite S)) ∘ Sum.inr =
      ((x ∘ ⇑(layout S)) ∘ Sum.inr) ∘ ⇑(siteEquiv S) := by
    funext w; exact congrArg x (hx (.inr w)).symm
  rw [h1, h2]

section PrepAmp

open FamilyPreparation

theorem product_eval {I : Type} (Wf : I → Type) (ψ : (i : I) → Ket (Wf i)) (js : List I)
    (f : ((i : I) × Wf i) → Bool) :
    product Wf ψ js (fun q => f (index Wf js q)) =
      (js.map fun i => ψ i (fun w => f ⟨i, w⟩)).prod := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    rfl

theorem index_surj {I : Type} [DecidableEq I] (Wf : I → Type) (js : List I)
    (σ : (i : I) × Wf i) (h : σ.1 ∈ js) : ∃ q, index Wf js q = σ := by
  induction js with
  | nil => simp at h
  | cons i js ih =>
    by_cases hi : σ.1 = i
    · obtain ⟨j, w⟩ := σ
      simp only at hi
      subst hi
      exact ⟨(Sum.inl w : Wf j ⊕ Bundle Wf js), rfl⟩
    · obtain ⟨q, hq⟩ := ih (by simpa [hi] using h)
      exact ⟨(Sum.inr q : Wf i ⊕ Bundle Wf js), hq⟩

/-- Every resource wire is a native shift wire, a parity port, or prepared by
a member of `prep`. -/
theorem prep_cover (w : Site S) :
    (∃ k i, w = sSource S k i) ∨ (∃ k e, w = sPort S k e) ∨ ∃ σ, prepPlaceFun S σ = w := by
  rcases w with (⟨k, i⟩ | ⟨k, i⟩ | ⟨g, c, r⟩) | (⟨k, w⟩ | g | ⟨g, r⟩ | ⟨k, e⟩)
  · exact Or.inl ⟨k, i, rfl⟩
  · exact Or.inr (Or.inr ⟨⟨.inr (.inr (k, i)), ()⟩, rfl⟩)
  · refine Or.inr (Or.inr ⟨⟨.inr (.inl g), (some (c.castSucc, if r then .B else .A) : GW)⟩, ?_⟩)
    cases r <;> simp [prepPlaceFun, sGadget, sV, sVertex, railBit]
  · exact Or.inr (Or.inr ⟨⟨.inl k, w⟩, rfl⟩)
  · exact Or.inr (Or.inr ⟨⟨.inr (.inl g), (none : GW)⟩, rfl⟩)
  · refine Or.inr (Or.inr ⟨⟨.inr (.inl g), (some (4, if r then .B else .A) : GW)⟩, ?_⟩)
    cases r <;> simp [prepPlaceFun, sGadget, sV, sCol4, railBit]
  · exact Or.inr (Or.inl ⟨k, e, rfl⟩)

theorem prepPlaceFun_ne_source (σ : Σ i : PrepJob S, PrepW S i) (k : Fin (S.tDepth + 1))
    (i : Seed.Coord N) : prepPlaceFun S σ ≠ sSource S k i := by
  rcases σ with ⟨j | g | ⟨j, i'⟩, w⟩
  · simp [prepPlaceFun, sChoi, sSource]
  · change Option (Fin 5 × RailSwap.Rail) at w
    rcases w with _ | ⟨k', J⟩ <;> simp only [prepPlaceFun, sGadget, sV, sTIn, sVertex, sCol4,
      sSource, Function.Embedding.coeFn_mk]
    · simp
    · split_ifs <;> simp
  · simp [prepPlaceFun, sWrite, sSource]

theorem prepPlaceFun_ne_port (σ : Σ i : PrepJob S, PrepW S i) (k : Fin (S.tDepth + 1))
    (e : RowPorts S k) : prepPlaceFun S σ ≠ sPort S k e := by
  rcases σ with ⟨j | g | ⟨j, i'⟩, w⟩
  · simp [prepPlaceFun, sChoi, sPort]
  · change Option (Fin 5 × RailSwap.Rail) at w
    rcases w with _ | ⟨k', J⟩ <;> simp only [prepPlaceFun, sGadget, sV, sTIn, sVertex, sCol4,
      sPort, Function.Embedding.coeFn_mk]
    · simp
    · split_ifs <;> simp
  · simp [prepPlaceFun, sWrite, sPort]

theorem prep_unused (w : Site S) :
    w ∉ Set.range (embedding (PrepW S) (prepPlace S) Finset.univ.toList (Finset.nodup_toList _)) ↔
      (∃ k i, w = sSource S k i) ∨ (∃ k e, w = sPort S k e) := by
  classical
  constructor
  · intro h
    rcases prep_cover S w with h1 | h1 | ⟨σ, rfl⟩
    · exact Or.inl h1
    · exact Or.inr h1
    · exfalso
      obtain ⟨q, hq⟩ := index_surj (PrepW S) Finset.univ.toList σ (by simp)
      exact h ⟨q, by simp [embedding, hq, prepPlace]⟩
  · rintro (⟨k, i, rfl⟩ | ⟨k, e, rfl⟩) ⟨q, hq⟩
    · exact prepPlaceFun_ne_source S _ k i hq
    · exact prepPlaceFun_ne_port S _ k e hq

theorem run_H_unit (y : Unit → Bool) :
    run [⟨[Gate.H ()], by simp⟩] (NativeBank.basis fun _ : Unit => false) y = Slots.scale := by
  simp only [run, List.foldl, Gate.act, Slots.H, NativeBank.basis]
  have h1 : Function.update y () false = fun _ => false := by funext u; simp
  have h2 : Function.update y () true ≠ fun _ => false := by
    intro h; simpa using congrFun h ()
  simp [h1, h2]

end PrepAmp

/-- P1: the prepared state is the product of all pending resources. -/
theorem prep_amp (ψ : Ket (Fin N)) (x : Glob S → Bool) :
    initGlob S ψ x = pendingAmp S 0 x * ψ (fun q => x (gData S q)) := by
  classical
  have e2 : (x ∘ dataSite S) ∘ Sum.inr = fun w => x (siteToGlob S w) := by
    funext w; rcases w with c | a <;> rfl
  have hI : initGlob S ψ x = ψ (fun q => x (gData S q)) *
      run (prepSite S) (NativeBank.basis fun _ => false) (fun w => x (siteToGlob S w)) := by
    simp only [initGlob, relabel, tensor]
    rw [e2]
    rfl
  rw [hI, mul_comm]
  congr 1
  have hR := FamilyPreparation.program_basis (PrepW S) (prepPlace S) Finset.univ.toList
    (Finset.nodup_toList _) (prepMember S) (fun _ => false)
  rw [prepSite, hR]
  simp only [relabel, tensor]
  have l1 : ((fun w => x (siteToGlob S w)) ∘ (FamilyPreparation.layout (PrepW S) (prepPlace S)
      Finset.univ.toList (Finset.nodup_toList _))) ∘ Sum.inl =
      fun q => (fun σ => x (siteToGlob S (prepPlaceFun S σ)))
        (FamilyPreparation.index (PrepW S) Finset.univ.toList q) := by
    funext q
    simp [FamilyPreparation.layout, FamilyPreparation.embedding]
    rfl
  rw [l1, product_eval (PrepW S) _ _ (fun σ => x (siteToGlob S (prepPlaceFun S σ))),
    Finset.prod_map_toList, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type]
  simp only [pendingAmp, Fin.zero_le, ite_true, Fin.val_zero, Nat.zero_le, true_implies]
  rw [← mul_assoc]
  congr 1
  · congr 1
    exact Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun i _ => run_H_unit _
  · have hb : ∀ y : FamilyPreparation.Unused (PrepW S) (prepPlace S) Finset.univ.toList
        (Finset.nodup_toList _) → Bool, NativeBank.basis (fun _ => false) y =
        if ∀ u, y u = false then 1 else 0 := by
      intro y
      simp only [NativeBank.basis]
      congr 1
      simp only [eq_iff_iff]
      exact ⟨fun h u => congrFun h u, fun h => funext h⟩
    rw [hb]
    congr 1
    simp only [eq_iff_iff]
    have hl : ∀ u, FamilyPreparation.layout (PrepW S) (prepPlace S) Finset.univ.toList
        (Finset.nodup_toList _) (Sum.inr u) = u.val := fun u => rfl
    simp only [Function.comp_apply, hl]
    constructor
    · intro h k
      refine ⟨fun i => h ⟨sSource S k i, (prep_unused S _).mpr (Or.inl ⟨k, i, rfl⟩)⟩,
        fun e => h ⟨sPort S k e, (prep_unused S _).mpr (Or.inr ⟨k, e, rfl⟩)⟩⟩
    · rintro h ⟨u, hu⟩
      rcases (prep_unused S u).mp hu with ⟨k, i, rfl⟩ | ⟨k, e, rfl⟩
      · exact (h k).1 i
      · exact (h k).2 e

/-- P1: the invariant holds before stage `0`. -/
theorem init : Inv S 0 (initGlob S) := by
  refine ⟨fun _ => 1, fun _ _ _ => rfl, fun ψ x => ?_⟩
  have h0 : frameAt S 0 x = fun _ => false := by
    funext i; simp [frameAt, prevAt, eval]
  rw [prep_amp, h0, show ((0 : Fin (S.tDepth + 1)) : ℕ) = 0 from rfl, prefixRun_zero]
  simp only [Seed.pauliAct, Seed.signWeight, Bool.false_and, one_mul]
  simp only [entry_zero, Slots.phase, Bool.false_eq_true, ite_false, Finset.prod_const_one, one_mul]
  congr 2
  funext q
  simp [Seed.shiftedBits]

theorem stagesUpTo_last (Φ : Ket (Glob S)) :
    stagesUpTo S (S.tDepth + 1) Φ = stageGlob S (Fin.last _) (stagesUpTo S S.tDepth Φ) := by
  simp only [stagesUpTo]
  rw [List.take_add_one, List.foldl_append,
    List.getElem?_eq_getElem (by simp), List.getElem_finRange]
  rfl

end DepthReduction.Manuscript.Relay

end

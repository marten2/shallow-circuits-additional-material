module

public import DepthReduction.Exact.SmallRegister
public import DepthReduction.Exact.CleanClockBatch
public import DepthReduction.Exact.PhaseHoist

/-! # Site extraction from normalized NSY clocks -/

@[expose] public section

namespace DepthReduction.Exact.SmallRegister.NSYClock

open Circuit

variable {W : Type} [DecidableEq W]

/-- Index gate occurrences by position, retaining every native or phase
site even when the gate list contains equal gates. -/
abbrev Site (l : CLayer W) := Fin l.gates.length

abbrev Wires (l : CLayer W) (i : Site l) := {w : W // w ∈ (l.gates.get i).support}

/-- The disjoint clock supplies an injective placement of the local
site wires into the original data register. -/
def placement (l : CLayer W) : ((i : Site l) × Wires l i) ↪ W where
  toFun x := x.2.val
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    change x.val = y.val at h
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hd := (List.pairwise_iff_get.mp l.disjoint) i j hij
      exact False.elim (Finset.disjoint_left.mp hd x.property (h ▸ y.property))
    · exact congrArg (Sigma.mk i) (Subtype.ext h)
    · have hd := (List.pairwise_iff_get.mp l.disjoint) j i hji
      exact False.elim (Finset.disjoint_left.mp hd y.property (h.symm ▸ x.property))

/-- Restrict a normalized gate to precisely its support. Renaming by
the subtype inclusion recovers the original gate. -/
theorem restrict_gate (g : CGate W) (hg : g.NativePhase) :
    ∃ q : CGate {w : W // w ∈ g.support},
      q.NativePhase ∧ q.rename (Function.Embedding.subtype _) = g := by
  cases g with
  | native g =>
    cases g with
    | H w => exact ⟨.native (.H ⟨w, by simp [CGate.support, Gate.support]⟩), trivial, rfl⟩
    | S w => exact ⟨.native (.S ⟨w, by simp [CGate.support, Gate.support]⟩), trivial, rfl⟩
    | T w => exact ⟨.native (.T ⟨w, by simp [CGate.support, Gate.support]⟩), trivial, rfl⟩
    | cnot c t h =>
      exact ⟨.native (.cnot ⟨c, by simp [CGate.support, Gate.support]⟩
        ⟨t, by simp [CGate.support, Gate.support]⟩ (fun e => h (congrArg Subtype.val e))),
        trivial, rfl⟩
    | fanout c ts h =>
      let S := (CGate.native (.fanout c ts h)).support
      let src : {w : W // w ∈ S} := ⟨c, by simp [S, CGate.support, Gate.support]⟩
      let emb : {w : W // w ∈ ts} ↪ {w : W // w ∈ S} :=
        ⟨fun w => ⟨w.1, by simp [S, CGate.support, Gate.support, w.2]⟩,
          fun _ _ e => Subtype.ext (congrArg (fun x : {w : W // w ∈ S} => x.val) e)⟩
      let tgt := ts.attach.map emb
      have fresh : src ∉ tgt := by
        intro hit
        obtain ⟨w, _, e⟩ := Finset.mem_map.mp hit
        have eq : w.val = c := congrArg Subtype.val e
        exact h (eq ▸ w.property)
      have ports : tgt.map (Function.Embedding.subtype (· ∈ S)) = ts := by
        ext w
        simp only [tgt, Finset.mem_map]
        constructor
        · rintro ⟨v, ⟨u, _, rfl⟩, rfl⟩
          exact u.property
        · intro hw
          exact ⟨emb ⟨w, hw⟩, ⟨⟨w, hw⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
      refine ⟨.native (.fanout src tgt fresh), trivial, ?_⟩
      change CGate.native (Gate.fanout c (tgt.map (Function.Embedding.subtype (· ∈ S))) _) = _
      congr 2
  | phase w θ => exact ⟨.phase ⟨w, by simp [CGate.support]⟩ θ, trivial, rfl⟩
  | «local» | mcx | cnz => exact hg.elim

theorem site_alphabet (p : CProgram W) (hp : NativePhase p) (l : CLayer W)
    (hl : l ∈ p) (i : Site l) : (l.gates.get i).NativePhase :=
  hp l hl _ (List.get_mem _ _)

/-- Every normalized gate occupies a wire, so disjointness bounds
the number of synthesis sites in a clock by the data width. -/
theorem site_count (l : CLayer W) [Fintype W]
    (ok : ∀ g ∈ l.gates, g.NativePhase) : l.gates.length ≤ Fintype.card W := by
  classical
  have inhabited (i : Site l) : Nonempty (Wires l i) := by
    have hg := ok _ (List.get_mem l.gates i)
    unfold Wires
    generalize l.gates.get i = g at hg ⊢
    cases g with
    | native g =>
      cases g with
      | H w | S w | T w | cnot w | fanout w =>
        exact ⟨⟨w, by simp [CGate.support, Gate.support]⟩⟩
    | phase w θ => exact ⟨⟨w, by simp [CGate.support]⟩⟩
    | «local» | mcx | cnz => exact hg.elim
  let e : Site l ↪ ((i : Site l) × Wires l i) :=
    ⟨fun i => ⟨i, Classical.choice (inhabited i)⟩, fun _ _ h => congrArg Sigma.fst h⟩
  simpa using Fintype.card_le_of_injective _ (e.trans (placement l)).injective

open GuardedNative (Bit)

/-- One-bit diagonal action used for exact native phase sites. -/
def diagonal (z : ℂ) : Ket Bit →ₗ[ℂ] Ket Bit where
  toFun ψ x := (if x 0 then z else 1) * ψ x
  map_add' ψ χ := by funext x; exact mul_add _ _ _
  map_smul' c ψ := by funext x; exact mul_left_comm _ _ _

/-- S and T have exact phase-one controlled implementations. Compute
the conjunction, apply the original phase to it, and uncompute. -/
theorem native_guarded_diagonal (t : Bool) :
    ∃ r : Program ((Bit ⊕ Bit) ⊕ Bit), depth r = 2 * toffoliDepth + 1 ∧
      ∀ ψ, run r (cleanInput ψ) = cleanInput (ControlledPauliBlock.controlledMap
        (diagonal (if t then eighthRoot else Complex.I)) ψ) := by
  let V := (Bit ⊕ Bit) ⊕ Bit
  let a : V := .inl (.inl 0)
  let b : V := .inl (.inr 0)
  let c : V := .inr 0
  let g := toffoliLayers a b c (by decide) (by decide) (by decide)
  let ph : Gate V := if t then .T c else .S c
  let tick : Program V := [⟨[ph], by simp⟩]
  refine ⟨g ++ tick ++ g, ?_, ?_⟩
  · have d : depth g = toffoliDepth := toffoliLayers_depth _ _ _ _ _ _
    have dt : depth tick = 1 := rfl
    simp only [depth, List.length_append] at *
    omega
  · intro ψ
    let move (x : V → Bool) := Function.update x c (xor (x c) (x a && x b))
    have go (v : Ket V) (x : V → Bool) : run g v x = v (move x) :=
      toffoliLayers_act _ _ _ _ _ _ v x
    have twice (x : V → Bool) : move (move x) = x := by
      funext j
      by_cases hj : j = c
      · subst j
        simp only [move, Function.update_self]
        rw [Function.update_of_ne (show a ≠ c by decide), Function.update_of_ne (show b ≠ c by decide)]
        cases x c <;> cases (x a && x b) <;> rfl
      · simp [move, Function.update_of_ne hj]
    have phase (v : Ket V) (x : V → Bool) :
        run tick v x = (if x c then (if t then eighthRoot else Complex.I) else 1) * v x := by
      cases t <;> rfl
    funext x
    rw [run_append, run_append, go, phase, go, twice]
    have flag (y : V → Bool) : (∀ j : Bit, y (.inr j) = false) ↔ y c = false :=
      ⟨fun h => h 0, fun h j => by have hj : j = 0 := Subsingleton.elim _ _; rw [hj]; exact h⟩
    simp only [cleanInput, flag]
    change (if xor (x c) (x a && x b) then _ else _) * (if x c = false then _ else _) = _
    cases hc : x c <;> cases ha : x a <;> cases hb : x b <;>
      simp [ha, hb, a, b, diagonal, ControlledPauliBlock.controlledMap, Spectator.slice]

/-- Join a compiled clock to a common data and work layout. The extra
data may include entangled transcript wires and the majority flag. The
extra work starts at zero and the placement adds no depth. -/
theorem place_clean_clock {L R D E V M : Type}
    [Fintype L] [Fintype R] [Fintype D] [Fintype E] [Fintype M]
    [DecidableEq L] [DecidableEq R] [DecidableEq D] [DecidableEq E]
    [DecidableEq V] [DecidableEq M]
    (data : L ⊕ D ≃ V) (work : R ⊕ E ≃ M) (p : Program (L ⊕ R))
    (P : Ket L →ₗ[ℂ] Ket L)
    (hp : ∀ ψ, run p (cleanInput ψ) = cleanInput (P ψ)) :
    ∃ r : Program (V ⊕ M), depth r = depth p ∧
      ∀ ψ, run r (cleanInput ψ) = cleanInput (relabel data
        (MixedSelectorClock.pairMap P LinearMap.id (relabel data.symm ψ))) := by
  obtain ⟨q, dq, hq⟩ := CleanMixedClock.parallel_clean_pair p ([] : Program (D ⊕ E))
    P LinearMap.id hp (fun _ => rfl)
  let e := Equiv.sumCongr data work
  have move (ψ : Ket (L ⊕ D)) : relabel e (cleanInput ψ) = cleanInput (relabel data ψ) := by
    funext x
    have flags : (∀ j : R ⊕ E, x (.inr (work j)) = false) ↔
        ∀ j : M, x (.inr j) = false := (work.surjective.forall (p := fun j => x (.inr j) = false)).symm
    change (if ∀ j : R ⊕ E, x (.inr (work j)) = false then
      ψ (x ∘ Sum.inl ∘ data) else 0) =
      (if ∀ j : M, x (.inr j) = false then ψ ((x ∘ Sum.inl) ∘ data) else 0)
    by_cases h : ∀ j : M, x (.inr j) = false
    · rw [ite_eq_left (flags.mpr h), ite_eq_left h]
      rfl
    · rw [ite_eq_right (fun bad => h (flags.mp bad)), ite_eq_right h]
  refine ⟨q.map (Layer.rename e.toEmbedding), ?_, ?_⟩
  · simpa only [depth, List.length_map, List.length_nil, Nat.max_zero] using dq
  · intro ψ
    have back : relabel data (relabel data.symm ψ) = ψ := by
      funext x
      apply congrArg ψ
      funext j
      exact congrArg x (data.apply_symm_apply j)
    have input := move (relabel data.symm ψ)
    rw [back] at input
    rw [← input, rename_run, hq, move]

/-- Place a disjoint batch on an ambient retained register, with a
common padded guard bank and one exterior selector. -/
theorem batch_on_placement {I : Type} [Fintype W]
    (A : I → Type) [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (loc : ((i : I) × A i) ↪ W) (sites : List I) (nd : sites.Nodup)
    (flags : I → Type) [∀ i, Fintype (flags i)] [∀ i, DecidableEq (flags i)]
    {E M : Type} [Fintype E] [Fintype M] [DecidableEq E] [DecidableEq M]
    (p : (i : I) → Program ((A i ⊕ GuardedNative.Bit) ⊕ flags i))
    (P : (i : I) → Ket (A i) →ₗ[ℂ] Ket (A i))
    (hp : ∀ i ψ, run (p i) (cleanInput ψ) =
      cleanInput (ControlledPauliBlock.controlledMap (P i) ψ))
    (work : (FamilyPreparation.Bundle (fun _ : I => GuardedNative.Bit) sites ⊕
      FamilyPreparation.Bundle flags sites) ⊕ E ≃ M) :
    ∃ (D : Type) (data : (FamilyPreparation.Bundle A sites ⊕
      GuardedNative.Bit) ⊕ D ≃ W ⊕ GuardedNative.Bit)
      (r : Program ((W ⊕ GuardedNative.Bit) ⊕ M)),
      depth r = (sites.map fun i => depth (p i)).foldr max 0 + 2 ∧
      ∀ ψ, run r (cleanInput ψ) = cleanInput (relabel data
        (MixedSelectorClock.pairMap (ControlledPauliBlock.controlledMap
          (CleanClockBatch.batchMap P sites)) LinearMap.id
          (relabel data.symm ψ))) := by
  classical
  let D := FamilyPreparation.Unused A loc sites nd
  let layout := FamilyPreparation.layout A loc sites nd
  let L := FamilyPreparation.Bundle A sites
  let Bit := GuardedNative.Bit
  let data : (L ⊕ Bit) ⊕ D ≃ W ⊕ Bit :=
    (Equiv.sumAssoc L Bit D).trans ((Equiv.sumCongr (Equiv.refl L) (Equiv.sumComm Bit D)).trans
      ((Equiv.sumAssoc L D Bit).symm.trans (Equiv.sumCongr layout (Equiv.refl Bit))))
  obtain ⟨mid,dm,hm⟩ := CleanClockBatch.native_clean_batch p P hp sites
  obtain ⟨r,dr,hr⟩ := place_clean_clock data work mid _ hm
  exact ⟨D,data,r,dr.trans dm,hr⟩

/-- Compile all extracted sites of this clock on the original data
register plus one exterior selector. The common clean bank can include
padding for use by clocks with different local workspace widths. -/
theorem batch_on_clock (l : CLayer W) [Fintype W]
    (flags : Site l → Type) [∀ i, Fintype (flags i)] [∀ i, DecidableEq (flags i)]
    {E M : Type} [Fintype E] [Fintype M] [DecidableEq E] [DecidableEq M]
    (p : (i : Site l) → Program ((Wires l i ⊕ GuardedNative.Bit) ⊕ flags i))
    (P : (i : Site l) → Ket (Wires l i) →ₗ[ℂ] Ket (Wires l i))
    (hp : ∀ i ψ, run (p i) (cleanInput ψ) =
      cleanInput (ControlledPauliBlock.controlledMap (P i) ψ))
    (work : (FamilyPreparation.Bundle (fun _ : Site l => GuardedNative.Bit) (List.finRange l.gates.length) ⊕
      FamilyPreparation.Bundle flags (List.finRange l.gates.length)) ⊕ E ≃ M) :
    ∃ (D : Type) (data : (FamilyPreparation.Bundle (Wires l) (List.finRange l.gates.length) ⊕
      GuardedNative.Bit) ⊕ D ≃ W ⊕ GuardedNative.Bit)
      (r : Program ((W ⊕ GuardedNative.Bit) ⊕ M)),
      depth r = ((List.finRange l.gates.length).map fun i => depth (p i)).foldr max 0 + 2 ∧
      ∀ ψ, run r (cleanInput ψ) = cleanInput (relabel data
        (MixedSelectorClock.pairMap (ControlledPauliBlock.controlledMap
          (CleanClockBatch.batchMap P (List.finRange l.gates.length))) LinearMap.id
          (relabel data.symm ψ))) :=
  batch_on_placement (Wires l) (placement l) _ (List.nodup_finRange _) flags p P hp work

/-- Name phase-reference work separately by clock and site. Wires of
the original logical register use the left summand. The right summand
assigns different retained references even to repeated gate supports. -/
def retainedPlacement {I V : Type} (A J : I → Type)
    (loc : ((i : I) × A i) ↪ V) :
    ((i : I) × (A i ⊕ J i)) ↪ V ⊕ ((i : I) × J i) where
  toFun x := x.2.elim (fun a => .inl (loc ⟨x.1,a⟩)) (fun j => .inr ⟨x.1,j⟩)
  inj' := by
    rintro ⟨i,a|a⟩ ⟨j,b|b⟩ h
    · exact congrArg (fun x : (i : I) × A i => (⟨x.1,.inl x.2⟩ : (i : I) × (A i ⊕ J i)))
        (loc.injective (Sum.inl.inj h))
    · change (Sum.inl (loc ⟨i,a⟩) : V ⊕ ((i : I) × J i)) = .inr ⟨j,b⟩ at h
      cases h
    · change (Sum.inr ⟨i,a⟩ : V ⊕ ((i : I) × J i)) = .inl (loc ⟨j,b⟩) at h
      cases h
    · exact congrArg (fun x : (i : I) × J i => (⟨x.1,.inr x.2⟩ : (i : I) × (A i ⊕ J i)))
        (Sum.inr.inj h)

/-- Reuse the common guard workspace between clocks. Any private
reference work that may leak is part of the retained register `L`. -/
theorem run_clean_schedule {I L M : Type} [Fintype M] [DecidableEq L] [DecidableEq M]
    (p : I → Program (L ⊕ M)) (P : I → Ket L → Ket L)
    (hp : ∀ i ψ, run (p i) (cleanInput ψ) = cleanInput (P i ψ))
    (is : List I) (ψ : Ket L) :
    run (is.flatMap p) (cleanInput ψ) =
      cleanInput (is.foldl (fun x i => P i x) ψ) := by
  induction is generalizing ψ with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons, run_append, hp, List.foldl_cons, ih]

/-- The inverse replica cancels the exact scalar of a normalized
continuous branch. The replica begins on its all-zero inactive eigenstate
and returns to zero, with no phase gate for the scalar itself. -/
theorem cancel_normalized_scalar {L A : Type} [Fintype L] [Fintype A]
    [DecidableEq L] [DecidableEq A] (p : CProgram (L ⊕ A))
    (ok : NativePhase p) (T : Ket L → Ket L) (z : ℂ) (hz : z ≠ 0)
    (act : ∀ ψ, crun p (cleanInput ψ) = z • cleanInput (T ψ))
    (idle : T (NativeBank.basis (fun _ : L => false)) = NativeBank.basis (fun _ => false)) :
    ∃ r : CProgram (L ⊕ (A ⊕ (L ⊕ A))), NativePhase r ∧ cdepth r ≤ 8 * cdepth p ∧
      ∀ ψ, crun r (cleanInput ψ) = cleanInput (T ψ) := by
  obtain ⟨s, hs, ds, es⟩ := PhaseHoist.separate p ok
  obtain ⟨q, hq, dq, eq⟩ := inverse_separated s hs
  let A' := L ⊕ A
  let φ : Ket A' := NativeBank.basis (fun _ => false)
  have zero : cleanInput (A := A) (NativeBank.basis (fun _ : L => false)) = φ := by
    rw [clean_tensor]
    rw [← NativeBank.tensor_basis]
    congr 1
    funext j
    cases j <;> rfl
  have eigen : crun s φ = z • φ := by
    rw [es, ← zero, act, idle]
  have inv : crun q φ = z⁻¹ • φ := by
    have h := eq φ
    rw [eigen, ← crunLinear_apply, map_smul, crunLinear_apply] at h
    have e := congrArg (fun x : Ket A' => z⁻¹ • x) h
    simpa [smul_smul, hz] using e
  let e := Equiv.sumAssoc L A A'
  have both := cparallel_supported p q ok (separated_nativePhase hq)
  refine ⟨cplace e.toEmbedding (cparallel p q), nativePhase_place _ both, ?_, ?_⟩
  · rw [cplace_depth, cparallel_depth]
    omega
  · intro ψ
    rw [← nested_input (A := A) (B := A') ψ, crun_place_equiv e _ both, clean_tensor (A := A'),
      cparallel_tensor p q ok (separated_nativePhase hq), act, show crun q φ = _ from inv]
    have cancel_tensor : tensor (z • cleanInput (A := A) (T ψ)) (z⁻¹ • φ) =
        cleanInput (A := A') (cleanInput (A := A) (T ψ)) := by
      rw [clean_tensor (A := A')]
      funext x
      change (z * cleanInput (A := A) (T ψ) (x ∘ Sum.inl)) *
        (z⁻¹ * φ (x ∘ Sum.inr)) = _
      rw [mul_mul_mul_comm, mul_inv_cancel₀ hz, one_mul]
      rfl
    rw [cancel_tensor, nested_input]

/-- The normalized NSY source admits phase-one clean action while
retaining constant continuous depth and at most doubling total width. -/
theorem normalize_nsy_absolute (nsy : NSYControlled) :
    ∃ C E : ℕ, ∀ (m : ℕ) (U : LocalUnitary m),
      ∃ (R : Paper.Composition.Register) (q : CProgram ((Fin m ⊕ Unit) ⊕ R.Wire)),
        NativePhase q ∧ cdepth q ≤ 8 * (GeneralizedParallel.generalizedDepth * nsy.depthCap) ∧
        (∀ ψ, crun q (cleanInput ψ) = cleanInput (controlled U ψ)) ∧
        let n := nsy.widthConstant * (2^m+2)^nsy.widthExponent
        Fintype.card ((Fin m ⊕ Unit) ⊕ R.Wire) ≤ 2 * (n+n*(C*(n+4)^E)) := by
  obtain ⟨C,E,h⟩ := normalize_nsy nsy
  refine ⟨C,E,fun m U => ?_⟩
  obtain ⟨A,B,p,z,ok,hz,d,act,w⟩ := h m U
  let L := Fin m ⊕ Unit
  let S := A.Wire ⊕ Fin B
  let e := Equiv.sumAssoc L A.Wire (Fin B)
  let p' := cplace e.toEmbedding p
  have act' (ψ : Ket L) : crun p' (cleanInput ψ) = z • cleanInput (controlled U ψ) := by
    rw [← nested_input (A := A.Wire) (B := Fin B), crun_place_equiv e _ ok, act]
    change z • relabel e (cleanInput (A := Fin B) (cleanInput (A := A.Wire) (controlled U ψ))) = _
    rw [nested_input]
  have idle : controlled U (NativeBank.basis (fun _ : L => false)) = NativeBank.basis (fun _ => false) := by
    funext x
    by_cases h : x (.inr ()) = true
    · have off (y : Fin m → Bool) : Sum.elim y (fun _ : Unit => true) ≠ (fun _ => false) :=
        fun e => Bool.noConfusion (congrFun e (.inr ()))
      have zero : (fun y : Fin m → Bool => NativeBank.basis (fun _ : L => false)
          (Sum.elim y (fun _ : Unit => true))) = 0 := by
        funext y
        exact ite_eq_right (off y)
      have off' : x ≠ (fun _ => false) := fun e => by
        have v := congrFun e (.inr ())
        rw [h] at v
        contradiction
      unfold controlled
      rw [ite_eq_left h, zero]
      simp only [WithLp.toLp_zero, map_zero, NativeBank.basis, ite_eq_right off']
      rfl
    · exact ite_eq_right h
  obtain ⟨q,qo,qd,qa⟩ := cancel_normalized_scalar p' (nativePhase_place _ ok) (controlled U) z
    (by intro eq; simp [eq] at hz) act' idle
  let R : Paper.Composition.Register := ⟨S ⊕ (L ⊕ S), inferInstance, inferInstance⟩
  refine ⟨R,q,qo,?_,qa,?_⟩
  · exact qd.trans (Nat.mul_le_mul_left _ ((cplace_depth e.toEmbedding p).trans_le d))
  · simp only [R, S, L, Fintype.card_sum, Fintype.card_fin] at w ⊢
    omega

end DepthReduction.Exact.SmallRegister.NSYClock

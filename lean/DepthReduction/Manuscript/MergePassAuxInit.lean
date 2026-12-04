module

public import DepthReduction.Manuscript.MergePassAux2
public import DepthReduction.Manuscript.Relay.Stage

/-! # Initialization of the stage invariant of the merge pass

Helper for `Manuscript.MergePass` (arXiv v1, counting.tex,
`lem:count` invariant (a), `lem:pass-compose`(a)): the input `|x⟩ ⊗ P|0⟩_R` of the
pass satisfies the stage invariant before stage `0` (`init_inv`). The
preparation `P` puts `P_res|0⟩` on the fresh wires of every pair
(`PairData.prep_exact`, scratch clean), the copy encoders
`E_p = H^{⊗p} R_p H` turn the head of every copied wire into the parity of
its `p` wires with the factor `2^{-(p-1)/2}` (`Slots.encode_apply`), and
`H` puts every terminal target in `|+⟩`.
-/

@[expose] public section

namespace DepthReduction.Manuscript.Merge

open Circuit Bank Pair PairData TerminalChain Paper.Composition

noncomputable section

/-! ## The copy encoders -/

theorem bZ_slotParity (k : ℕ) (f : NativeSlots.Wire k → Bool) :
    bZ (Slots.parity k (NativeSlots.bits k f)) = ∑ v, bZ (f v) := by
  induction k with
  | zero => change bZ (f ()) = ∑ v : Unit, bZ (f v); simp
  | succ k ih =>
    change bZ (xor (f (.inl ())) (Slots.parity k (NativeSlots.bits k (f ∘ Sum.inr)))) = _
    rw [bZ_xor, ih]
    change _ = ∑ v : Unit ⊕ NativeSlots.Wire k, bZ (f v)
    rw [Fintype.sum_sum_type]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rfl

theorem slotIdx_bijective (k : ℕ) : Function.Bijective (slotIdx k) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨slotIdx_injective k, by simp [NativeSlots.wire_card]⟩

/-- The parity of the encoder register of a copied wire is the parity of its
copy wires (head and copies). -/
theorem slot_parity (c : ActiveChain) (w : PairRes c) (r : Res c → Bool) :
    Slots.parity (nCopies c w) (NativeSlots.bits _ fun v => r (slotRes w v)) =
      Junction.parity ((copyWires w).map fun p => Sum.elim (fun _ => false) r p) := by
  apply bZ_inj
  rw [bZ_slotParity, bZ_parity]
  have e1 : ∑ v, bZ (r (slotRes w v)) = ∑ o : Option (Fin (nCopies c w)), bZ (match o with
      | none => r (.inl w) | some i => r (.inr (.inl ⟨w, i⟩))) := by
    refine Fintype.sum_equiv (Equiv.ofBijective _ (slotIdx_bijective (nCopies c w))) _ _ fun v => ?_
    simp only [Equiv.ofBijective_apply, slotRes]
    cases slotIdx _ v <;> rfl
  rw [e1, Fintype.sum_option]
  simp only [copyWires, List.map_cons, List.sum_cons, List.map_map]
  congr 1

theorem slotIdx_live : ∀ k, slotIdx k (NativeSlots.live k) = none
  | 0 => rfl
  | k + 1 => by simp [slotIdx, NativeSlots.live, slotIdx_live k]

theorem slotIdx_eq_none {k : ℕ} {v : NativeSlots.Wire k} (h : slotIdx k v = none) :
    v = NativeSlots.live k :=
  slotIdx_injective k (h.trans (slotIdx_live k).symm)

/-- The encoder on a basis input with clean copies. -/
theorem encode_basis (k : ℕ) (b : Bool) (f : NativeSlots.Wire k → Bool) :
    run (NativeSlots.encode k) (NativeBank.basis fun v => if v = NativeSlots.live k then b else false) f =
      Slots.scale ^ k * (if Slots.parity k (NativeSlots.bits k f) = b then 1 else 0) := by
  have e : (NativeBank.basis fun v => if v = NativeSlots.live k then b else false) =
      NativeSlots.input k (fun b' => if b' = b then 1 else 0) := by
    funext x
    simp only [NativeBank.basis, NativeSlots.input]
    by_cases h : ∀ j, j ≠ NativeSlots.live k → x j = false
    · rw [ite_eq_left h]
      congr 1
      apply propext
      constructor
      · intro hx; rw [hx]; simp
      · intro hx; funext v; by_cases hv : v = NativeSlots.live k
        · subst hv; simpa using hx
        · simp [hv, h v hv]
    · rw [ite_eq_right h, ite_eq_right]
      intro hx; apply h; intro j hj; rw [hx]; simp [hj]
  rw [e, NativeSlots.encode_exact]
  simp only [NativeSlots.lift, Function.comp_apply, Slots.encode_apply]

theorem basis_apply {W : Type} [Fintype W] (v y : W → Bool) :
    NativeBank.basis v y = if ∀ w, y w = v w then 1 else 0 := by
  simp only [NativeBank.basis]
  congr 1
  exact propext ⟨fun h w => by rw [h], fun h => funext h⟩

theorem range_encEmbedding (c : ActiveChain) (q : Res c) :
    q ∈ Set.range (FamilyPreparation.embedding (fun w : Copied c => NativeSlots.Wire (nCopies c w.1))
      (encPlace c) (Finset.univ : Finset (Copied c)).toList (Finset.nodup_toList _)) ↔
      q ∈ Set.range (encPlace c) := by
  constructor
  · rintro ⟨b, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨σ, rfl⟩
    obtain ⟨b, hb⟩ := Relay.index_surj (fun w : Copied c => NativeSlots.Wire (nCopies c w.1))
      (Finset.univ : Finset (Copied c)).toList σ (by simp)
    exact ⟨b, by simp [FamilyPreparation.embedding, hb]⟩

/-- The copy encoders on a basis input with clean copies. -/
theorem encProg_basis (c : ActiveChain) (x : Res c → Bool) (hx : ∀ u : Copy c, x (.inr (.inl u)) = false)
    (r : Res c → Bool) :
    run (encProg c) (NativeBank.basis x) r =
      (∏ w : Copied c, Slots.scale ^ nCopies c w.1) *
      (if (∀ w : Copied c, Slots.parity _ (NativeSlots.bits _ fun v => r (slotRes w.1 v)) = x (.inl w.1)) ∧
          (∀ q : Res c, q ∉ Set.range (encPlace c) → r q = x q) then 1 else 0) := by
  classical
  rw [encProg, FamilyPreparation.program_basis]
  simp only [relabel, tensor]
  have l1 : ((r ∘ (FamilyPreparation.layout (fun w : Copied c => NativeSlots.Wire (nCopies c w.1))
      (encPlace c) (Finset.univ : Finset (Copied c)).toList (Finset.nodup_toList _))) ∘ Sum.inl) =
      fun q => (fun σ => r (encPlace c σ))
        (FamilyPreparation.index (fun w : Copied c => NativeSlots.Wire (nCopies c w.1))
          (Finset.univ : Finset (Copied c)).toList q) := by
    funext q
    simp [FamilyPreparation.layout, FamilyPreparation.embedding]
    rfl
  rw [l1]
  erw [Relay.product_eval (fun w : Copied c => NativeSlots.Wire (nCopies c w.1)) _ _
    (fun σ => r (encPlace c σ))]
  rw [Finset.prod_map_toList]
  have hf : ∀ w : Copied c, run (NativeSlots.encode (nCopies c w.1))
      (NativeBank.basis fun v => x (encPlace c ⟨w, v⟩)) (fun v => r (encPlace c ⟨w, v⟩)) =
      Slots.scale ^ nCopies c w.1 *
        (if Slots.parity _ (NativeSlots.bits _ fun v => r (slotRes w.1 v)) = x (.inl w.1) then 1 else 0) := by
    intro w
    have e : (fun v => x (encPlace c ⟨w, v⟩)) =
        fun v => if v = NativeSlots.live (nCopies c w.1) then x (.inl w.1) else false := by
      funext v
      simp only [encPlace, Function.Embedding.coeFn_mk, encPlaceFun, slotRes]
      split_ifs with hv
      · subst hv; rw [slotIdx_live]
      · rcases h : slotIdx _ v with _ | i
        · exact absurd (slotIdx_eq_none h) hv
        · exact hx _
    rw [e, encode_basis]
    rfl
  rw [Finset.prod_congr rfl fun w _ => hf w, Finset.prod_mul_distrib, Finset.prod_boole, basis_apply,
    mul_assoc]
  congr 1
  have hU : (∀ q : FamilyPreparation.Unused (fun w : Copied c => NativeSlots.Wire (nCopies c w.1))
      (encPlace c) (Finset.univ : Finset (Copied c)).toList (Finset.nodup_toList _),
      ((r ∘ (FamilyPreparation.layout (fun w : Copied c => NativeSlots.Wire (nCopies c w.1))
        (encPlace c) (Finset.univ : Finset (Copied c)).toList (Finset.nodup_toList _))) ∘ Sum.inr) q =
        x q.val) ↔ ∀ q : Res c, q ∉ Set.range (encPlace c) → r q = x q := by
    constructor
    · intro h q hq
      exact h ⟨q, (range_encEmbedding c q).not.mpr hq⟩
    · intro h q
      exact h q.val ((range_encEmbedding c q.val).not.mp q.2)
  simp only [Finset.mem_univ, true_implies]
  by_cases h1 : ∀ w : Copied c, Slots.parity _ (NativeSlots.bits _ fun v => r (slotRes w.1 v)) = x (.inl w.1)
  · by_cases h2 : ∀ q : Res c, q ∉ Set.range (encPlace c) → r q = x q
    · rw [ite_eq_left h1, ite_eq_left (hU.mpr h2), ite_eq_left ⟨h1, h2⟩, one_mul]
    · rw [ite_eq_left h1, ite_eq_right (fun h => h2 (hU.mp h)), mul_zero,
        ite_eq_right (fun (h : _ ∧ _) => h2 h.2)]
  · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun (h : _ ∧ _) => h1 h.1)]

theorem range_pairEmbedding (c : ActiveChain) (q : Res c) :
    q ∈ Set.range (FamilyPreparation.embedding (fun J : Fin (nPairs c) => (pairData c J).PWire)
      (pairPlace c) (List.finRange (nPairs c)) (List.nodup_finRange _)) ↔
      (∃ w, q = .inl w) ∨ ∃ z, q = .inr (.inr (.inr z)) := by
  constructor
  · rintro ⟨b, rfl⟩
    simp only [FamilyPreparation.embedding, Function.Embedding.coeFn_mk, Function.comp_apply]
    obtain ⟨J, u | u⟩ := FamilyPreparation.index _ _ b
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  · intro h
    have hσ : ∃ σ, pairPlaceFun c σ = q := by
      rcases h with ⟨⟨J, w⟩, rfl⟩ | ⟨⟨J, z⟩, rfl⟩
      · exact ⟨⟨J, .inl w⟩, rfl⟩
      · exact ⟨⟨J, .inr z⟩, rfl⟩
    obtain ⟨σ, rfl⟩ := hσ
    obtain ⟨b, hb⟩ := Relay.index_surj (fun J : Fin (nPairs c) => (pairData c J).PWire)
      (List.finRange (nPairs c)) σ (by simp)
    exact ⟨b, by simp [FamilyPreparation.embedding, hb]; rfl⟩

/-- The pair preparations on `|0⟩`. -/
theorem pairsProg_zero (c : ActiveChain) (r : Res c → Bool) :
    run (pairsProg c) (NativeBank.basis fun _ => false) r =
      (∏ J : Fin (nPairs c), (pairData c J).prepared fun w => r (.inl ⟨J, w⟩)) *
      (if (∀ z : PassScratch c, r (.inr (.inr (.inr z))) = false) ∧
          (∀ u : Copy c, r (.inr (.inl u)) = false) ∧ (∀ x : RetT c, r (.inr (.inr (.inl x))) = false)
        then 1 else 0) := by
  classical
  rw [pairsProg, FamilyPreparation.program_basis]
  simp only [relabel, tensor]
  have l1 : ((r ∘ (FamilyPreparation.layout (fun J : Fin (nPairs c) => (pairData c J).PWire)
      (pairPlace c) (List.finRange (nPairs c)) (List.nodup_finRange _))) ∘ Sum.inl) =
      fun q => (fun σ => r (pairPlace c σ))
        (FamilyPreparation.index (fun J : Fin (nPairs c) => (pairData c J).PWire)
          (List.finRange (nPairs c)) q) := by
    funext q
    simp [FamilyPreparation.layout, FamilyPreparation.embedding]
    rfl
  rw [l1]
  erw [Relay.product_eval (fun J : Fin (nPairs c) => (pairData c J).PWire) _ _
    (fun σ => r (pairPlace c σ))]
  simp only [PairData.prep_exact, cleanInput]
  rw [← Fin.prod_univ_def]
  have e1 : ∀ J : Fin (nPairs c), (if ∀ (a : (pairData c J).Scratch), r ((pairPlace c) ⟨J, Sum.inr a⟩) = false then
      (pairData c J).prepared ((fun w => r ((pairPlace c) ⟨J, w⟩)) ∘ Sum.inl) else 0) =
      (pairData c J).prepared (fun w => r (.inl ⟨J, w⟩)) *
        (if ∀ (a : (pairData c J).Scratch), r (.inr (.inr (.inr ⟨J, a⟩))) = false then 1 else 0) := by
    intro J
    have e : (∀ (a : (pairData c J).Scratch), r ((pairPlace c) ⟨J, Sum.inr a⟩) = false) ↔
        (∀ (a : (pairData c J).Scratch), r (.inr (.inr (.inr ⟨J, a⟩))) = false) := Iff.rfl
    by_cases h : ∀ (a : (pairData c J).Scratch), r (.inr (.inr (.inr ⟨J, a⟩))) = false
    · rw [ite_eq_left (e.mpr h), ite_eq_left h, mul_one]; rfl
    · rw [ite_eq_right (fun h' => h (e.mp h')), ite_eq_right h, mul_zero]
  rw [Finset.prod_congr rfl fun J _ => e1 J, Finset.prod_mul_distrib, Finset.prod_boole, basis_apply,
    mul_assoc]
  congr 1
  have hU : (∀ q : FamilyPreparation.Unused (fun J : Fin (nPairs c) => (pairData c J).PWire)
      (pairPlace c) (List.finRange (nPairs c)) (List.nodup_finRange _),
      ((r ∘ (FamilyPreparation.layout (fun J : Fin (nPairs c) => (pairData c J).PWire)
        (pairPlace c) (List.finRange (nPairs c)) (List.nodup_finRange _))) ∘ Sum.inr) q = false) ↔
      (∀ u : Copy c, r (.inr (.inl u)) = false) ∧ (∀ x : RetT c, r (.inr (.inr (.inl x))) = false) := by
    constructor
    · intro h
      refine ⟨fun u => h ⟨.inr (.inl u), ?_⟩, fun x => h ⟨.inr (.inr (.inl x)), ?_⟩⟩
      · rw [range_pairEmbedding]; rintro (⟨w, hw⟩ | ⟨z, hz⟩)
        · cases hw
        · cases hz
      · rw [range_pairEmbedding]; rintro (⟨w, hw⟩ | ⟨z, hz⟩)
        · cases hw
        · cases hz
    · rintro ⟨h1, h2⟩ ⟨q, hq⟩
      rw [range_pairEmbedding] at hq
      change r q = false
      rcases q with w | u | x | z
      · exact absurd (Or.inl ⟨w, rfl⟩) hq
      · exact h1 u
      · exact h2 x
      · exact absurd (Or.inr ⟨z, rfl⟩) hq
  have hS : (∀ J ∈ (Finset.univ : Finset (Fin (nPairs c))),
      ∀ (a : (pairData c J).Scratch), r (.inr (.inr (.inr ⟨J, a⟩))) = false) ↔
      ∀ z : PassScratch c, r (.inr (.inr (.inr z))) = false :=
    ⟨fun h z => h z.1 (Finset.mem_univ _) z.2, fun h J _ a => h ⟨J, a⟩⟩
  by_cases h1 : ∀ z : PassScratch c, r (.inr (.inr (.inr z))) = false
  · by_cases h2 : (∀ u : Copy c, r (.inr (.inl u)) = false) ∧ (∀ x : RetT c, r (.inr (.inr (.inl x))) = false)
    · rw [ite_eq_left (hS.mpr h1), ite_eq_left (hU.mpr h2), ite_eq_left ⟨h1, h2⟩, one_mul]
    · rw [ite_eq_left (hS.mpr h1), ite_eq_right (fun h => h2 (hU.mp h)), mul_zero,
        ite_eq_right (fun (h : _ ∧ _) => h2 h.2)]
  · rw [ite_eq_right (fun h => h1 (hS.mp h)), zero_mul, ite_eq_right (fun (h : _ ∧ _) => h1 h.1)]

/-- The word on the fresh register before the copy encoders, read off a word
after them: every head carries the parity of its copy wires, copies are
clean. -/
def encStar (c : ActiveChain) (r : Res c → Bool) : Res c → Bool
  | .inl w => Junction.parity ((copyWires w).map fun p => Sum.elim (fun _ => false) r p)
  | .inr (.inl _) => false
  | q => r q

theorem copyWires_zero {c : ActiveChain} {w : PairRes c} (h : nCopies c w = 0) :
    copyWires w = [headPos w] := by
  simp only [copyWires]
  congr 1
  apply List.eq_nil_of_length_eq_zero
  simp only [List.length_map, List.length_finRange]
  exact h

theorem copy_mem_range (c : ActiveChain) (u : Copy c) : (.inr (.inl u) : Res c) ∈ Set.range (encPlace c) := by
  obtain ⟨w, i⟩ := u
  have hw : 0 < nCopies c w := by have := i.2; unfold nCopies; omega
  obtain ⟨v, hv⟩ := (slotIdx_bijective (nCopies c w)).2 (some i)
  refine ⟨⟨⟨w, hw⟩, v⟩, ?_⟩
  simp only [encPlace, Function.Embedding.coeFn_mk, encPlaceFun, slotRes, hv]

theorem head_mem_range {c : ActiveChain} {w : PairRes c} (h : (.inl w : Res c) ∈ Set.range (encPlace c)) :
    0 < nCopies c w := by
  obtain ⟨⟨⟨w', hw'⟩, v⟩, hv⟩ := h
  simp only [encPlace, Function.Embedding.coeFn_mk, encPlaceFun, slotRes] at hv
  rcases e : slotIdx _ v with _ | i <;> rw [e] at hv <;> simp at hv
  subst hv; exact hw'

/-- **The copy encoders collapse**: on a state with clean copies, the
encoders multiply by `(1/√2)^{#copies}` and read every head as the parity
of its copy wires. -/
theorem enc_collapse (c : ActiveChain) (A : Ket (Res c))
    (hA : ∀ x, (∃ u : Copy c, x (.inr (.inl u)) = true) → A x = 0) (r : Res c → Bool) :
    run (encProg c) A r = (∏ w : Copied c, Slots.scale ^ nCopies c w.1) * A (encStar c r) := by
  classical
  have span : A = ∑ x, A x • NativeBank.basis x := by
    funext v; simp [Finset.sum_apply, NativeBank.basis, mul_ite]
  conv_lhs => rw [span, ← linearRun_apply, map_sum]
  simp only [map_smul, linearRun_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (encStar c r)]
  · rw [encProg_basis c _ (fun u => rfl), ite_eq_left]
    · rw [mul_one, mul_comm]
    · refine ⟨fun w => slot_parity c w.1 r, fun q hq => ?_⟩
      rcases q with w | u | x | z
      · have h0 : nCopies c w = 0 := by
          by_contra h; exact hq ⟨⟨⟨w, Nat.pos_of_ne_zero h⟩, NativeSlots.live _⟩, by
            simp [encPlace, encPlaceFun, slotRes, slotIdx_live]⟩
        simp only [encStar, copyWires_zero h0, List.map_cons, List.map_nil, headPos, Sum.elim_inr]
        simp [Junction.parity]
      · exact absurd (copy_mem_range c u) hq
      · rfl
      · rfl
  · intro x _ hx
    by_cases hc : ∃ u : Copy c, x (.inr (.inl u)) = true
    · rw [hA x hc, zero_mul]
    · have hc' : ∀ u : Copy c, x (.inr (.inl u)) = false := fun u => by
        cases hu : x (.inr (.inl u))
        · rfl
        · exact absurd ⟨u, hu⟩ hc
      rw [encProg_basis c x hc', ite_eq_right, mul_zero, mul_zero]
      rintro ⟨h1, h2⟩
      apply hx
      funext q
      rcases q with w | u | y | z
      · by_cases hw : 0 < nCopies c w
        · rw [← h1 ⟨w, hw⟩, slot_parity]; rfl
        · have h0 : nCopies c w = 0 := by omega
          rw [← h2 (.inl w) (fun h => hw (head_mem_range h))]
          simp only [encStar, copyWires_zero h0, List.map_cons, List.map_nil, headPos, Sum.elim_inr]
          simp [Junction.parity]
      · rw [hc' u]; rfl
      · exact (h2 _ (fun ⟨σ, hσ⟩ => by
          simp only [encPlace, Function.Embedding.coeFn_mk, encPlaceFun, slotRes] at hσ
          rcases e : slotIdx _ σ.2 with _ | i <;> rw [e] at hσ <;> cases hσ)).symm
      · exact (h2 _ (fun ⟨σ, hσ⟩ => by
          simp only [encPlace, Function.Embedding.coeFn_mk, encPlaceFun, slotRes] at hσ
          rcases e : slotIdx _ σ.2 with _ | i <;> rw [e] at hσ <;> cases hσ)).symm
  · simp

/-- `H` on the terminal targets of a state where they are `0`. -/
theorem ret_layer (c : ActiveChain) (B : Ket (Res c))
    (hB : ∀ y, (∃ x : RetT c, y (.inr (.inr (.inl x))) = true) → B y = 0) (r : Res c → Bool) :
    run [retLayer c] B r =
      (∏ q : Res c, if isRetRes c q then Slots.scale else 1) *
        B (fun q => if isRetRes c q then false else r q) := by
  classical
  rw [retLayer, boundary_sweep]
  beta_reduce
  rw [Finset.sum_eq_single (fun q => if isRetRes c q then false else r q)]
  · congr 1
    simp only [hKernel]
    refine Finset.prod_congr rfl fun q _ => ?_
    by_cases h : isRetRes c q = true
    · simp [hFactor, h, Slots.phase]
    · simp [hFactor, h]
  · intro y _ hy
    by_cases hr : ∃ x : RetT c, y (.inr (.inr (.inl x))) = true
    · rw [hB y hr, mul_zero]
    · have : ∃ q, isRetRes c q = false ∧ y q ≠ r q := by
        by_contra hc
        apply hy
        funext q
        by_cases hq : isRetRes c q = true
        · rw [ite_eq_left hq]
          rcases q with w | u | x | z
          · simp [isRetRes] at hq
          · simp [isRetRes] at hq
          · cases hyx : y (.inr (.inr (.inl x)))
            · rfl
            · exact absurd ⟨x, hyx⟩ hr
          · simp [isRetRes] at hq
        · rw [ite_eq_right hq]
          by_contra hne
          exact hc ⟨q, by simpa using hq, hne⟩
      obtain ⟨q, hq, hne⟩ := this
      simp only [hKernel]
      rw [Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hFactor, hq]; exact hne), zero_mul]
  · simp

theorem prod_copied_scale (c : ActiveChain) :
    (∏ w : Copied c, Slots.scale ^ nCopies c w.1) =
      ∏ K : Fin (nPairs c), Slots.scale ^ (∑ w : (pairData c K).Res, nCopies c ⟨K, w⟩) := by
  classical
  simp only [← Finset.prod_pow_eq_pow_sum]
  rw [show (∏ x : Fin (nPairs c), ∏ i : (pairData c x).Res, Slots.scale ^ nCopies c ⟨x, i⟩) =
      ∏ σ : PairRes c, Slots.scale ^ nCopies c σ from
    (Fintype.prod_sigma (fun σ : PairRes c => Slots.scale ^ nCopies c σ)).symm]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun σ : PairRes c => 0 < nCopies c σ)]
  have h1 : ∏ σ ∈ Finset.univ.filter (fun σ : PairRes c => ¬ 0 < nCopies c σ),
      Slots.scale ^ nCopies c σ = 1 := by
    apply Finset.prod_eq_one
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hσ
    rw [hσ, pow_zero]
  rw [h1, mul_one]
  exact (Finset.prod_subtype (Finset.univ.filter fun σ : PairRes c => 0 < nCopies c σ)
    (p := fun σ => 0 < nCopies c σ) (fun σ => by simp) (fun σ => Slots.scale ^ nCopies c σ)).symm

theorem pend_zero (c : ActiveChain) (V : Type) [Fintype V] [DecidableEq V] (z : Wl c V → Bool) :
    pend 0 z = (∏ K : Fin (nPairs c), pairAmp K z) * (∏ _x : RetT c, Slots.scale) *
      (if ∀ q : PassScratch c, z (scrW q) = false then 1 else 0) := by
  unfold pend
  rw [Finset.prod_congr rfl (fun K _ => ite_eq_left (Nat.zero_le K.1)),
    Finset.prod_congr rfl (fun (x : RetT c) _ => ite_eq_left (Nat.zero_le (x.1.1 + 1)))]

theorem prod_isRet (c : ActiveChain) :
    (∏ q : Res c, if isRetRes c q = true then Slots.scale else 1) = ∏ _x : RetT c, Slots.scale := by
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [isRetRes, Bool.false_eq_true, ite_false, ite_true, Finset.prod_const_one, one_mul,
    mul_one]

theorem encStar_head (c : ActiveChain) (V : Type) [Fintype V] [DecidableEq V] (z : Wl c V → Bool)
    (σ : PairRes c) :
    encStar c (fun q => if isRetRes c q = true then false else (z ∘ Sum.inr) q) (.inl σ) =
      Junction.parity ((copyWires σ).map fun p => z (wl p)) := by
  simp only [encStar]
  congr 1
  apply List.map_congr_left
  intro p hp
  simp only [copyWires, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hp
  rcases hp with rfl | ⟨k, rfl⟩
  · simp [headPos, isRetRes, wl]
  · simp [copyAt, isRetRes, wl]

theorem prep_amp (c : ActiveChain) (V : Type) [Fintype V] [DecidableEq V] (z : Wl c V → Bool) :
    run (prepProgram c) (NativeBank.basis fun _ => false) (z ∘ Sum.inr) = pend 0 z := by
  classical
  have hA1 := pairsProg_zero c
  rw [prepProgram, run_append, run_append]
  rw [ret_layer c _ (fun y ⟨x, hx⟩ => by
    rw [enc_collapse c _ (fun x' ⟨u, hu⟩ => by
      rw [hA1, ite_eq_right (fun h => by rw [h.2.1 u] at hu; cases hu), mul_zero]), hA1,
      ite_eq_right (fun h => by
        have := h.2.2 x
        simp only [encStar] at this
        rw [this] at hx; cases hx), mul_zero, mul_zero])]
  rw [enc_collapse c _ (fun x' ⟨u, hu⟩ => by
      rw [hA1, ite_eq_right (fun h => by rw [h.2.1 u] at hu; cases hu), mul_zero]), hA1, pend_zero]
  by_cases hS : ∀ q : PassScratch c, z (scrW q) = false
  · rw [ite_eq_left ⟨fun q => by simpa [encStar, isRetRes, scrW] using hS q, fun u => rfl,
      fun x => by simp [encStar, isRetRes]⟩, ite_eq_left hS, prod_isRet, prod_copied_scale]
    simp only [encStar_head, pairAmp, Finset.prod_mul_distrib]
    ring
  · rw [ite_eq_right (fun h => hS fun q => by simpa [encStar, isRetRes, scrW] using h.1 q), ite_eq_right hS]
    ring


/-! ## Initialization -/

variable (s : RoundState)

/-- **Initialization**: the input `|x⟩ ⊗ P|0⟩_R` satisfies the invariant
before stage `0`. -/
theorem init_inv : Inv s 0 (initKet s.chain s.spectators.Wire) := by
  refine ⟨⟨fun _ => 1, fun _ _ _ => rfl, fun _ _ => trivial, fun x z => ?_⟩⟩
  have hl : logicalAt s 0 x = NativeBank.basis x := rfl
  rw [hl, one_mul]
  change NativeBank.basis x (z ∘ Sum.inl) *
      run (prepProgram s.chain) (NativeBank.basis fun _ => false) (z ∘ Sum.inr) =
    pend 0 z * (Frame.zero).act (NativeBank.basis x) (fun a => z (.inl a))
  rw [Frame.act_zero, prep_amp, mul_comm]
  rfl

end

end DepthReduction.Manuscript.Merge

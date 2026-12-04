module

public import DepthReduction.Exact.WeightFlagBank

/-! # Decode and uncompute the parallel weight flags -/

@[expose] public section

namespace DepthReduction.Exact.WeightFlagBank

open Circuit BigOperators WeightProbe

noncomputable section

set_option synthInstance.maxSize 512

def flagWire {u : ℕ} {w : Work u} (j : Tests u) : Physical w :=
  .inr ⟨j, .inl (.inl (.inr ()))⟩

def flagPlace {u : ℕ} (w : Work u) : Tests u ↪ Physical w :=
  ⟨flagWire, fun _ _ eq => congrArg Sigma.fst (Sum.inr.inj eq)⟩

abbrev Other {u : ℕ} (w : Work u) := {v : Physical w // v ∉ Set.range (flagPlace w)}

def splitFlags {u : ℕ} (w : Work u) : Tests u ⊕ Other w ≃ Physical w :=
  (Equiv.sumCongr (Equiv.ofInjective _ (flagPlace w).injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range (flagPlace w)))

def decoderLayout {u : ℕ} (w : Work u) (B : Type) :
    (Tests u ⊕ B) ⊕ Other w ≃ Physical w ⊕ B :=
  (Equiv.sumAssoc _ _ _).trans
    ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
      ((Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr (splitFlags w) (Equiv.refl _))))

def decodedMove {u : ℕ} {B : Type} [DecidableEq B] [Fintype B]
    (w : Work u) (f : Tests u → B → Bool) (v : Physical w ⊕ B → Bool) : Physical w ⊕ B → Bool :=
  Sum.elim (v ∘ Sum.inl) fun b =>
    xor (v (.inr b)) (CoherentWrite.values (WeightFlagDecoder.rows f) (fun j => v (.inl (flagWire j))) b)

private theorem decoder_layout_move {u : ℕ} {B : Type} [DecidableEq B] [Fintype B]
    (w : Work u) (f : Tests u → B → Bool) (v : Physical w ⊕ B → Bool) :
    decodedMove w f v ∘ decoderLayout w B =
      Sum.elim (CoherentWrite.move (CoherentWrite.values (WeightFlagDecoder.rows f))
        CoherentWrite.controls (v ∘ decoderLayout w B ∘ Sum.inl))
        (v ∘ decoderLayout w B ∘ Sum.inr) := by
  funext i
  rcases i with (j | b) | other
  · rfl
  · simp [decodedMove, CoherentWrite.move, CoherentWrite.controls, Function.comp_def]
    rfl
  · rfl

abbrev DecodeScratch {u : ℕ} {B : Type} [DecidableEq B] [Fintype B] (f : Tests u → B → Bool) :=
  NativeBank.Work (CoherentWrite.polynomial (WeightFlagDecoder.rows f) CoherentWrite.controls)

private theorem placed_decode {u : ℕ} {B : Type} [DecidableEq B] [Fintype B]
    (w : Work u) (f : Tests u → B → Bool) :
    ∃ r : Program ((Physical w ⊕ B) ⊕ DecodeScratch f),
      depth r ≤ 7 ∧ ∀ ψ, run r (cleanInput ψ) = cleanInput (ψ ∘ decodedMove w f) := by
  classical
  let d := CoherentWrite.compile (WeightFlagDecoder.rows f)
  let pre := SubtractionWrite.carrySpectator (J := Other w) d
  let e := decoderLayout w B
  let ext := Equiv.sumCongr e (Equiv.refl (DecodeScratch f))
  let r := pre.map (Layer.rename ext.toEmbedding)
  obtain ⟨dep, action⟩ := WeightFlagDecoder.decode f
  refine ⟨r, ?_, fun ψ => ?_⟩
  · have h : depth pre = depth d := by
      simp only [pre, SubtractionWrite.carrySpectator, depth, List.length_map]
      exact (parallel_depth d ([] : Program (Other w))).trans (max_zero _)
    simpa only [r, depth, List.length_map] using h.le.trans dep
  · have back (φ : Ket (Physical w ⊕ B)) : relabel e (relabel e.symm φ) = φ := by
      funext v
      apply congrArg φ
      funext i
      simp [Function.comp_def]
    have lift (φ : Ket ((Tests u ⊕ B) ⊕ Other w)) :
        relabel ext (cleanInput (A := DecodeScratch f) φ) = cleanInput (relabel e φ) := rfl
    have packedInput : cleanInput (A := DecodeScratch f) ψ =
        relabel ext (cleanInput (A := DecodeScratch f) (relabel e.symm ψ)) := by
      rw [lift, back]
    dsimp only [r]
    rw [packedInput, rename_run, show run pre (cleanInput (relabel e.symm ψ)) =
      _ from SubtractionWrite.carrySpectator_exact d _ action (relabel e.symm ψ), lift]
    apply congrArg cleanInput
    funext v
    change ψ (Sum.elim (CoherentWrite.move (CoherentWrite.values (WeightFlagDecoder.rows f))
      CoherentWrite.controls (v ∘ e ∘ Sum.inl)) (v ∘ e ∘ Sum.inr) ∘ e.symm) =
      ψ (decodedMove w f v)
    rw [← decoder_layout_move]
    apply congrArg ψ
    funext i
    change decodedMove w f v (e (e.symm i)) = _
    rw [e.apply_symm_apply]

def extended {u : ℕ} {B : Type} (w : Work u) (mark : FlagState u)
    (ψ : Ket (Fin u ⊕ B)) : Ket (Physical w ⊕ B) :=
  fun v => packed w false mark (fun d => ψ (Sum.elim d (v ∘ Sum.inr))) (v ∘ Sum.inl)

def oracle {u : ℕ} {B : Type} [DecidableEq B] [Fintype B] (f : Tests u → B → Bool)
    (ψ : Ket (Fin u ⊕ B)) : Ket (Fin u ⊕ B) := fun v =>
  let x := v ∘ Sum.inl
  let t : Tests u := ⟨WeightProbe.weight x, Nat.lt_succ_of_le (WeightProbe.weight_le x)⟩
  ψ (Sum.elim x (fun b => xor (v (.inr b)) (f t b)))

private theorem read_marked {u : ℕ} {B : Type} [DecidableEq B] [Fintype B]
    (w : Work u) (f : Tests u → B → Bool) (ψ : Ket (Fin u ⊕ B)) :
    extended w flags ψ ∘ decodedMove w f = extended w flags (oracle f ψ) := by
  funext v
  let x := v ∘ Sum.inl ∘ Sum.inl
  let t : Tests u := ⟨WeightProbe.weight x, Nat.lt_succ_of_le (WeightProbe.weight_le x)⟩
  let side := ParallelKetFamilies.productKet
    (fun j => memberKet w j (fun _ => false) (flags x j)) (v ∘ Sum.inl ∘ Sum.inr)
  let reported := fun j : Tests u => v (.inl (flagWire j))
  change ψ (Sum.elim x (fun b => xor (v (.inr b))
      (CoherentWrite.values (WeightFlagDecoder.rows f) reported b))) * side =
    ψ (Sum.elim x (fun b => xor (v (.inr b)) (f t b))) * side
  by_cases h : side = 0
  · simp [h]
  · have correct (j : Tests u) : reported j = flags x j := by
      have nz : memberKet w j (fun _ => false) (flags x j)
          (fun k => v (.inl (.inr ⟨j, k⟩))) ≠ 0 := by
        intro zero
        apply h
        exact Finset.prod_eq_zero (Finset.mem_univ j) zero
      rw [memberKet_coord] at nz
      split at nz <;> rename_i H
      · exact H.2.2.2
      · contradiction
    have one : reported = WeightFlagDecoder.oneHot t := by
      funext j
      rw [correct]
      simp [flags, WeightFlagDecoder.oneHot, Fin.ext_iff, eq_comm, t]
    rw [one, WeightFlagDecoder.decoder_correct]

private theorem bank_extended {u : ℕ} {B : Type} [DecidableEq B] [Fintype B]
    (w : Work u) (p : Program (Physical w)) (z : ℂ)
    (h : ∀ ψ, run p (packed w false allClear ψ) = z • packed w false flags ψ)
    (ψ : Ket (Fin u ⊕ B)) :
    run (parallel p ([] : Program B)) (extended w allClear ψ) = z • extended w flags ψ := by
  funext x
  let b := x ∘ Sum.inr
  have rejoin : Sum.elim (x ∘ Sum.inl) b = x := by funext i; cases i <;> rfl
  have eq := congrFun (Spectator.parallel_slice p (extended w allClear ψ) b) (x ∘ Sum.inl)
  change run (parallel p ([] : Program B)) (extended w allClear ψ)
    (Sum.elim (x ∘ Sum.inl) b) =
      run p (packed w false allClear (fun d => ψ (Sum.elim d b))) (x ∘ Sum.inl) at eq
  rw [rejoin, h] at eq
  exact eq

private theorem decoder_scratch_bound {u : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (f : Tests u → B → Bool) :
    Fintype.card (DecodeScratch f) ≤ 5 * ((u + 1) * Fintype.card B) := by
  have row (b : B) : (WeightFlagDecoder.rows f b).length ≤ u + 1 := by
    simp only [WeightFlagDecoder.rows, List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  have sumBound (js : List B) :
      (js.map (fun j => (WeightFlagDecoder.rows f j).length)).sum ≤ (u + 1) * js.length := by
    induction js with
    | nil => simp
    | cons j js ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ, Nat.add_comm (WeightFlagDecoder.rows f j).length]
      exact Nat.add_le_add ih (row j)
  have count := sumBound CoherentWrite.controls
  simp only [CoherentWrite.controls, Finset.length_toList, Finset.card_univ] at count
  have h := (CoherentWrite.resources (WeightFlagDecoder.rows f) 1 (WeightFlagDecoder.rows_degree f)).2
  change Fintype.card (DecodeScratch f) ≤ _ at h
  refine h.trans ?_
  rw [Nat.mul_comm 5]
  exact Nat.mul_le_mul_right 5 count

/-- Compute all weight flags in parallel, XOR the selected output table
into arbitrary targets, then reverse the flag bank to restore the
supplied cosets and clear every copied input and readout flag. -/
theorem symmetric_oracle {u : ℕ} {B : Type} [DecidableEq B] [Fintype B]
    (f : Tests u → B → Bool) :
    ∃ (w : Work u) (p : Program ((Physical w ⊕ B) ⊕ DecodeScratch f)),
      depth p ≤ 30 * Manuscript.depthBound + 117 ∧
      Fintype.card ((Physical w ⊕ B) ⊕ DecodeScratch f) ≤
        u + (u + 1) * (familyWidth u (compiledRowWidth (Nat.clog 2 (u + 1))) +
          compiledReadoutWidth (Nat.clog 2 (u + 1))) +
        Fintype.card B + 5 * ((u + 1) * Fintype.card B) ∧
      ∀ ψ : Ket (Fin u ⊕ B), run p (cleanInput (extended w allClear ψ)) =
        cleanInput (extended w allClear (oracle f ψ)) := by
  obtain ⟨w, bank, z, _, dep, width, action⟩ := parallel_flags u
  obtain ⟨q, dq, eq⟩ := placed_decode w f
  let bankLift := parallel bank ([] : Program B)
  let prep := parallel bankLift ([] : Program (DecodeScratch f))
  let undo := parallel (Inverse.program bankLift) ([] : Program (DecodeScratch f))
  let p := prep ++ q ++ undo
  refine ⟨w, p, ?_, ?_, fun ψ => ?_⟩
  · have db : depth bankLift = depth bank :=
      (parallel_depth bank ([] : Program B)).trans (max_zero _)
    have df : depth prep = depth bankLift :=
      (parallel_depth bankLift ([] : Program (DecodeScratch f))).trans (max_zero _)
    have du : depth undo = 4 * depth bankLift :=
      ((parallel_depth (Inverse.program bankLift) ([] : Program (DecodeScratch f))).trans
        (max_zero _)).trans (Inverse.depth_program _)
    simp only [p, depth, List.length_append] at db df du dq dep ⊢
    omega
  · simp only [Physical, Fintype.card_sum, Fintype.card_fin] at width ⊢
    have ws := decoder_scratch_bound f
    omega
  · have lift (ξ : Ket (Fin u ⊕ B)) :
        run prep (cleanInput (extended w allClear ξ)) = cleanInput (z • extended w flags ξ) := by
      rw [show prep = _ from rfl, logical_action, bank_extended w bank z action]
    have read :
        run q (cleanInput (z • extended w flags ψ)) =
          cleanInput (z • extended w flags (oracle f ψ)) := by
      rw [eq]
      apply congrArg cleanInput
      have scalar : (z • extended w flags ψ) ∘ decodedMove w f =
          z • (extended w flags ψ ∘ decodedMove w f) := rfl
      rw [scalar, read_marked]
    dsimp only [p]
    rw [run_append, run_append, lift, read, ← lift]
    simp only [prep, undo, logical_action, Inverse.cancel]

private theorem table_width_poly (C E u m width : ℕ)
    (h : width ≤ C * (u + 4)^E) :
    u + (u + 1) * width + m + 5 * ((u + 1) * m) ≤
      (C + 7) * (u + m + 4)^(E + 2) := by
  let n := u + m + 4
  let P := n^(E + 2)
  have np : 1 ≤ n := by dsimp [n]; omega
  have u₀ : u ≤ n := by dsimp [n]; omega
  have u₁ : u + 1 ≤ n := by dsimp [n]; omega
  have u₄ : u + 4 ≤ n := by dsimp [n]; omega
  have hm : m ≤ n := by dsimp [n]; omega
  have nP : n ≤ P := (pow_one n ▸ Nat.pow_le_pow_right np (by omega : 1 ≤ E+2))
  have P1 : n^(E+1) ≤ P := Nat.pow_le_pow_right np (by omega)
  have P2 : n^2 ≤ P := Nat.pow_le_pow_right np (by omega)
  calc
    _ ≤ n + n * (C * n^E) + n + 5 * (n * n) := by
      gcongr
      exact h.trans (by gcongr)
    _ = n + C * n^(E+1) + n + 5 * n^2 := by rw [pow_succ]; ring
    _ ≤ P + C * P + P + 5 * P := by gcongr
    _ = _ := by ring

/-- Constant native depth and a uniform polynomial in the data and
output widths for any supplied-coset symmetric table. -/
theorem symmetric_polynomial :
    ∃ C E : ℕ, ∀ {u : ℕ} {B : Type} [DecidableEq B] [Fintype B] (f : Tests u → B → Bool),
      ∃ (w : Work u) (p : Program ((Physical w ⊕ B) ⊕ DecodeScratch f)),
        depth p ≤ 30 * Manuscript.depthBound + 117 ∧
        Fintype.card ((Physical w ⊕ B) ⊕ DecodeScratch f) ≤ C * (u + Fintype.card B + 4)^E ∧
        ∀ ψ : Ket (Fin u ⊕ B), run p (cleanInput (extended w allClear ψ)) =
          cleanInput (extended w allClear (oracle f ψ)) := by
  obtain ⟨C, E, h⟩ := online_width_polynomial
  refine ⟨C + 7, E + 2, fun {u B} _ _ f => ?_⟩
  obtain ⟨w, p, dep, width, eq⟩ := symmetric_oracle f
  exact ⟨w, p, dep, width.trans (table_width_poly C E u (Fintype.card B) _ (h u)), eq⟩

end

end DepthReduction.Exact.WeightFlagBank

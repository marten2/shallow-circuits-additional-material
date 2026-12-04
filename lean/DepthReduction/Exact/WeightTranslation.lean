module

public import DepthReduction.Exact.WeightProbeCircuit
public import DepthReduction.Exact.WeightProbeBounds
public import DepthReduction.Exact.PlacedReversibleRows

/-! # Binary modular shifts for the online weight probes -/

@[expose] public section

namespace DepthReduction.Exact.WeightProbe

open Circuit BigOperators
open Catalyst.Encoding (binary)

noncomputable section
set_option synthInstance.maxSize 512

def toWord (k : ℕ) (z : ZMod (2 ^ k)) : BitVec k :=
  BitVec.ofFin ((ZMod.finEquiv _).symm z)

theorem toWord_bits (k : ℕ) (z : ZMod (2 ^ k)) (i : Fin k) :
    (toWord k z).getLsbD i.val = binary k z i := rfl

private theorem finEquiv_val (n : ℕ) [NeZero n] (z : ZMod n) :
    ((ZMod.finEquiv n).symm z).val = z.val := by
  cases n
  · exact (NeZero.ne 0 rfl).elim
  · rfl

theorem toWord_val (k : ℕ) (z : ZMod (2 ^ k)) : (toWord k z).toNat = z.val :=
  finEquiv_val _ z

theorem toWord_add (k : ℕ) (a b : ZMod (2 ^ k)) :
    toWord k (a + b) = toWord k a + toWord k b := by
  apply BitVec.eq_of_toNat_eq
  simp only [toWord_val, BitVec.toNat_add, ZMod.val_add]

theorem toWord_zero (k : ℕ) : toWord k 0 = 0#k := by
  apply BitVec.eq_of_toNat_eq
  simp [toWord_val]

theorem toWord_neg (k : ℕ) (z : ZMod (2 ^ k)) : toWord k (-z) = -(toWord k z) := by
  have h := toWord_add k (-z) z
  rw [neg_add_cancel, toWord_zero] at h
  have cancel := congrArg (fun x : BitVec k => x - toWord k z) h
  simpa [BitVec.zero_sub, BitVec.add_sub_cancel] using cancel.symm

/-- The forward counterpart to `translateBack`. -/
def translate {u : ℕ} (j : ℕ) (x : Wires u → Bool) : Wires u → Bool
  | .inr (.inr ⟨k, i⟩) =>
    if probeBits x k then (SumCoset.shift (shifts k.val j (dataBits x)) (resourceBits x k)) i
    else resourceBits x k i
  | w => x w

private theorem translated_resource {u j : ℕ} (x : Wires u → Bool) (k : Probes u) :
    resourceBits (translate j x) k =
      if probeBits x k then SumCoset.shift (shifts k.val j (dataBits x)) (resourceBits x k)
      else resourceBits x k := by
  funext i
  cases h : probeBits x k <;> simp [resourceBits, translate, h]

private theorem back_resource {u j : ℕ} (x : Wires u → Bool) (k : Probes u) :
    resourceBits (translateBack j x) k =
      if probeBits x k then (SumCoset.shift (shifts k.val j (dataBits x))).symm (resourceBits x k)
      else resourceBits x k := by
  funext i
  cases h : probeBits x k <;> simp [resourceBits, translateBack, h]

/-- The controlled modular-translation permutation of all logical wires. -/
def translation {u : ℕ} (j : ℕ) : Equiv.Perm (Wires u → Bool) where
  toFun := translate j
  invFun := translateBack j
  left_inv x := by
    funext w
    rcases w with w | (w | ⟨k, i⟩)
    · cases w <;> rfl
    · rfl
    · change resourceBits (translateBack j (translate j x)) k i = resourceBits x k i
      rw [back_resource, translated_resource, show dataBits (translate j x) = dataBits x from rfl]
      change ((if probeBits x k then _ else _) : Coset u k.val → Bool) i = _
      cases probeBits x k <;> simp
  right_inv x := by
    funext w
    rcases w with w | (w | ⟨k, i⟩)
    · cases w <;> rfl
    · rfl
    · change resourceBits (translate j (translateBack j x)) k i = resourceBits x k i
      rw [translated_resource, back_resource, show dataBits (translateBack j x) = dataBits x from rfl]
      change ((if probeBits x k then _ else _) : Coset u k.val → Bool) i = _
      cases probeBits x k <;> simp

abbrev Row (u : ℕ) := Probes u × Fin (u + 1)
abbrev Copies (u : ℕ) := Row u × DoubleControlledAddition.Controls

def rowConstant {u : ℕ} (j : ℕ) (r : Row u) : ZMod (2 ^ (r.1.val + 1)) :=
  Fin.cases (-(j : ZMod _)) (fun _ => 1) r.2

def secondControl {u : ℕ} (r : Row u) : Wires u :=
  Fin.cases (probeWire r.1) (fun i => .inr (.inl i)) r.2

def copySource {u : ℕ} (r : Copies u) : Wires u :=
  Sum.elim (fun _ => probeWire r.1.1) (fun _ => secondControl r.1) r.2

abbrev RowRegister (u : ℕ) := Row u → Paper.Composition.Register

def ordinaryRegister {u : ℕ} (j : ℕ) (r : Row u) : Paper.Composition.Register :=
  ⟨DoubleControlledAddition.Work (toWord (r.1.val + 1) (rowConstant j r)), inferInstance, inferInstance⟩

abbrev RowWork {u : ℕ} (w : RowRegister u) (r : Row u) := (w r).Wire

abbrev RowWires {u : ℕ} (w : RowRegister u) (r : Row u) :=
  DoubleControlledAddition.Logical (r.1.val + 1) ⊕ RowWork w r

abbrev BankWork {u : ℕ} (w : RowRegister u) := (r : Row u) × RowWork w r
abbrev Scratch {u : ℕ} (w : RowRegister u) := Copies u ⊕ BankWork w
abbrev Physical {u : ℕ} (w : RowRegister u) := (Wires u ⊕ Copies u) ⊕ BankWork w

instance bankWorkDecEq {u : ℕ} (w : RowRegister u) : DecidableEq (BankWork w) := Classical.decEq _
instance bankWorkFinite {u : ℕ} (w : RowRegister u) : Fintype (BankWork w) := inferInstanceAs
  (Fintype (Sigma (fun r : Row u => RowWork w r)))

def placeWire {u : ℕ} {w : RowRegister u} : ((r : Row u) × RowWires w r) → Physical w
  | ⟨r, .inl (.inl c)⟩ => .inl (.inr (r, c))
  | ⟨r, .inl (.inr i)⟩ => .inl (.inl (.inr (.inr ⟨r.1, (r.2, i)⟩)))
  | ⟨r, .inr a⟩ => .inr ⟨r, a⟩

private def readPlacement {u : ℕ} {w : RowRegister u} : Physical w → Option ((r : Row u) × RowWires w r)
  | .inl (.inr (r, c)) => some ⟨r, .inl (.inl c)⟩
  | .inl (.inl (.inr (.inr ⟨k, (r, i)⟩))) => some ⟨(k, r), .inl (.inr i)⟩
  | .inr ⟨r, a⟩ => some ⟨r, .inr a⟩
  | _ => none

theorem placeWire_injective {u : ℕ} {w : RowRegister u} : Function.Injective (placeWire (u := u) (w := w)) := by
  have decode (slot : (r : Row u) × RowWires w r) : readPlacement (placeWire slot) = some slot := by
    rcases slot with ⟨⟨k, r⟩, (c | a)⟩
    · cases c <;> rfl
    · rfl
  intro a b eq
  exact Option.some.inj ((decode a).symm.trans ((congrArg readPlacement eq).trans (decode b)))

def placement {u : ℕ} (w : RowRegister u) : ((r : Row u) × RowWires w r) ↪ Physical w :=
  ⟨placeWire, placeWire_injective⟩

/-- Both controls of the offset row receive the probe bit. Every other
row receives the probe bit and its own input bit. -/
theorem enabled_shift {u : ℕ} (j : ℕ) (r : Row u) (x : Wires u → Bool) :
    (if x (probeWire r.1) && x (secondControl r) then rowConstant j r else 0) =
    if probeBits x r.1 then shifts r.1.val j (dataBits x) r.2 else 0 := by
  rcases r with ⟨k, i⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · cases h : probeBits x k <;> simp [rowConstant, secondControl, shifts, probeWire, probeBits] at h ⊢ <;> simp [h]
  · cases h : probeBits x k <;> cases hx : dataBits x i <;>
      simp [rowConstant, secondControl, shifts, probeWire, probeBits, dataBits] at h hx ⊢ <;> simp [h, hx]

def rowValue {u : ℕ} (x : Wires u → Bool) (r : Row u) : ZMod (2 ^ (r.1.val + 1)) :=
  SumCoset.words (u + 1) (r.1.val + 1) (resourceBits x r.1) r.2

theorem rowValue_bits {u : ℕ} (x : Wires u → Bool) (r : Row u) (i : Fin (r.1.val + 1)) :
    binary (r.1.val + 1) (rowValue x r) i = resourceBits x r.1 (r.2, i) := by
  change binary _ ((binary _).symm (fun l => resourceBits x r.1 (r.2, l))) i = _
  rw [Equiv.apply_symm_apply]

theorem rowValue_translate {u : ℕ} (j : ℕ) (x : Wires u → Bool) (r : Row u) :
    rowValue (translate j x) r =
      rowValue x r + (if x (probeWire r.1) && x (secondControl r) then rowConstant j r else 0) := by
  rw [enabled_shift]
  unfold rowValue
  rw [translated_resource]
  cases h : probeBits x r.1 <;>
    simp [SumCoset.shift, Equiv.addRight]

def rowLogical {u : ℕ} (x : Wires u → Bool) (r : Row u) :
    DoubleControlledAddition.Logical (r.1.val + 1) → Bool :=
  Sum.elim (fun c => x (copySource (r, c))) (fun i => resourceBits x r.1 (r.2, i))

/-- The local inverse word action reads the pre-translation row, with
both copied controls unchanged. -/
theorem row_action {u : ℕ} (j : ℕ) (x : Wires u → Bool) (r : Row u) :
    DoubleControlledAddition.action (toWord (r.1.val + 1) (rowConstant j r))
      (rowLogical (translate j x) r) = rowLogical x r := by
  let a := x (probeWire r.1)
  let b := x (secondControl r)
  have form (v : Wires u → Bool) :
      rowLogical v r = Sum.elim (Sum.elim (fun _ => v (probeWire r.1))
        (fun _ => v (secondControl r))) (fun i => (toWord _ (rowValue v r)).getLsbD i.val) := by
    funext n
    rcases n with (q | q) | i
    · rfl
    · rfl
    · change resourceBits v r.1 (r.2, i) = (toWord _ (rowValue v r)).getLsbD i.val
      rw [toWord_bits, rowValue_bits]
  have readA : translate j x (probeWire r.1) = a := rfl
  have readB : translate j x (secondControl r) = x (secondControl r) := by
    obtain ⟨k, i⟩ := r
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  change translate j x (secondControl r) = b at readB
  rw [form (translate j x), readA, readB, DoubleControlledAddition.action_word, form x]
  have hword :
      toWord (r.1.val + 1) (rowValue (translate j x) r) +
        (if a && b then -(toWord (r.1.val + 1) (rowConstant j r)) else 0#(r.1.val + 1)) =
      toWord (r.1.val + 1) (rowValue x r) := by
    rw [rowValue_translate, toWord_add]
    change toWord _ (rowValue x r) + toWord _
      (if a && b then rowConstant j r else 0) + _ = _
    cases a && b <;> simp [toWord_zero]
  rw [hword]

def enumerated (u : ℕ) : List (Row u) := Finset.univ.toList
private theorem enum_nodup (u : ℕ) : (enumerated u).Nodup := Finset.nodup_toList _

private theorem indexed {I : Type} (V : I → Type) (is : List I) (i : I) (v : V i)
    (mem : i ∈ is) : ∃ q : FamilyPreparation.Bundle V is, FamilyPreparation.index V is q = ⟨i, v⟩ := by
  induction is with
  | nil => simp at mem
  | cons j is ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · subst j
      exact ⟨.inl v, rfl⟩
    · obtain ⟨q, hq⟩ := ih tail
      exact ⟨.inr q, hq⟩

private theorem occupied {u : ℕ} {w : RowRegister u} (r : Row u) (qWire : RowWires w r) :
    placeWire ⟨r, qWire⟩ ∈ Set.range
      (FamilyPreparation.embedding (RowWires w) (placement w) (enumerated u) (enum_nodup u)) := by
  obtain ⟨q, hq⟩ := indexed (RowWires w) (enumerated u) r qWire (by simp [enumerated])
  exact ⟨q, congrArg (placement w) hq⟩

private def src {u : ℕ} : Copies u → Option (Wires u) := some ∘ copySource

private def copyProgram {u : ℕ} (w : RowRegister u) : Program (Physical w) :=
  parallel [Scatter.layer (src (u := u))] ([] : Program (BankWork w))

private def loaded {u : ℕ} {w : RowRegister u} (x : Wires u → Bool) : Physical w → Bool :=
  Sum.elim (Sum.elim x (x ∘ copySource)) (fun _ => false)

private theorem copy_basis {u : ℕ} {w : RowRegister u} (x : Wires u → Bool) :
    run (copyProgram w) (NativeBank.basis
      (Sum.elim (PlacedReversibleRows.zeroExtend x) (fun _ => false))) =
      NativeBank.basis (loaded (w := w) x) := by
  rw [NativeBank.tensor_basis, copyProgram, parallel_run, run_nil]
  have h : run [Scatter.layer (src (u := u))] (NativeBank.basis (PlacedReversibleRows.zeroExtend x)) =
      NativeBank.basis (Sum.elim x (x ∘ copySource)) := by
    funext v
    rw [run_singleton, Scatter.layer_act]
    have correct : Scatter.copyWord src (Sum.elim x (x ∘ copySource)) = PlacedReversibleRows.zeroExtend x := by
      funext l
      cases l <;> simp [src, Scatter.copyWord, PlacedReversibleRows.zeroExtend]
    have eq : Scatter.copyWord src v = PlacedReversibleRows.zeroExtend x ↔ v = Sum.elim x (x ∘ copySource) := by
      constructor
      · intro e
        rw [← correct] at e
        have hh := congrArg (Scatter.copyWord src) e
        simpa only [Scatter.copy_twice] using hh
      · rintro rfl
        exact correct
    classical
    simp [NativeBank.basis, eq]
  rw [h, ← NativeBank.tensor_basis]
  rfl

private theorem erase_basis {u : ℕ} {w : RowRegister u} (x : Wires u → Bool) :
    run (copyProgram w) (NativeBank.basis (loaded (w := w) x)) =
      NativeBank.basis (Sum.elim (PlacedReversibleRows.zeroExtend x) (fun _ => false)) := by
  change run (copyProgram w) (NativeBank.basis
    (Sum.elim (Sum.elim x (x ∘ copySource)) (fun _ => false))) = _
  rw [NativeBank.tensor_basis, copyProgram, parallel_run, run_nil]
  have h : run [Scatter.layer (src (u := u))] (NativeBank.basis (Sum.elim x (x ∘ copySource))) =
      NativeBank.basis (PlacedReversibleRows.zeroExtend x) := by
    funext v
    rw [run_singleton, Scatter.layer_act]
    have correct : Scatter.copyWord src (PlacedReversibleRows.zeroExtend x) = Sum.elim x (x ∘ copySource) := by
      funext l
      cases l <;> simp [src, Scatter.copyWord, PlacedReversibleRows.zeroExtend]
    have eq : Scatter.copyWord src v = Sum.elim x (x ∘ copySource) ↔
        v = PlacedReversibleRows.zeroExtend x := by
      constructor
      · intro e
        rw [← correct] at e
        have hh := congrArg (Scatter.copyWord src) e
        simpa only [Scatter.copy_twice] using hh
      · rintro rfl
        exact correct
    classical
    simp [NativeBank.basis, eq]
  rw [h, ← NativeBank.tensor_basis]

private theorem copySource_translate {u : ℕ} (j : ℕ) (x : Wires u → Bool) (r : Copies u) :
    translate j x (copySource r) = x (copySource r) := by
  obtain ⟨⟨k, i⟩, c⟩ := r
  cases c with
  | inl c => rfl
  | inr c =>
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl

private theorem loaded_site {u : ℕ} {w : RowRegister u} (x : Wires u → Bool) (r : Row u) :
    (fun qWire => loaded (w := w) x (placeWire ⟨r, qWire⟩)) =
      PlacedReversibleRows.zeroExtend (A := RowWork w r) (rowLogical x r) := by
  funext w
  rcases w with (c | i) | a <;> rfl

private theorem placed_exact {u j : ℕ} {w : RowRegister u} (p : (r : Row u) → Program (RowWires w r))
    (phase : Row u → ℂ)
    (localExact : ∀ r ψ, run (p r) (cleanInput ψ) =
      phase r • cleanInput (ψ ∘ DoubleControlledAddition.action (toWord (r.1.val + 1) (rowConstant j r))))
    (x : Wires u → Bool) :
    run (FamilyPreparation.program (RowWires w) (placement w) (enumerated u) (enum_nodup u) p)
      (NativeBank.basis (loaded (w := w) x)) =
      ((enumerated u).map phase).prod • NativeBank.basis (loaded (w := w) (translate j x)) := by
  apply PlacedReversibleRows.run_basis_scaled
  · intro r
    change run (p r) (NativeBank.basis (fun qWire => loaded (w := w) x (placeWire ⟨r, qWire⟩))) =
      phase r • NativeBank.basis (fun qWire => loaded (w := w) (translate j x) (placeWire ⟨r, qWire⟩))
    rw [loaded_site x r, loaded_site (translate j x) r,
      ← PlacedReversibleRows.clean_basis, ← PlacedReversibleRows.clean_basis, localExact]
    apply congrArg (phase r • ·)
    apply congrArg cleanInput
    funext v
    let d := toWord (r.1.val + 1) (rowConstant j r)
    have e : DoubleControlledAddition.action d v = rowLogical x r ↔
        v = rowLogical (translate j x) r := by
      constructor
      · intro h
        apply (DoubleControlledAddition.action_inverse d).injective
        exact h.trans (row_action j x r).symm
      · rintro rfl
        exact row_action j x r
    classical
    simp only [Function.comp_apply, NativeBank.basis]
    dsimp only [d] at e
    by_cases h : v = rowLogical (translate j x) r <;> simp [h, e, row_action]

  · rintro ⟨v, unused⟩
    rcases v with (slot | c) | a
    · rcases slot with q | (i | ⟨k, r, i⟩)
      · cases q <;> rfl
      · rfl
      · exact (unused (occupied (u := u) (w := w) (k, r) (.inl (.inr i)))).elim
    · exact (copySource_translate j x c).symm
    · rfl

/-- Assemble clean arithmetic rows into a parallel controlled translation.
Each clock budget is local and the constant phase is independent of the data. -/
theorem translation_family {u j : ℕ} (w : RowRegister u) (p : (r : Row u) → Program (RowWires w r))
    (phase : Row u → ℂ) (D : ℕ) (dep : ∀ r, depth (p r) ≤ D)
    (norm : ∀ r, ‖phase r‖ = 1)
    (localExact : ∀ r ψ, run (p r) (cleanInput ψ) = phase r •
      cleanInput (ψ ∘ DoubleControlledAddition.action (toWord (r.1.val + 1) (rowConstant j r)))) :
    ∃ q : Program (Wires u ⊕ Scratch w),
      depth q ≤ D + 2 ∧ ‖((enumerated u).map phase).prod‖ = 1 ∧
      ∀ ψ : Ket (Wires u), run q (cleanInput ψ) =
        ((enumerated u).map phase).prod • cleanInput (ψ ∘ translateBack j) := by
  let family := FamilyPreparation.program (RowWires w) (placement w) (enumerated u) (enum_nodup u) p
  let copy := copyProgram w
  let raw := copy ++ family ++ copy
  let e := Equiv.sumAssoc (Wires u) (Copies u) (BankWork w)
  let out := raw.map (Layer.rename e.toEmbedding)
  let z := ((enumerated u).map phase).prod
  have normZ : ‖z‖ = 1 := by
    change ‖((enumerated u).map phase).prod‖ = 1
    generalize enumerated u = ls
    induction ls with
    | nil => simp
    | cons r ls ih => simp [norm, ih]
  refine ⟨out, ?_, normZ, fun ψ => ?_⟩
  · have dc : depth copy = 1 := rfl
    have df : depth family ≤ D := FamilyPreparation.program_depth _ _ _ _ _ _ (fun r _ => dep r)
    simp only [out, raw, depth, List.length_map, List.length_append] at dc df ⊢
    omega
  apply PlacedReversibleRows.of_basis_scaled out (translation j) z _ ψ
  intro x
  have start (v : Wires u → Bool) : cleanInput (A := Scratch w) (NativeBank.basis v) =
      relabel e (NativeBank.basis
        (Sum.elim (PlacedReversibleRows.zeroExtend (A := Copies u) v)
          (fun _ : BankWork w => false))) := by
    change cleanInput (NativeBank.basis v) =
      relabel e (NativeBank.basis (PlacedReversibleRows.zeroExtend (A := BankWork w)
        (PlacedReversibleRows.zeroExtend (A := Copies u) v)))
    rw [← PlacedReversibleRows.clean_basis (A := BankWork w),
      ← PlacedReversibleRows.clean_basis (A := Copies u), nested_input]
  dsimp only [out]
  rw [start x, start ((translation j) x), rename_run]
  change relabel e (run raw _) = relabel e (z • _)
  apply congrArg (relabel e)
  simp only [raw, run_append, copy]
  rw [copy_basis, placed_exact p phase localExact, ← linearRun_apply, map_smul,
    linearRun_apply, erase_basis]
  rfl

theorem translation_program_bounded (u j : ℕ) :
    ∃ (a : Paper.Composition.Register) (p : Program (Wires u ⊕ a.Wire)),
      depth p ≤ rowDepth (Nat.clog 2 (u + 1)) + 2 ∧
      ∀ ψ : Ket (Wires u), run p (cleanInput ψ) = cleanInput (ψ ∘ translateBack j) := by
  have localCircuit (r : Row u) := DoubleControlledAddition.inplace
    (toWord (r.1.val + 1) (rowConstant j r))
  choose p hp using localCircuit
  let w := ordinaryRegister (u := u) j
  let a : Paper.Composition.Register := ⟨Scratch w, inferInstance, inferInstance⟩
  -- A phase-one family has the same exact action on the entire clean input space.
  have aux (r : Row u) : depth (p r) ≤ rowDepth (Nat.clog 2 (u + 1)) :=
    (hp r).1.trans (rowDepth_mono (Nat.succ_le_of_lt r.1.isLt))
  obtain ⟨q, dq, _, h⟩ := translation_family (u := u) (j := j) w p (fun _ => 1)
    _ aux (fun _ => norm_one) (fun r ψ => by rw [one_smul]; exact (hp r).2.2 ψ)
  have scalar : ((enumerated u).map (fun _ => (1 : ℂ))).prod = 1 := by
    generalize enumerated u = ls
    induction ls <;> simp_all
  refine ⟨a, q, dq, fun ψ => ?_⟩
  simpa only [scalar, one_smul] using h ψ

/-- The controlled translations use two native scatter layers around a
parallel family of individually clean arithmetic circuits. -/
theorem translation_program (u j : ℕ) :
    ∃ (a : Paper.Composition.Register) (p : Program (Wires u ⊕ a.Wire)),
      ∀ ψ : Ket (Wires u), run p (cleanInput ψ) = cleanInput (ψ ∘ translateBack j) := by
  obtain ⟨a, p, _, h⟩ := translation_program_bounded u j
  exact ⟨a, p, h⟩

/-- The exact online Hamming-weight test on arbitrary input kets and
supplied signed sum cosets, with all probes and scratch restored. -/
theorem online_weight_test {u j : ℕ} (hj : j ≤ u) :
    ∃ (a : Paper.Composition.Register) (p : Program (Wires u ⊕ a.Wire)),
      ∀ ψ : Ket (Data u), run p (cleanInput (input ψ)) =
        cleanInput (input (weightXor j ψ)) := by
  obtain ⟨a, p, shift⟩ := translation_program u j
  obtain ⟨b, q, _, h⟩ := test_from_translation hj a p shift
  exact ⟨a.sum b, q, h⟩

/-- Bound the full logical resource register, copies, and placed scratch
when every local work register has cardinality at most `S`. -/
def familyWidth (u S : ℕ) : ℕ :=
  let K := Nat.clog 2 (u + 1)
  (K + 1 + u) + K * (u + 1) * (K + 2 + S)

theorem family_width {u S : ℕ} (w : RowRegister u)
    (bound : ∀ r, Fintype.card (w r).Wire ≤ S) :
    Fintype.card (Wires u ⊕ Scratch w) ≤ familyWidth u S := by
  let K := Nat.clog 2 (u + 1)
  have resources : Fintype.card (Resources u) ≤ K * ((u + 1) * K) := by
    change Fintype.card (Sigma (fun k : Probes u => Coset u k.val)) ≤ _
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : Probes u, (u + 1) * K := by
        apply Finset.sum_le_sum
        intro k _
        simp only [Coset, Fintype.card_prod, Fintype.card_fin]
        exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt k.isLt)
      _ = _ := by simp [K, Probes]
  have work : Fintype.card (BankWork w) ≤ K * (u + 1) * S := by
    change Fintype.card (Sigma (fun r : Row u => (w r).Wire)) ≤ _
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : Row u, S := Finset.sum_le_sum (fun r _ => bound r)
      _ = _ := by simp [K, Row, Probes, Nat.mul_comm]
  simp only [Wires, Readout, Scratch, Copies, Row, DoubleControlledAddition.Controls,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  change K + 1 + (u + Fintype.card (Resources u)) +
    (K * (u + 1) * (1 + 1) + Fintype.card (BankWork w)) ≤ familyWidth u S
  unfold familyWidth
  calc
    _ ≤ K + 1 + (u + K * ((u + 1) * K)) +
        (K * (u + 1) * (1 + 1) + K * (u + 1) * S) := by gcongr
    _ = _ := by
      change _ = K + 1 + u + K * (u + 1) * (K + 2 + S)
      ring

/-- Compile each arithmetic row before the two native control scatters.
The resulting depth bound is independent of the number of rows. -/
theorem translation_constant_depth (u j : ℕ) :
    ∃ (a : Paper.Composition.Register) (p : Program (Wires u ⊕ a.Wire)),
      Clean p (fun ψ => ψ ∘ translateBack j) ∧ depth p ≤ Manuscript.depthBound + 2 ∧
      Fintype.card (Wires u ⊕ a.Wire) ≤ familyWidth u (compiledRowWidth (Nat.clog 2 (u + 1))) := by
  have localCircuit (r : Row u) := DoubleControlledAddition.inplace_constant_depth
    (toWord (r.1.val + 1) (rowConstant j r))
  choose a p hp using localCircuit
  have ph (r : Row u) := (hp r).1
  choose z nz ez using ph
  obtain ⟨q, dq, nq, eq⟩ := translation_family (u := u) (j := j) a p z
    Manuscript.depthBound (fun r => (hp r).2.1) nz ez
  let reg : Paper.Composition.Register := ⟨Scratch a, inferInstance, inferInstance⟩
  refine ⟨reg, q, ⟨_, nq, eq⟩, dq, ?_⟩
  apply family_width a
  intro r
  have h := (hp r).2.2
  have full : Fintype.card (DoubleControlledAddition.Logical (r.1.val + 1) ⊕ (a r).Wire) ≤
      compiledRowWidth (r.1.val + 1) := h
  rw [Fintype.card_sum] at full
  exact (Nat.le_add_left _ _).trans (full.trans (compiledRowWidth_mono (Nat.succ_le_of_lt r.1.isLt)))

/-- The width bound for the local all-zero readout after compression. -/
def compiledReadoutWidth (K : ℕ) : ℕ :=
  Manuscript.Assembly.ordinaryPolynomial (3 * K + 1) (SmallArithmetic.depthBudget K) *
    2 ^ (Manuscript.Assembly.ordinaryExponent * (SmallArithmetic.depthBudget K + 1)^2)

/-- Supplied-coset weight equality at a uniform constant native depth.
The probe-bank phase cancels exactly. The readout contributes only a
common unit phase independent of the input and target amplitudes. -/
theorem online_weight_test_constant_depth {u j : ℕ} (hj : j ≤ u) :
    ∃ (a : Paper.Composition.Register) (p : Program (Wires u ⊕ a.Wire)) (z : ℂ),
      ‖z‖ = 1 ∧ depth p ≤ 6 * Manuscript.depthBound + 20 ∧
      Fintype.card (Wires u ⊕ a.Wire) ≤
        familyWidth u (compiledRowWidth (Nat.clog 2 (u + 1))) + compiledReadoutWidth (Nat.clog 2 (u + 1)) ∧
      ∀ ψ : Ket (Data u), run p (cleanInput (input ψ)) =
        z • cleanInput (input (weightXor j ψ)) := by
  obtain ⟨a, p, ⟨zp, _, ep⟩, dp, wp⟩ := translation_constant_depth u j
  obtain ⟨c, dc, ec⟩ := compute_from_translation_scaled a p zp ep
  obtain ⟨b, r, ⟨zr, hr, er⟩, dr, wr⟩ := SmallArithmetic.all_zero_constant_depth (Nat.clog 2 (u + 1))
  obtain ⟨q, dq, eq⟩ := finish_with_readout hj a c zp ec b r zr
    (fun φ => by rw [clean_scale]; exact er φ)
  refine ⟨a.sum b, q, zr, hr, ?_, ?_, eq⟩
  · omega
  · simp only [Paper.Composition.Register.sum, Fintype.card_sum] at wp wr ⊢
    unfold compiledReadoutWidth
    omega

end

end DepthReduction.Exact.WeightProbe

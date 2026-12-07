module

public import DepthReduction.Uniform.TerminalMiddle
public import Mathlib.Data.List.Sort

/-! # The terminal middle on the canonical bank wire layout

The bank clock is a zip of the private monomial clocks. The right
bank receives a wire offset equal to the complete left private width,
independent of which gates are live in the clock.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMiddleBank

open Circuit CircuitCode TerminalMiddle TerminalOrigins

private def targetNumbers {n : ℕ} (ports : Finset (Fin n)) : List ℕ :=
  ((List.finRange n).filter (· ∈ ports)).map Fin.val

private theorem targetNumbers_mem {n : ℕ} (ports : Finset (Fin n)) (k : ℕ) :
    k ∈ targetNumbers ports ↔ ∃ j : Fin n, j ∈ ports ∧ j.val = k := by
  simp [targetNumbers, List.mem_map]

private theorem targetNumbers_pairwise {n : ℕ} (ports : Finset (Fin n)) :
    (targetNumbers ports).Pairwise (· < ·) := by
  have increasing : (List.finRange n).Pairwise (fun a b : Fin n => a.val < b.val) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb h
    simpa using h
  exact List.pairwise_map.mpr (increasing.filter _)

/-- Ordinal shifts preserve the canonical order of the fanout target
list as well as all one- and two-port fields. -/
theorem encode_rename_offset {w v : ℕ} (shift : ℕ) (e : Fin w ↪ Fin v)
    (ordinal : ∀ i, (e i).val = shift + i.val) (g : Gate (Fin w)) :
    GateCode.encode (g.rename e) = (GateCode.encode g).mapWires (shift + ·) := by
  cases g with
  | H q | S q | T q => simp [Gate.rename, GateCode.encode, GateCode.mapWires, ordinal]
  | cnot c t h => simp [Gate.rename, GateCode.encode, GateCode.mapWires, ordinal]
  | fanout c ports h =>
    change GateCode.fanout (e c).val (targetNumbers (ports.map e)) =
      GateCode.fanout (shift+c.val) ((targetNumbers ports).map (shift + ·))
    rw [ordinal c]
    congr 1
    let a := targetNumbers (ports.map e)
    let b := (targetNumbers ports).map (shift + ·)
    have ap : a.Pairwise (· < ·) := targetNumbers_pairwise _
    have bp : b.Pairwise (· < ·) := List.pairwise_map.mpr <|
      (targetNumbers_pairwise ports).imp (fun h => Nat.add_lt_add_left h shift)
    have same (n : ℕ) : n ∈ a ↔ n ∈ b := by
      change n ∈ targetNumbers (ports.map e) ↔ n ∈ (targetNumbers ports).map (shift + ·)
      rw [targetNumbers_mem, List.mem_map]
      constructor
      · rintro ⟨k,hk,rfl⟩
        obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hk
        exact ⟨i.val, (targetNumbers_mem ports _).mpr ⟨i,hi,rfl⟩, (ordinal i).symm⟩
      · rintro ⟨k,hk,rfl⟩
        obtain ⟨i,hi,rfl⟩ := (targetNumbers_mem ports _).mp hk
        exact ⟨e i, Finset.mem_map.mpr ⟨i,hi,rfl⟩, ordinal i⟩
    have perm := (List.perm_ext_iff_of_nodup (ap.imp (fun h => ne_of_lt h))
      (bp.imp (fun h => ne_of_lt h))).2 same
    exact perm.eq_of_sortedLE (List.sortedLE_iff_pairwise.mpr (ap.imp (fun h => h.le)))
      (List.sortedLE_iff_pairwise.mpr (bp.imp (fun h => h.le)))

private theorem rename_gate_comp {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f : A ↪ B) (g : B ↪ C) (x : Gate A) : (x.rename f).rename g = x.rename (f.trans g) := by
  cases x <;> simp [Gate.rename, Finset.map_map]

private theorem rename_program_comp {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f : A ↪ B) (g : B ↪ C) (p : Program A) :
    (p.map (Layer.rename f)).map (Layer.rename g) = p.map (Layer.rename (f.trans g)) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro l _
  simp only [Function.comp_apply, Layer.rename, Layer.mk.injEq, List.map_map]
  apply List.map_congr_left
  intro x _
  exact rename_gate_comp f g x

private theorem parallelLayer_encode_offset {w v total : ℕ} (e : Fin w ⊕ Fin v ↪ Fin total)
    (left : ∀ i, (e (.inl i)).val = i.val) (right : ∀ i, (e (.inr i)).val = w + i.val)
    (p : Layer (Fin w)) (q : Layer (Fin v)) :
    ((parallelLayer p q).rename e).gates.map GateCode.encode =
      p.gates.map GateCode.encode ++ q.gates.map (fun g => (GateCode.encode g).mapWires (w + ·)) := by
  simp only [parallelLayer, Layer.rename, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro g _
    simp only [Function.comp_apply, rename_gate_comp]
    have h := encode_rename_offset 0 (Function.Embedding.inl.trans e) (by simpa using left) g
    have zero (code : GateCode) : code.mapWires (0 + ·) = code := by
      cases code <;> simp [GateCode.mapWires]
    rwa [zero] at h
  · apply List.map_congr_left
    intro g _
    simp only [Function.comp_apply, rename_gate_comp]
    exact encode_rename_offset w (Function.Embedding.inr.trans e) right g

/-- The validated parallel encoding has the exact same gate records as
the native zipped program, including the ordering within fanout fields. -/
theorem encode_parallel_offset {w v total : ℕ} (e : Fin w ⊕ Fin v ↪ Fin total)
    (size : total = w+v) (left : ∀ i, (e (.inl i)).val = i.val)
    (right : ∀ i, (e (.inr i)).val = w+i.val) (p : Program (Fin w)) (q : Program (Fin v)) :
    CircuitCode.encode ((Circuit.parallel p q).map (Layer.rename e)) =
      CircuitCode.parallelCode (CircuitCode.encode p) (CircuitCode.encode q) := by
  unfold CircuitCode.encode CircuitCode.parallelCode
  congr 1
  simp only [List.map_map, Function.comp_def]
  induction p generalizing q with
  | nil =>
    simp only [Circuit.parallel, List.map_nil, parallelRows, List.map_map]
    apply List.map_congr_left
    intro r _
    simpa only [Function.comp_apply, idle, List.map_nil, List.nil_append] using
      parallelLayer_encode_offset e left right idle r
  | cons l p ih =>
    cases q with
    | nil =>
      simp only [Circuit.parallel, List.map_cons, List.map_nil, parallelRows, List.map_map]
      congr 1
      · simpa only [idle, List.map_nil, List.append_nil] using parallelLayer_encode_offset e left right l idle
      · apply List.map_congr_left
        intro r _
        simpa only [Function.comp_apply, idle, List.map_nil, List.append_nil] using
          parallelLayer_encode_offset e left right r idle
    | cons r q =>
      simp only [Circuit.parallel, List.map_cons, parallelRows]
      exact congrArg₂ List.cons (parallelLayer_encode_offset e left right l r) (ih q)

private theorem rename_parallelLayer {A B C D : Type} [DecidableEq A] [DecidableEq B]
    [DecidableEq C] [DecidableEq D] (e : A ≃ C) (f : B ≃ D) (l : Layer A) (r : Layer B) :
    (parallelLayer l r).rename (Equiv.sumCongr e f).toEmbedding =
      parallelLayer (l.rename e.toEmbedding) (r.rename f.toEmbedding) := by
  simp only [parallelLayer, Layer.rename, Layer.mk.injEq, List.map_append, List.map_map]
  congr 1
  all_goals
    apply List.map_congr_left
    intro g _
    simp only [Function.comp_apply, rename_gate_comp]
    rfl

private theorem rename_parallel {A B C D : Type} [DecidableEq A] [DecidableEq B]
    [DecidableEq C] [DecidableEq D] (e : A ≃ C) (f : B ≃ D) (p : Program A) (q : Program B) :
    (Circuit.parallel p q).map (Layer.rename (Equiv.sumCongr e f).toEmbedding) =
      Circuit.parallel (p.map (Layer.rename e.toEmbedding)) (q.map (Layer.rename f.toEmbedding)) := by
  have idleEq {X Y : Type} [DecidableEq X] [DecidableEq Y] (g : X ↪ Y) :
      (idle : Layer X).rename g = (idle : Layer Y) := rfl
  induction p generalizing q with
  | nil => simp [Circuit.parallel, List.map_map, Function.comp_def, rename_parallelLayer, idleEq]
  | cons l p ih =>
    cases q with
    | nil => simp [Circuit.parallel, List.map_map, Function.comp_def, rename_parallelLayer, idleEq]
    | cons r q => simp [Circuit.parallel, rename_parallelLayer, ih]

def numberedMiddle {α : Type} (bank : Bank.Poly α) : Program (Fin (bankSlots bank).length) :=
  (NativeBank.privateProgram bank).map (Layer.rename (bankNumbering bank).toEmbedding)

def middleBankCode {α : Type} (bank : Bank.Poly α) : CircuitCode :=
  CircuitCode.encode (numberedMiddle bank)

theorem numberedMiddle_cons {α : Type} (term : List α) (bank : Bank.Poly α) :
    numberedMiddle (term :: bank) =
      (Circuit.parallel (numberedMonomial term) (numberedMiddle bank)).map
        (Layer.rename (concatNumbering (monomialSlots term) (bankSlots bank)).toEmbedding) := by
  let e := Equiv.sumCongr (monomialNumbering term) (bankNumbering bank)
  let z := concatNumbering (monomialSlots term) (bankSlots bank)
  change (Circuit.parallel (NativeBank.localProgram term) (NativeBank.privateProgram bank)).map
    (Layer.rename (e.toEmbedding.trans z.toEmbedding)) = _
  rw [← rename_program_comp, rename_parallel]
  rfl

/-- The assembled middle has the exact zipped encoding on the canonical
postorder numbering shared with the terminal scatter origins. -/
theorem middleBankCode_cons {α : Type} (term : List α) (bank : Bank.Poly α) :
    middleBankCode (term :: bank) = CircuitCode.parallelCode (monomialCode term) (middleBankCode bank) := by
  unfold middleBankCode monomialCode
  rw [numberedMiddle_cons]
  exact encode_parallel_offset (concatNumbering (monomialSlots term) (bankSlots bank)).toEmbedding
    List.length_append (fun _ => rfl) (fun _ => rfl) _ _

def zipCodes : List CircuitCode → CircuitCode
  | [] => ⟨0, []⟩
  | code :: rest => CircuitCode.parallelCode code (zipCodes rest)

theorem middleBankCode_zip {α : Type} (bank : Bank.Poly α) :
    middleBankCode bank = zipCodes (bank.map monomialCode) := by
  induction bank with
  | nil => rfl
  | cons term bank ih => simp only [middleBankCode_cons, List.map_cons, zipCodes, ← ih]

/-- Located gate slots count only the gates present in the selected
clock row. After those of the first monomial, the remaining slots use
the suffix bank and shift by the first monomial's full private width. -/
theorem middleBankCode_slot_cons {α : Type} (term : List α) (bank : Bank.Poly α) (clock slot : ℕ) :
    (((middleBankCode (term::bank)).clocks[clock]?).getD [])[slot]? =
      let left := ((monomialCode term).clocks[clock]?).getD []
      let right := ((middleBankCode bank).clocks[clock]?).getD []
      if slot < left.length then left[slot]?
      else (right[slot-left.length]?).map (GateCode.mapWires ((monomialSlots term).length + ·)) := by
  rw [middleBankCode_cons, CircuitCode.parallelCode_slot]
  rfl

def termClockRow {α : Type} (term : List α) (clock : ℕ) : List GateCode :=
  ((monomialCode term).clocks[clock]?).getD []

def gateOffset {α : Type} (earlier : Bank.Poly α) (clock : ℕ) : ℕ :=
  (earlier.map (fun t => (termClockRow t clock).length)).sum

def wireOffset {α : Type} (earlier : Bank.Poly α) : ℕ :=
  (earlier.map (fun t => (monomialSlots t).length)).sum

/-- The middle clock's serialized gate count is the sum of the
individual template row lengths, including absent rows as zero. -/
theorem middleBankCode_row_count {α : Type} (bank : Bank.Poly α) (clock : ℕ) :
    (((middleBankCode bank).clocks[clock]?).getD []).length = gateOffset bank clock := by
  induction bank with
  | nil => cases clock <;> rfl
  | cons term bank ih =>
    have row := CircuitCode.parallelRows_lookup (monomialCode term).clocks
      ((middleBankCode bank).clocks.map (List.map (GateCode.mapWires ((monomialCode term).width + ·)))) clock
    rw [middleBankCode_cons]
    change ((CircuitCode.parallelRows _ _)[clock]?.getD []).length = _
    rw [row, List.length_append]
    change (termClockRow term clock).length + _ = (termClockRow term clock).length + gateOffset bank clock
    congr 1
    rw [List.getElem?_map]
    cases atClock : (middleBankCode bank).clocks[clock]? <;> simpa [atClock] using ih

theorem middleBankCode_bounds {α : Type} (bank : Bank.Poly α)
    (degree : ∀ term ∈ bank, (term : List α).length ≤ 12) :
    (middleBankCode bank).width ≤ 25*bank.length ∧
      (middleBankCode bank).clocks.length ≤ 49 ∧
      ∀ clock, gateOffset bank clock ≤ 25*bank.length := by
  induction bank with
  | nil => simp [middleBankCode, numberedMiddle, NativeBank.privateProgram, CircuitCode.encode,
      bankSlots,gateOffset]
  | cons term bank ih =>
    obtain ⟨width,depth,rows⟩ := monomialCode_bounds term (degree term (by simp))
    obtain ⟨widthRest,depthRest,rowsRest⟩ := ih (fun t ht => degree t (by simp [ht]))
    simp only [middleBankCode_cons, CircuitCode.parallelCode, CircuitCode.parallelRows_length,
      List.length_map, List.length_cons]
    refine ⟨by omega,max_le depth depthRest,fun clock => ?_⟩
    have front : (termClockRow term clock).length ≤ 25 := by
      unfold termClockRow
      cases atClock : (monomialCode term).clocks[clock]? with
      | none => simp
      | some row => exact rows row (List.mem_of_getElem? atClock)
    have tail := rowsRest clock
    change (termClockRow term clock).length + gateOffset bank clock ≤ 25*(bank.length+1)
    omega

private theorem mapWires_zero (g : GateCode) : g.mapWires (0 + ·) = g := by
  cases g <;> simp [GateCode.mapWires]

private theorem mapWires_add (g : GateCode) (u v : ℕ) :
    (g.mapWires (v + ·)).mapWires (u + ·) = g.mapWires ((u + v) + ·) := by
  cases g <;> simp [GateCode.mapWires, List.map_map, Function.comp_def, Nat.add_assoc]

/-- A local slot becomes a global slot by adding the number of gates
in the preceding monomial rows at this clock. Its ports are shifted by
the preceding private wire widths, which can differ from that count. -/
theorem middleBankCode_slot_route {α : Type} (earlier : Bank.Poly α) (term : List α)
    (suffix : Bank.Poly α) (clock slot : ℕ) (within : slot < (termClockRow term clock).length) :
    (((middleBankCode (earlier ++ term :: suffix)).clocks[clock]?).getD [])[gateOffset earlier clock + slot]? =
      ((termClockRow term clock)[slot]?).map (GateCode.mapWires (wireOffset earlier + ·)) := by
  induction earlier with
  | nil =>
    simp only [List.nil_append, gateOffset, wireOffset, List.map_nil, List.sum_nil, Nat.zero_add]
    rw [middleBankCode_slot_cons]
    have within' : slot < (((monomialCode term).clocks[clock]?).getD []).length := within
    rw [ite_eq_left within']
    change (termClockRow term clock)[slot]? = ((termClockRow term clock)[slot]?).map _
    cases atSlot : (termClockRow term clock)[slot]? with
    | none => rfl
    | some g => simpa only [Nat.zero_add, Option.map_some] using (congrArg some (mapWires_zero g)).symm
  | cons a earlier ih =>
    change (((middleBankCode (a :: (earlier ++ term :: suffix))).clocks[clock]?).getD
        [])[(termClockRow a clock).length + gateOffset earlier clock + slot]? =
      ((termClockRow term clock)[slot]?).map
        (GateCode.mapWires (((monomialSlots a).length + wireOffset earlier) + ·))
    rw [middleBankCode_slot_cons]
    have beyond : ¬ (termClockRow a clock).length + gateOffset earlier clock + slot <
        (((monomialCode a).clocks[clock]?).getD []).length := by
      change ¬ _ < (termClockRow a clock).length
      omega
    rw [ite_eq_right beyond]
    have index : (termClockRow a clock).length + gateOffset earlier clock + slot -
        (((monomialCode a).clocks[clock]?).getD []).length = gateOffset earlier clock + slot := by
      change _ - (termClockRow a clock).length = _
      omega
    rw [index, ih, Option.map_map]
    cases atSlot : (termClockRow term clock)[slot]? with
    | none => rfl
    | some g => exact congrArg some (mapWires_add g (monomialSlots a).length (wireOffset earlier))

end DepthReduction.Uniform.TerminalMiddleBank

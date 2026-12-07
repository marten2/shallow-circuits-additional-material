module

public import DepthReduction.Uniform.TerminalRouting
public import DepthReduction.Uniform.CircuitEncoding
public import DepthReduction.Uniform.TerminalOrigins

/-! # Native templates for the terminal-bank middle

The private middle uses literal values only at the scatter boundaries.
Here literal labels are erased while preserving native gates, their
clock placement, and the shape of the private wire layout.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMiddle

open Circuit

section Rename

variable {A B C D : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

private theorem rename_gate_comp (f : A ↪ B) (g : B ↪ C) (a : Gate A) :
    (a.rename f).rename g = a.rename (f.trans g) := by
  cases a <;> simp [Gate.rename, Finset.map_map]

private theorem rename_program_comp (f : A ↪ B) (g : B ↪ C) (p : Program A) :
    (p.map (Layer.rename f)).map (Layer.rename g) = p.map (Layer.rename (f.trans g)) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro l _
  simp only [Function.comp_apply, Layer.rename, Layer.mk.injEq, List.map_map]
  apply List.map_congr_left
  intro x _
  exact rename_gate_comp f g x

private theorem numbered_program_eq {n m : ℕ} (e : A ≃ B) (f : A ≃ Fin n) (g : B ≃ Fin m)
    (p : Program A) (q : Program B)
    (renames : p.map (Layer.rename e.toEmbedding) = q)
    (values : ∀ i, (g (e i)).val = (f i).val) :
    CircuitCode.encode (p.map (Layer.rename f.toEmbedding)) =
      CircuitCode.encode (q.map (Layer.rename g.toEmbedding)) := by
  have sizes : n = m := by simpa using Fintype.card_congr (f.symm.trans (e.trans g))
  subst m
  have comp : e.toEmbedding.trans g.toEmbedding = f.toEmbedding :=
    Function.Embedding.ext (fun i => Fin.ext (values i))
  rw [← renames, rename_program_comp, comp]

private theorem rename_parallelLayer (e : A ≃ C) (f : B ≃ D) (l : Layer A) (r : Layer B) :
    (parallelLayer l r).rename (Equiv.sumCongr e f).toEmbedding =
      parallelLayer (l.rename e.toEmbedding) (r.rename f.toEmbedding) := by
  simp only [parallelLayer, Layer.rename, Layer.mk.injEq, List.map_append, List.map_map]
  congr 1
  all_goals
    apply List.map_congr_left
    intro g _
    simp only [Function.comp_apply, rename_gate_comp]
    rfl

private theorem rename_idle (e : A ↪ B) : (idle : Layer A).rename e = (idle : Layer B) :=
  rfl

private theorem rename_parallel (e : A ≃ C) (f : B ≃ D) (p : Program A) (q : Program B) :
    (parallel p q).map (Layer.rename (Equiv.sumCongr e f).toEmbedding) =
      parallel (p.map (Layer.rename e.toEmbedding)) (q.map (Layer.rename f.toEmbedding)) := by
  induction p generalizing q with
  | nil => simp [parallel, List.map_map, Function.comp_def, rename_parallelLayer, rename_idle]
  | cons l p ih =>
    cases q with
    | nil =>
      simp [parallel, List.map_map, Function.comp_def, rename_parallelLayer, rename_idle]
    | cons r q => simp [parallel, rename_parallelLayer, ih]

private theorem rename_serial (e : A ↪ B) (gates : List (Gate A)) :
    (serial gates).map (Layer.rename e) = serial (gates.map (Gate.rename e)) := by
  simp only [serial, List.map_map]
  rfl

private theorem rename_cz (e : A ↪ B) (a b : A) (ab : a ≠ b) :
    (czLayers a b ab).map (Layer.rename e) = czLayers (e a) (e b) (e.injective.ne ab) := by
  rw [czLayers, rename_serial]
  rfl

private theorem map_layerGates_injective : Function.Injective (List.map (Layer.gates : Layer A → _)) := by
  apply List.map_injective_iff.mpr
  intro l r h
  cases l; cases r; cases h; rfl

private theorem ccz_clock_rows (a b c : A) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (cczLayers a b c ab ac bc).map Layer.gates = cczClocks a b c ab ac bc := by
  simp [cczLayers, List.map_map, Function.comp_def]

private theorem rename_ccz (e : A ↪ B) (a b c : A) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (cczLayers a b c ab ac bc).map (Layer.rename e) =
      cczLayers (e a) (e b) (e c) (e.injective.ne ab) (e.injective.ne ac) (e.injective.ne bc) := by
  apply map_layerGates_injective
  rw [ccz_clock_rows]
  have rows :
      ((cczLayers a b c ab ac bc).map (Layer.rename e)).map Layer.gates =
        ((cczLayers a b c ab ac bc).map Layer.gates).map (List.map (Gate.rename e)) := by
    simp only [List.map_map]
    rfl
  rw [rows, ccz_clock_rows]
  simp [cczClocks, Gate.rename, Finset.map_insert, Finset.map_singleton]

private theorem rename_toffoli (e : A ↪ B) (a b c : A) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (toffoliLayers a b c ab ac bc).map (Layer.rename e) =
      toffoliLayers (e a) (e b) (e c) (e.injective.ne ab) (e.injective.ne ac) (e.injective.ne bc) := by
  simp only [toffoliLayers, List.map_append, List.map_singleton, List.map_drop, rename_ccz]
  rfl

end Rename

namespace Tree

variable {α : Type*}

def erase : AndTree α → AndTree Unit
  | .leaf _ => .leaf ()
  | .node l r => .node (erase l) (erase r)

/-- Wire erasure preserves every subtree slot and each internal root. -/
def wireEquiv : (t : AndTree α) → t.Wires ≃ (erase t).Wires
  | .leaf _ => Equiv.refl _
  | .node l r => Equiv.sumCongr (Equiv.sumCongr (wireEquiv l) (wireEquiv r)) (Equiv.refl Unit)

theorem wireEquiv_root (t : AndTree α) : wireEquiv t t.root = (erase t).root := by
  cases t <;> rfl

theorem erase_insert (a : α) (t : AndTree α) : erase (AndTree.insert a t) =
    AndTree.insert () (erase t) := by
  induction t with
  | leaf _ => rfl
  | node l r hl hr => simp [AndTree.insert, erase, hr]

/-- All monomials of a given arity erase to the same balanced tree. -/
theorem erase_ofList (a : α) (t : List α) :
    erase (AndTree.ofList a t) = AndTree.ofList () (List.replicate t.length ()) := by
  induction t generalizing a with
  | nil => rfl
  | cons b t ih =>
    simp only [AndTree.ofList, erase_insert, ih, List.length_cons, List.replicate_succ]

private theorem rename_join (l r : AndTree α) :
    (AndTree.join l r).map (Layer.rename (wireEquiv (.node l r)).toEmbedding) =
      AndTree.join (erase l) (erase r) := by
  rw [AndTree.join, rename_toffoli, AndTree.join]
  congr 1
  · exact congrArg (fun w => Sum.inl (Sum.inl w)) (wireEquiv_root l)
  · exact congrArg (fun w => Sum.inl (Sum.inr w)) (wireEquiv_root r)

theorem rename_up (t : AndTree α) :
    t.up.map (Layer.rename (wireEquiv t).toEmbedding) = (erase t).up := by
  induction t with
  | leaf _ => rfl
  | node l r hl hr =>
    simp only [AndTree.up, List.map_append, erase]
    erw [rename_join]
    change (parallel (parallel l.up r.up) ([] : Program Unit)).map
        (Layer.rename (Equiv.sumCongr (Equiv.sumCongr (wireEquiv l) (wireEquiv r))
          (Equiv.refl Unit)).toEmbedding) ++ (erase l).join (erase r) = _
    rw [rename_parallel, rename_parallel, hl, hr]
    rfl

theorem rename_down (t : AndTree α) :
    t.down.map (Layer.rename (wireEquiv t).toEmbedding) = (erase t).down := by
  induction t with
  | leaf _ => rfl
  | node l r hl hr =>
    simp only [AndTree.down, List.map_append, erase]
    erw [rename_join]
    change (erase l).join (erase r) ++
      (parallel (parallel l.down r.down) ([] : Program Unit)).map
        (Layer.rename (Equiv.sumCongr (Equiv.sumCongr (wireEquiv l) (wireEquiv r))
          (Equiv.refl Unit)).toEmbedding) = _
    rw [rename_parallel, rename_parallel, hl, hr]
    rfl

theorem rename_sign (t : AndTree α) :
    t.sign.map (Layer.rename (wireEquiv t).toEmbedding) = (erase t).sign := by
  cases t with
  | leaf _ => rfl
  | node l r =>
    have cz :
        (czLayers (W := AndTree.Wires (.node l r)) (.inl (.inl l.root)) (.inl (.inr r.root)) (by simp)).map
          (Layer.rename (wireEquiv (.node l r)).toEmbedding) =
        czLayers (W := AndTree.Wires (.node (erase l) (erase r)))
          (.inl (.inl (erase l).root)) (.inl (.inr (erase r).root)) (by simp) := by
      rw [rename_cz]
      congr 1
      · exact congrArg (fun w => Sum.inl (Sum.inl w)) (wireEquiv_root l)
      · exact congrArg (fun w => Sum.inl (Sum.inr w)) (wireEquiv_root r)
    simp only [AndTree.sign, erase, List.map_append]
    erw [cz]
    change ((parallel (parallel l.up r.up) ([] : Program Unit)).map
      (Layer.rename (Equiv.sumCongr (Equiv.sumCongr (wireEquiv l) (wireEquiv r)) (Equiv.refl Unit)).toEmbedding)
      ++ _) ++ ((parallel (parallel l.down r.down) ([] : Program Unit)).map
      (Layer.rename (Equiv.sumCongr (Equiv.sumCongr (wireEquiv l) (wireEquiv r)) (Equiv.refl Unit)).toEmbedding)) = _
    simp only [rename_parallel, rename_up, rename_down, List.map_nil]

end Tree

namespace Triple

open AndTree
variable {α : Type*}

def erase (s : AndTree.Triple α) : AndTree.Triple Unit :=
  ⟨Tree.erase s.first, Tree.erase s.second, Tree.erase s.third⟩

def wireEquiv (s : AndTree.Triple α) : s.Wires ≃ (erase s).Wires :=
  Equiv.sumCongr (Equiv.sumCongr (Tree.wireEquiv s.first) (Tree.wireEquiv s.second))
    (Tree.wireEquiv s.third)

theorem erase_ofList (a b c : α) (t : List α) :
    erase (AndTree.Triple.ofList a b c t) = AndTree.Triple.ofList () () () (List.replicate t.length ()) := by
  simp [erase, AndTree.Triple.ofList, Tree.erase_ofList, List.take_replicate,
    List.drop_replicate, List.length_take, List.length_drop, Nat.sub_sub]

private theorem rootSign_rename (s : AndTree.Triple α) :
    s.rootSign.map (Layer.rename (wireEquiv s).toEmbedding) = (erase s).rootSign := by
  unfold AndTree.Triple.rootSign
  rw [rename_ccz]
  congr 1
  · exact congrArg (fun w => Sum.inl (Sum.inl w)) (Tree.wireEquiv_root s.first)
  · exact congrArg (fun w => Sum.inl (Sum.inr w)) (Tree.wireEquiv_root s.second)
  · exact congrArg (fun w => Sum.inr w) (Tree.wireEquiv_root s.third)

theorem rename_sign (s : AndTree.Triple α) :
    s.sign.map (Layer.rename (wireEquiv s).toEmbedding) = (erase s).sign := by
  simp only [AndTree.Triple.sign, List.map_append, rootSign_rename]
  change ((parallel (parallel s.first.up s.second.up) s.third.up).map
      (Layer.rename (Equiv.sumCongr (Equiv.sumCongr (Tree.wireEquiv s.first) (Tree.wireEquiv s.second))
        (Tree.wireEquiv s.third)).toEmbedding) ++ _) ++
    ((parallel (parallel s.first.down s.second.down) s.third.down).map
      (Layer.rename (Equiv.sumCongr (Equiv.sumCongr (Tree.wireEquiv s.first) (Tree.wireEquiv s.second))
        (Tree.wireEquiv s.third)).toEmbedding)) = _
  simp only [rename_parallel, Tree.rename_up, Tree.rename_down]
  rfl

end Triple

open NativeBank TerminalOrigins

private theorem treeSlots_erase_length {α : Type} (t : AndTree α) :
    (treeSlots (Tree.erase t)).length = (treeSlots t).length := by
  induction t with
  | leaf _ => rfl
  | node l r hl hr => simp [Tree.erase, treeSlots, hl, hr]

private theorem treeNumbering_erase_val {α : Type} (t : AndTree α) (i : t.Wires) :
    (treeNumbering (Tree.erase t) (Tree.wireEquiv t i)).val = (treeNumbering t i).val := by
  induction t with
  | leaf a => rfl
  | node l r hl hr =>
    rcases i with (i|i)|⟨⟩
    · exact hl i
    · change (treeSlots (Tree.erase l)).length +
          (treeNumbering (Tree.erase r) (Tree.wireEquiv r i)).val =
        (treeSlots l).length + (treeNumbering r i).val
      rw [treeSlots_erase_length, hr]
    · change (treeSlots (Tree.erase l) ++ treeSlots (Tree.erase r)).length + 0 =
        (treeSlots l ++ treeSlots r).length + 0
      simp [treeSlots_erase_length]

private theorem tripleNumbering_erase_val {α : Type} (s : AndTree.Triple α) (i : s.Wires) :
    (tripleNumbering (Triple.erase s) (Triple.wireEquiv s i)).val = (tripleNumbering s i).val := by
  rcases i with (i|i)|i
  · exact treeNumbering_erase_val _ i
  · change (treeSlots (Tree.erase s.first)).length +
        (treeNumbering (Tree.erase s.second) (Tree.wireEquiv s.second i)).val =
      (treeSlots s.first).length + (treeNumbering s.second i).val
    rw [treeSlots_erase_length, treeNumbering_erase_val]
  · change (treeSlots (Tree.erase s.first) ++ treeSlots (Tree.erase s.second)).length +
        (treeNumbering (Tree.erase s.third) (Tree.wireEquiv s.third i)).val =
      (treeSlots s.first ++ treeSlots s.second).length + (treeNumbering s.third i).val
    simp [treeSlots_erase_length, treeNumbering_erase_val]

def treeCode {α : Type} (t : AndTree α) : CircuitCode :=
  CircuitCode.encode (t.sign.map (Layer.rename (treeNumbering t).toEmbedding))

def tripleCode {α : Type} (t : AndTree.Triple α) : CircuitCode :=
  CircuitCode.encode (t.sign.map (Layer.rename (tripleNumbering t).toEmbedding))

theorem treeCode_erase {α : Type} (t : AndTree α) : treeCode t = treeCode (Tree.erase t) :=
  numbered_program_eq (Tree.wireEquiv t) _ _ _ _ (Tree.rename_sign t) (treeNumbering_erase_val t)

theorem tripleCode_erase {α : Type} (t : AndTree.Triple α) : tripleCode t = tripleCode (Triple.erase t) :=
  numbered_program_eq (Triple.wireEquiv t) _ _ _ _ (Triple.rename_sign t) (tripleNumbering_erase_val t)

def numberedMonomial {α : Type} (t : List α) : Program (Fin (monomialSlots t).length) :=
  (localProgram t).map (Layer.rename (monomialNumbering t).toEmbedding)

/-- Canonical code in the same postorder layout as the scatter origins. -/
def monomialCode {α : Type} (t : List α) : CircuitCode := CircuitCode.encode (numberedMonomial t)

theorem monomialCode_read {α : Type} (t : List α) :
    CircuitCode.read (monomialCode t).bits =
      some ⟨(monomialSlots t).length, numberedMonomial t⟩ :=
  CircuitCode.read_encode_bits _

private def chartCode {α : Type} {t : List α} (m : MonomialCircuit t)
    (c : OriginChart m.origin) : CircuitCode :=
  CircuitCode.encode (m.program.map (@Layer.rename _ _ m.wireEq _ c.number.toEmbedding))

private theorem chartCode_triple {α : Type} (a b c : α) (t : List α) (split : t = [] ∨ 6 ≤ t.length)
    (hi : t.length ≤ 9) :
    chartCode (MonomialCircuit.triple a b c t split hi) (tripleChart a b c t split hi) =
      tripleCode (AndTree.Triple.ofList a b c t) := rfl

private theorem chartCode_dite {α : Type} {t : List α} (p : Prop) [dec : Decidable p]
    (a : p → MonomialCircuit t) (b : ¬p → MonomialCircuit t)
    (ac : ∀ h, OriginChart (a h).origin) (bc : ∀ h, OriginChart (b h).origin) :
    chartCode (dite p a b) (chartDite p a b ac bc) =
      dite p (fun h => chartCode (a h) (ac h)) (fun h => chartCode (b h) (bc h)) := by
  cases dec <;> rfl

/-- The canonical middle gate records are determined by the arity.
Literal labels are used by the associated origin chart, not by the
middle program. -/
theorem monomialCode_arity {α : Type} (t : List α) :
    monomialCode t = monomialCode (List.replicate t.length ()) := by
  have bin (a : α) (t : List α) :
      treeCode (AndTree.ofList a t) = treeCode (AndTree.ofList () (List.replicate t.length ())) :=
    (treeCode_erase _).trans (congrArg treeCode (Tree.erase_ofList a t))
  have tri (a b c : α) (t : List α) :
      tripleCode (AndTree.Triple.ofList a b c t) =
        tripleCode (AndTree.Triple.ofList () () () (List.replicate t.length ())) :=
    (tripleCode_erase _).trans (congrArg tripleCode (Triple.erase_ofList a b c t))
  rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d,t⟩⟩⟩⟩
  · rfl
  · exact bin a []
  · exact bin a [b]
  · change chartCode (MonomialCircuit.triple a b c [] (.inl rfl) (Nat.zero_le 9))
        (tripleChart a b c [] (.inl rfl) (Nat.zero_le 9)) =
      chartCode (MonomialCircuit.triple () () () [] (.inl rfl) (Nat.zero_le 9))
        (tripleChart () () () [] (.inl rfl) (Nat.zero_le 9))
    rw [chartCode_triple, chartCode_triple]
    simpa only [List.length_nil, List.replicate_zero] using tri a b c []
  · change chartCode _ (monomialChart (a::b::c::d::t)) =
      chartCode _ (monomialChart (()::()::()::()::List.replicate t.length ()))
    simp only [monomialChart]
    erw [chartCode_dite, chartCode_dite]
    by_cases h : 6 ≤ (d::t).length ∧ (d::t).length ≤ 9
    · have h' : 6 ≤ (() :: List.replicate t.length ()).length ∧
          (() :: List.replicate t.length ()).length ≤ 9 := by
        simpa only [List.length_cons, List.length_replicate] using h
      rw [dite_eq_left h, dite_eq_left h']
      exact tri a b c (d :: t)
    · have h' : ¬(6 ≤ (() :: List.replicate t.length ()).length ∧
          (() :: List.replicate t.length ()).length ≤ 9) := by
        simpa only [List.length_cons, List.length_replicate] using h
      rw [dite_eq_right h, dite_eq_right h']
      exact bin a (b :: c :: d :: t)

/-- Fields of the padded, rectangular middle-gate chart. Absent rows
and gates have zero-valued fields, with a separate presence bit. -/
inductive MiddleField where
  | depth | width | rowSize | present | opcode | primary | targetCount
  | target (index : ℕ)

def targetPorts : GateCode → List ℕ
  | .cnot _ b => [b]
  | .fanout _ targets => targets
  | _ => []

def MiddleField.get (field : MiddleField) (code : CircuitCode) (clock slot : ℕ) : ℕ :=
  let row := code.clocks[clock]?.getD []
  match field with
  | .depth => code.clocks.length
  | .width => code.width
  | .rowSize => row.length
  | selected =>
    match row[slot]? with
    | none => 0
    | some gate =>
      match selected with
      | .present => 1
      | .opcode => SerializedScan.opcode gate
      | .primary => SerializedScan.primary gate
      | .targetCount => (targetPorts gate).length
      | .target index => (targetPorts gate)[index]?.getD 0
      | _ => 0

private def gateNumbers (g : GateCode) : List ℕ :=
  [SerializedScan.opcode g, SerializedScan.primary g, (targetPorts g).length] ++ targetPorts g

private def rowFits (row : List GateCode) : Bool :=
  decide (row.length ≤ 25) && row.all (fun g => (gateNumbers g).all (fun n => decide (n ≤ 25)))

/-- The entire finite chart fits in its advertised rectangle, including
the numeric opcode and port fields. This checks the concrete bounded
native templates, using ordinary kernel reduction. -/
private theorem boundedTemplate (d : Fin 13) :
    let code := monomialCode (List.replicate d.val ())
    code.width ≤ 25 ∧ code.clocks.length ≤ 49 ∧ code.clocks.all rowFits = true := by
  fin_cases d <;> decide

theorem monomialCode_bounds {α : Type} (t : List α) (degree : t.length ≤ 12) :
    (monomialCode t).width ≤ 25 ∧ (monomialCode t).clocks.length ≤ 49 ∧
      ∀ row ∈ (monomialCode t).clocks, row.length ≤ 25 := by
  have bk := boundedTemplate ⟨t.length, by omega⟩
  rw [monomialCode_arity t]
  exact ⟨bk.1, bk.2.1, fun row hr => by
    have ok := List.all_eq_true.mp bk.2.2 row hr
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1⟩

theorem field_le {α : Type} (field : MiddleField) (t : List α) (degree : t.length ≤ 12)
    (clock slot : ℕ) : field.get (monomialCode t) clock slot ≤ 49 := by
  rw [monomialCode_arity t]
  let code := monomialCode (List.replicate t.length ())
  change field.get code clock slot ≤ 49
  have bk := boundedTemplate ⟨t.length, by omega⟩
  have width : code.width ≤ 25 := bk.1
  have dep : code.clocks.length ≤ 49 := bk.2.1
  have rows : code.clocks.all rowFits = true := bk.2.2
  cases r : code.clocks[clock]? with
  | none => cases field <;> simp [MiddleField.get, r, width.trans (by decide : 25 ≤ 49), dep]
  | some row =>
    have memRow := List.mem_of_getElem? r
    have fits : rowFits row = true := List.all_eq_true.mp rows row memRow
    have check := Bool.and_eq_true_iff.mp fits
    have size : row.length ≤ 25 := of_decide_eq_true check.1
    cases g : row[slot]? with
    | none => cases field <;> simp [MiddleField.get, r, g, width.trans (by decide : 25 ≤ 49), dep,
        size.trans (by decide : 25 ≤ 49)]
    | some gate =>
      have fitsGate : (gateNumbers gate).all (fun n => decide (n ≤ 25)) = true :=
        List.all_eq_true.mp check.2 gate (List.mem_of_getElem? g)
      have number (n : ℕ) (h : n ∈ gateNumbers gate) : n ≤ 49 :=
        (of_decide_eq_true (List.all_eq_true.mp fitsGate n h)).trans (by decide : 25 ≤ 49)
      cases field with
      | depth => exact dep
      | width => exact width.trans (by decide)
      | rowSize => simpa [MiddleField.get, r] using size.trans (by decide : 25 ≤ 49)
      | present => simp [MiddleField.get, r, g]
      | opcode => simpa [MiddleField.get, r, g] using
          (number (SerializedScan.opcode gate) (by simp [gateNumbers]))
      | primary => simpa [MiddleField.get, r, g] using
          (number (SerializedScan.primary gate) (by simp [gateNumbers]))
      | targetCount => simpa [MiddleField.get, r, g] using
          (number (targetPorts gate).length (by simp [gateNumbers]))
      | target i =>
        cases h : (targetPorts gate)[i]? with
        | none => simp [MiddleField.get, r, g, h]
        | some n =>
          simpa [MiddleField.get, r, g, h] using (number n (by
              apply List.mem_append_right
              exact List.mem_of_getElem? h))

def selectSlot (field : MiddleField) (d c : ℕ) : Code 2 :=
  codeAt (.arith .mod .position (.const 25)) (List.ofFn fun s : Fin 25 =>
    .set 0 (.const (field.get (monomialCode (List.replicate d ())) c s.val)))

def selectClock (field : MiddleField) (d : ℕ) : Code 2 :=
  codeAt (.arith .div .position (.const 25))
    (List.ofFn fun c : Fin 49 => selectSlot field d c.val)

def middleCode (field : MiddleField) : Code 2 :=
  .seq (SerializedScan.unary 0 1)
    (codeAt (.reg 1) (List.ofFn fun a : Fin 13 => selectClock field a.val))

/-- One fixed counter program reads the arity on the input tape and a
packed clock-and-slot index. Only the thirteen fixed arities used by
the degree-twelve terminal depth bound appear in the program text. -/
def middleQuery (field : MiddleField) : Query := .counter ⟨1,11,middleCode field⟩

private theorem codeAt_ofFn_run {r cap n : ℕ} (input : Input) (pos : ℕ) (hc : 1 < cap)
    (s : Fin r → Fin cap) (expr : Expr r) (f : Fin n → Code r) (i : Fin n)
    (idx : (expr.eval (by omega : 0 < cap) input pos s).val = i.val) :
    (codeAt expr (List.ofFn f)).run (by omega : 0 < cap) input pos s =
      (f i).run (by omega : 0 < cap) input pos s := by
  let j : Fin (List.ofFn f).length := ⟨i.val, by simp⟩
  have pick : (List.ofFn f).get j = f i := by
    rw [List.get_ofFn]
    rfl
  rw [codeAt_run input pos hc s expr _ j idx, pick]

private theorem middleCode_run {cap : ℕ} (field : MiddleField) (input : Input) (s : Fin 2 → Fin cap)
    (term : List ℕ) (c : Fin 49) (j : Fin 25) (degree : term.length ≤ 12)
    (pre post : List Bool)
    (tape : input = Input.ofList (pre ++ CircuitCode.putList CircuitCode.putNat term ++ post))
    (fits : input.length < cap) (cap25 : 25 < cap) (posFits : c.val*25+j.val < cap)
    (start : (s 0).val = pre.length) :
    let pos := c.val*25+j.val
    ((middleCode field).run (by omega : 0 < cap) input pos s 0).val =
      field.get (monomialCode term) c.val j.val % cap := by
  let pos := c.val*25+j.val
  have hc : 1 < cap := by omega
  let a := (SerializedScan.unary 0 1).run (by omega : 0 < cap) input pos s
  have headTape : input = Input.ofList (pre ++ CircuitCode.putNat term.length ++
      (term.flatMap CircuitCode.putNat ++ post)) := by
    simpa only [CircuitCode.putList, List.append_assoc] using tape
  obtain ⟨_, arity, _⟩ := SerializedScan.unary_correct input pos hc s 0 1 (by decide)
    pre (term.flatMap CircuitCode.putNat ++ post) term.length headTape fits start
  let d : Fin 13 := ⟨term.length, by omega⟩
  have dEq : ((Expr.reg 1).eval (by omega : 0 < cap) input pos a).val = d.val := arity
  have cFit : c.val < cap := by omega
  have jFit : j.val < cap := j.isLt.trans cap25
  have posLt : pos < cap := posFits
  have div : pos / 25 = c.val := by
    dsimp only [pos]
    rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have mod : pos % 25 = j.val := by
    dsimp only [pos]
    rw [Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  have cEq :
      ((Expr.arith .div .position (.const 25)).eval (by omega : 0 < cap) input pos a).val = c.val := by
    simp only [Expr.eval, Arith.eval, Nat.mod_eq_of_lt posLt, Nat.mod_eq_of_lt cap25, div,
      Nat.mod_eq_of_lt cFit]
  have jEq :
      ((Expr.arith .mod .position (.const 25)).eval (by omega : 0 < cap) input pos a).val = j.val := by
    simp only [Expr.eval, Arith.eval, Nat.mod_eq_of_lt posLt, Nat.mod_eq_of_lt cap25, mod,
      Nat.mod_eq_of_lt jFit]
  change ((codeAt (.reg 1) (List.ofFn fun arity => selectClock field arity.val)).run
      (by omega : 0 < cap) input pos a 0).val = _
  rw [codeAt_ofFn_run input pos hc a (.reg 1) _ d dEq]
  unfold selectClock
  rw [codeAt_ofFn_run input pos hc a _ _ c cEq]
  unfold selectSlot
  rw [codeAt_ofFn_run input pos hc a _ _ j jEq]
  simp only [Code.run, Expr.eval, Function.update_self, d, ← monomialCode_arity term]

/-- Read one middle field with the cursor already positioned at a
monomial record on a larger read-only tape. The query returns the
field in register zero, which previously held the input cursor. -/
theorem middleCode_run_exact {cap : ℕ} (field : MiddleField) (input : Input) (s : Fin 2 → Fin cap)
    (term : List ℕ) (c : Fin 49) (j : Fin 25) (degree : term.length ≤ 12)
    (pre post : List Bool)
    (tape : input = Input.ofList (pre ++ CircuitCode.putList CircuitCode.putNat term ++ post))
    (fits : input.length < cap) (cap49 : 49 < cap) (posFits : c.val*25+j.val < cap)
    (start : (s 0).val = pre.length) :
    ((middleCode field).run (by omega : 0 < cap) input (c.val*25+j.val) s 0).val =
      field.get (monomialCode term) c.val j.val :=
  (middleCode_run field input s term c j degree pre post tape fits (by omega) posFits start).trans
    (Nat.mod_eq_of_lt ((field_le field term degree c.val j.val).trans_lt cap49))

theorem middleQuery_eval (field : MiddleField) (term : List ℕ)
    (c : Fin 49) (j : Fin 25) (degree : term.length ≤ 12) :
    (middleQuery field).eval (Input.ofList (CircuitCode.putList CircuitCode.putNat term))
      (c.val*25+j.val) = field.get (monomialCode term) c.val j.val := by
  let tape := CircuitCode.putList CircuitCode.putNat term
  let K := (tape.length+2)^12
  have atLeast : 2^11 ≤ (tape.length+2)^11 := Nat.pow_le_pow_left (by omega) 11
  have big : 2^12 ≤ K := Nat.pow_le_pow_left (by omega) 12
  have fits : tape.length < K := by
    dsimp only [K]
    rw [show 12 = 11+1 from rfl, Nat.pow_succ]
    have small : tape.length+2 ≤ (tape.length+2)^11 * (tape.length+2) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have posFits : c.val*25+j.val < K := by
    have := c.isLt
    have := j.isLt
    omega
  exact middleCode_run_exact field (Input.ofList tape) (cap := K)
    (fun _ => ⟨0, by omega⟩) term c j degree [] [] (by simp [tape]) fits (by omega) posFits rfl

/-- The syntax records only the ordinal values of the literal wires.
The selected gate is the field of the actual finite-wire monomial. -/
theorem middleQuery_finite (field : MiddleField) {n : ℕ} (term : List (Fin n))
    (c : Fin 49) (j : Fin 25) (degree : term.length ≤ 12) :
    (middleQuery field).eval (Input.ofList (CircuitCode.putList CircuitCode.putNat (term.map Fin.val)))
      (c.val*25+j.val) = field.get (monomialCode term) c.val j.val := by
  rw [middleQuery_eval _ _ _ _ (by simpa using degree)]
  rw [monomialCode_arity (term.map Fin.val), monomialCode_arity term, List.length_map]

theorem middleQuery_workspace (field : MiddleField) :
    ∃ C : ℕ, ∀ size, (middleQuery field).workspaceBits size ≤ C * Nat.clog 2 (size+2) :=
  ⟨_, (middleQuery field).workspaceBits_le⟩

end DepthReduction.Uniform.TerminalMiddle

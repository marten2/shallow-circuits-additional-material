module

public import DepthReduction.Efficient.FactoryRowsCleanup
public import DepthReduction.Efficient.FactoryRowsCoded

/-! # Physical write pointers of the coded row factory -/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.Rows

open Circuit FamilyPreparation

variable {X : Type}

/-- The pointer belonging to the row at this position in the list. -/
def pointer : (ws : Polys X) → Fin ws.length → WriteBank ws
  | [], j => j.elim0
  | _ :: ws, j => Fin.cases (.inl (.inl ())) (fun i => .inr (pointer ws i)) j

def pointerIndex : (ws : Polys X) → WriteBank ws → Option (Fin ws.length)
  | [], w => nomatch w
  | _ :: _, .inl (.inl _) => some 0
  | _ :: _, .inl (.inr _) => none
  | _ :: ws, .inr w => (pointerIndex ws w).map Fin.succ

theorem pointer_index (ws : Polys X) (j : Fin ws.length) :
    pointerIndex ws (pointer ws j) = some j := by
  induction ws with
  | nil => exact j.elim0
  | cons ts ws ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · rfl
    · change (pointerIndex ws (pointer ws i)).map Fin.succ = _
      rw [ih]
      rfl

theorem index_pointer (ws : Polys X) (w : WriteBank ws) (i : Fin ws.length)
    (h : pointerIndex ws w = some i) : pointer ws i = w := by
  induction ws with
  | nil => exact nomatch w
  | cons ts ws ih =>
    rcases w with (u | w)|w
    · obtain rfl : 0 = i := Option.some.inj h
      cases u
      rfl
    · change none = some i at h
      cases h
    · change (pointerIndex ws w).map Fin.succ = some i at h
      obtain ⟨j,hj,he⟩ := Option.map_eq_some_iff.mp h
      subst i
      change Sum.inr (pointer ws j) = Sum.inr w
      rw [ih w j hj]

def writeAddress (ps ws : Polys X) (j : Fin ws.length) : WriteBank (ps ++ ws) :=
  match ps with
  | [] => pointer ws j
  | _ :: ps => .inr (writeAddress ps ws j)

def writeIndex : (ps ws : Polys X) → WriteBank (ps ++ ws) → Option (Fin ws.length)
  | [], ws, w => pointerIndex ws w
  | _ :: _ps, _ws, .inl _ => none
  | _ :: ps, ws, .inr w => writeIndex ps ws w

theorem write_index (ps ws : Polys X) (i : Fin ws.length) :
    writeIndex ps ws (writeAddress ps ws i) = some i := by
  induction ps with
  | nil => exact pointer_index ws i
  | cons ts ps ih => exact ih

theorem write_address (ps ws : Polys X) (w : WriteBank (ps ++ ws)) (i : Fin ws.length)
    (h : writeIndex ps ws w = some i) : writeAddress ps ws i = w := by
  induction ps with
  | nil => exact index_pointer ws w i h
  | cons ts ps ih =>
    cases w with
    | inl w =>
      change none = some i at h
      cases h
    | inr w => exact congrArg Sum.inr (ih w h)

theorem write_bits_index (x : X → Bool) (ps ws : Polys X) (w : WriteBank (ps ++ ws)) :
    writeBits x ps ws w = ((writeIndex ps ws w).map (fun j => value x (ws.get j))).getD false := by
  induction ps with
  | nil =>
    induction ws with
    | nil => exact nomatch w
    | cons ts ws ih =>
      rcases w with (u|u)|w
      · rfl
      · rfl
      · change writeBits x [] ws w =
          (((pointerIndex ws w).map Fin.succ).map (fun j => value x ((ts::ws).get j))).getD false
        rw [ih w]
        change ((pointerIndex ws w).map (fun j => value x (ws.get j))).getD false = _
        cases pointerIndex ws w <;> rfl
  | cons ts ps ih =>
    cases w with
    | inl w => rfl
    | inr w => exact ih w

namespace CodedPlacement

open CodeSeed

abbrev Seed (k : ℕ) := ControlledWire k
abbrev Site (k : ℕ) := ControlledColumn k
abbrev FactoryWork (k : ℕ) := Rows.Work (Rows.codedPhases k) (Rows.codedWrites k)

noncomputable def columnList (k : ℕ) : List (Site k) := Finset.univ.toList

theorem writes_length (k : ℕ) : (Rows.codedWrites k).length = (columnList k).length := by
  simp [Rows.codedWrites, Rows.codedWritePolys, columnList]

noncomputable def columnOrder (k : ℕ) : Fin (Rows.codedWrites k).length ≃ Site k :=
  (finCongr (writes_length k)).trans <| Equiv.ofBijective (columnList k).get <| by
    constructor
    · exact (Finset.nodup_toList _).injective_get
    · intro a
      exact List.mem_iff_get.mp (by simp [columnList] : a ∈ columnList k)

private theorem get_map_map {A B C : Type} (xs : List A) (f : A → B) (g : B → C)
    (i : Fin ((xs.map f).map g).length) :
    ((xs.map f).map g).get i = g (f (xs.get ⟨i.val, by simpa only [List.length_map] using i.isLt⟩)) := by
  simp only [List.get_eq_getElem, List.getElem_map]

theorem write_get (k : ℕ) (i : Fin (Rows.codedWrites k).length) :
    (Rows.codedWrites k).get i = ofPoly (controlledEncodeRows k (columnOrder k i)) := by
  exact get_map_map (columnList k) (controlledEncodeRows k) ofPoly i

noncomputable def address (k : ℕ) : Site k ↪ FactoryWork k where
  toFun i := .inr (writeAddress (codedPhases k) (codedWrites k) ((columnOrder k).symm i))
  inj' := by
    intro i j he
    apply (columnOrder k).symm.injective
    exact Option.some.inj <| by
      have h := congrArg (writeIndex (codedPhases k) (codedWrites k)) (Sum.inr.inj he)
      simpa only [write_index] using h

abbrev Scratch (k : ℕ) := {w : FactoryWork k // w ∉ Set.range (address k)}

noncomputable def layout (k : ℕ) : Site k ⊕ Scratch k ≃ FactoryWork k :=
  (Equiv.sumCongr (Equiv.ofInjective (address k) (address k).injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range (address k)))

noncomputable def unbiased (k : ℕ) (x : Seed k → Bool) (i : Site k) : Bool :=
  value x (ofPoly (controlledEncodeRows k i))

noncomputable def columnBias (k : ℕ) (i : Site k) : Bool := bias (controlledEncodeRows k i)

theorem write_word (k : ℕ) (x : Seed k → Bool) :
    (Sum.elim (fun _ => false) (writeBits x (codedPhases k) (codedWrites k))) ∘ layout k =
      Sum.elim (unbiased k x) (fun _ => false) := by
  funext q
  cases q with
  | inl i =>
    change writeBits x (codedPhases k) (codedWrites k)
      (writeAddress (codedPhases k) (codedWrites k) ((columnOrder k).symm i)) = _
    rw [write_bits_index, write_index]
    change value x ((codedWrites k).get ((columnOrder k).symm i)) = unbiased k x i
    rw [write_get, Equiv.apply_symm_apply, unbiased]
  | inr w =>
    change (Sum.elim (fun _ => false) (writeBits x (codedPhases k) (codedWrites k))) w.val = false
    rcases w with ⟨w|w,hw⟩
    · exact nomatch w
    · change writeBits x (codedPhases k) (codedWrites k) w = false
      rw [write_bits_index]
      cases h : writeIndex (codedPhases k) (codedWrites k) w with
      | none => rfl
      | some j =>
        exfalso
        apply hw
        refine ⟨columnOrder k j, ?_⟩
        change Sum.inr (writeAddress (codedPhases k) (codedWrites k)
          ((columnOrder k).symm (columnOrder k j))) = _
        rw [Equiv.symm_apply_apply, write_address _ _ _ _ h]

end CodedPlacement
end DepthReduction.Efficient.Factory.Schedule.Rows

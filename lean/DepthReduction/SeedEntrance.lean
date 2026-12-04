module

public import DepthReduction.SeedConnections
public import DepthReduction.PassComposition

/-! # Computing native seed labels from the interstage Bell outcomes

The X record of a clock is on the incoming Choi half and the Z record is
on the measured predecessor's output. Apply the clock's actual symplectic
transfer rows to these bits, with one fresh target per source coordinate.
-/

@[expose] public section
namespace DepthReduction.Seed.Native.Spatial
open Circuit

section Writes
variable {W T : Type} [DecidableEq W] [DecidableEq T]

def rowGates (w : W) (cs : List W) (sep : ∀ c ∈ cs, c ≠ w) : List (Gate W) :=
  cs.attach.map fun c => .cnot c.val w (sep c.val c.property)

theorem rowGates_run (w : W) (cs : List W) (sep : ∀ c ∈ cs, c ≠ w) (ψ : Ket W) (y : W → Bool) :
    sweep (rowGates w cs sep) ψ y =
      ψ (Function.update y w (xor (y w) (Junction.parity (cs.map y)))) := by
  induction cs generalizing ψ with
  | nil => simp [rowGates,Junction.parity]
  | cons c cs ih =>
    let rest : ∀ z ∈ cs, z ≠ w := fun z h => sep z (List.mem_cons_of_mem _ h)
    have head : rowGates w (c::cs) sep =
        .cnot c w (sep c (List.mem_cons_self ..)) :: rowGates w cs rest := by
      simp [rowGates,List.attach_cons]
    rw [head,sweep_cons,ih]
    change ψ (flipTargets c {w} (Function.update y w _)) = ψ (Function.update y w _)
    congr 1
    funext i
    by_cases h : i = w
    · subst i
      simp [Junction.parity,Function.update_of_ne (sep c (List.mem_cons_self ..)),flipTargets,
        Bool.xor_left_comm,Bool.xor_comm]
    · simp [flipTargets,h,Function.update_of_ne]

def tableProgram (targets : T → W) (cs : T → List W) (sep : ∀ i j c, c ∈ cs i → c ≠ targets j)
    (rows : List T) : Program W := serial (rows.flatMap fun i => rowGates (targets i) (cs i) (sep i i))

def tableMove (decode : W → Option T) (cs : T → List W) (rows : List T) (x : W → Bool) (w : W) :=
  match decode w with
  | some i => if i ∈ rows then xor (x w) (Junction.parity ((cs i).map x)) else x w
  | none => x w

theorem table_action (targets : T → W) (decode : W → Option T) (inverse : ∀ w t, decode w = some t ↔ w = targets t)
    (cs : T → List W) (sep : ∀ i j c, c ∈ cs i → c ≠ targets j)
    (rows : List T) (nd : rows.Nodup) (ψ : Ket W) (y : W → Bool) :
    run (tableProgram targets cs sep rows) ψ y = ψ (tableMove decode cs rows y) := by
  simp only [tableProgram,run_serial]
  induction rows generalizing ψ with
  | nil =>
    change ψ y = ψ _; apply congrArg ψ; funext w; cases h : decode w <;> simp [tableMove,h]
  | cons i rows ih =>
    rw [List.flatMap_cons,sweep_append,ih nd.of_cons,rowGates_run]
    congr 1
    have csOK : (cs i).map (tableMove decode cs rows y) = (cs i).map y := by
      apply List.map_congr_left
      intro c hc
      cases hd : decode c with
      | none => simp [tableMove,hd]
      | some j => exact (sep i j c hc ((inverse c j).1 hd)).elim
    have own : decode (targets i) = some i := (inverse _ _).2 rfl
    have unused := (List.nodup_cons.mp nd).1
    funext w
    rw [csOK]
    by_cases h : w = targets i
    · subst w; simp [tableMove,own,unused]
    · rw [Function.update_of_ne h]
      cases hw : decode w with
      | none => simp [tableMove,hw]
      | some j =>
        have ne : j ≠ i := fun e => h ((inverse _ _).1 (e ▸ hw))
        simp [tableMove,hw,ne]

omit [DecidableEq T] in
theorem table_clifford (targets : T → W) (cs : T → List W) (sep : ∀ i j c, c ∈ cs i → c ≠ targets j)
    (rows : List T) : Paper.Composition.CliffordProgram (tableProgram targets cs sep rows) := by
  intro l hl g hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
  obtain rfl := List.mem_singleton.mp hg
  obtain ⟨i,_,hm⟩ := List.mem_flatMap.mp ha
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hm
  rfl

end Writes

abbrev RowIndex (p : Program (Fin n)) := Fin p.length × Coord n

def labelPort (p : Program (Fin n)) (t : RowIndex p) : Physical n p.length :=
  .inr (.inl (t.1,sourceAt t.2))

def labelIndex (p : Program (Fin n)) : Physical n p.length → Option (RowIndex p)
  | .inr (.inl (j,.inr (.inr (.inr (.inl c))))) => some (j,coordinate.symm c)
  | _ => none

theorem label_decode (p : Program (Fin n)) (w : Physical n p.length) (t : RowIndex p) :
    labelIndex p w = some t ↔ w = labelPort p t := by
  constructor
  · intro h; unfold labelIndex at h; split at h
    · cases h; simp [labelPort,sourceAt]
    · contradiction
  · rintro rfl; simp [labelIndex,labelPort,sourceAt]

def measured (p : Program (Fin n)) (j : Fin p.length) : Coord n → Physical n p.length
  | (q,.X) => downstream p (j,q)
  | (q,.Z) => upstream p (j,q)

def controls (p : Program (Fin n)) (t : RowIndex p) :=
  (((ofPhysical (p.get t.1)).transfer t.2).map (measured p t.1))

theorem measure_label_free (p : Program (Fin n)) (j : Fin p.length) (a : Coord n) :
    labelIndex p (measured p j a) = none := by
  rcases a with ⟨q,(_|_)⟩
  · rfl
  · rcases j with ⟨_|j,h⟩
    · rfl
    · simp only [measured,upstream,live]; split <;> rfl

theorem controls_separate (p : Program (Fin n)) (i j : RowIndex p) (w : Physical n p.length)
    (h : w ∈ controls p i) : w ≠ labelPort p j := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  intro eq
  have bad := (label_decode p _ _).2 eq
  rw [measure_label_free] at bad; contradiction

noncomputable def labels (p : Program (Fin n)) : Program (Physical n p.length) :=
  tableProgram (labelPort p) (controls p) (controls_separate p) Finset.univ.toList

noncomputable def entrance (p : Program (Fin n)) : Program (Physical n p.length) := connect p ++ labels p

/-- Arbitrary amplitudes are reindexed by the reversible XOR into the source
slots. The native labels remain available as coherent Bell records. -/
theorem labels_run (p : Program (Fin n)) (ψ : Ket (Physical n p.length)) (y : Physical n p.length → Bool) :
    run (labels p) ψ y = ψ (tableMove (labelIndex p) (controls p) Finset.univ.toList y) :=
  table_action _ _ (label_decode p) _ _ _ (Finset.nodup_toList _) ψ y

theorem labels_clifford (p : Program (Fin n)) : Paper.Composition.CliffordProgram (labels p) :=
  table_clifford (labelPort p) (controls p) (controls_separate p) _

theorem label_value (p : Program (Fin n)) (t : RowIndex p) (y : Physical n p.length → Bool) :
    tableMove (labelIndex p) (controls p) Finset.univ.toList y (labelPort p t) =
      xor (y (labelPort p t)) (rowBits (ofPhysical (p.get t.1)).transfer
        (bellBits (fun q => y (downstream p (t.1,q))) (fun q => y (upstream p (t.1,q)))) t.2) := by
  have h := (label_decode p (labelPort p t) t).2 rfl
  simp only [tableMove,h,Finset.mem_toList,Finset.mem_univ,ite_true,controls,List.map_map,rowBits]
  congr 3
  funext a
  rcases a with ⟨q,(_|_)⟩ <;> rfl

/-- The physically produced label equals the symplectic transfer row on
every nonzero branch, provided the destination register starts at zero. -/
theorem observed_label (p : Program (Fin n)) (t : RowIndex p) (ψ : Ket (Physical n p.length))
    (blank : ∀ x, ψ x ≠ 0 → x (labelPort p t) = false) (y : Physical n p.length → Bool)
    (supported : run (labels p) ψ y ≠ 0) :
    y (labelPort p t) = rowBits (ofPhysical (p.get t.1)).transfer
      (bellBits (fun q => y (downstream p (t.1,q))) (fun q => y (upstream p (t.1,q)))) t.2 := by
  rw [labels_run] at supported
  have h := blank _ supported
  rw [label_value] at h
  simpa using h

theorem connect_clifford (p : Program (Fin n)) : Paper.Composition.CliffordProgram (connect p) := by
  unfold connect placed
  apply Paper.Composition.CliffordProgram.rename
  apply Paper.Composition.CliffordProgram.pad
  unfold bellProgram
  apply Paper.Composition.CliffordProgram.append
  · intro l hl g hg
    obtain rfl := List.mem_singleton.mp hl
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hg
    rfl
  · apply Paper.Composition.CliffordProgram.pad
    intro l hl g hg
    obtain rfl := List.mem_singleton.mp hl
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hg
    rfl

theorem entrance_clifford (p : Program (Fin n)) : Paper.Composition.CliffordProgram (entrance p) :=
  (connect_clifford p).append (labels_clifford p)

end DepthReduction.Seed.Native.Spatial

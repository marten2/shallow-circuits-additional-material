module

public import DepthReduction.Manuscript.Source
public import DepthReduction.Manuscript.Toffoli
public import DepthReduction.PassComposition

/-! # The flagged source and the flag pass (`cor:main-from-hd`)

`cor:main-from-hd` builds a flagged version `Ũ` of the source
`U = C_{d+1} T_d C_d ⋯ T_1 C_1`: every `T^{±1}` gate `g` on a data wire `q`
gets its own flag `f_g` and a fresh zero scratch `s_g`, and is replaced by a
Toffoli `s_g ← f_g ∧ q` (Selinger's `T`-depth-one Toffoli with four clean
auxiliaries, `Toffoli.lean`), the gate `T^{±1}` on `s_g`, and an uncomputing
Toffoli reusing the four auxiliaries. The replacements of one `T` layer run
in parallel on disjoint `7`-qubit blocks, and the auxiliaries are reused
across layers (`t_max` slots of four). Hence

* `width_eq`: `N' = n + 1 + 2τ + 4 t_max` (the paper's `n + 2τ + 4t_max`,
  plus the driver flag, see below);
* `flag_tDepth`: `Ũ` has `T`-depth `3d` (each `T` layer becomes three);
* `flag_sparse`: every Clifford of `Ũ` has spread at most `196 (ℓ+1)` when
  every `C_j` has spread at most `ℓ` (the paper's `ℓ' = O(ℓ)`);
* `flag_sector`: with all flags `b` and clean scratch, `Ũ` acts as `U`
  (`b = 1`) or as `C_0 = C_{d+1} ⋯ C_1` (`b = 0`), returning every scratch
  wire to `0` (sector semantics of `cor:main-from-hd`, after `[kl25]`).

**Layout of `Ũ`**. Source stage `j` (the
paper's `(C_{j+1}, T_{j+1})`) becomes three stages `A_j, B_j, C_j`:

* `A_j`: Clifford `carry_j ++ C_j↑ ++ H_s ++ enc_j`, rotations `pattern_j`
  (the `T`-layer of the computing Toffoli);
* `B_j`: Clifford `dec_j ++ H_s`, rotations `T^{±1}` on the scratch `s_g`;
* `C_j`: Clifford `H_s ++ enc_j`, rotations `pattern_j` (uncomputing Toffoli);

and the decoder `carry_{j+1} = dec_j ++ H_s` of the uncomputing Toffoli is
absorbed into the next Clifford (`A_{j+1}` or the final `carry_d ++ C_{d+1}↑`).

**Flags.** `Pass` requires the logical source `flagged label p`, whose flags
are indexed through a label map of the data wires and whose correctness must
hold for every input. The `τ` gate flags therefore are not inputs: the pass
takes one driver flag (`driver`, flag type `PEmpty`, so `Flags PEmpty` is the
single driver wire), copies it onto all `f_g` with one fanout layer before
`Ũ` and clears the copies with the same fanout after `Ũ` (`pass`). The
paper's `X^{⊗τ}` becomes `X` on the driver, conjugated by this fanout.
-/

@[expose] public section

namespace DepthReduction.Manuscript

open Circuit

/-- The source unitary as an active operator on its `N` wires (the logical
side of `lem:relayed`, the physical side of the flag pass). -/
noncomputable def srcActive {N : ℕ} (S : Source N) : Paper.Composition.Active :=
  ⟨⟨Fin N, inferInstance, inferInstance⟩, S.run⟩

namespace Flag

open Paper.Restoration NativeBank

variable {n : ℕ} (S : Source n)

/-- Every data wire is labelled by the single driver flag. -/
def driver : Fin n → Flags PEmpty := fun _ => .inl ()

/-- The fresh wires of the flag pass: gate flags `f_g`, scratch `s_g`, and
the Selinger auxiliaries `(slot, i)`, `i < 4`, of `t_max` reusable slots. -/
abbrev Res := S.TSite ⊕ S.TSite ⊕ (Fin S.tMax × Fin 4)

/-- (Instance search does not find this through the nested sums unaided.) -/
instance resDecEq : DecidableEq (Res S) := inferInstance

/-- All wires of `Ũ`: data, driver, then the fresh wires. -/
abbrev FWire := (Fin n ⊕ Flags PEmpty) ⊕ Res S

/-- `N'`, the number of wires of `Ũ`. -/
def width : ℕ := Fintype.card (FWire S)

/-- Numbering of the wires of `Ũ`. -/
noncomputable def e : FWire S ≃ Fin (width S) := Fintype.equivFin _

/-! ## Wire names -/

def data (q : Fin n) : FWire S := .inl (.inl q)
def drv : FWire S := .inl (.inr (.inl ()))
def flag (g : S.TSite) : FWire S := .inr (.inl g)
def scratch (g : S.TSite) : FWire S := .inr (.inr (.inl g))
def aux (t : Fin S.tMax) (i : Fin 4) : FWire S := .inr (.inr (.inr (t, i)))

/-- The rotated qubits of source stage `j`. -/
abbrev Rotated (j : Fin S.tDepth) := {q : Fin n // (S.stage j).rot q ≠ .identity}

theorem card_rotated (j : Fin S.tDepth) : Fintype.card ((Rotated S) j) = S.tCount j := by
  rw [Source.tCount_fin, Fintype.card_subtype]

/-- The auxiliary slot of gate `(j, q)`: the rank of `q` among the rotated
qubits of stage `j`, below `τ_j ≤ t_max`. -/
noncomputable def slot (j : Fin S.tDepth) (q : (Rotated S) j) : Fin S.tMax :=
  ⟨Fintype.equivFin ((Rotated S) j) q, lt_of_lt_of_le (Fin.isLt _)
    (((card_rotated S) j).trans_le (S.tCount_le_tMax j))⟩

theorem slot_injective (j : Fin S.tDepth) : Function.Injective ((slot S) j) := by
  intro a b h
  apply (Fintype.equivFin ((Rotated S) j)).injective
  exact Fin.ext (congrArg Fin.val h :)

/-- The seven wires `(f, q, s, a₀, a₁, a₂, a₃)` of gate `(j, q)`. -/
noncomputable def blockWire (j : Fin S.tDepth) (q : (Rotated S) j) : Fin 7 → FWire S :=
  ![(flag S) ⟨j, q⟩, (data S) q.1, (scratch S) ⟨j, q⟩, (aux S) ((slot S) j q) 0, (aux S) ((slot S) j q) 1,
    (aux S) ((slot S) j q) 2, (aux S) ((slot S) j q) 3]

theorem blockWire_injective (j : Fin S.tDepth) (q : (Rotated S) j) :
    Function.Injective ((blockWire S) j q) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [blockWire, flag, data, scratch, aux] at h ⊢

/-- The Selinger block of gate `(j, q)`. -/
noncomputable def block (j : Fin S.tDepth) (q : (Rotated S) j) : Toffoli.Block (FWire S) :=
  ⟨⟨(blockWire S) j q, (blockWire_injective S) j q⟩⟩

/-- The parallel Selinger blocks of source stage `j`. -/
noncomputable def family (j : Fin S.tDepth) : Toffoli.Family ((Rotated S) j) (FWire S) where
  block := (block S) j
  disjoint := by
    intro q q' hqq' a b h
    have hs := slot_injective S j
    fin_cases a <;> fin_cases b <;> simp [block, blockWire, flag, data, scratch, aux] at h <;>
      first
      | exact hqq' h
      | exact hqq' (Subtype.ext h)
      | exact hqq' (hs h)

/-! ## The stages of `Ũ` -/

/-- The data embedding `q ↦ data q`. -/
def dataEmb : Fin n ↪ FWire S := ⟨(data S), fun a b h => by simpa [data] using h⟩

/-- `C↑`: a data program acting on the data wires of `Ũ`. -/
def lift (C : Program (Fin n)) : Program (FWire S) := C.map (Layer.rename (dataEmb S))

/-- Selinger's rotation layer of stage `j` (the pattern on every block of
stage `j`, identity elsewhere). -/
noncomputable def patternRot (j : Fin S.tDepth) : FWire S → Seed.Rotation
  | .inl (.inl q) => if (S.stage j).rot q ≠ .identity then .T else .identity
  | .inl (.inr _) => .identity
  | .inr (.inl g) => if g.1 = j then .T else .identity
  | .inr (.inr (.inl g)) => if g.1 = j then .T else .identity
  | .inr (.inr (.inr (t, i))) =>
      if ∃ q : (Rotated S) j, (slot S) j q = t then Toffoli.pattern (Fin.natAdd 3 i) else .identity

/-- The original rotation `T^{±1}` of gate `g = (j, q)`, moved onto its scratch `s_g`. -/
def tRot (j : Fin S.tDepth) : FWire S → Seed.Rotation
  | .inr (.inr (.inl g)) => if g.1 = j then (S.stage g.1).rot g.2.1 else .identity
  | _ => .identity

/-- `H` on the scratch wires of stage `j`. -/
noncomputable def hs (j : Fin S.tDepth) : Layer (FWire S) := Toffoli.hs ((family S) j)
/-- The parity encoder of stage `j`. -/
noncomputable def enc (j : Fin S.tDepth) : Program (FWire S) := Toffoli.enc ((family S) j)
/-- The parity decoder of stage `j`. -/
noncomputable def dec (j : Fin S.tDepth) : Program (FWire S) := Toffoli.dec ((family S) j)

/-- The pending tail `dec_{j-1} ++ H_s` of the uncomputing Toffoli of stage
`j - 1`, absorbed into the next Clifford. -/
noncomputable def carry : ℕ → Program (FWire S)
  | 0 => []
  | k + 1 => if h : k < S.tDepth then (dec S) ⟨k, h⟩ ++ [(hs S) ⟨k, h⟩] else []

/-- The Cliffords of `A_j`, `B_j`, `C_j`. -/
noncomputable def cliffA (j : Fin S.tDepth) : Program (FWire S) :=
  (carry S) j ++ (lift S) (S.stage j).clifford ++ [(hs S) j] ++ (enc S) j
noncomputable def cliffB (j : Fin S.tDepth) : Program (FWire S) := (dec S) j ++ [(hs S) j]
noncomputable def cliffC (j : Fin S.tDepth) : Program (FWire S) := [(hs S) j] ++ (enc S) j
/-- The final Clifford `carry_d ++ C_{d+1}↑`. -/
noncomputable def cliffLast : Program (FWire S) := (carry S) S.tDepth ++ (lift S) S.last

/-! ### Clifford-ness -/

theorem isClifford_append {W : Type*} [DecidableEq W] {p q : Program W}
    (hp : GeneralClifford.IsClifford p) (hq : GeneralClifford.IsClifford q) :
    GeneralClifford.IsClifford (p ++ q) := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact hp l h
  · exact hq l h

theorem isClifford_rename {V W : Type*} [DecidableEq V] [DecidableEq W] (f : V ↪ W)
    {p : Program V} (hp : GeneralClifford.IsClifford p) :
    GeneralClifford.IsClifford (p.map (Layer.rename f)) := by
  intro l hl g hg i
  obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
  cases g' with
  | T w => exact absurd rfl (hp l' hl' _ hg' w)
  | _ => simp [Gate.rename]

theorem hs_clifford (j : Fin S.tDepth) : GeneralClifford.IsClifford [(hs S) j] :=
  Toffoli.hs_clifford _

theorem carry_clifford (k : ℕ) : GeneralClifford.IsClifford ((carry S) k) := by
  cases k with
  | zero => intro l hl; simp [carry] at hl
  | succ k =>
    by_cases h : k < S.tDepth
    · simp only [carry, h, ↓reduceDIte]
      exact isClifford_append (Toffoli.enc_clifford _) ((hs_clifford S) _)
    · simp only [carry, h, ↓reduceDIte]
      intro l hl; simp at hl

theorem cliffA_clifford (j : Fin S.tDepth) : GeneralClifford.IsClifford ((cliffA S) j) :=
  isClifford_append (isClifford_append (isClifford_append ((carry_clifford S) _)
    (isClifford_rename _ (S.stage j).isClifford)) ((hs_clifford S) j)) (Toffoli.enc_clifford _)

theorem cliffB_clifford (j : Fin S.tDepth) : GeneralClifford.IsClifford ((cliffB S) j) :=
  isClifford_append (Toffoli.enc_clifford _) ((hs_clifford S) j)

theorem cliffC_clifford (j : Fin S.tDepth) : GeneralClifford.IsClifford ((cliffC S) j) :=
  isClifford_append ((hs_clifford S) j) (Toffoli.enc_clifford _)

theorem cliffLast_clifford : GeneralClifford.IsClifford (cliffLast S) :=
  isClifford_append ((carry_clifford S) _) (isClifford_rename _ S.lastClifford)

/-! ### The flagged source -/

/-- A program on the wires of `Ũ`, numbered. -/
noncomputable def toFin (p : Program (FWire S)) : Program (Fin (width S)) :=
  p.map (Layer.rename ((e S)).toEmbedding)

/-- A stage of `Ũ` from a Clifford and a rotation map on its named wires. -/
noncomputable def toStage (p : Program (FWire S)) (hp : GeneralClifford.IsClifford p)
    (r : FWire S → Seed.Rotation) : Stage (width S) :=
  ⟨(toFin S) p, isClifford_rename _ hp, r ∘ (e S).symm⟩

/-- The three stages `A_j, B_j, C_j` replacing source stage `j`. -/
noncomputable def triple (j : Fin S.tDepth) : List (Stage (width S)) :=
  [(toStage S) ((cliffA S) j) ((cliffA_clifford S) j) ((patternRot S) j),
    (toStage S) ((cliffB S) j) ((cliffB_clifford S) j) ((tRot S) j),
    (toStage S) ((cliffC S) j) ((cliffC_clifford S) j) ((patternRot S) j)]

/-- The flagged source `Ũ` of `cor:main-from-hd`. -/
noncomputable def flagSource : Source (width S) where
  stages := (List.finRange S.tDepth).flatMap (triple S)
  last := (toFin S) (cliffLast S)
  lastClifford := isClifford_rename _ (cliffLast_clifford S)

/-! ## Counting -/

theorem flag_tDepth : (flagSource S).tDepth = 3 * S.tDepth := by
  have h : ∀ l : List (Fin S.tDepth), (l.flatMap (triple S)).length = 3 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, List.length_append, ih]; simp [triple]; ring
  change ((List.finRange S.tDepth).flatMap (triple S)).length = _
  rw [h, List.length_finRange]

theorem card_res : Fintype.card (Res S) = 2 * Fintype.card S.TSite + 4 * S.tMax := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- `N' = n + 1 + 2τ + 4 t_max` (the paper's `n + 2τ + 4 t_max`, plus the driver). -/
theorem width_eq : width S = n + 1 + 2 * Fintype.card S.TSite + 4 * S.tMax := by
  rw [width, Fintype.card_sum, card_res, Fintype.card_sum]
  simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_unit, Fintype.card_of_isEmpty]
  ring

/-- `N' ≤ n + 6τ + 1 = O(n (d+1))`. -/
theorem width_le : width S ≤ n + 1 + 6 * Fintype.card S.TSite := by
  have h : S.tMax ≤ Fintype.card S.TSite := by
    rw [Source.card_TSite]
    apply Finset.sup_le
    intro j _
    exact Finset.single_le_sum (f := fun j : Fin S.tDepth => S.tCount j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  rw [width_eq]
  omega

/-! ### The rotation maps -/

theorem aux_slot (j : Fin S.tDepth) (q : (Rotated S) j) (i : Fin 4) :
    (aux S) ((slot S) j q) i = (blockWire S) j q (Fin.natAdd 3 i) := by
  fin_cases i <;> rfl

theorem block_wire (j : Fin S.tDepth) (q : (Rotated S) j) (k : Fin 7) :
    ((block S) j q).wire k = (blockWire S) j q k := rfl

/-- The rotation map of `A_j` and `C_j` is Selinger's pattern on the blocks of stage `j`. -/
theorem patternRot_isPattern (j : Fin S.tDepth) :
    Toffoli.IsPattern ((family S) j) ((patternRot S) j) := by
  constructor
  · intro q k
    change (patternRot S) j ((blockWire S) j q k) = _
    have hq := q.2
    fin_cases k <;> simp [blockWire, patternRot, flag, data, scratch, aux, hq, Toffoli.pattern]
  · intro w hw
    change ∀ q k, (blockWire S) j q k ≠ w at hw
    rcases w with (q | d) | g | g | ⟨t, i⟩
    · simp only [patternRot]
      split_ifs with h
      · exact absurd rfl (hw ⟨q, h⟩ 1)
      · rfl
    · rfl
    · simp only [patternRot]
      split_ifs with h
      · obtain ⟨j', q⟩ := g
        dsimp only at h
        subst h
        exact absurd rfl (hw q 0)
      · rfl
    · simp only [patternRot]
      split_ifs with h
      · obtain ⟨j', q⟩ := g
        dsimp only at h
        subst h
        exact absurd rfl (hw q 2)
      · rfl
    · simp only [patternRot]
      split_ifs with h
      · obtain ⟨q, rfl⟩ := h
        exact absurd (aux_slot S j q i).symm (hw q _)
      · rfl

/-! ### Counting rotations -/

theorem card_TSite_list {N : ℕ} (T : Source N) : Fintype.card T.TSite =
    (T.stages.map fun st => (Finset.univ.filter fun q => st.rot q ≠ .identity).card).sum := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_subtype]
  exact Fin.sum_univ_fun_getElem T.stages
    (fun st => (Finset.univ.filter fun q => st.rot q ≠ .identity).card)

theorem card_rot (r : FWire S → Seed.Rotation) :
    (Finset.univ.filter fun q : Fin (width S) => (r ∘ (e S).symm) q ≠ .identity).card =
      (Finset.univ.filter fun w => r w ≠ .identity).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr ((e S).symm.subtypeEquiv (fun _ => Iff.rfl))

theorem card_patternRot (j : Fin S.tDepth) :
    (Finset.univ.filter fun w => (patternRot S) j w ≠ .identity).card ≤ 7 * S.tCount j := by
  calc _ ≤ ((Finset.univ : Finset ((Rotated S) j × Fin 7)).image
        fun p => (blockWire S) j p.1 p.2).card := by
        apply Finset.card_le_card
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
        by_contra h
        push Not at h
        exact hw ((patternRot_isPattern S j).2 w h)
    _ ≤ (Finset.univ : Finset ((Rotated S) j × Fin 7)).card := Finset.card_image_le
    _ = 7 * S.tCount j := by
        rw [Finset.card_univ, Fintype.card_prod, card_rotated, Fintype.card_fin, Nat.mul_comm]

theorem card_tRot (j : Fin S.tDepth) :
    (Finset.univ.filter fun w => (tRot S) j w ≠ .identity).card ≤ S.tCount j := by
  calc _ ≤ ((Finset.univ : Finset ((Rotated S) j)).image fun q => (scratch S) ⟨j, q⟩).card := by
        apply Finset.card_le_card
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        rcases w with (q | d) | g | g | ⟨t, i⟩
        · exact absurd rfl hw
        · exact absurd rfl hw
        · exact absurd rfl hw
        · obtain ⟨j', q⟩ := g
          by_cases h : j' = j
          · subst h; exact ⟨q, rfl⟩
          · exact absurd (by simp [tRot, h]) hw
        · exact absurd rfl hw
    _ ≤ (Finset.univ : Finset ((Rotated S) j)).card := Finset.card_image_le
    _ = S.tCount j := by rw [Finset.card_univ, card_rotated]

theorem triple_count (j : Fin S.tDepth) :
    (((triple S) j).map fun st => (Finset.univ.filter fun q => st.rot q ≠ .identity).card).sum ≤
      15 * S.tCount j := by
  simp only [triple, toStage, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, card_rot]
  have := card_patternRot S j
  have := card_tRot S j
  omega

/-- The `T^{±1}` gates of `Ũ`: `7 τ_j + τ_j + 7 τ_j` per source stage. -/
theorem flag_turning : Fintype.card (flagSource S).TSite ≤ 15 * Fintype.card S.TSite := by
  rw [card_TSite_list, Source.card_TSite, ← List.sum_ofFn, List.ofFn_eq_map]
  change (((List.finRange S.tDepth).flatMap (triple S)).map _).sum ≤ _
  generalize List.finRange S.tDepth = l
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    have := triple_count S j
    omega

/-! ### Spread -/

theorem gate_rename_trans {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f : A ↪ B) (g : B ↪ C) (x : Gate A) : (x.rename f).rename g = x.rename (f.trans g) := by
  cases x <;> simp [Gate.rename, Finset.map_map]

theorem program_rename_trans {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f : A ↪ B) (g : B ↪ C) (p : Program A) :
    (p.map (Layer.rename f)).map (Layer.rename g) = p.map (Layer.rename (f.trans g)) := by
  rw [List.map_map]
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp_apply, Layer.rename, List.map_map, Layer.mk.injEq]
  refine List.map_congr_left fun x _ => ?_
  exact gate_rename_trans f g x

theorem toFin_append (p q : Program (FWire S)) : (toFin S) (p ++ q) = (toFin S) p ++ (toFin S) q :=
  List.map_append ..

/-- Every gate of `p` acts on one wire or inside one block of `F`. -/
def Local {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Toffoli.Family ι (FWire S))
    (p : Program (FWire S)) : Prop :=
  ∀ l ∈ p, ∀ g ∈ l.gates, ∀ w ∈ g.support, ∀ w' ∈ g.support,
    w = w' ∨ ∃ i a b, (F.block i).wire a = w ∧ (F.block i).wire b = w'

theorem local_append {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Toffoli.Family ι (FWire S)}
    {p q : Program (FWire S)} (hp : (Local S) F p) (hq : (Local S) F q) : (Local S) F (p ++ q) := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact hp l h
  · exact hq l h

theorem local_enc {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Toffoli.Family ι (FWire S)) :
    (Local S) F (Toffoli.enc F) := by
  intro l hl g hg w hw w' hw'
  simp only [Toffoli.enc, List.mem_cons, List.not_mem_nil, or_false] at hl
  right
  rcases hl with rfl | rfl | rfl <;>
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hg
    obtain ⟨a, ha⟩ := Toffoli.encGate_support _ _ w hw
    obtain ⟨b, hb⟩ := Toffoli.encGate_support _ _ w' hw'
    exact ⟨i, a, b, ha, hb⟩

theorem local_hs {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Toffoli.Family ι (FWire S)) :
    (Local S) F [Toffoli.hs F] := by
  intro l hl g hg w hw w' hw'
  rw [List.mem_singleton] at hl
  subst hl
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hg
  simp only [Gate.support, Finset.mem_singleton] at hw hw'
  exact Or.inl (hw.trans hw'.symm)

/-- Block-local Selinger Cliffords have spread at most `14`. -/
theorem sparse_local {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Toffoli.Family ι (FWire S))
    (p : Program (FWire S)) (hp : (Local S) F p) :
    Seed.Native.Spread.Sparse ((toFin S) p) 14 := by
  classical
  let blk : Fin (width S) → ι ⊕ Fin (width S) := fun q =>
    if h : ∃ i a, (F.block i).wire a = (e S).symm q then .inl (Classical.choose h) else .inr q
  have blk_wire : ∀ i a, blk ((e S) ((F.block i).wire a)) = .inl i := by
    intro i a
    have h : ∃ i' a', (F.block i').wire a' = (e S).symm ((e S) ((F.block i).wire a)) :=
      ⟨i, a, by simp⟩
    simp only [blk, dite_eq_left_of_eq_true (eq_true h), Sum.inl.injEq]
    obtain ⟨a', ha'⟩ := Classical.choose_spec h
    exact ((Toffoli.wire_eq_iff F).mp (ha'.trans (Equiv.symm_apply_apply _ _))).1
  have blk_inl : ∀ q i, blk q = .inl i → ∃ a, (e S) ((F.block i).wire a) = q := by
    intro q i hq
    by_cases h : ∃ i a, (F.block i).wire a = (e S).symm q
    · obtain ⟨i', a, ha⟩ := h
      have := blk_wire i' a
      rw [ha, Equiv.apply_symm_apply, hq, Sum.inl.injEq] at this
      subst this
      exact ⟨a, by rw [ha, Equiv.apply_symm_apply]⟩
    · simp only [blk, dite_eq_right_of_eq_false (eq_false h), reduceCtorEq] at hq
  have blk_inr : ∀ q q', blk q = .inr q' → q = q' := by
    intro q q' hq
    by_cases h : ∃ i a, (F.block i).wire a = (e S).symm q
    · simp only [blk, dite_eq_left_of_eq_true (eq_true h), reduceCtorEq] at hq
    · simpa only [blk, dite_eq_right_of_eq_false (eq_false h), Sum.inr.injEq] using hq
  have := Sparse.block blk 7 ((toFin S) p) ?_ ?_
  · exact this
  · intro q
    cases hq : blk q with
    | inl i =>
      calc _ ≤ ((Finset.univ : Finset (Fin 7)).image fun a => (e S) ((F.block i).wire a)).card := by
            apply Finset.card_le_card
            intro q' hq'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq'
            obtain ⟨a, ha⟩ := blk_inl q' i hq'
            exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩
        _ ≤ 7 := Finset.card_image_le.trans (by simp)
    | inr q'' =>
      calc _ ≤ ({q} : Finset (Fin (width S))).card := by
            apply Finset.card_le_card
            intro q' hq'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq'
            rw [Finset.mem_singleton, blk_inr q' q'' hq', ← blk_inr q q'' hq]
        _ ≤ 7 := by simp
  · intro l hl g hg q hq q' hq'
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
    rw [Gate.support_rename] at hq hq'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hq
    obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hq'
    rcases hp l0 hl0 g0 hg0 w hw w' hw' with rfl | ⟨i, a, b, rfl, rfl⟩
    · rfl
    · simp only [Equiv.coe_toEmbedding]
      rw [blk_wire, blk_wire]

theorem sparse_carry (k : ℕ) : Seed.Native.Spread.Sparse ((toFin S) ((carry S) k)) 14 := by
  cases k with
  | zero => exact Sparse.mono (by norm_num) Sparse.nil
  | succ k =>
    by_cases h : k < S.tDepth
    · simp only [carry, h, ↓reduceDIte]
      exact (sparse_local S _ _ (local_append S (local_enc S _) (local_hs S _)))
    · simp only [carry, h, ↓reduceDIte]
      exact Sparse.mono (by norm_num) Sparse.nil

theorem sparse_lift (C : Program (Fin n)) {ℓ : ℕ} (h : Seed.Native.Spread.Sparse C ℓ) :
    Seed.Native.Spread.Sparse ((toFin S) ((lift S) C)) (max ℓ 1) := by
  rw [toFin, lift, program_rename_trans]
  exact Sparse.embed _ h

/-- `ℓ' = O(ℓ)`: every Clifford of `Ũ` has spread at most `196 (ℓ + 1)`
(`14` per block-local Selinger Clifford, `max ℓ 1` for `C_j↑`). -/
theorem flag_sparse (ℓ : ℕ) (h : S.Sparse ℓ) : (flagSource S).Sparse (196 * (ℓ + 1)) := by
  have h14 : 14 ≤ 196 * (ℓ + 1) := by omega
  have hmax : 14 * (max ℓ 1 * 14) ≤ 196 * (ℓ + 1) := by
    have : max ℓ 1 ≤ ℓ + 1 := max_le (by omega) (by omega)
    calc 14 * (max ℓ 1 * 14) = 196 * max ℓ 1 := by ring
      _ ≤ 196 * (ℓ + 1) := Nat.mul_le_mul_left _ this
  have hmax' : 14 * max ℓ 1 ≤ 196 * (ℓ + 1) := by
    have : max ℓ 1 ≤ ℓ + 1 := max_le (by omega) (by omega)
    calc 14 * max ℓ 1 ≤ 196 * max ℓ 1 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 196 * (ℓ + 1) := Nat.mul_le_mul_left _ this
  have hloc : ∀ j : Fin S.tDepth, Seed.Native.Spread.Sparse ((toFin S) ([(hs S) j] ++ (enc S) j)) 14 :=
    fun j => sparse_local S _ _ (local_append S (local_hs S _) (local_enc S _))
  refine ⟨fun st hst => ?_, ?_⟩
  · obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hst
    simp only [triple, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · apply Sparse.mono hmax
      change Seed.Native.Spread.Sparse ((toFin S) ((cliffA S) j)) _
      rw [cliffA, List.append_assoc, List.append_assoc, toFin_append, toFin_append]
      exact Sparse.append (sparse_carry S _)
        (Sparse.append (sparse_lift S _ (h.1 _ (List.get_mem _ _))) (hloc j))
    · exact Sparse.mono h14 (sparse_local S _ _ (local_append S (local_enc S _) (local_hs S _)))
    · exact Sparse.mono h14 (hloc j)
  · apply Sparse.mono hmax'
    change Seed.Native.Spread.Sparse ((toFin S) (cliffLast S)) _
    rw [cliffLast, toFin_append]
    exact Sparse.append (sparse_carry S _) (sparse_lift S _ h.2)

/-! ## Sector semantics -/

/-- The fresh wires in sector `b`: flags `b`, scratch and auxiliaries `0`. -/
def resBits (b : Bool) : Res S → Bool
  | .inl _ => b
  | .inr _ => false

/-- The stages `A_j, B_j, C_j` of `Ũ` on named wires. -/
noncomputable def wtriple (j : Fin S.tDepth) : List (Program (FWire S) × (FWire S → Seed.Rotation)) :=
  [((cliffA S) j, (patternRot S) j), ((cliffB S) j, (tRot S) j), ((cliffC S) j, (patternRot S) j)]

/-- `Ũ` on named wires (before numbering the wires). -/
noncomputable def wrun (ψ : Ket (FWire S)) : Ket (FWire S) :=
  run (cliffLast S) (((List.finRange S.tDepth).flatMap (wtriple S)).foldl
    (fun φ st => Toffoli.rotateOn st.2 (run st.1 φ)) ψ)

theorem rotate_relabel (r : FWire S → Seed.Rotation) (φ : Ket (FWire S)) :
    Source.rotate (r ∘ (e S).symm) (relabel (e S) φ) = relabel (e S) (Toffoli.rotateOn r φ) := by
  funext x
  simp only [Source.rotate, relabel, Toffoli.rotateOn, Function.comp_apply]
  congr 1
  rw [← Equiv.prod_comp (e S)]
  simp

private theorem fold_toFin (L : List (Fin S.tDepth)) (ψ : Ket (FWire S)) :
    (L.flatMap (triple S)).foldl (fun φ st => Source.rotate st.rot (run st.clifford φ))
        (relabel (e S) ψ) =
      relabel (e S) ((L.flatMap (wtriple S)).foldl
        (fun φ st => Toffoli.rotateOn st.2 (run st.1 φ)) ψ) := by
  induction L generalizing ψ with
  | nil => rfl
  | cons j L ih =>
    simp only [List.flatMap_cons, List.foldl_append]
    rw [← ih]
    congr 1
    simp only [triple, wtriple, toStage, toFin, List.foldl_cons, List.foldl_nil, rename_run,
      rotate_relabel]

/-- `Ũ` is `wrun` after numbering the wires. -/
theorem run_toFin (ψ : Ket (FWire S)) :
    (flagSource S).run (relabel (e S) ψ) = relabel (e S) (wrun S ψ) := by
  change run (toFin S (cliffLast S)) (((List.finRange S.tDepth).flatMap (triple S)).foldl _ _) = _
  rw [fold_toFin, toFin, rename_run]
  rfl

/-! ### Sector states -/

/-- The sector state `(χ ⊗ |b⟩_drv) ⊗ |flags = b, scratch = 0, aux = 0⟩`. -/
noncomputable def sec (b : Bool) (χ : Ket (Fin n)) : Ket (FWire S) :=
  tensor (tensor χ (basis fun _ => b)) (basis ((resBits S) b))

/-- A basis state of sector `b`. -/
def InSec (b : Bool) (x : FWire S → Bool) : Prop :=
  x (drv S) = b ∧ ∀ r, x (.inr r) = (resBits S) b r

instance (b : Bool) : DecidablePred ((InSec S) b) := fun x => by
  unfold InSec; infer_instance

theorem sec_apply (b : Bool) (χ : Ket (Fin n)) (x : FWire S → Bool) :
    (sec S) b χ x = if (InSec S) b x then χ (fun q => x ((data S) q)) else 0 := by
  classical
  have h1 : ((x ∘ Sum.inl) ∘ Sum.inr = fun _ => b) ↔ x (drv S) = b := by
    constructor
    · intro h; exact congrFun h (.inl ())
    · intro h; funext f; rcases f with ⟨⟩ | f
      · exact h
      · exact f.elim
  have h2 : (x ∘ Sum.inr = (resBits S) b) ↔ ∀ r, x (.inr r) = (resBits S) b r := funext_iff
  simp only [sec, tensor, basis]
  simp only [h1, h2]
  by_cases hd : x (drv S) = b <;> by_cases hr : ∀ r, x (.inr r) = (resBits S) b r <;>
    simp [InSec, hd, hr] <;> rfl

theorem sec_auxClean (b : Bool) (χ : Ket (Fin n)) (j : Fin S.tDepth) :
    Toffoli.AuxClean ((family S) j) ((sec S) b χ) := by
  rintro x ⟨q, k, hk, hx⟩
  rw [sec_apply, ite_eq_right_iff.mpr (fun h => ?_)]
  obtain ⟨-, hr⟩ := h
  change x ((blockWire S) j q k) = true at hx
  fin_cases k <;> simp at hk <;> simp only [blockWire, aux] at hx <;>
    simp [hr, resBits] at hx

theorem run_rename_inl {A B : Type*} [DecidableEq A] [DecidableEq B] (p : Program A)
    (ψ : Ket A) (φ : Ket B) :
    run (p.map (Layer.rename Function.Embedding.inl)) (tensor ψ φ) = tensor (run p ψ) φ := by
  have hpad : parallel p ([] : Program B) = p.map (parallelLayer · idle) := by cases p <;> rfl
  have hrun : ∀ (q : Program A) (χ : Ket (A ⊕ B)),
      run (q.map (Layer.rename Function.Embedding.inl)) χ = run (q.map (parallelLayer · idle)) χ := by
    intro q
    induction q with
    | nil => intro χ; rfl
    | cons l q ih =>
      intro χ
      rw [List.map_cons, List.map_cons, run_cons, run_cons, ih]
      congr 1
      change _ = sweep (_ ++ _) χ
      rw [sweep_append]
      rfl
  rw [hrun, ← hpad, parallel_run, run_nil]

theorem dataEmb_eq : dataEmb S = (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Flags PEmpty).trans
    (Function.Embedding.inl : Fin n ⊕ Flags PEmpty ↪ FWire S) := by
  ext q; rfl

theorem run_lift (C : Program (Fin n)) (b : Bool) (χ : Ket (Fin n)) :
    run ((lift S) C) ((sec S) b χ) = (sec S) b (run C χ) := by
  rw [lift, dataEmb_eq, ← program_rename_trans, sec, run_rename_inl, run_rename_inl]
  rfl

/-! ### One source stage in the sector -/

/-- One source stage `A_j, B_j, C_j` of `Ũ` on named wires. -/
noncomputable def stepF (Φ : Ket (FWire S)) (j : Fin S.tDepth) : Ket (FWire S) :=
  ((wtriple S) j).foldl (fun φ st => Toffoli.rotateOn st.2 (run st.1 φ)) Φ

/-- Its action in sector `b`: `C_j` followed by `T_j` (`b = 1`) or by nothing (`b = 0`). -/
noncomputable def stepG (b : Bool) (χ : Ket (Fin n)) (j : Fin S.tDepth) : Ket (Fin n) :=
  Source.rotate (fun q => if b then (S.stage j).rot q else .identity) (run (S.stage j).clifford χ)

theorem carry_succ (j : Fin S.tDepth) : (carry S) (j.val + 1) = (dec S) j ++ [(hs S) j] := by
  simp only [carry, j.isLt, ↓reduceDIte]

theorem toffoli_stage (j : Fin S.tDepth) (Y : Ket (FWire S)) (hY : Toffoli.AuxClean ((family S) j) Y) :
    run [(hs S) j] (run ((dec S) j) (Toffoli.rotateOn ((patternRot S) j)
      (run ((enc S) j) (run [(hs S) j] Y)))) = permuteKet (Toffoli.andMap ((family S) j)) Y :=
  Toffoli.toffoli_exact _ _ (patternRot_isPattern S j) Y hY

theorem andMap_scratch (b : Bool) (j : Fin S.tDepth) (x : FWire S → Bool) (hx : (InSec S) b x)
    (q : (Rotated S) j) :
    Toffoli.andMap ((family S) j) x ((scratch S) ⟨j, q⟩) = (b && x ((data S) q.1)) := by
  change Toffoli.andMap ((family S) j) x (Toffoli.targetW ((family S) j) q) = _
  rw [Toffoli.andMap_apply, Toffoli.andCtl_target]
  change xor (x (.inr (.inr (.inl ⟨j, q⟩)))) (x (.inr (.inl ⟨j, q⟩)) && x ((data S) q.1)) = _
  rw [hx.2, hx.2]
  simp [resBits]

theorem prod_tRot (b : Bool) (j : Fin S.tDepth) (x : FWire S → Bool) (hx : (InSec S) b x) :
    ∏ w, Seed.rotWeight ((tRot S) j w) (Toffoli.andMap ((family S) j) x w) =
      ∏ q, Seed.rotWeight (if b then (S.stage j).rot q else .identity) (x ((data S) q)) := by
  simp only [Fintype.prod_sum_type, tRot, Source.rotWeight_identity, Finset.prod_const_one,
    one_mul, mul_one]
  rw [Fintype.prod_sigma, Fintype.prod_eq_single j]
  · simp only [↓reduceIte]
    have hrhs : ∀ q, Seed.rotWeight (if b then (S.stage j).rot q else .identity) (x ((data S) q)) =
        Seed.rotWeight ((S.stage j).rot q) (b && x ((data S) q)) := by
      intro q
      cases b <;> simp [Source.rotWeight_identity, Source.rotWeight_false]
    simp only [hrhs]
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun q => (S.stage j).rot q ≠ .identity)]
    have hone : ∏ q : {q // ¬ (S.stage j).rot q ≠ .identity},
        Seed.rotWeight ((S.stage j).rot q) (b && x ((data S) q)) = 1 :=
      Finset.prod_eq_one fun q _ => by rw [not_not.mp q.2, Source.rotWeight_identity]
    rw [hone, mul_one]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [← andMap_scratch S b j x hx q]
    rfl
  · intro j' hj'
    refine Finset.prod_eq_one fun q _ => ?_
    simp only [hj', ↓reduceIte, Source.rotWeight_identity]

theorem sector_tgate (b : Bool) (j : Fin S.tDepth) (χ : Ket (Fin n)) :
    permuteKet (Toffoli.andMap ((family S) j)) (Toffoli.rotateOn ((tRot S) j)
      (permuteKet (Toffoli.andMap ((family S) j)) ((sec S) b χ))) =
      (sec S) b (Source.rotate (fun q => if b then (S.stage j).rot q else .identity) χ) := by
  funext x
  simp only [permuteKet, Toffoli.rotateOn, Toffoli.andMap_involutive _ x]
  rw [sec_apply, sec_apply]
  by_cases hx : (InSec S) b x
  · simp only [hx, ↓reduceIte]
    rw [prod_tRot S b j x hx]
    rfl
  · simp only [hx, ↓reduceIte, mul_zero]

theorem step_sector (b : Bool) (j : Fin S.tDepth) (Φ : Ket (FWire S)) (χ : Ket (Fin n))
    (h : run ((carry S) j) Φ = (sec S) b χ) :
    run ((carry S) (j.val + 1)) ((stepF S) Φ j) = (sec S) b ((stepG S) b χ j) := by
  have hY := sec_auxClean S b (run (S.stage j).clifford χ) j
  have hA : run ((cliffA S) j) Φ =
      run ((enc S) j) (run [(hs S) j] ((sec S) b (run (S.stage j).clifford χ))) := by
    rw [cliffA, run_append, run_append, run_append, h, run_lift]
  simp only [stepF, wtriple, List.foldl_cons, List.foldl_nil]
  rw [hA, cliffB, run_append, toffoli_stage S j _ hY, cliffC, run_append, carry_succ, run_append,
    toffoli_stage S j _ (Toffoli.auxClean_rotateOn _ _ _ (Toffoli.auxClean_permute _ _ hY)),
    sector_tgate]
  rfl

/-! ### All stages -/

theorem fold_sector (b : Bool) : ∀ (m a : ℕ), a + m = S.tDepth → ∀ (Φ : Ket (FWire S)) (χ : Ket (Fin n)),
    run ((carry S) a) Φ = (sec S) b χ →
      run ((carry S) S.tDepth) (((List.finRange S.tDepth).drop a).foldl (stepF S) Φ) =
        (sec S) b (((List.finRange S.tDepth).drop a).foldl ((stepG S) b) χ) := by
  intro m
  induction m with
  | zero =>
    intro a ha Φ χ h
    rw [add_zero] at ha
    subst ha
    rw [List.drop_of_length_le (by simp)]
    exact h
  | succ m ih =>
    intro a ha Φ χ h
    have hlt : a < (List.finRange S.tDepth).length := by rw [List.length_finRange]; omega
    rw [List.drop_eq_getElem_cons hlt, List.foldl_cons, List.foldl_cons]
    apply ih (a + 1) (by omega)
    have := step_sector S b (List.finRange S.tDepth)[a] Φ χ (by simpa using h)
    simpa using this

theorem stages_foldl {β : Type*} (f : β → Stage n → β) (init : β) :
    S.stages.foldl f init = (List.finRange S.tDepth).foldl (fun acc j => f acc (S.stage j)) init := by
  conv_lhs => rw [← List.ofFn_get S.stages, List.ofFn_eq_map]
  rw [List.foldl_map]
  rfl

theorem rotate_identity (χ : Ket (Fin n)) : Source.rotate (fun _ => .identity) χ = χ := by
  funext x
  simp [Source.rotate, Source.rotWeight_identity]

theorem wrun_sector (b : Bool) (φ : Ket (Fin n)) :
    (wrun S) ((sec S) b φ) = (sec S) b (if b then S.run φ else S.clifford0 φ) := by
  rw [wrun, List.foldl_flatMap, cliffLast, run_append]
  have := fold_sector S b S.tDepth 0 (by omega) ((sec S) b φ) φ rfl
  rw [List.drop_zero] at this
  change run ((lift S) S.last) (run ((carry S) S.tDepth)
    ((List.finRange S.tDepth).foldl (stepF S) ((sec S) b φ))) = _
  rw [this, run_lift]
  congr 1
  cases b
  · have hG : (stepG S) false = fun acc j => run (S.stage j).clifford acc := by
      funext acc j
      simp only [stepG, Bool.false_eq_true, ↓reduceIte, rotate_identity]
    simp only [Source.clifford0, stages_foldl, hG, Bool.false_eq_true, ↓reduceIte]
  · have hG : (stepG S) true = fun acc j => Source.rotate (S.stage j).rot (run (S.stage j).clifford acc) := by
      funext acc j
      simp only [stepG, ↓reduceIte]
    simp only [Source.run, stages_foldl, hG, ↓reduceIte]

/-- Sector lemma (`cor:main-from-hd`): on clean scratch, `Ũ` acts as `U` when
all flags are `1` and as `C_0` when all flags are `0`, and returns all scratch
and auxiliary wires to `0`. -/
theorem flag_sector (b : Bool) (φ : Ket (Fin n)) :
    (flagSource S).run (relabel (e S) (tensor (tensor φ (basis fun _ => b)) (basis ((resBits S) b)))) =
      relabel (e S) (tensor (tensor (if b then S.run φ else S.clifford0 φ) (basis fun _ => b))
        (basis ((resBits S) b))) := by
  have := wrun_sector S b φ
  rw [sec, sec] at this
  rw [run_toFin, this]

/-! ## The flag pass -/

/-- The fanout copying the driver onto every gate flag `f_g`. -/
def fanGate : Gate (FWire S) :=
  .fanout (drv S) (Finset.univ.map ⟨(flag S), fun a b h => by simpa [flag] using h⟩)
    (by rw [Finset.mem_map]; rintro ⟨g, -, h⟩; exact Sum.inr_ne_inl h)

/-- The exterior of the flag pass: one fanout layer, before and after `Ũ`. -/
noncomputable def fanout : Program (Fin (width S)) :=
  (toFin S) [⟨[(fanGate S)], List.pairwise_singleton _ _⟩]

/-! ### Linearity -/

theorem run_add {W : Type*} [DecidableEq W] (p : Program W) (ψ φ : Ket W) :
    run p (ψ + φ) = run p ψ + run p φ := by
  rw [← linearRun_apply, ← linearRun_apply, ← linearRun_apply, map_add]

theorem source_run_add {N : ℕ} (T : Source N) (ψ φ : Ket (Fin N)) :
    T.run (ψ + φ) = T.run ψ + T.run φ := by
  rw [← T.program_run, ← T.program_run, ← T.program_run, run_add]

theorem action_add {A F : Type} [DecidableEq A] [DecidableEq F] [Fintype A] [Fintype F]
    (label : A → F) (p : Program A) (ψ φ : Ket (A ⊕ F)) :
    FlagEncoding.action label p (ψ + φ) =
      FlagEncoding.action label p ψ + FlagEncoding.action label p φ := by
  induction p generalizing ψ φ with
  | nil => rfl
  | cons l p ih =>
    simp only [FlagEncoding.action]
    rw [← ih]
    congr 1
    funext v
    simp only [FlagEncoding.clockAction, Pi.add_apply, run_add, mul_add]

theorem tensor_add_left {A B : Type*} (ψ ψ' : Ket A) (φ : Ket B) :
    tensor (ψ + ψ') φ = tensor ψ φ + tensor ψ' φ := by
  funext x
  simp only [tensor, Pi.add_apply, add_mul]

theorem relabel_add {A B : Type*} (f : A ≃ B) (ψ φ : Ket A) :
    relabel f (ψ + φ) = relabel f ψ + relabel f φ := rfl

/-- A ket on data and driver splits by the driver bit. -/
theorem split_driver (ψ : Ket (Fin n ⊕ Flags PEmpty)) :
    ψ = tensor (fun y => ψ (Sum.elim y fun _ => false)) (basis fun _ => false) +
      tensor (fun y => ψ (Sum.elim y fun _ => true)) (basis fun _ => true) := by
  classical
  funext x
  have hc : ∀ c : Bool, (x ∘ Sum.inr = fun _ => c) ↔ x (.inr (.inl ())) = c := by
    intro c
    constructor
    · intro h; exact congrFun h (.inl ())
    · intro h; funext f; rcases f with ⟨⟩ | f
      · exact h
      · exact f.elim
  have hx : ∀ c : Bool, x (.inr (.inl ())) = c → Sum.elim (x ∘ Sum.inl) (fun _ => c) = x := by
    intro c h
    funext w
    rcases w with q | ⟨⟩ | f
    · rfl
    · exact h.symm
    · exact f.elim
  simp only [Pi.add_apply, tensor, basis, hc]
  cases h : x (.inr (.inl ())) <;> simp [hx _ h]

/-! ### The driver fanout -/

theorem secAt_apply (b c : Bool) (χ : Ket (Fin n)) (x : FWire S → Bool) :
    tensor (tensor χ (basis fun _ => b)) (basis ((resBits S) c)) x =
      if x (drv S) = b ∧ ∀ r, x (.inr r) = (resBits S) c r then χ (fun q => x ((data S) q))
      else 0 := by
  classical
  have h1 : ((x ∘ Sum.inl) ∘ Sum.inr = fun _ => b) ↔ x (drv S) = b := by
    constructor
    · intro h; exact congrFun h (.inl ())
    · intro h; funext f; rcases f with ⟨⟩ | f
      · exact h
      · exact f.elim
  have h2 : (x ∘ Sum.inr = (resBits S) c) ↔ ∀ r, x (.inr r) = (resBits S) c r := funext_iff
  simp only [tensor, basis]
  simp only [h1, h2]
  by_cases hd : x (drv S) = b <;> by_cases hr : ∀ r, x (.inr r) = (resBits S) c r <;>
    simp [hd, hr] <;> rfl

theorem fan_act (b c : Bool) (χ : Ket (Fin n)) :
    (fanGate S).act (tensor (tensor χ (basis fun _ => b)) (basis ((resBits S) c))) =
      tensor (tensor χ (basis fun _ => b)) (basis ((resBits S) (xor c b))) := by
  funext x
  simp only [fanGate, Gate.act]
  rw [secAt_apply, secAt_apply]
  have hflip : ∀ w, flipTargets (drv S) (Finset.univ.map ⟨(flag S), fun a b h => by simpa [flag] using h⟩)
      x w = if ∃ g, w = (flag S) g then xor (x w) (x (drv S)) else x w := by
    intro w
    simp only [flipTargets, Finset.mem_map, Finset.mem_univ, true_and]
    congr 1
    exact propext ⟨fun ⟨g, hg⟩ => ⟨g, hg.symm⟩, fun ⟨g, hg⟩ => ⟨g, hg.symm⟩⟩
  have hd : flipTargets (drv S) (Finset.univ.map ⟨(flag S), fun a b h => by simpa [flag] using h⟩)
      x (drv S) = x (drv S) := by
    rw [hflip, ite_eq_right]
    rintro ⟨g, hg⟩
    exact Sum.inl_ne_inr hg
  have hq : ∀ q, flipTargets (drv S) (Finset.univ.map ⟨(flag S), fun a b h => by simpa [flag] using h⟩)
      x ((data S) q) = x ((data S) q) := by
    intro q
    rw [hflip, ite_eq_right]
    rintro ⟨g, hg⟩
    exact Sum.inl_ne_inr hg
  simp only [hd, hq]
  congr 1
  apply propext
  apply and_congr_right
  intro hb
  apply forall_congr'
  intro r
  rcases r with g | r
  · rw [hflip, ite_eq_left ⟨g, rfl⟩, hb]
    simp only [resBits]
    cases b <;> cases c <;> simp
  · rw [hflip, ite_eq_right (by rintro ⟨g, hg⟩; exact Sum.inr_ne_inl (Sum.inr_injective hg))]
    exact Iff.rfl

theorem resBits_false : (resBits S) false = fun _ => false := by
  funext r; rcases r with _ | _ <;> rfl

theorem run_fanout (b c : Bool) (χ : Ket (Fin n)) :
    run (fanout S) (relabel (e S) (tensor (tensor χ (basis fun _ => b)) (basis ((resBits S) c)))) =
      relabel (e S) (tensor (tensor χ (basis fun _ => b)) (basis ((resBits S) (xor c b)))) := by
  rw [fanout, toFin, rename_run, run_singleton]
  exact congrArg (relabel (e S)) (fan_act S b c χ)

theorem pass_sector (p : Program (Fin n)) (hrun : ∀ ψ, S.run ψ = run p ψ)
    (hcl : ∀ ψ, S.clifford0 ψ = run (Paper.Restoration.cliffordPart p) ψ)
    (b : Bool) (φ : Ket (Fin n)) :
    run (fanout S) ((flagSource S).run (run (fanout S)
      (relabel (e S) (tensor (tensor φ (basis fun _ => b)) (basis fun _ => false))))) =
      relabel (e S) (tensor (FlagEncoding.action driver p (tensor φ (basis fun _ => b)))
        (basis fun _ => false)) := by
  rw [← resBits_false, run_fanout, Bool.false_xor, flag_sector, run_fanout, Bool.xor_self,
    FlagEncoding.action_sector]
  congr 3
  have hb : ((fun _ => b) ∘ driver : Fin n → Bool) = fun _ => b := rfl
  rw [hb]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hcl φ
  · have hid : (FlagEncoding.selected (fun _ => true) : Layer (Fin n) → Layer (Fin n)) = id :=
      funext FlagEncoding.all_one
    simp only [↓reduceIte, hid, List.map_id]
    exact hrun φ

/-- The flag pass `flagged driver p → Ũ` (`cor:main-from-hd`): a fresh
register for the gate flags, scratch and auxiliaries, no preparation, and the
driver fanout before and after `Ũ`. -/
noncomputable def pass (p : Program (Fin n)) (hrun : ∀ ψ, S.run ψ = run p ψ)
    (hcl : ∀ ψ, S.clifford0 ψ = run (Paper.Restoration.cliffordPart p) ψ) :
    Paper.Composition.Pass (Paper.Composition.flagged driver p) (srcActive (flagSource S)) where
  resource := ⟨Res S, inferInstance, inferInstance⟩
  layout := (e S)
  prep := []
  before := (fanout S)
  after := (fanout S)
  transcript := basis fun _ => false
  correct := by
    intro ψ
    change run (fanout S) ((flagSource S).run (run (fanout S)
      (relabel (e S) (tensor ψ (basis fun _ => false))))) =
      relabel (e S) (tensor (FlagEncoding.action driver p ψ) (basis fun _ => false))
    rw [split_driver ψ]
    simp only [tensor_add_left, relabel_add, run_add, source_run_add, action_add]
    rw [pass_sector S p hrun hcl, pass_sector S p hrun hcl]

variable (p : Program (Fin n)) (hrun : ∀ ψ, S.run ψ = run p ψ)
  (hcl : ∀ ψ, S.clifford0 ψ = run (Paper.Restoration.cliffordPart p) ψ)

theorem pass_cliffords : ((pass S) p hrun hcl).cliffords := by
  have h : Paper.Composition.CliffordProgram (fanout S) := by
    intro l hl g hg
    simp only [fanout, toFin, List.map_cons, List.map_nil, List.mem_singleton] at hl
    subst hl
    simp only [Layer.rename, List.map_cons, List.map_nil, List.mem_singleton] at hg
    subst hg
    rfl
  exact ⟨h, h⟩

theorem pass_prep : depth ((pass S) p hrun hcl).prep = 0 := rfl

theorem pass_unprep : depth ((pass S) p hrun hcl).unprep = 0 := rfl

theorem pass_width :
    Fintype.card ((pass S) p hrun hcl).resource.Wire = 2 * Fintype.card S.TSite + 4 * S.tMax :=
  card_res S

end Flag

end DepthReduction.Manuscript

module

public import DepthReduction.Manuscript.SparseOps
public import DepthReduction.SpreadProgram
public import DepthReduction.SeedBranch
public import DepthReduction.SeedSize
public import DepthReduction.DirtyToClean

/-! # The source model `U = C_{d+1} T_d C_d ⋯ T_1 C_1`

Source circuits of `lem:relayed` and `thm:main` (`construction.tex`,
`counting.tex`, proof of `cor:main-from-hd`).

A `Source N` on `N` qubits is a list of `d` stages `(C_j, T_j)` followed by a
final Clifford `C_{d+1}`. Each `C_j` is an arbitrary native Clifford program
(`GeneralClifford.IsClifford`, no `T` gates) and each `T_j` is a layer of
gates from `{T, T†}`, recorded per qubit as a `Seed.Rotation`
(`identity`, `T`, `invT`). Since the native gate set has no `T†`, the source
unitary is given semantically:

* `Source.run`: `U ψ = C_{d+1} T_d C_d ⋯ T_1 C_1 ψ`, where a rotation layer
  multiplies the basis amplitude `x` by `∏_q ω^{± x_q}` (`Seed.rotWeight`);
* `Source.clifford0`: the Clifford product `C_0 = C_{d+1} ⋯ C_1`
  (`cor:main-from-hd`);
* `Source.program`: a native program for `U`, writing `T†` as `T^7`, with
  `program_run` and `program_clifford0` (`cliffordPart` deletes all `T`s).

The spread hypothesis of `thm:main` / `lem:relayed` is `Source.Sparse ℓ`: every
`C_j` (including `C_{d+1}`) has spread at most `ℓ` (`def:spread`). The frame
maps `M_j` enter the relayed chain through `Source.blocks`, whose transfer rows
are the nonzero columns `Spread.transfers C_j` of each row of `M_{C_j}`.

The two sources of `thm:main`:

* `ofSpread`: an existing `Seed.Native.Spread.Source n b` (T-depth `d`, every
  `C_j` of spread at most `b`), the spread clause;
* `ofOrdinary`: a bounded-arity circuit of ordinary depth `D`, split clock layer
  by clock layer into its Clifford gates followed by its `T` gates ("inserting
  empty `T` layers where needed", `introduction.tex`), giving `d = D` and spread
  at most `4`.

`τ_j` is `tCount j`, `τ = Σ_j τ_j = |TSite|`, and `t_max` is `tMax`.
-/

@[expose] public section

namespace DepthReduction.Manuscript

open Circuit

/-- One source stage `(C_j, T_j)`: a Clifford program followed by a layer of
`T`/`T†` rotations. -/
structure Stage (N : ℕ) where
  clifford : Program (Fin N)
  isClifford : GeneralClifford.IsClifford clifford
  rot : Fin N → Seed.Rotation

/-- A source circuit `U = C_{d+1} T_d C_d ⋯ T_1 C_1`: `d` stages and the final
Clifford `C_{d+1}`. -/
structure Source (N : ℕ) where
  stages : List (Stage N)
  last : Program (Fin N)
  lastClifford : GeneralClifford.IsClifford last

namespace Source

variable {N : ℕ} (S : Source N)

/-- The rotation layer `T_j` acting on amplitudes: `|x⟩ ↦ ∏_q ω^{±x_q} |x⟩`. -/
noncomputable def rotate (r : Fin N → Seed.Rotation) (ψ : Ket (Fin N)) : Ket (Fin N) :=
  fun x => (∏ q, Seed.rotWeight (r q) (x q)) * ψ x

/-- The source unitary `U = C_{d+1} T_d C_d ⋯ T_1 C_1`. -/
noncomputable def run (ψ : Ket (Fin N)) : Ket (Fin N) :=
  Circuit.run S.last (S.stages.foldl (fun φ st => rotate st.rot (Circuit.run st.clifford φ)) ψ)

/-- The Clifford product `C_0 = C_{d+1} ⋯ C_1` (all rotations removed). -/
noncomputable def clifford0 (ψ : Ket (Fin N)) : Ket (Fin N) :=
  Circuit.run S.last (S.stages.foldl (fun φ st => Circuit.run st.clifford φ) ψ)

/-- The `T`-depth `d`. -/
def tDepth : ℕ := S.stages.length

/-- Stage `j` (0-based), i.e. the paper's `(C_{j+1}, T_{j+1})`. -/
def stage (j : Fin S.tDepth) : Stage N := S.stages.get j

/-- `C_{j+1}` for `j < d`, and `C_{d+1}` for `j = d`. -/
def cliff (j : Fin (S.tDepth + 1)) : Program (Fin N) :=
  if h : j.val < S.tDepth then (S.stage ⟨j.val, h⟩).clifford else S.last

theorem cliff_ok (j : Fin (S.tDepth + 1)) : GeneralClifford.IsClifford (S.cliff j) := by
  unfold cliff
  split
  · exact (S.stage _).isClifford
  · exact S.lastClifford

/-! ## A native program for the source -/

/-- Layer `k` of the native rotation block of `T_j`: `T` on the `T`-qubits at
`k = 0` and on the `T†`-qubits at every `k < 7` (`T† = T^7`). -/
noncomputable def rotLayer (r : Fin N → Seed.Rotation) (k : ℕ) : Circuit.Layer (Fin N) :=
  ⟨(Finset.univ.filter fun q => (r q = .T ∧ k = 0) ∨ r q = .invT).toList.map Gate.T, by
    apply List.Pairwise.map _ _ (Finset.nodup_toList _)
    intro a b hab
    simpa [Gate.support] using hab⟩

/-- The native program of one stage: `C_j` followed by seven rotation layers. -/
noncomputable def stageProgram (st : Stage N) : Program (Fin N) :=
  st.clifford ++ (List.range 7).map (rotLayer st.rot)

/-- A native program for `U` (with `T† = T^7`). -/
noncomputable def program : Program (Fin N) :=
  S.stages.flatMap stageProgram ++ S.last

/-! ## Spread and the relayed blocks -/

/-- `def:spread` for the source: every `C_j`, including `C_{d+1}`, has spread
at most `ℓ`. -/
def Sparse (ℓ : ℕ) : Prop :=
  (∀ st ∈ S.stages, Seed.Native.Spread.Sparse st.clifford ℓ) ∧
    Seed.Native.Spread.Sparse S.last ℓ

/-- The `d + 1` blocks of the relayed chain (`lem:relayed`(a)): block `j < d`
has the rotations of `T_{j+1}` and the frame map of `C_{j+1}`; the final block
has no rotations and the frame map of `C_{d+1}`. -/
noncomputable def blocks : List (Seed.Layer N) :=
  S.stages.map (fun st => ⟨st.rot, Seed.Native.Spread.transfers st.clifford⟩) ++
    [⟨fun _ => .identity, Seed.Native.Spread.transfers S.last⟩]

/-- The non-identity rotation sites `(j, q)`, i.e. the `τ` gates of `{T, T†}`. -/
abbrev TSite := Σ j : Fin S.tDepth, {q : Fin N // (S.stage j).rot q ≠ .identity}

/-- `τ_j` (0-based stage index; `0` past the last stage, so `τ_{d+1} = 0`). -/
def tCount (j : ℕ) : ℕ :=
  match S.stages[j]? with
  | some st => (Finset.univ.filter fun q => st.rot q ≠ .identity).card
  | none => 0

/-- `t_max`, the largest number of `T^{±1}` gates in any single layer. -/
def tMax : ℕ := Finset.univ.sup fun j : Fin S.tDepth => S.tCount j

/-! ## Basic facts -/

theorem run_def (ψ : Ket (Fin N)) :
    S.run ψ = Circuit.run S.last
      (S.stages.foldl (fun φ st => rotate st.rot (Circuit.run st.clifford φ)) ψ) := rfl

theorem blocks_length : S.blocks.length = S.tDepth + 1 := by
  simp [blocks, tDepth]

theorem tCount_fin (j : Fin S.tDepth) :
    S.tCount j = (Finset.univ.filter fun q => (S.stage j).rot q ≠ .identity).card := by
  unfold tCount
  rw [List.getElem?_eq_getElem j.isLt]
  rfl

theorem tCount_of_le {j : ℕ} (h : S.tDepth ≤ j) : S.tCount j = 0 := by
  simp [tCount, List.getElem?_eq_none (show S.stages.length ≤ j from h)]

theorem tCount_le (j : ℕ) : S.tCount j ≤ N := by
  unfold tCount
  split
  · exact (Finset.card_filter_le _ _).trans (by simp)
  · exact Nat.zero_le _

theorem tCount_le_tMax (j : Fin S.tDepth) : S.tCount j ≤ S.tMax :=
  Finset.le_sup (f := fun j : Fin S.tDepth => S.tCount j) (Finset.mem_univ j)

theorem tMax_le : S.tMax ≤ N :=
  Finset.sup_le fun j _ => S.tCount_le j

theorem card_TSite : Fintype.card S.TSite = ∑ j : Fin S.tDepth, S.tCount j := by
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tCount_fin, Fintype.card_subtype]

theorem card_TSite_le : Fintype.card S.TSite ≤ N * S.tDepth := by
  rw [card_TSite]
  calc ∑ j : Fin S.tDepth, S.tCount j ≤ ∑ _j : Fin S.tDepth, N :=
        Finset.sum_le_sum fun j _ => S.tCount_le j
    _ = N * S.tDepth := by simp [Nat.mul_comm]

/-! ## Rotation weights -/

theorem rotWeight_false (r : Seed.Rotation) : Seed.rotWeight r false = 1 := by
  cases r <;> rfl

theorem rotWeight_identity (b : Bool) : Seed.rotWeight .identity b = 1 := by
  cases b <;> rfl

theorem rotWeight_T : Seed.rotWeight .T true = eighthRoot := by
  change eighthRoot ^ 1 = eighthRoot
  exact pow_one _

theorem rotWeight_invT : Seed.rotWeight .invT true = eighthRoot ^ 7 := rfl

/-- `rotate` for a layer of `T` gates only (no `T†`), in the form of
`Seed.ofPhysical_action`. -/
theorem rotate_of_noInv (r : Fin N → Seed.Rotation) (hr : ∀ q, r q ≠ .invT)
    (ψ : Ket (Fin N)) (y : Fin N → Bool) :
    rotate r ψ y = (∏ q, if r q = .T ∧ y q then eighthRoot else 1) * ψ y := by
  unfold rotate
  congr 1
  refine Finset.prod_congr rfl fun q _ => ?_
  have := hr q
  cases h : r q <;> cases hy : y q <;> simp_all [rotWeight_false, rotWeight_identity, rotWeight_T]

/-! ## The native program -/

private theorem sweep_T (qs : List (Fin N)) (φ : Ket (Fin N)) (y : Fin N → Bool) :
    sweep (qs.map Gate.T) φ y = (qs.map fun q => if y q then eighthRoot else 1).prod * φ y := by
  induction qs generalizing φ with
  | nil => simp
  | cons q qs ih =>
    rw [List.map_cons, sweep_cons, ih]
    simp only [Gate.act, List.map_cons, List.prod_cons]
    ring

private theorem run_rotLayers (r : Fin N → Seed.Rotation) (ks : List ℕ) (φ : Ket (Fin N))
    (y : Fin N → Bool) :
    Circuit.run (ks.map (rotLayer r)) φ y =
      (ks.map fun k => ∏ q, if (r q = .T ∧ k = 0) ∨ r q = .invT then
        (if y q then eighthRoot else 1) else 1).prod * φ y := by
  induction ks generalizing φ with
  | nil => simp
  | cons k ks ih =>
    rw [List.map_cons, run_cons, ih, List.map_cons, List.prod_cons]
    simp only [rotLayer, sweep_T, Finset.prod_map_toList]
    rw [Finset.prod_filter]
    ring

theorem run_rotBlock (r : Fin N → Seed.Rotation) (φ : Ket (Fin N)) :
    Circuit.run ((List.range 7).map (rotLayer r)) φ = rotate r φ := by
  funext y
  rw [run_rotLayers, rotate]
  congr 1
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  cases h : r q <;> cases hy : y q <;> simp [rotWeight_false, rotWeight_identity, rotWeight_T,
    rotWeight_invT]
  ring

private theorem run_flatMap (sts : List (Stage N)) (ψ : Ket (Fin N)) :
    Circuit.run (sts.flatMap stageProgram) ψ =
      sts.foldl (fun φ st => rotate st.rot (Circuit.run st.clifford φ)) ψ := by
  induction sts generalizing ψ with
  | nil => rfl
  | cons st sts ih =>
    rw [List.flatMap_cons, run_append, ih, List.foldl_cons, stageProgram, run_append, run_rotBlock]

theorem program_run (ψ : Ket (Fin N)) : Circuit.run S.program ψ = S.run ψ := by
  rw [program, run_append, run_flatMap]
  rfl

/-- `cliffordPart` leaves a Clifford program unchanged. -/
theorem cliffordPart_of_clifford {p : Program (Fin N)} (hp : GeneralClifford.IsClifford p) :
    Paper.Restoration.cliffordPart p = p := by
  unfold Paper.Restoration.cliffordPart
  conv_rhs => rw [← List.map_id p]
  refine List.map_congr_left fun l hl => ?_
  obtain ⟨gs, dis⟩ := l
  simp only [FlagEncoding.selected, id, Circuit.Layer.mk.injEq]
  refine List.filter_eq_self.mpr fun g hg => ?_
  cases g with
  | T i => exact absurd rfl (hp _ hl _ hg i)
  | _ => rfl

private theorem run_cliffordPart_rotBlock (r : Fin N → Seed.Rotation) (φ : Ket (Fin N)) :
    Circuit.run (Paper.Restoration.cliffordPart ((List.range 7).map (rotLayer r))) φ = φ := by
  unfold Paper.Restoration.cliffordPart
  generalize List.range 7 = ks
  induction ks generalizing φ with
  | nil => rfl
  | cons k ks ih =>
    rw [List.map_cons, List.map_cons, run_cons]
    convert ih φ using 2
    simp only [FlagEncoding.selected, rotLayer]
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    · intro g hg
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hg
      simp [FlagEncoding.keep, FlagEncoding.tWire]

theorem program_clifford0 (ψ : Ket (Fin N)) :
    Circuit.run (Paper.Restoration.cliffordPart S.program) ψ = S.clifford0 ψ := by
  have hsplit : ∀ p q : Program (Fin N), Paper.Restoration.cliffordPart (p ++ q) =
      Paper.Restoration.cliffordPart p ++ Paper.Restoration.cliffordPart q :=
    fun p q => List.map_append ..
  rw [program, hsplit, run_append, cliffordPart_of_clifford S.lastClifford, clifford0]
  congr 1
  generalize S.stages = sts
  induction sts generalizing ψ with
  | nil => rfl
  | cons st sts ih =>
    rw [List.flatMap_cons, hsplit, run_append, ih, List.foldl_cons, stageProgram, hsplit,
      run_append, run_cliffordPart_rotBlock, cliffordPart_of_clifford st.isClifford]

end Source

/-! ## Spread sources (`thm:main`, second bound) -/

open Seed.Native.Spread in
/-- An existing bounded-spread source as a `Source`: its `T` layers become
rotations `T` (no `T†` occurs in `Spread.Source`). -/
def ofSpread {n b : ℕ} : Seed.Native.Spread.Source n b → Source n
  | .finish p cl _ => ⟨[], p, cl⟩
  | .step p cl _ t _ r =>
    ⟨⟨p, cl, (Seed.ofPhysical t).rotation⟩ :: (ofSpread r).stages, (ofSpread r).last,
      (ofSpread r).lastClifford⟩

private theorem ofPhysical_noInv {n : ℕ} (t : Circuit.Layer (Fin n)) (q : Fin n) :
    (Seed.ofPhysical t).rotation q ≠ .invT := by
  simp only [Seed.ofPhysical]
  split <;> simp

private theorem cliffordGates_onlyT {n : ℕ} (t : Circuit.Layer (Fin n))
    (ht : Seed.Native.Spread.OnlyT t) : Seed.cliffordGates t.gates = [] := by
  refine List.filter_eq_nil_iff.mpr fun g hg => ?_
  obtain ⟨i, rfl⟩ := ht g hg
  simp

private theorem run_onlyT {n : ℕ} (t : Circuit.Layer (Fin n)) (ht : Seed.Native.Spread.OnlyT t)
    (φ : Ket (Fin n)) : Circuit.run [t] φ = Source.rotate (Seed.ofPhysical t).rotation φ := by
  funext y
  rw [Seed.ofPhysical_action, cliffordGates_onlyT t ht, sweep_nil,
    Source.rotate_of_noInv _ (ofPhysical_noInv t)]

theorem ofSpread_run {n b : ℕ} (s : Seed.Native.Spread.Source n b) (ψ : Ket (Fin n)) :
    (ofSpread s).run ψ = Circuit.run s.flatten ψ := by
  induction s generalizing ψ with
  | finish p cl sp => rfl
  | step p cl sp t ht r ih =>
    change (ofSpread r).run (Source.rotate _ (Circuit.run p ψ)) = _
    rw [ih, Seed.Native.Spread.Source.flatten, run_append, run_cons, ← run_singleton,
      run_onlyT t ht]

theorem ofSpread_clifford0 {n b : ℕ} (s : Seed.Native.Spread.Source n b) (ψ : Ket (Fin n)) :
    (ofSpread s).clifford0 ψ = Circuit.run (Paper.Restoration.cliffordPart s.flatten) ψ := by
  induction s generalizing ψ with
  | finish p cl sp =>
    change Circuit.run p ψ = _
    rw [Seed.Native.Spread.Source.flatten, Source.cliffordPart_of_clifford cl]
  | step p cl sp t ht r ih =>
    change (ofSpread r).clifford0 (Circuit.run p ψ) = _
    rw [ih, Seed.Native.Spread.Source.flatten]
    unfold Paper.Restoration.cliffordPart
    rw [List.map_append, List.map_cons, run_append, run_cons]
    have hp := Source.cliffordPart_of_clifford cl
    unfold Paper.Restoration.cliffordPart at hp
    rw [hp]
    congr 1
    simp only [FlagEncoding.selected]
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    · intro g hg
      obtain ⟨i, rfl⟩ := ht g hg
      simp [FlagEncoding.keep, FlagEncoding.tWire]

theorem ofSpread_tDepth {n b : ℕ} (s : Seed.Native.Spread.Source n b) :
    (ofSpread s).tDepth = s.tDepth := by
  induction s with
  | finish => rfl
  | step p cl sp t ht r ih =>
    change (ofSpread r).stages.length + 1 = r.tDepth + 1
    rw [← ih]
    rfl

theorem ofSpread_sparse {n b : ℕ} (s : Seed.Native.Spread.Source n b) : (ofSpread s).Sparse b := by
  induction s with
  | finish p cl sp => exact ⟨by simp [ofSpread], sp⟩
  | step p cl sp t ht r ih =>
    refine ⟨fun st hst => ?_, ih.2⟩
    rcases List.mem_cons.mp hst with rfl | h
    · exact sp
    · exact ih.1 st h

/-! ## Ordinary sources (`thm:main`, first bound) -/

/-- One clock layer `l` as a stage: its Clifford gates, then its `T` gates. -/
def ordinaryStage {n : ℕ} (l : Circuit.Layer (Fin n)) : Stage n where
  clifford := [FlagEncoding.selected (fun _ => false) l]
  isClifford := by
    intro l' hl' g hg i hgi
    obtain rfl := List.mem_singleton.mp hl'
    subst hgi
    simp [FlagEncoding.selected, FlagEncoding.keep, FlagEncoding.tWire] at hg
  rot := (Seed.ofPhysical l).rotation

/-- A bounded-arity circuit of ordinary depth `D` as a source of `T`-depth `D`
(each clock layer split into its Clifford gates and its `T` gates; `C_{D+1}`
is empty). -/
def ofOrdinary {n : ℕ} (p : Program (Fin n)) : Source n where
  stages := p.map ordinaryStage
  last := []
  lastClifford := by intro l hl; simp at hl

private theorem cliffordGates_eq {n : ℕ} (gs : List (Gate (Fin n))) :
    Seed.cliffordGates gs = gs.filter (FlagEncoding.keep (fun _ => false)) := by
  refine List.filter_congr fun g _ => ?_
  cases g <;> rfl

private theorem run_ordinaryStage {n : ℕ} (l : Circuit.Layer (Fin n)) (φ : Ket (Fin n)) :
    Source.rotate (ordinaryStage l).rot (Circuit.run (ordinaryStage l).clifford φ) =
      Circuit.run [l] φ := by
  funext y
  show Source.rotate (Seed.ofPhysical l).rotation
    (Circuit.run [FlagEncoding.selected (fun _ => false) l] φ) y = _
  rw [Seed.ofPhysical_action, Source.rotate_of_noInv _ (ofPhysical_noInv l), cliffordGates_eq]
  rfl

theorem ofOrdinary_run {n : ℕ} (p : Program (Fin n)) (ψ : Ket (Fin n)) :
    (ofOrdinary p).run ψ = Circuit.run p ψ := by
  change Circuit.run [] ((p.map ordinaryStage).foldl _ ψ) = _
  rw [run_nil]
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih =>
    rw [List.map_cons, List.foldl_cons, ih, run_ordinaryStage, ← run_append]
    rfl

theorem ofOrdinary_clifford0 {n : ℕ} (p : Program (Fin n)) (ψ : Ket (Fin n)) :
    (ofOrdinary p).clifford0 ψ = Circuit.run (Paper.Restoration.cliffordPart p) ψ := by
  change Circuit.run [] ((p.map ordinaryStage).foldl _ ψ) = _
  rw [run_nil]
  unfold Paper.Restoration.cliffordPart
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih =>
    rw [List.map_cons, List.foldl_cons, ih, List.map_cons, run_cons]
    rfl

theorem ofOrdinary_tDepth {n : ℕ} (p : Program (Fin n)) : (ofOrdinary p).tDepth = p.length := by
  simp [ofOrdinary, Source.tDepth]

theorem ofOrdinary_sparse {n : ℕ} (p : Program (Fin n))
    (h : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) : (ofOrdinary p).Sparse 4 := by
  refine ⟨fun st hst => ?_, Sparse.mono (by norm_num) Sparse.nil⟩
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hst
  apply Sparse.layer _ 2 (by norm_num)
  intro g hg
  have hg' : g ∈ l.gates := (List.mem_filter.mp hg).1
  have ho := h l hl g hg'
  cases g with
  | H q | S q | T q => simp [Gate.support]
  | cnot c t hc => exact (Finset.card_insert_le _ _).trans (by simp)
  | fanout c qs hc => exact ho.elim

end DepthReduction.Manuscript

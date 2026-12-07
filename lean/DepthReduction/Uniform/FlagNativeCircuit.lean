module

public import DepthReduction.DirtyToClean
public import DepthReduction.Manuscript.Toffoli
public import DepthReduction.Uniform.TerminalMergePrefixJoin

/-! # Clean native flagged circuit on `7 * n + 1` wires

Given any native circuit `p : Program (Fin n)` (with arbitrary unbounded
fanout and any `n : ℕ`, including `n = 0`), `flagNative p` is a clean
native circuit on `Fin (7 * n + 1)` with exact depth `2 + 26 * p.length`.

Wire layout on `Fin (7 * n + 1)`:
- `0 .. n - 1`: data wire `q`
- `n`: single driver wire `drv`
- `n + 1 + q`: per-wire flag copy `f_q`
- `2 * n + 1 + q`: per-wire clean scratch `s_q`
- `3 * n + 1 + 4 * q + i` (`i : Fin 4`): per-wire Selinger auxiliaries `a_{q,i}`

On `flagInput ψ b` (data `ψ`, driver `b`, all remaining `6 * n` wires `|0⟩`),
`flagNative p` acts with phase `1` as `run p ψ` when `b = true` and as
`run (Paper.Restoration.cliffordPart p) ψ` when `b = false`, restoring all
`6 * n` ancilla wires cleanly to `|0⟩`.
-/

@[expose] public section

namespace DepthReduction.Uniform.FlagNativeUniform

open Circuit Manuscript Manuscript.Toffoli
open TerminalMergeReceiver (cleanPrefix writePrefixLayout writePrefixClean_iff
  writePrefixLayout_left_val writePrefixLayout_right_val)

/-! ## Wire layout on `Fin (7 * n + 1)` -/

def dataWire {n : ℕ} (q : Fin n) : Fin (7 * n + 1) :=
  ⟨q.val, by omega⟩

def drvWire (n : ℕ) : Fin (7 * n + 1) :=
  ⟨n, by omega⟩

def flagWire {n : ℕ} (q : Fin n) : Fin (7 * n + 1) :=
  ⟨n + 1 + q.val, by omega⟩

def scratchWire {n : ℕ} (q : Fin n) : Fin (7 * n + 1) :=
  ⟨2 * n + 1 + q.val, by omega⟩

def auxWire {n : ℕ} (q : Fin n) (i : Fin 4) : Fin (7 * n + 1) :=
  ⟨3 * n + 1 + 4 * q.val + i.val, by omega⟩

def dataEmb (n : ℕ) : Fin n ↪ Fin (7 * n + 1) :=
  Fin.castLEEmb (by omega : n ≤ 7 * n + 1)

theorem dataEmb_apply {n : ℕ} (q : Fin n) : dataEmb n q = dataWire q := rfl

def selingerWireFun {n : ℕ} (q : Fin n) (k : Fin 7) : Fin (7 * n + 1) :=
  match k.val with
  | 0 => flagWire q
  | 1 => dataWire q
  | 2 => scratchWire q
  | 3 => auxWire q 0
  | 4 => auxWire q 1
  | 5 => auxWire q 2
  | _ => auxWire q 3

theorem selingerWireFun_eq_iff {n : ℕ} {q q' : Fin n} {a b : Fin 7} :
    selingerWireFun q a = selingerWireFun q' b ↔ q = q' ∧ a = b := by
  constructor
  · intro h
    fin_cases a <;> fin_cases b <;>
      simp [selingerWireFun, flagWire, dataWire, scratchWire, auxWire, Fin.ext_iff] at h ⊢ <;>
      omega
  · rintro ⟨rfl, rfl⟩; rfl

def selingerWire {n : ℕ} (q : Fin n) : Fin 7 ↪ Fin (7 * n + 1) :=
  ⟨selingerWireFun q, fun _ _ h => (selingerWireFun_eq_iff.mp h).2⟩

def selingerBlock {n : ℕ} (q : Fin n) : Toffoli.Block (Fin (7 * n + 1)) :=
  ⟨selingerWire q⟩

theorem flagWire_injective {n : ℕ} : Function.Injective (@flagWire n) := by
  intro a b h
  have := congrArg Fin.val h
  simp only [flagWire] at this
  exact Fin.ext (by omega)

theorem scratchWire_injective {n : ℕ} : Function.Injective (@scratchWire n) := by
  intro a b h
  have := congrArg Fin.val h
  simp only [scratchWire] at this
  exact Fin.ext (by omega)

theorem dataWire_injective {n : ℕ} : Function.Injective (@dataWire n) := by
  intro a b h
  have := congrArg Fin.val h
  simp only [dataWire] at this
  exact Fin.ext this

theorem auxWire_injective {n : ℕ} {q q' : Fin n} {i j : Fin 4}
    (h : auxWire q i = auxWire q' j) : q = q' ∧ i = j := by
  have hv := congrArg Fin.val h
  simp only [auxWire] at hv
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-! ## Explicit native layers and circuit definition -/

def flagTargets (n : ℕ) : Finset (Fin (7 * n + 1)) :=
  ((List.finRange n).map flagWire).toFinset

theorem mem_flagTargets_iff {n : ℕ} (w : Fin (7 * n + 1)) :
    w ∈ flagTargets n ↔ ∃ q : Fin n, flagWire q = w := by
  simp [flagTargets]

theorem drvWire_not_mem_flagTargets (n : ℕ) : drvWire n ∉ flagTargets n := by
  rw [mem_flagTargets_iff]
  rintro ⟨q, hq⟩
  have := congrArg Fin.val hq
  simp only [flagWire, drvWire] at this
  omega

/-- Opening and closing fanout clock: copies `drv` onto `{f_0, ..., f_{n-1}}`.
Works uniformly for all `n : ℕ` (for `n = 0`, targets are `∅`). -/
def fanoutFlagsLayer (n : ℕ) : Layer (Fin (7 * n + 1)) :=
  ⟨[Gate.fanout (drvWire n) (flagTargets n) (drvWire_not_mem_flagTargets n)], by simp⟩

/-- T-gate wires of a layer are pairwise distinct because the layer has disjoint supports. -/
theorem ts_nodup {n : ℕ} (l : Layer (Fin n)) : (FlagEncoding.ts l).Nodup := by
  unfold FlagEncoding.ts
  have h : ∀ gs : List (Gate (Fin n)),
      gs.Pairwise (fun g h => Disjoint g.support h.support) →
      (gs.filterMap FlagEncoding.tWire).Nodup := by
    intro gs hdis
    induction gs with
    | nil => simp
    | cons g gs ih =>
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hdis
      cases g with
      | H _ | S _ | cnot _ _ _ | fanout _ _ _ =>
        simp only [List.filterMap_cons, FlagEncoding.tWire]
        exact ih htail
      | T q =>
        simp only [List.filterMap_cons, FlagEncoding.tWire, List.nodup_cons]
        refine ⟨?_, ih htail⟩
        intro hmem
        obtain ⟨g', hg', htw⟩ := List.mem_filterMap.mp hmem
        cases g' with
        | T q' =>
          simp only [FlagEncoding.tWire, Option.some.injEq] at htw
          subst htw
          exact Finset.disjoint_left.mp (hhead _ hg')
            (Finset.mem_singleton_self q') (Finset.mem_singleton_self q')
        | H _ | S _ | cnot _ _ _ | fanout _ _ _ =>
          simp [FlagEncoding.tWire] at htw
  exact h l.gates l.disjoint

/-- Clock 0 of a layer: all Clifford gates of `l` placed on data wires `0 .. n-1`. -/
def cliffordLayer {n : ℕ} (l : Layer (Fin n)) : Layer (Fin (7 * n + 1)) :=
  (FlagEncoding.selected (fun _ => false) l).rename (dataEmb n)

/-- Parallel Hadamards on `s_q` for `q ∈ qs`. -/
def hScratchLayer {n : ℕ} (qs : List (Fin n)) (hq : qs.Nodup) : Layer (Fin (7 * n + 1)) :=
  ⟨qs.map (fun q => Gate.H (scratchWire q)), by
    apply List.Pairwise.map _ _ hq
    intro a b hab
    simp [Gate.support, scratchWire_injective.ne hab]⟩

/-- The `k`-th Selinger parity fanout gate for wire `q`. -/
def encFanoutGate {n : ℕ} (k : Fin 3) (q : Fin n) : Gate (Fin (7 * n + 1)) :=
  match k.val with
  | 0 => Gate.fanout (flagWire q) {auxWire q 0, auxWire q 1, auxWire q 3} (by
      simp [flagWire, auxWire, Fin.ext_iff]; omega)
  | 1 => Gate.fanout (dataWire q) {auxWire q 0, auxWire q 2, auxWire q 3} (by
      simp [dataWire, auxWire, Fin.ext_iff]; omega)
  | _ => Gate.fanout (scratchWire q) {auxWire q 1, auxWire q 2, auxWire q 3} (by
      simp [scratchWire, auxWire, Fin.ext_iff]; omega)

theorem encFanoutGate_eq_toffoli {n : ℕ} (k : Fin 3) (q : Fin n) :
    encFanoutGate k q = Toffoli.encGate (selingerBlock q) k := by
  fin_cases k
  · simp only [encFanoutGate, Toffoli.encGate, Toffoli.encControl, Toffoli.encTargets,
      selingerBlock, selingerWire]
    congr 1; ext w; simp; tauto
  · simp only [encFanoutGate, Toffoli.encGate, Toffoli.encControl, Toffoli.encTargets,
      selingerBlock, selingerWire]
    congr 1; ext w; simp; tauto
  · simp only [encFanoutGate, Toffoli.encGate, Toffoli.encControl, Toffoli.encTargets,
      selingerBlock, selingerWire]
    congr 1; ext w; simp; tauto

/-- Parallel `k`-th Selinger fanout layer over `qs`. -/
def encFanoutLayer {n : ℕ} (k : Fin 3) (qs : List (Fin n)) (hq : qs.Nodup) :
    Layer (Fin (7 * n + 1)) :=
  ⟨qs.map (encFanoutGate k), by
    apply List.Pairwise.map _ _ hq
    intro a b hab
    rw [encFanoutGate_eq_toffoli, encFanoutGate_eq_toffoli, Finset.disjoint_left]
    intro w ha hb
    obtain ⟨i, rfl⟩ := Toffoli.encGate_support (selingerBlock a) k w ha
    obtain ⟨j, hj⟩ := Toffoli.encGate_support (selingerBlock b) k _ hb
    exact hab (selingerWireFun_eq_iff.mp hj.symm).1⟩

/-- The 7 `T` gates on block `q`. -/
def tAll7Gates {n : ℕ} (q : Fin n) : List (Gate (Fin (7 * n + 1))) :=
  [Gate.T (flagWire q), Gate.T (dataWire q), Gate.T (scratchWire q),
   Gate.T (auxWire q 0), Gate.T (auxWire q 1), Gate.T (auxWire q 2), Gate.T (auxWire q 3)]

private theorem pairwise_flatMap_disjoint {α β : Type*} [DecidableEq β]
    {f : α → List (Gate β)} {xs : List α} (hnd : xs.Nodup)
    (hinner : ∀ a, (f a).Pairwise (fun g h => Disjoint g.support h.support))
    (hcross : ∀ a b, a ≠ b → ∀ g ∈ f a, ∀ h ∈ f b, Disjoint g.support h.support) :
    (xs.flatMap f).Pairwise (fun g h => Disjoint g.support h.support) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨hinner a, ih hnd', ?_⟩
    intro g hg h hh
    obtain ⟨b, hb, hhb⟩ := List.mem_flatMap.mp hh
    have hab : a ≠ b := fun e => ha (e ▸ hb)
    exact hcross a b hab g hg h hhb

/-- Clock 5 of Selinger Toffoli: parallel `T` on all 7 wires of every block `q ∈ qs`. -/
def tAll7Layer {n : ℕ} (qs : List (Fin n)) (hq : qs.Nodup) : Layer (Fin (7 * n + 1)) :=
  ⟨qs.flatMap tAll7Gates, by
    refine pairwise_flatMap_disjoint hq ?_ ?_
    · intro q
      have h7 : tAll7Gates q = (List.finRange 7).map (fun k => Gate.T (selingerWireFun q k)) := by
        simp [tAll7Gates, List.finRange, selingerWireFun]
      rw [h7]
      apply List.Pairwise.map _ _ (List.nodup_finRange 7)
      intro a b hab
      simp only [Gate.support, Finset.disjoint_singleton]
      intro eq
      exact hab (selingerWireFun_eq_iff.mp eq).2
    · intro a b hab g hg h hh
      have hga : ∃ k : Fin 7, g = Gate.T (selingerWireFun a k) := by
        simp only [tAll7Gates, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
        · exact ⟨6, rfl⟩
      have hhb : ∃ k : Fin 7, h = Gate.T (selingerWireFun b k) := by
        simp only [tAll7Gates, List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
        · exact ⟨6, rfl⟩
      obtain ⟨i, rfl⟩ := hga
      obtain ⟨j, rfl⟩ := hhb
      simp only [Gate.support, Finset.disjoint_singleton]
      intro eq
      exact hab (selingerWireFun_eq_iff.mp eq).1⟩

/-- The 3 `S` gates on `{a_{q,0}, a_{q,1}, a_{q,2}}` of block `q`. -/
def sAux3Gates {n : ℕ} (q : Fin n) : List (Gate (Fin (7 * n + 1))) :=
  [Gate.S (auxWire q 0), Gate.S (auxWire q 1), Gate.S (auxWire q 2)]

/-- Clocks 6, 7, 8 of Selinger Toffoli: parallel `S` on `{a_{q,0}, a_{q,1}, a_{q,2}}`. -/
def sAux3Layer {n : ℕ} (qs : List (Fin n)) (hq : qs.Nodup) : Layer (Fin (7 * n + 1)) :=
  ⟨qs.flatMap sAux3Gates, by
    refine pairwise_flatMap_disjoint hq ?_ ?_
    · intro q
      have h3 : sAux3Gates q = ([(0 : Fin 4), 1, 2]).map (fun i => Gate.S (auxWire q i)) := rfl
      rw [h3]
      apply List.Pairwise.map _ _ (by decide : ([(0 : Fin 4), 1, 2]).Nodup)
      intro i j hij
      simp only [Gate.support, Finset.disjoint_singleton]
      intro eq
      exact hij (auxWire_injective eq).2
    · intro a b hab g hg h hh
      simp only [sAux3Gates, List.mem_cons, List.not_mem_nil, or_false] at hg hh
      rcases hg with rfl | rfl | rfl <;> rcases hh with rfl | rfl | rfl <;>
        simp only [Gate.support, Finset.disjoint_singleton] <;>
        intro eq <;> exact hab (auxWire_injective eq).1⟩

/-- 12-clock native Selinger Toffoli `s_q ← s_q ⊕ (f_q ∧ q)` in parallel for all `q ∈ qs`. -/
def toffoliProgram {n : ℕ} (qs : List (Fin n)) (hq : qs.Nodup) : Program (Fin (7 * n + 1)) :=
  [ hScratchLayer qs hq,
    encFanoutLayer 0 qs hq,
    encFanoutLayer 1 qs hq,
    encFanoutLayer 2 qs hq,
    tAll7Layer qs hq,
    sAux3Layer qs hq,
    sAux3Layer qs hq,
    sAux3Layer qs hq,
    encFanoutLayer 0 qs hq,
    encFanoutLayer 1 qs hq,
    encFanoutLayer 2 qs hq,
    hScratchLayer qs hq ]

/-- Clock 13: parallel `T` on scratch wires `s_q` for `q ∈ qs`. -/
def tScratchLayer {n : ℕ} (qs : List (Fin n)) (hq : qs.Nodup) : Layer (Fin (7 * n + 1)) :=
  ⟨qs.map (fun q => Gate.T (scratchWire q)), by
    apply List.Pairwise.map _ _ hq
    intro a b hab
    simp [Gate.support, scratchWire_injective.ne hab]⟩

/-- 26-clock flagged realization of a single native layer `l`. -/
def flagLayer {n : ℕ} (l : Layer (Fin n)) : Program (Fin (7 * n + 1)) :=
  let qs := FlagEncoding.ts l
  let hq := ts_nodup l
  [cliffordLayer l] ++ toffoliProgram qs hq ++ [tScratchLayer qs hq] ++ toffoliProgram qs hq

/-- Clean native flagged circuit on `Fin (7 * n + 1)` with depth `2 + 26 * p.length`. -/
def flagNative {n : ℕ} (p : Program (Fin n)) : Program (Fin (7 * n + 1)) :=
  [fanoutFlagsLayer n] ++ p.flatMap flagLayer ++ [fanoutFlagsLayer n]

theorem flagLayer_length {n : ℕ} (l : Layer (Fin n)) : (flagLayer l).length = 26 := by
  simp [flagLayer, toffoliProgram]

theorem flagNative_depth {n : ℕ} (p : Program (Fin n)) :
    depth (flagNative p) = 2 + 26 * p.length := by
  have hflat : (p.flatMap flagLayer).length = 26 * p.length := by
    induction p with
    | nil => simp
    | cons l p ih =>
      simp only [List.flatMap_cons, List.length_append, flagLayer_length, ih, List.length_cons]
      omega
  simp only [flagNative, depth, List.length_append, List.length_singleton, hflat]
  omega

/-! ## Input state and loaded intermediate state -/

noncomputable section

/-- Standard input state on `Fin (7 * n + 1)`: data `ψ` on `0 .. n-1`,
driver bit `b` on wire `n`, and clean `|0⟩` on wires `n+1 .. 7*n`. -/
def flagInput {n : ℕ} (ψ : Ket (Fin n)) (b : Bool) : Ket (Fin (7 * n + 1)) :=
  cleanPrefix (by omega : n + 1 ≤ 7 * n + 1)
    (relabel finSumFinEquiv (tensor ψ (NativeBank.basis (fun _ : Fin 1 => b))))

/-- Intermediate state after the opening fanout: data `ψ`, driver `b`, all `f_q = b`,
and all scratch/auxiliary wires `2*n+1 .. 7*n` clean `|0⟩`. -/
private def loadedKet {n : ℕ} (ψ : Ket (Fin n)) (b : Bool) : Ket (Fin (7 * n + 1)) :=
  fun x =>
    if x (drvWire n) = b ∧ (∀ q : Fin n, x (flagWire q) = b) ∧
       (∀ j : Fin (7 * n + 1), 2 * n + 1 ≤ j.val → x j = false)
    then ψ (fun q => x (dataWire q))
    else 0

private theorem flagInput_apply {n : ℕ} (ψ : Ket (Fin n)) (b : Bool)
    (x : Fin (7 * n + 1) → Bool) :
    flagInput ψ b x =
      if x (drvWire n) = b ∧ (∀ j : Fin (7 * n + 1), n + 1 ≤ j.val → x j = false)
      then ψ (fun q => x (dataWire q))
      else 0 := by
  unfold flagInput cleanPrefix relabel cleanInput tensor NativeBank.basis
  simp only [Function.comp_apply, writePrefixClean_iff]
  have hdrv : (writePrefixLayout (n + 1) (7 * n + 1) (by omega)
      (.inl (finSumFinEquiv (.inr (0 : Fin 1))))) = drvWire n := by
    apply Fin.ext
    simp [writePrefixLayout_left_val, drvWire]
  have hdata (q : Fin n) : (writePrefixLayout (n + 1) (7 * n + 1) (by omega)
      (.inl (finSumFinEquiv (.inl q)))) = dataWire q := by
    apply Fin.ext
    simp [writePrefixLayout_left_val, dataWire]
  have hdrvEq :
      (((((x ∘ ⇑(writePrefixLayout (n + 1) (7 * n + 1) (by omega))) ∘ Sum.inl) ∘
        ⇑finSumFinEquiv) ∘ Sum.inr) = fun _ : Fin 1 => b) ↔ x (drvWire n) = b := by
    constructor
    · intro h
      simpa only [Function.comp_apply, hdrv] using congrFun h 0
    · intro h
      funext i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      simpa only [Function.comp_apply, hdrv] using h
  by_cases hsuf : ∀ a : Fin (7 * n + 1), n + 1 ≤ a.val → x a = false
  · rw [ite_eq_left hsuf]
    by_cases hd : x (drvWire n) = b
    · rw [ite_eq_left (hdrvEq.mpr hd), ite_eq_left ⟨hd, hsuf⟩, mul_one]
      congr 1
    · rw [ite_eq_right (fun h => hd (hdrvEq.mp h)), ite_eq_right (fun h => hd h.1), mul_zero]
  · rw [ite_eq_right hsuf, ite_eq_right (fun h => hsuf h.2)]

private theorem run_fanoutFlags_flagInput {n : ℕ} (ψ : Ket (Fin n)) (b : Bool) :
    run [fanoutFlagsLayer n] (flagInput ψ b) = loadedKet ψ b := by
  funext x
  simp only [run_singleton, fanoutFlagsLayer, sweep_cons, sweep_nil, Gate.act,
    flagInput_apply, loadedKet]
  let y := flipTargets (drvWire n) (flagTargets n) x
  have hy_data (q : Fin n) : y (dataWire q) = x (dataWire q) := by
    have hnot : dataWire q ∉ flagTargets n := by
      rw [mem_flagTargets_iff]; rintro ⟨q', hq'⟩
      have := congrArg Fin.val hq'; simp [flagWire, dataWire] at this; omega
    simp [y, flipTargets, hnot]
  have hy_drv : y (drvWire n) = x (drvWire n) := by
    simp [y, flipTargets, drvWire_not_mem_flagTargets n]
  have hy_flag (q : Fin n) : y (flagWire q) = xor (x (flagWire q)) (x (drvWire n)) := by
    have hmem : flagWire q ∈ flagTargets n := (mem_flagTargets_iff _).mpr ⟨q, rfl⟩
    simp [y, flipTargets, hmem]
  have hy_hi (j : Fin (7 * n + 1)) (hj : 2 * n + 1 ≤ j.val) : y j = x j := by
    have hnot : j ∉ flagTargets n := by
      rw [mem_flagTargets_iff]; rintro ⟨q', hq'⟩
      have := congrArg Fin.val hq'; simp [flagWire] at this; omega
    simp [y, flipTargets, hnot]
  have hiff :
      (y (drvWire n) = b ∧ ∀ j : Fin (7 * n + 1), n + 1 ≤ j.val → y j = false) ↔
      (x (drvWire n) = b ∧ (∀ q : Fin n, x (flagWire q) = b) ∧
        ∀ j : Fin (7 * n + 1), 2 * n + 1 ≤ j.val → x j = false) := by
    constructor
    · rintro ⟨hd, hsuf⟩
      rw [hy_drv] at hd
      refine ⟨hd, fun q => ?_, fun j hj => ?_⟩
      · have hfq := hsuf (flagWire q) (by simp [flagWire])
        rw [hy_flag, hd] at hfq
        cases hxf : x (flagWire q) <;> cases b <;> simp_all
      · simpa only [hy_hi j hj] using hsuf j (by omega)
    · rintro ⟨hd, hflags, hhi⟩
      refine ⟨hy_drv.trans hd, fun j hj => ?_⟩
      by_cases hmid : j.val < 2 * n + 1
      · let q : Fin n := ⟨j.val - (n + 1), by omega⟩
        have hjeq : flagWire q = j := Fin.ext (by simp [flagWire, q]; omega)
        rw [← hjeq, hy_flag, hflags q, hd]
        cases b <;> rfl
      · rw [hy_hi j (by omega)]
        exact hhi j (by omega)
  have hdata_eq : (fun q : Fin n => y (dataWire q)) = (fun q : Fin n => x (dataWire q)) :=
    funext hy_data
  by_cases hcond : y (drvWire n) = b ∧ ∀ j : Fin (7 * n + 1), n + 1 ≤ j.val → y j = false
  · rw [ite_eq_left hcond, ite_eq_left (hiff.mp hcond), hdata_eq]
  · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond (hiff.mpr h))]

private theorem run_fanoutFlags_loadedKet {n : ℕ} (ψ : Ket (Fin n)) (b : Bool) :
    run [fanoutFlagsLayer n] (loadedKet ψ b) = flagInput ψ b := by
  rw [← run_fanoutFlags_flagInput]
  simp only [run_singleton, fanoutFlagsLayer, sweep_cons, sweep_nil]
  exact fanout_self_inverse (drvWire n) (flagTargets n) (drvWire_not_mem_flagTargets n) _

/-! ## Clock 0: data Clifford gates act cleanly on `loadedKet` -/

private theorem dataGate_loadedKet {n : ℕ} (g : Gate (Fin n)) (ψ : Ket (Fin n)) (b : Bool) :
    (g.rename (dataEmb n)).act (loadedKet ψ b) = loadedKet (g.act ψ) b := by
  funext x
  let P (z : Fin (7 * n + 1) → Bool) : Prop :=
    z (drvWire n) = b ∧ (∀ q : Fin n, z (flagWire q) = b) ∧
      (∀ j : Fin (7 * n + 1), 2 * n + 1 ≤ j.val → z j = false)
  have hflip_P (c : Fin n) (qs : Finset (Fin n)) :
      P (flipTargets (dataEmb n c) (qs.map (dataEmb n)) x) ↔ P x := by
    have hunch (w : Fin (7 * n + 1)) (hw : n ≤ w.val) :
        flipTargets (dataEmb n c) (qs.map (dataEmb n)) x w = x w := by
      have hnot : w ∉ qs.map (dataEmb n) := by
        intro hm
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hm
        simp [dataEmb] at hw
        omega
      simp [flipTargets, hnot]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, fun q => ?_, fun j hj => ?_⟩
      · simpa only [hunch (drvWire n) (by simp [drvWire])] using h1
      · simpa only [hunch (flagWire q) (by simp [flagWire]; omega)] using h2 q
      · simpa only [hunch j (by omega)] using h3 j hj
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, fun q => ?_, fun j hj => ?_⟩
      · simpa only [hunch (drvWire n) (by simp [drvWire])] using h1
      · simpa only [hunch (flagWire q) (by simp [flagWire]; omega)] using h2 q
      · simpa only [hunch j (by omega)] using h3 j hj
  have hflip_data (c : Fin n) (qs : Finset (Fin n)) :
      (fun q : Fin n => flipTargets (dataEmb n c) (qs.map (dataEmb n)) x (dataWire q)) =
        flipTargets c qs (fun q => x (dataWire q)) := by
    funext q
    have hmem : dataWire q ∈ qs.map (dataEmb n) ↔ q ∈ qs := by
      rw [← dataEmb_apply, Finset.mem_map']
    simp [flipTargets, hmem, dataEmb_apply]
  cases g with
  | H q =>
    have hupd_P (v : Bool) : P (Function.update x (dataWire q) v) ↔ P x := by
      have hne (w : Fin (7 * n + 1)) (hw : n ≤ w.val) : w ≠ dataWire q := by
        intro h; have := congrArg Fin.val h; simp [dataWire] at this; omega
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨?_, fun q' => ?_, fun j hj => ?_⟩
        · simpa only [Function.update_of_ne (hne (drvWire n) (by simp [drvWire]))] using h1
        · simpa only [Function.update_of_ne (hne (flagWire q') (by simp [flagWire]; omega))] using h2 q'
        · simpa only [Function.update_of_ne (hne j (by omega))] using h3 j hj
      · rintro ⟨h1, h2, h3⟩
        refine ⟨?_, fun q' => ?_, fun j hj => ?_⟩
        · simpa only [Function.update_of_ne (hne (drvWire n) (by simp [drvWire]))] using h1
        · simpa only [Function.update_of_ne (hne (flagWire q') (by simp [flagWire]; omega))] using h2 q'
        · simpa only [Function.update_of_ne (hne j (by omega))] using h3 j hj
    have hupd_data (v : Bool) :
        (fun q' : Fin n => Function.update x (dataWire q) v (dataWire q')) =
          Function.update (fun q' => x (dataWire q')) q v := by
      funext q'
      by_cases h : q' = q
      · subst h; simp
      · simp [Function.update_of_ne h, Function.update_of_ne (dataWire_injective.ne h)]
    simp only [Gate.rename, dataEmb_apply, Gate.act, loadedKet, Slots.H]
    change Slots.scale * ((if P (Function.update x (dataWire q) false) then _ else 0) +
      Slots.phase (x (dataWire q)) * (if P (Function.update x (dataWire q) true) then _ else 0)) =
      if P x then Slots.scale * (ψ (Function.update _ q false) +
        Slots.phase (x (dataWire q)) * ψ (Function.update _ q true)) else 0
    by_cases hP : P x
    · simp [hupd_P, hP, hupd_data]
    · simp [hupd_P, hP]
  | S q =>
    simp only [Gate.rename, dataEmb_apply, Gate.act, loadedKet]
    split <;> simp
  | T q =>
    simp only [Gate.rename, dataEmb_apply, Gate.act, loadedKet]
    split <;> simp
  | cnot c t hne =>
    have hsingle : ({t} : Finset (Fin n)).map (dataEmb n) = {dataEmb n t} := by simp
    simp only [Gate.rename, Gate.act, loadedKet]
    change (if P (flipTargets (dataEmb n c) {dataEmb n t} x) then _ else 0) =
      if P x then ψ (flipTargets c {t} _) else 0
    rw [← hsingle]
    by_cases hP : P x
    · rw [ite_eq_left ((hflip_P c {t}).mpr hP), ite_eq_left hP, hflip_data]
    · rw [ite_eq_right (fun h => hP ((hflip_P c {t}).mp h)), ite_eq_right hP]
  | fanout c qs hsep =>
    simp only [Gate.rename, Gate.act, loadedKet]
    change (if P (flipTargets (dataEmb n c) (qs.map (dataEmb n)) x) then _ else 0) =
      if P x then ψ (flipTargets c qs _) else 0
    by_cases hP : P x
    · rw [ite_eq_left ((hflip_P c qs).mpr hP), ite_eq_left hP, hflip_data]
    · rw [ite_eq_right (fun h => hP ((hflip_P c qs).mp h)), ite_eq_right hP]

private theorem dataSweep_loadedKet {n : ℕ} (gs : List (Gate (Fin n))) (ψ : Ket (Fin n)) (b : Bool) :
    sweep (gs.map (Gate.rename (dataEmb n))) (loadedKet ψ b) = loadedKet (sweep gs ψ) b := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, sweep_cons, dataGate_loadedKet, ih]

/-! ## Connecting `toffoliProgram` to `Manuscript.Toffoli.toffoli_exact` -/

private def toffoliFamily {n : ℕ} (qs : List (Fin n)) (hq : qs.Nodup) :
    Toffoli.Family (Fin qs.length) (Fin (7 * n + 1)) where
  block i := selingerBlock (qs.get i)
  disjoint i j hij a b h := by
    have hqeq := (selingerWireFun_eq_iff.mp h).1
    exact hij ((List.Nodup.get_inj_iff hq).mp hqeq)

private def toffoliPattern {n : ℕ} (qs : List (Fin n)) (hq : qs.Nodup) :
    Fin (7 * n + 1) → Seed.Rotation := fun w =>
  if h : ∃ i : Fin qs.length, ∃ k : Fin 7, ((toffoliFamily qs hq).block i).wire k = w then
    Toffoli.pattern (Classical.choose (Classical.choose_spec h))
  else .identity

private theorem toffoliPattern_isPattern {n : ℕ} (qs : List (Fin n)) (hq : qs.Nodup) :
    Toffoli.IsPattern (toffoliFamily qs hq) (toffoliPattern qs hq) := by
  constructor
  · intro i k
    have hex : ∃ i' : Fin qs.length, ∃ k' : Fin 7,
        ((toffoliFamily qs hq).block i').wire k' = ((toffoliFamily qs hq).block i).wire k :=
      ⟨i, k, rfl⟩
    simp only [toffoliPattern, dite_eq_left hex]
    have hspec := Classical.choose_spec (Classical.choose_spec hex)
    have heq := (Toffoli.wire_eq_iff (toffoliFamily qs hq)).mp hspec
    rw [heq.2]
  · intro w hw
    have hnot : ¬ ∃ i : Fin qs.length, ∃ k : Fin 7, ((toffoliFamily qs hq).block i).wire k = w := by
      rintro ⟨i, k, hk⟩; exact hw i k hk
    simp only [toffoliPattern, dite_eq_right hnot]

private theorem hadamard_comm {W : Type*} [DecidableEq W] {u v : W} (huv : u ≠ v) (ψ : Ket W) :
    (Gate.H u).act ((Gate.H v).act ψ) = (Gate.H v).act ((Gate.H u).act ψ) := by
  funext x
  simp only [Gate.act, Slots.H, Function.update_of_ne huv.symm, Function.update_of_ne huv,
    Function.update_comm huv]
  ring

private theorem sweep_H_perm {W : Type*} [DecidableEq W] {l₁ l₂ : List W}
    (hperm : l₁.Perm l₂) (hnd : l₁.Nodup) (ψ : Ket W) :
    sweep (l₁.map Gate.H) ψ = sweep (l₂.map Gate.H) ψ := by
  induction hperm generalizing ψ with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.map_cons, sweep_cons]
    exact ih (List.nodup_cons.mp hnd).2 _
  | swap x y l =>
    have hne : x ≠ y := by
      have h1 := (List.nodup_cons.mp hnd).1
      exact fun e => h1 (by simp [e])
    simp only [List.map_cons, sweep_cons, hadamard_comm hne.symm]
  | trans p1 p2 ih1 ih2 =>
    exact (ih1 hnd ψ).trans (ih2 (p1.nodup_iff.mp hnd) ψ)

private theorem run_hScratch_eq_hs {n : ℕ} (qs : List (Fin n)) (hq : qs.Nodup)
    (ψ : Ket (Fin (7 * n + 1))) :
    run [hScratchLayer qs hq] ψ = run [Toffoli.hs (toffoliFamily qs hq)] ψ := by
  let F := toffoliFamily qs hq
  have hperm : (qs.map scratchWire).Perm (Finset.univ.filter (fun w => Toffoli.targetSet F w)).toList := by
    apply (List.perm_ext_iff_of_nodup (hq.map scratchWire_injective) (Finset.nodup_toList _)).mpr
    intro w
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
      Toffoli.targetSet, decide_eq_true_eq, Toffoli.targetW, F, toffoliFamily, selingerBlock,
      selingerWire]
    constructor
    · rintro ⟨q, hqmem, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hqmem
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨qs.get i, List.get_mem qs i, rfl⟩
  have hmap : (hScratchLayer qs hq).gates = (qs.map scratchWire).map Gate.H := by
    simp [hScratchLayer, List.map_map, Function.comp_def]
  rw [run_singleton, run_singleton, hmap]
  exact sweep_H_perm hperm (hq.map scratchWire_injective) ψ

private theorem run_encFanout_eq_encLayer {n : ℕ} (k : Fin 3) (qs : List (Fin n)) (hq : qs.Nodup)
    (ψ : Ket (Fin (7 * n + 1))) :
    run [encFanoutLayer k qs hq] ψ = run [Toffoli.encLayer (toffoliFamily qs hq) k] ψ := by
  let F := toffoliFamily qs hq
  have hlist : (encFanoutLayer k qs hq).gates =
      (List.finRange qs.length).map (fun i => Toffoli.encGate (F.block i) k) := by
    simp only [encFanoutLayer, F, toffoliFamily]
    have hqeq : qs = (List.finRange qs.length).map qs.get := (List.map_get_finRange qs).symm
    conv_lhs => rw [hqeq]
    rw [List.map_map]
    exact List.map_congr_left fun i _ => encFanoutGate_eq_toffoli k (qs.get i)
  have hdis : ∀ i ∈ List.finRange qs.length, ∀ j ∈ List.finRange qs.length, i ≠ j →
      Disjoint (insert ((F.block i).wire (Toffoli.encControl k))
          ((Toffoli.encTargets k).map (F.block i).wire))
        (insert ((F.block j).wire (Toffoli.encControl k))
          ((Toffoli.encTargets k).map (F.block j).wire)) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro w hi hj
    simp only [Finset.mem_insert, Finset.mem_map] at hi hj
    have ha : ∃ a, (F.block i).wire a = w := by rcases hi with rfl | ⟨a, -, rfl⟩ <;> exact ⟨_, rfl⟩
    have hb : ∃ b, (F.block j).wire b = w := by rcases hj with rfl | ⟨b, -, rfl⟩ <;> exact ⟨_, rfl⟩
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, hb⟩ := hb
    exact F.disjoint i j hij a b hb.symm
  rw [run_singleton, run_singleton, hlist, Toffoli.sweep_encLayer]
  have hsw := Toffoli.sweep_fanouts (List.finRange qs.length) (List.nodup_finRange _)
    (fun i => (F.block i).wire (Toffoli.encControl k))
    (fun i => (Toffoli.encTargets k).map (F.block i).wire)
    (fun i => by rw [Finset.mem_map' (F.block i).wire]; exact Toffoli.encControl_not_mem k)
    hdis ψ
  refine Eq.trans hsw ?_
  funext x
  congr 1
  funext w
  simp [Toffoli.layerMap, F]

private theorem run_enc_eq {n : ℕ} (qs : List (Fin n)) (hq : qs.Nodup)
    (ψ : Ket (Fin (7 * n + 1))) :
    run [encFanoutLayer 0 qs hq, encFanoutLayer 1 qs hq, encFanoutLayer 2 qs hq] ψ =
      run (Toffoli.enc (toffoliFamily qs hq)) ψ := by
  simp only [Toffoli.enc, run_cons, run_nil]
  have h0 := run_encFanout_eq_encLayer 0 qs hq ψ
  have h1 := run_encFanout_eq_encLayer 1 qs hq (run [Toffoli.encLayer (toffoliFamily qs hq) 0] ψ)
  have h2 := run_encFanout_eq_encLayer 2 qs hq
    (run [Toffoli.encLayer (toffoliFamily qs hq) 1] (run [Toffoli.encLayer (toffoliFamily qs hq) 0] ψ))
  simp only [run_singleton] at h0 h1 h2
  rw [h0, h1, h2]

private theorem sweep_T_list {W : Type*} [DecidableEq W] (ws : List W) (ψ : Ket W) (x : W → Bool) :
    sweep (ws.map Gate.T) ψ x = (ws.map (fun w => if x w then eighthRoot else 1)).prod * ψ x := by
  induction ws generalizing ψ with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, sweep_cons, List.prod_cons, ih, Gate.act]
    ring

private theorem sweep_S_list {W : Type*} [DecidableEq W] (ws : List W) (ψ : Ket W) (x : W → Bool) :
    sweep (ws.map Gate.S) ψ x = (ws.map (fun w => if x w then Complex.I else 1)).prod * ψ x := by
  induction ws generalizing ψ with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, sweep_cons, List.prod_cons, ih, Gate.act]
    ring

private theorem eighthRoot_sq : eighthRoot ^ 2 = Complex.I := by
  have hscale : Slots.scale ^ 2 = (1 / 2 : ℂ) := by
    rw [sq, Slots.scale_sq]
  calc
    eighthRoot ^ 2 = (Slots.scale * (1 + Complex.I)) ^ 2 := rfl
    _ = Slots.scale ^ 2 * (1 + Complex.I) ^ 2 := by ring
    _ = (1 / 2 : ℂ) * (1 + 2 * Complex.I + Complex.I ^ 2) := by rw [hscale]; ring
    _ = Complex.I := by rw [Complex.I_sq]; ring

private theorem rotWeight_T (b : Bool) :
    Seed.rotWeight .T b = if b then eighthRoot else 1 := by
  cases b <;> simp [Seed.rotWeight, Seed.rootPhase, Seed.angle, Teleportation.bit]

private theorem rotWeight_invT (b : Bool) :
    Seed.rotWeight .invT b = (if b then eighthRoot else 1) * (if b then Complex.I else 1) ^ 3 := by
  cases b with
  | false => simp [Seed.rotWeight, Seed.rootPhase, Seed.angle, Teleportation.bit]
  | true =>
    have h7 : Seed.rotWeight .invT true = eighthRoot ^ 7 := by
      simp [Seed.rotWeight, Seed.rootPhase, Seed.angle, Teleportation.bit]
    rw [h7, ite_eq_left rfl, ite_eq_left rfl, ← eighthRoot_sq]
    ring

private theorem run_T_S3_eq_rotateOn {n : ℕ} (qs : List (Fin n)) (hq : qs.Nodup)
    (ψ : Ket (Fin (7 * n + 1))) :
    run [tAll7Layer qs hq, sAux3Layer qs hq, sAux3Layer qs hq, sAux3Layer qs hq] ψ =
      Toffoli.rotateOn (toffoliPattern qs hq) ψ := by
  have hr := toffoliPattern_isPattern qs hq
  let tWires : List (Fin (7 * n + 1)) :=
    qs.flatMap (fun q => [flagWire q, dataWire q, scratchWire q,
      auxWire q 0, auxWire q 1, auxWire q 2, auxWire q 3])
  let sWires : List (Fin (7 * n + 1)) :=
    qs.flatMap (fun q => [auxWire q 0, auxWire q 1, auxWire q 2])
  have ht_eq : (tAll7Layer qs hq).gates = tWires.map Gate.T := by
    simp only [tAll7Layer, tWires, List.map_flatMap]; rfl
  have hs_eq : (sAux3Layer qs hq).gates = sWires.map Gate.S := by
    simp only [sAux3Layer, sWires, List.map_flatMap]; rfl
  funext x
  simp only [run_cons, run_nil, ht_eq, hs_eq, sweep_S_list, sweep_T_list, Toffoli.rotateOn]
  have hprod_eq :
      (sWires.map (fun w => if x w then Complex.I else 1)).prod *
      ((sWires.map (fun w => if x w then Complex.I else 1)).prod *
      ((sWires.map (fun w => if x w then Complex.I else 1)).prod *
      (tWires.map (fun w => if x w then eighthRoot else 1)).prod)) =
      ∏ w : Fin (7 * n + 1), Seed.rotWeight (toffoliPattern qs hq w) (x w) := by
    rw [Toffoli.prod_blocks (toffoliFamily qs hq)
      (fun w => Seed.rotWeight (toffoliPattern qs hq w) (x w))
      (fun w hw => by rw [hr.2 w hw]; exact Toffoli.rotWeight_identity' _)]
    have hinner (i : Fin qs.length) :
        ∏ k : Fin 7, Seed.rotWeight (toffoliPattern qs hq (((toffoliFamily qs hq).block i).wire k))
            (x (((toffoliFamily qs hq).block i).wire k)) =
          (if x (flagWire (qs.get i)) then eighthRoot else 1) *
          (if x (dataWire (qs.get i)) then eighthRoot else 1) *
          (if x (scratchWire (qs.get i)) then eighthRoot else 1) *
          ((if x (auxWire (qs.get i) 0) then eighthRoot else 1) *
            (if x (auxWire (qs.get i) 0) then Complex.I else 1) ^ 3) *
          ((if x (auxWire (qs.get i) 1) then eighthRoot else 1) *
            (if x (auxWire (qs.get i) 1) then Complex.I else 1) ^ 3) *
          ((if x (auxWire (qs.get i) 2) then eighthRoot else 1) *
            (if x (auxWire (qs.get i) 2) then Complex.I else 1) ^ 3) *
          (if x (auxWire (qs.get i) 3) then eighthRoot else 1) := by
      simp_rw [hr.1 i]
      rw [Fin.prod_univ_seven]
      have hp0 : Toffoli.pattern 0 = .T := rfl
      have hp1 : Toffoli.pattern 1 = .T := rfl
      have hp2 : Toffoli.pattern 2 = .T := rfl
      have hp3 : Toffoli.pattern 3 = .invT := rfl
      have hp4 : Toffoli.pattern 4 = .invT := rfl
      have hp5 : Toffoli.pattern 5 = .invT := rfl
      have hp6 : Toffoli.pattern 6 = .T := rfl
      rw [hp0, hp1, hp2, hp3, hp4, hp5, hp6]
      simp only [rotWeight_T, rotWeight_invT]
      rfl
    have hfinProd :
        ∏ i : Fin qs.length, ∏ k : Fin 7,
          Seed.rotWeight (toffoliPattern qs hq (((toffoliFamily qs hq).block i).wire k))
            (x (((toffoliFamily qs hq).block i).wire k)) =
        (qs.map (fun q =>
          (if x (flagWire q) then eighthRoot else 1) *
          (if x (dataWire q) then eighthRoot else 1) *
          (if x (scratchWire q) then eighthRoot else 1) *
          ((if x (auxWire q 0) then eighthRoot else 1) * (if x (auxWire q 0) then Complex.I else 1) ^ 3) *
          ((if x (auxWire q 1) then eighthRoot else 1) * (if x (auxWire q 1) then Complex.I else 1) ^ 3) *
          ((if x (auxWire q 2) then eighthRoot else 1) * (if x (auxWire q 2) then Complex.I else 1) ^ 3) *
          (if x (auxWire q 3) then eighthRoot else 1))).prod := by
      simp_rw [hinner]
      rw [← List.prod_ofFn, List.ofFn_eq_map]
      have hm := congrArg (List.map (fun q =>
          (if x (flagWire q) then eighthRoot else 1) *
          (if x (dataWire q) then eighthRoot else 1) *
          (if x (scratchWire q) then eighthRoot else 1) *
          ((if x (auxWire q 0) then eighthRoot else 1) * (if x (auxWire q 0) then Complex.I else 1) ^ 3) *
          ((if x (auxWire q 1) then eighthRoot else 1) * (if x (auxWire q 1) then Complex.I else 1) ^ 3) *
          ((if x (auxWire q 2) then eighthRoot else 1) * (if x (auxWire q 2) then Complex.I else 1) ^ 3) *
          (if x (auxWire q 3) then eighthRoot else 1))) (List.map_get_finRange qs)
      simp only [List.map_map, Function.comp_def] at hm
      rw [hm]
    rw [hfinProd]
    have hrec : ∀ ls : List (Fin n),
        let tL := ls.flatMap (fun q => [flagWire q, dataWire q, scratchWire q,
          auxWire q 0, auxWire q 1, auxWire q 2, auxWire q 3])
        let sL := ls.flatMap (fun q => [auxWire q 0, auxWire q 1, auxWire q 2])
        (sL.map (fun w => if x w then Complex.I else 1)).prod *
        ((sL.map (fun w => if x w then Complex.I else 1)).prod *
        ((sL.map (fun w => if x w then Complex.I else 1)).prod *
        (tL.map (fun w => if x w then eighthRoot else 1)).prod)) =
        (ls.map (fun q =>
          (if x (flagWire q) then eighthRoot else 1) *
          (if x (dataWire q) then eighthRoot else 1) *
          (if x (scratchWire q) then eighthRoot else 1) *
          ((if x (auxWire q 0) then eighthRoot else 1) * (if x (auxWire q 0) then Complex.I else 1) ^ 3) *
          ((if x (auxWire q 1) then eighthRoot else 1) * (if x (auxWire q 1) then Complex.I else 1) ^ 3) *
          ((if x (auxWire q 2) then eighthRoot else 1) * (if x (auxWire q 2) then Complex.I else 1) ^ 3) *
          (if x (auxWire q 3) then eighthRoot else 1))).prod := by
      intro ls
      induction ls with
      | nil => simp
      | cons q ls ih =>
        dsimp only at ih ⊢
        simp only [List.flatMap_cons, List.map_append, List.prod_append,
          List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        linear_combination
          (if x (flagWire q) then eighthRoot else 1) *
          (if x (dataWire q) then eighthRoot else 1) *
          (if x (scratchWire q) then eighthRoot else 1) *
          ((if x (auxWire q 0) then eighthRoot else 1) * (if x (auxWire q 0) then Complex.I else 1) ^ 3) *
          ((if x (auxWire q 1) then eighthRoot else 1) * (if x (auxWire q 1) then Complex.I else 1) ^ 3) *
          ((if x (auxWire q 2) then eighthRoot else 1) * (if x (auxWire q 2) then Complex.I else 1) ^ 3) *
          (if x (auxWire q 3) then eighthRoot else 1) * ih
    exact hrec qs
  rw [← hprod_eq]
  ring

private theorem run_toffoliProgram {n : ℕ} (qs : List (Fin n)) (hq : qs.Nodup)
    (ψ : Ket (Fin (7 * n + 1))) (hψ : Toffoli.AuxClean (toffoliFamily qs hq) ψ) :
    run (toffoliProgram qs hq) ψ =
      Manuscript.permuteKet (Toffoli.andMap (toffoliFamily qs hq)) ψ := by
  let F := toffoliFamily qs hq
  let r := toffoliPattern qs hq
  have hr := toffoliPattern_isPattern qs hq
  have hsplit : toffoliProgram qs hq =
      [hScratchLayer qs hq] ++
      [encFanoutLayer 0 qs hq, encFanoutLayer 1 qs hq, encFanoutLayer 2 qs hq] ++
      [tAll7Layer qs hq, sAux3Layer qs hq, sAux3Layer qs hq, sAux3Layer qs hq] ++
      [encFanoutLayer 0 qs hq, encFanoutLayer 1 qs hq, encFanoutLayer 2 qs hq] ++
      [hScratchLayer qs hq] := rfl
  rw [hsplit, run_append, run_append, run_append, run_append,
    run_hScratch_eq_hs, run_enc_eq, run_T_S3_eq_rotateOn, run_enc_eq, run_hScratch_eq_hs]
  exact Toffoli.toffoli_exact F r hr ψ hψ

private theorem loadedKet_auxClean {n : ℕ} (qs : List (Fin n)) (hq : qs.Nodup)
    (ψ : Ket (Fin n)) (b : Bool) :
    Toffoli.AuxClean (toffoliFamily qs hq) (loadedKet ψ b) := by
  rintro x ⟨i, k, hk, hx⟩
  simp only [loadedKet]
  rw [ite_eq_right]
  rintro ⟨_, _, hhi⟩
  have hge : 2 * n + 1 ≤ (((toffoliFamily qs hq).block i).wire k).val := by
    fin_cases k
    · simp at hk
    · simp at hk
    · simp at hk
    · simp [toffoliFamily, selingerBlock, selingerWire, selingerWireFun, auxWire]; omega
    · simp [toffoliFamily, selingerBlock, selingerWire, selingerWireFun, auxWire]; omega
    · simp [toffoliFamily, selingerBlock, selingerWire, selingerWireFun, auxWire]; omega
    · simp [toffoliFamily, selingerBlock, selingerWire, selingerWireFun, auxWire]; omega
  have hf := hhi _ hge
  rw [hx] at hf
  exact Bool.noConfusion hf

/-! ## Splitting T phases out of a disjoint layer (matching `FlagEncoding`) -/

private theorem gate_outside_phase {n : ℕ} (q : Fin n) (g : Gate (Fin n))
    (hg : q ∉ g.support) (m : Bool → ℂ) (ψ : Ket (Fin n)) :
    g.act (fun x => m (x q) * ψ x) = fun x => m (x q) * g.act ψ x := by
  funext x
  cases g with
  | H j =>
    have h : q ≠ j := by simpa [Gate.support] using hg
    simp only [Gate.act, Slots.H, Function.update_of_ne h]
    ring
  | S j | T j => simp only [Gate.act]; ring
  | cnot c t h =>
    have ht : q ≠ t := by
      intro e; subst e; exact hg (by simp [Gate.support])
    simp [Gate.act, flipTargets, ht]
  | fanout c qs h =>
    have hn : q ∉ qs := fun hh => hg (Finset.mem_insert_of_mem hh)
    simp [Gate.act, flipTargets, hn]

private theorem sweep_outside_phase {n : ℕ} (q : Fin n) (gs : List (Gate (Fin n)))
    (hg : ∀ g ∈ gs, q ∉ g.support) (m : Bool → ℂ) (ψ : Ket (Fin n)) :
    sweep gs (fun x => m (x q) * ψ x) = fun x => m (x q) * sweep gs ψ x := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    rw [sweep_cons, gate_outside_phase q g (hg g (by simp)),
      ih (fun a ha => hg a (by simp [ha]))]
    rfl

private theorem split_layer_phase {n : ℕ} (b : Bool) (gs : List (Gate (Fin n)))
    (dis : gs.Pairwise (fun g h => Disjoint g.support h.support))
    (ψ : Ket (Fin n)) (x : Fin n → Bool) :
    ((gs.filterMap FlagEncoding.tWire).map (fun q => if b && x q then eighthRoot else 1)).prod *
      sweep (gs.filter (FlagEncoding.keep (fun _ => false))) ψ x =
    sweep (gs.filter (FlagEncoding.keep (fun _ => b))) ψ x := by
  induction gs generalizing ψ with
  | nil => simp
  | cons g gs ih =>
    have tail := ih dis.of_cons
    cases g with
    | H q | S q | cnot c t h | fanout c qs h =>
      simpa [List.filter_cons, List.filterMap_cons, FlagEncoding.keep, FlagEncoding.tWire,
        sweep_cons] using tail _
    | T q =>
      have notin : ∀ g ∈ gs.filter (FlagEncoding.keep (fun _ => b)), q ∉ g.support := fun g hg =>
        Finset.disjoint_left.mp ((List.pairwise_cons.mp dis).1 _ (List.mem_filter.mp hg).1)
          (by simp [Gate.support])
      cases b with
      | false =>
        simp [FlagEncoding.keep, FlagEncoding.tWire]
      | true =>
        simp only [Bool.true_and] at tail
        simp only [List.filter_cons, List.filterMap_cons, FlagEncoding.keep, FlagEncoding.tWire,
          Option.elim_some, ite_true, Bool.false_eq_true, ite_false, List.map_cons,
          List.prod_cons, Bool.true_and, sweep_cons]
        change _ = sweep (gs.filter (FlagEncoding.keep (fun _ => true)))
          (fun y => (if y q then eighthRoot else 1) * ψ y) x
        rw [sweep_outside_phase q _ notin (fun v => if v then eighthRoot else 1) ψ]
        dsimp only
        rw [← tail ψ]
        ring

/-! ## Single layer and full program sector semantics -/

private theorem run_flagLayer_loadedKet {n : ℕ} (l : Layer (Fin n)) (ψ : Ket (Fin n)) (b : Bool) :
    run (flagLayer l) (loadedKet ψ b) =
      loadedKet (sweep (FlagEncoding.selected (fun _ => b) l).gates ψ) b := by
  let qs := FlagEncoding.ts l
  let hq := ts_nodup l
  let F := toffoliFamily qs hq
  let φ : Ket (Fin n) := sweep (FlagEncoding.selected (fun _ => false) l).gates ψ
  have hclk0 : run [cliffordLayer l] (loadedKet ψ b) = loadedKet φ b := by
    rw [run_singleton]
    exact dataSweep_loadedKet (FlagEncoding.selected (fun _ => false) l).gates ψ b
  have hclean0 : Toffoli.AuxClean F (loadedKet φ b) := loadedKet_auxClean qs hq φ b
  have hclean1 : Toffoli.AuxClean F (Manuscript.permuteKet (Toffoli.andMap F) (loadedKet φ b)) :=
    Toffoli.auxClean_permute F _ hclean0
  have htscratch (χ : Ket (Fin (7 * n + 1))) (x : Fin (7 * n + 1) → Bool) :
      run [tScratchLayer qs hq] χ x =
        (qs.map (fun q => if x (scratchWire q) then eighthRoot else 1)).prod * χ x := by
    rw [run_singleton]
    have hmap : (tScratchLayer qs hq).gates = (qs.map scratchWire).map Gate.T := by
      simp [tScratchLayer, List.map_map, Function.comp_def]
    rw [hmap, sweep_T_list, List.map_map]
    rfl
  have hclean2 : Toffoli.AuxClean F
      (run [tScratchLayer qs hq] (Manuscript.permuteKet (Toffoli.andMap F) (loadedKet φ b))) := by
    intro x hx
    rw [htscratch, hclean1 x hx, mul_zero]
  unfold flagLayer
  dsimp only
  rw [run_append, run_append, run_append, hclk0,
    run_toffoliProgram qs hq _ hclean0,
    run_toffoliProgram qs hq _ hclean2]
  funext x
  simp only [Manuscript.permuteKet, htscratch]
  have hinv : Toffoli.andMap (toffoliFamily qs hq) (Toffoli.andMap (toffoliFamily qs hq) x) = x :=
    Toffoli.andMap_involutive (toffoliFamily qs hq) x
  rw [show Toffoli.andMap F (Toffoli.andMap (toffoliFamily qs hq) x) = x from hinv]
  simp only [loadedKet]
  by_cases hcond : x (drvWire n) = b ∧ (∀ q : Fin n, x (flagWire q) = b) ∧
      (∀ j : Fin (7 * n + 1), 2 * n + 1 ≤ j.val → x j = false)
  · rw [ite_eq_left hcond, ite_eq_left hcond]
    obtain ⟨_, hflags, hhi⟩ := hcond
    have hand (q : Fin n) (hqm : q ∈ qs) :
        Toffoli.andMap (toffoliFamily qs hq) x (scratchWire q) = (b && x (dataWire q)) := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hqm
      let idx : Fin qs.length := ⟨i, hi⟩
      have htw : Toffoli.targetW F idx = scratchWire (qs.get idx) := rfl
      have hfw : Toffoli.flagW F idx = flagWire (qs.get idx) := rfl
      have hdw : Toffoli.dataW F idx = dataWire (qs.get idx) := rfl
      have hs0 : x (scratchWire (qs.get idx)) = false :=
        hhi (scratchWire (qs.get idx)) (by simp [scratchWire])
      change Toffoli.andMap F x (Toffoli.targetW F idx) = _
      rw [Toffoli.andMap_apply, Toffoli.andCtl_target, htw, hfw, hdw, hs0, hflags (qs.get idx)]
      cases b <;> cases x (dataWire (qs.get idx)) <;> rfl
    have hprod_congr :
        (qs.map (fun q => if Toffoli.andMap (toffoliFamily qs hq) x (scratchWire q) then eighthRoot else 1)).prod =
        (qs.map (fun q => if b && x (dataWire q) then eighthRoot else 1)).prod := by
      congr 1
      exact List.map_congr_left fun q hqm => by rw [hand q hqm]
    rw [hprod_congr]
    exact split_layer_phase b l.gates l.disjoint ψ (fun q => x (dataWire q))
  · rw [ite_eq_right hcond, ite_eq_right hcond, mul_zero]

private theorem run_flatMap_flagLayer_loadedKet {n : ℕ} (p : Program (Fin n))
    (ψ : Ket (Fin n)) (b : Bool) :
    run (p.flatMap flagLayer) (loadedKet ψ b) =
      loadedKet (run (p.map (FlagEncoding.selected (fun _ => b))) ψ) b := by
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih =>
    rw [List.flatMap_cons, run_append, run_flagLayer_loadedKet, ih]
    rfl

/-- Exact sector theorem for `flagNative`:
- on driver `b = true`, implements `run p ψ` with phase `1` and restores all `6 * n` ancillas;
- on driver `b = false`, implements `run (Paper.Restoration.cliffordPart p) ψ` with phase `1`
  and restores all `6 * n` ancillas. -/
theorem flagNative_sector {n : ℕ} (p : Program (Fin n)) (ψ : Ket (Fin n)) (b : Bool) :
    run (flagNative p) (flagInput ψ b) =
      flagInput (if b then run p ψ else run (Paper.Restoration.cliffordPart p) ψ) b := by
  rw [flagNative, run_append, run_append, run_fanoutFlags_flagInput,
    run_flatMap_flagLayer_loadedKet, run_fanoutFlags_loadedKet]
  cases b with
  | false => rfl
  | true =>
    have h1 : p.map (FlagEncoding.selected (fun _ => true)) = p := by
      rw [show FlagEncoding.selected (A := Fin n) (fun _ => true) = id from
        funext FlagEncoding.all_one]
      simp
    rw [h1, ite_eq_left rfl]

end

end DepthReduction.Uniform.FlagNativeUniform

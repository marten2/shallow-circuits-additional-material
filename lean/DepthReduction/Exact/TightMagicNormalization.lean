module

public import DepthReduction.Exact.MagicNormalization
public import DepthReduction.Exact.PhaseHoist
public import DepthReduction.Exact.FastCollapse
public import DepthReduction.Exact.SelectContinuous

/-! # Tight magic-level normalization, non-Clifford slot tracking, and structured phase hoisting -/

@[expose] public section

namespace DepthReduction.Exact.TightMagic

open Circuit LocalParallel GeneralizedParallel
open Paper.Composition (Register)

noncomputable section

/-! ## Section 1: Tight clock predicates on `CProgram` -/

section Predicates

variable {W V : Type} [DecidableEq W] [DecidableEq V]

def isNonCliffordGate : CGate W → Bool
  | .native (.T _) => true
  | .phase _ _ => true
  | _ => false

def isCliffordGate : CGate W → Bool
  | .native (.T _) => false
  | .native _ => true
  | _ => false

def hasNonClifford (l : CLayer W) : Bool :=
  l.gates.any isNonCliffordGate

def hasClifford (l : CLayer W) : Bool :=
  l.gates.any isCliffordGate

def isMixedClock (l : CLayer W) : Bool :=
  hasClifford l && hasNonClifford l

def nonCliffordClocks (p : CProgram W) : ℕ :=
  (p.filter hasNonClifford).length

def mixedClocks (p : CProgram W) : ℕ :=
  (p.filter isMixedClock).length

theorem isNonCliffordGate_eq_not_isCliffordGate {g : CGate W} (ok : g.NativePhase) :
    isNonCliffordGate g = !isCliffordGate g := by
  cases g with
  | native a => cases a <;> rfl
  | phase _ _ => rfl
  | «local» | mcx | cnz => exact False.elim ok

theorem isNonCliffordGate_rename (e : W ↪ V) (g : CGate W) :
    isNonCliffordGate (g.rename e) = isNonCliffordGate g := by
  cases g with
  | native a => cases a <;> rfl
  | _ => rfl

theorem isCliffordGate_rename (e : W ↪ V) (g : CGate W) :
    isCliffordGate (g.rename e) = isCliffordGate g := by
  cases g with
  | native a => cases a <;> rfl
  | _ => rfl

theorem nativeT_rename (e : W ↪ V) (g : CGate W) :
    MagicNormalization.nativeT (g.rename e) = MagicNormalization.nativeT g := by
  cases g with
  | native a => cases a <;> rfl
  | _ => rfl

theorem hasNonClifford_rename (e : W ↪ V) (l : CLayer W) :
    hasNonClifford (l.rename e) = hasNonClifford l := by
  unfold hasNonClifford CLayer.rename
  rw [List.any_map]
  have h : isNonCliffordGate ∘ CGate.rename e = isNonCliffordGate := by
    funext g
    exact isNonCliffordGate_rename e g
  rw [h]

theorem hasClifford_rename (e : W ↪ V) (l : CLayer W) :
    hasClifford (l.rename e) = hasClifford l := by
  unfold hasClifford CLayer.rename
  rw [List.any_map]
  have h : isCliffordGate ∘ CGate.rename e = isCliffordGate := by
    funext g
    exact isCliffordGate_rename e g
  rw [h]

theorem isMixedClock_rename (e : W ↪ V) (l : CLayer W) :
    isMixedClock (l.rename e) = isMixedClock l := by
  simp only [isMixedClock, hasClifford_rename, hasNonClifford_rename]

theorem clockT_rename (e : W ↪ V) (l : CLayer W) :
    MagicNormalization.clockT (l.rename e) = MagicNormalization.clockT l := by
  unfold MagicNormalization.clockT CLayer.rename
  rw [List.any_map]
  have h : MagicNormalization.nativeT ∘ CGate.rename e = MagicNormalization.nativeT := by
    funext g
    exact nativeT_rename e g
  rw [h]

@[simp] theorem nonCliffordClocks_nil : nonCliffordClocks ([] : CProgram W) = 0 := rfl

@[simp] theorem mixedClocks_nil : mixedClocks ([] : CProgram W) = 0 := rfl

theorem nonCliffordClocks_cons (l : CLayer W) (p : CProgram W) :
    nonCliffordClocks (l :: p) =
      (if hasNonClifford l then 1 else 0) + nonCliffordClocks p := by
  unfold nonCliffordClocks
  rw [List.filter_cons]
  cases hasNonClifford l <;> simp [Nat.add_comm]

theorem mixedClocks_cons (l : CLayer W) (p : CProgram W) :
    mixedClocks (l :: p) =
      (if isMixedClock l then 1 else 0) + mixedClocks p := by
  unfold mixedClocks
  rw [List.filter_cons]
  cases isMixedClock l <;> simp [Nat.add_comm]

theorem nonCliffordClocks_le (p : CProgram W) : nonCliffordClocks p ≤ cdepth p :=
  List.length_filter_le _ _

theorem nonCliffordClocks_append (p q : CProgram W) :
    nonCliffordClocks (p ++ q) = nonCliffordClocks p + nonCliffordClocks q := by
  simp [nonCliffordClocks, List.filter_append]

theorem mixedClocks_append (p q : CProgram W) :
    mixedClocks (p ++ q) = mixedClocks p + mixedClocks q := by
  simp [mixedClocks, List.filter_append]

theorem nonCliffordClocks_place (e : W ↪ V) (p : CProgram W) :
    nonCliffordClocks (cplace e p) = nonCliffordClocks p := by
  unfold nonCliffordClocks cplace
  rw [List.filter_map, List.length_map]
  have h : hasNonClifford ∘ CLayer.rename e = hasNonClifford := by
    funext l
    exact hasNonClifford_rename e l
  rw [h]

theorem mixedClocks_place (e : W ↪ V) (p : CProgram W) :
    mixedClocks (cplace e p) = mixedClocks p := by
  unfold mixedClocks cplace
  rw [List.filter_map, List.length_map]
  have h : isMixedClock ∘ CLayer.rename e = isMixedClock := by
    funext l
    exact isMixedClock_rename e l
  rw [h]

theorem mixedClocks_le_nonCliffordClocks (p : CProgram W) :
    mixedClocks p ≤ nonCliffordClocks p := by
  induction p with
  | nil => exact Nat.le_refl 0
  | cons l p ih =>
    rw [mixedClocks_cons, nonCliffordClocks_cons]
    unfold isMixedClock
    cases hasClifford l <;> cases hasNonClifford l <;> simp <;> omega

theorem nativeT_implies_isNonCliffordGate {g : CGate W}
    (h : MagicNormalization.nativeT g = true) : isNonCliffordGate g = true := by
  cases g with
  | native a => cases a <;> simp [MagicNormalization.nativeT, isNonCliffordGate] at h ⊢
  | _ => simp [MagicNormalization.nativeT] at h

theorem clockT_implies_hasNonClifford {l : CLayer W}
    (h : MagicNormalization.clockT l = true) : hasNonClifford l = true := by
  unfold MagicNormalization.clockT at h
  unfold hasNonClifford
  obtain ⟨g, hg, ht⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨g, hg, nativeT_implies_isNonCliffordGate ht⟩

theorem nativeTDepth_le_nonCliffordClocks (p : CProgram W) :
    MagicNormalization.nativeTDepth p ≤ nonCliffordClocks p := by
  induction p with
  | nil => exact Nat.le_refl 0
  | cons l p ih =>
    rw [nonCliffordClocks_cons]
    unfold MagicNormalization.nativeTDepth at ih ⊢
    rw [List.filter_cons]
    cases ht : MagicNormalization.clockT l
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih.trans (Nat.le_add_left _ _)
    · have hnc := clockT_implies_hasNonClifford ht
      simp only [hnc, ↓reduceIte, List.length_cons]
      omega

theorem hasNonClifford_ofNative_clifford (l : Layer W)
    (h : ∀ g ∈ l.gates, ∀ i, g ≠ .T i) :
    hasNonClifford (CLayer.ofNative l) = false := by
  unfold hasNonClifford CLayer.ofNative
  apply List.any_eq_false.mpr
  intro g hg
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
  cases a with
  | T i => exact False.elim (h _ ha i rfl)
  | H _ | S _ | cnot _ _ _ | fanout _ _ _ => simp [isNonCliffordGate]

theorem nonCliffordClocks_ofNative_clifford (p : Program W) (h : GeneralClifford.IsClifford p) :
    nonCliffordClocks (ofNative p) = 0 := by
  induction p with
  | nil => rfl
  | cons l p ih =>
    have h0 : hasNonClifford (CLayer.ofNative l) = false :=
      hasNonClifford_ofNative_clifford l (h l List.mem_cons_self)
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    change nonCliffordClocks (CLayer.ofNative l :: ofNative p) = 0
    rw [nonCliffordClocks_cons, h0, ht]
    rfl

theorem mixedClocks_ofNative_clifford (p : Program W) (h : GeneralClifford.IsClifford p) :
    mixedClocks (ofNative p) = 0 :=
  Nat.eq_zero_of_le_zero ((mixedClocks_le_nonCliffordClocks (ofNative p)).trans
    (nonCliffordClocks_ofNative_clifford p h).le)

theorem hasClifford_of_phaseOnly (l : CLayer W) (h : ∀ g ∈ l.gates, g.PhaseOnly) :
    hasClifford l = false := by
  unfold hasClifford
  apply List.any_eq_false.mpr
  intro g hg
  have hp := h g hg
  cases g with
  | phase _ _ => simp [isCliffordGate]
  | native _ | «local» _ _ _ | mcx _ _ _ | cnz _ _ _ => exact False.elim hp

theorem mixedClocks_of_phaseOnly (p : CProgram W) (h : ∀ l ∈ p, ∀ g ∈ l.gates, g.PhaseOnly) :
    mixedClocks p = 0 := by
  induction p with
  | nil => rfl
  | cons l p ih =>
    have hc : hasClifford l = false := hasClifford_of_phaseOnly l (h l List.mem_cons_self)
    have hm : isMixedClock l = false := by simp [isMixedClock, hc]
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rw [mixedClocks_cons, hm, ht]
    rfl

theorem nonCliffordClocks_singleton (l : CLayer W) :
    nonCliffordClocks [l] ≤ 1 :=
  nonCliffordClocks_le [l]

theorem nonCliffordClocks_singleton_phaseOnly (l : CLayer W) (_ : ∀ g ∈ l.gates, g.PhaseOnly) :
    nonCliffordClocks [l] ≤ 1 :=
  nonCliffordClocks_le [l]

theorem nativeTDepth_of_phaseOnly (p : CProgram W) (h : ∀ l ∈ p, ∀ g ∈ l.gates, g.PhaseOnly) :
    MagicNormalization.nativeTDepth p = 0 := by
  induction p with
  | nil => rfl
  | cons l p ih =>
    have hc : MagicNormalization.clockT l = false := by
      unfold MagicNormalization.clockT
      apply List.any_eq_false.mpr
      intro g hg
      have hp := h l List.mem_cons_self g hg
      cases g with
      | phase _ _ => simp [MagicNormalization.nativeT]
      | native _ | «local» _ _ _ | mcx _ _ _ | cnz _ _ _ => exact False.elim hp
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold MagicNormalization.nativeTDepth at ht ⊢
    rw [List.filter_cons, hc]
    exact ht

end Predicates

/-! ## Section 2: Tight Magic Normalization -/

section TightMagicNormalization

variable {W : Type} [DecidableEq W]

private def cliffordPart : CGate W → Option (Gate W)
  | .native (.T _) => none
  | .native g => some g
  | _ => none

private theorem cliffordPart_sound {a : CGate W} {b : Gate W}
    (h : cliffordPart a = some b) : CGate.native b = a ∧ ∀ i, b ≠ .T i := by
  cases a with
  | native a =>
    cases a <;> simp [cliffordPart] at h <;> subst b <;> simp
  | _ => simp [cliffordPart] at h

private theorem cliffordPart_filter (gs : List (CGate W)) :
    (gs.filterMap cliffordPart).map CGate.native = gs.filter isCliffordGate := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.filterMap_cons, List.filter_cons]
    cases g with
    | native a => cases a <;> simp [cliffordPart, isCliffordGate, ih]
    | _ => simpa [cliffordPart, isCliffordGate] using ih

private theorem residual_site {g : CGate W} (ok : g.NativePhase) (h : isCliffordGate g = false) :
    g.NativePhase ∧ g.support.card ≤ 2 := by
  refine ⟨ok, ?_⟩
  cases g with
  | native a =>
    cases a <;> simp_all [isCliffordGate, CGate.support, Gate.support]
  | phase w t => simp [CGate.support]
  | «local» | mcx | cnz => exact False.elim ok

private def cliffClock (l : CLayer W) : Layer W :=
  ⟨l.gates.filterMap cliffordPart, by
    have h : ((l.gates.filterMap cliffordPart).map CGate.native).Pairwise
        (fun a b => Disjoint a.support b.support) := by
      rw [cliffordPart_filter]
      exact l.disjoint.filter _
    have hp := List.pairwise_map.mp h
    exact hp⟩

private def localClock (l : CLayer W) : CLayer W :=
  ⟨l.gates.filter (fun g => !isCliffordGate g), l.disjoint.filter _⟩

private theorem cliffClock_ok (l : CLayer W) : GeneralClifford.IsClifford [cliffClock l] := by
  intro t ht g hg
  obtain rfl := List.mem_singleton.mp ht
  obtain ⟨a, _, eq⟩ := List.mem_filterMap.mp hg
  exact (cliffordPart_sound eq).2

private theorem localClock_ok (l : CLayer W) (ok : ∀ g ∈ l.gates, g.NativePhase) :
    (localClock l).Local 2 := by
  intro g hg
  obtain ⟨hm, hc⟩ := List.mem_filter.mp hg
  exact (residual_site (ok g hm) (by simpa using hc)).2

private theorem localClock_nativePhase (l : CLayer W) (ok : ∀ g ∈ l.gates, g.NativePhase) :
    NativePhase [localClock l] := by
  intro t ht g hg
  obtain rfl := List.mem_singleton.mp ht
  exact ok g (List.mem_of_mem_filter hg)

private theorem cliffClock_eq_of_no_nonClifford (l : CLayer W)
    (ok : ∀ g ∈ l.gates, g.NativePhase) (hnc : hasNonClifford l = false) :
    CLayer.ofNative (cliffClock l) = l := by
  cases l with
  | mk gs dis =>
    simp only [CLayer.ofNative, cliffClock, CLayer.mk.injEq, cliffordPart_filter]
    apply List.filter_eq_self.mpr
    intro g hg
    have hnot : isNonCliffordGate g = false := by
      have hfalse := List.any_eq_false.mp hnc g hg
      cases h : isNonCliffordGate g
      · rfl
      · exact False.elim (hfalse h)
    have heq := isNonCliffordGate_eq_not_isCliffordGate (ok g hg)
    rw [hnot] at heq
    cases hc : isCliffordGate g <;> simp [hc] at heq ⊢

private theorem localClock_eq_of_no_clifford (l : CLayer W) (hcl : hasClifford l = false) :
    localClock l = l := by
  cases l with
  | mk gs dis =>
    simp only [localClock, CLayer.mk.injEq]
    apply List.filter_eq_self.mpr
    intro g hg
    have hfalse := List.any_eq_false.mp hcl g hg
    cases hc : isCliffordGate g
    · rfl
    · exact False.elim (hfalse hc)

private theorem clockT_localClock (l : CLayer W) :
    MagicNormalization.clockT (localClock l) = MagicNormalization.clockT l := by
  unfold MagicNormalization.clockT localClock
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_filter]
  constructor
  · rintro ⟨g, ⟨hg, _⟩, ht⟩
    exact ⟨g, hg, ht⟩
  · rintro ⟨g, hg, ht⟩
    refine ⟨g, ⟨hg, ?_⟩, ht⟩
    cases g with
    | native a => cases a <;> simp [MagicNormalization.nativeT, isCliffordGate] at ht ⊢
    | _ => simp [MagicNormalization.nativeT] at ht

private theorem isClifford_append {p q : Program W}
    (hp : GeneralClifford.IsClifford p) (hq : GeneralClifford.IsClifford q) :
    GeneralClifford.IsClifford (p ++ q) := by
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · exact hp l hl
  · exact hq l hl

private theorem split_clock_action (l : CLayer W) (ok : ∀ g ∈ l.gates, g.NativePhase) (ψ : Ket W) :
    crun (ofNative [cliffClock l] ++ [localClock l]) ψ = csweep l.gates ψ := by
  change csweep (l.gates.filter fun g => !isCliffordGate g)
    (csweep ((l.gates.filterMap cliffordPart).map CGate.native) ψ) = _
  rw [cliffordPart_filter]
  exact (sweep_partition _ _ l.disjoint ok ψ).symm

private theorem fold_tight (p : CProgram W) (ok : NativePhase p)
    (acc : Program W) (hacc : GeneralClifford.IsClifford acc) :
    ∃ m : MagicPresentation W,
      NativePhase m.flatten ∧
      m.stages.length = nonCliffordClocks p ∧
      cdepth m.flatten = depth acc + cdepth p + mixedClocks p ∧
      MagicNormalization.nativeTDepth m.flatten = MagicNormalization.nativeTDepth p ∧
      ∀ ψ, crun m.flatten ψ = crun p (run acc ψ) := by
  induction p generalizing acc with
  | nil =>
    let m : MagicPresentation W := ⟨[], acc, by simp, by simp, hacc⟩
    have hflat : m.flatten = ofNative acc := rfl
    refine ⟨m, hflat ▸ nativePhase_ofNative acc, rfl, ?_, ?_, fun ψ => ?_⟩
    · rw [hflat, cdepth_ofNative]
      simp [cdepth]
    · rw [hflat, MagicNormalization.nativeTDepth_of_clifford acc hacc]
      rfl
    · rw [hflat, crun_ofNative]
      rfl
  | cons l ps ih =>
    have hl : ∀ g ∈ l.gates, g.NativePhase := ok l List.mem_cons_self
    have hps : NativePhase ps := fun a ha => ok a (List.mem_cons_of_mem _ ha)
    cases hnc : hasNonClifford l
    · -- Purely Clifford clock: absorb into accumulator (0 stages, 0 extra clocks)
      have hacc' : GeneralClifford.IsClifford (acc ++ [cliffClock l]) :=
        isClifford_append hacc (cliffClock_ok l)
      obtain ⟨m, mok, mst, mdep, mt, mact⟩ := ih hps (acc ++ [cliffClock l]) hacc'
      have hmix : isMixedClock l = false := by simp [isMixedClock, hnc]
      have hct : MagicNormalization.clockT l = false := by
        cases hc : MagicNormalization.clockT l
        · rfl
        · exact False.elim (by rw [clockT_implies_hasNonClifford hc] at hnc; cases hnc)
      refine ⟨m, mok, ?_, ?_, ?_, fun ψ => ?_⟩
      · rw [nonCliffordClocks_cons, hnc]
        simpa using mst
      · rw [mixedClocks_cons, hmix, mdep]
        change depth (acc ++ [cliffClock l]) + ps.length + mixedClocks ps =
          depth acc + (ps.length + 1) + (0 + mixedClocks ps)
        have hd : depth (acc ++ [cliffClock l]) = depth acc + 1 := List.length_append
        omega
      · rw [mt]
        unfold MagicNormalization.nativeTDepth
        rw [List.filter_cons, hct]
        rfl
      · rw [mact, run_append, ← crun_ofNative [cliffClock l]]
        change crun ps (crun [CLayer.ofNative (cliffClock l)] (run acc ψ)) =
          crun ps (csweep l.gates (run acc ψ))
        rw [cliffClock_eq_of_no_nonClifford l hl hnc]
        rfl
    · -- Has non-Clifford gate: check whether mixed or purely non-Clifford
      cases hcl : hasClifford l
      · -- Purely non-Clifford clock: 1 stage, 0 extra clocks
        obtain ⟨mTail, mok, mst, mdep, mt, mact⟩ :=
          ih hps [] (by simp [GeneralClifford.IsClifford])
        let m : MagicPresentation W :=
          ⟨(acc, localClock l) :: mTail.stages, mTail.tail,
            by
              intro s hs
              rcases List.mem_cons.mp hs with rfl | hs
              · exact hacc
              · exact mTail.clifford s hs,
            by
              intro s hs
              rcases List.mem_cons.mp hs with rfl | hs
              · exact localClock_ok l hl
              · exact mTail.localLayer s hs,
            mTail.tailClifford⟩
        have hflat : m.flatten = ofNative acc ++ [localClock l] ++ mTail.flatten := by
          simp [m, MagicPresentation.flatten, List.append_assoc]
        have hmix : isMixedClock l = false := by simp [isMixedClock, hcl]
        refine ⟨m, ?_, ?_, ?_, ?_, fun ψ => ?_⟩
        · rw [hflat]
          exact nativePhase_append
            (nativePhase_append (nativePhase_ofNative acc) (localClock_nativePhase l hl)) mok
        · rw [nonCliffordClocks_cons, hnc]
          change mTail.stages.length + 1 = 1 + nonCliffordClocks ps
          omega
        · rw [hflat, mixedClocks_cons, hmix]
          have hd1 : cdepth (ofNative acc ++ [localClock l] ++ mTail.flatten) =
              cdepth (ofNative acc) + 1 + cdepth mTail.flatten := by
            simp only [cdepth, List.length_append, List.length_cons, List.length_nil]
          rw [hd1, cdepth_ofNative, mdep]
          change depth acc + 1 + (0 + ps.length + mixedClocks ps) =
            depth acc + (ps.length + 1) + (0 + mixedClocks ps)
          omega
        · rw [hflat, MagicNormalization.nativeTDepth_append,
            MagicNormalization.nativeTDepth_append,
            MagicNormalization.nativeTDepth_of_clifford acc hacc, zero_add, mt]
          unfold MagicNormalization.nativeTDepth
          rw [List.filter_cons, List.filter_cons, List.filter_nil, clockT_localClock]
          cases MagicNormalization.clockT l <;> simp [Nat.add_comm]
        · rw [hflat, crun_append, crun_append, crun_ofNative, mact, run_nil,
            localClock_eq_of_no_clifford l hcl]
          rfl
      · -- Mixed clock: split into Clifford subclock + local subclock (1 stage, +1 clock)
        have hacc' : GeneralClifford.IsClifford (acc ++ [cliffClock l]) :=
          isClifford_append hacc (cliffClock_ok l)
        obtain ⟨mTail, mok, mst, mdep, mt, mact⟩ :=
          ih hps [] (by simp [GeneralClifford.IsClifford])
        let m : MagicPresentation W :=
          ⟨(acc ++ [cliffClock l], localClock l) :: mTail.stages, mTail.tail,
            by
              intro s hs
              rcases List.mem_cons.mp hs with rfl | hs
              · exact hacc'
              · exact mTail.clifford s hs,
            by
              intro s hs
              rcases List.mem_cons.mp hs with rfl | hs
              · exact localClock_ok l hl
              · exact mTail.localLayer s hs,
            mTail.tailClifford⟩
        have hflat : m.flatten =
            ofNative (acc ++ [cliffClock l]) ++ [localClock l] ++ mTail.flatten := by
          simp [m, MagicPresentation.flatten, List.append_assoc]
        have hmix : isMixedClock l = true := by simp [isMixedClock, hcl, hnc]
        refine ⟨m, ?_, ?_, ?_, ?_, fun ψ => ?_⟩
        · rw [hflat]
          exact nativePhase_append
            (nativePhase_append (nativePhase_ofNative _) (localClock_nativePhase l hl)) mok
        · rw [nonCliffordClocks_cons, hnc]
          change mTail.stages.length + 1 = 1 + nonCliffordClocks ps
          omega
        · rw [hflat, mixedClocks_cons, hmix]
          have hd1 : cdepth (ofNative (acc ++ [cliffClock l]) ++ [localClock l] ++ mTail.flatten) =
              cdepth (ofNative (acc ++ [cliffClock l])) + 1 + cdepth mTail.flatten := by
            simp only [cdepth, List.length_append, List.length_cons, List.length_nil]
          have hd2 : depth (acc ++ [cliffClock l]) = depth acc + 1 := List.length_append
          rw [hd1, cdepth_ofNative, hd2, mdep]
          change depth acc + 1 + 1 + (0 + ps.length + mixedClocks ps) =
            depth acc + (ps.length + 1) + (1 + mixedClocks ps)
          omega
        · rw [hflat, MagicNormalization.nativeTDepth_append,
            MagicNormalization.nativeTDepth_append,
            MagicNormalization.nativeTDepth_of_clifford _ hacc', zero_add, mt]
          unfold MagicNormalization.nativeTDepth
          rw [List.filter_cons, List.filter_cons, List.filter_nil, clockT_localClock]
          cases MagicNormalization.clockT l <;> simp [Nat.add_comm]
        · rw [hflat, crun_append, crun_append, crun_ofNative, run_append, mact, run_nil]
          have hstep : crun [localClock l] (run [cliffClock l] (run acc ψ)) =
              csweep l.gates (run acc ψ) := by
            rw [← crun_ofNative [cliffClock l], ← crun_append]
            exact split_clock_action l hl (run acc ψ)
          rw [hstep]
          rfl

/-- Tight Clifford/local magic-level normalization: only clocks containing a
non-Clifford gate (`T` or `phase`) become magic stages, and only mixed clocks
(containing both Clifford and non-Clifford gates) incur an extra physical clock.
Native `T`-depth and exact state action are preserved. -/
theorem magic_of_nativePhase_tight {W : Type} [DecidableEq W]
    (p : CProgram W) (ok : NativePhase p) :
    ∃ q : CProgram W, NativePhase q ∧
      MagicLevel q (nonCliffordClocks p) ∧
      cdepth q ≤ cdepth p + mixedClocks p ∧
      MagicNormalization.nativeTDepth q = MagicNormalization.nativeTDepth p ∧
      ∀ ψ, crun q ψ = crun p ψ := by
  obtain ⟨m, mok, mst, mdep, mt, mact⟩ :=
    fold_tight p ok [] (by simp [GeneralClifford.IsClifford])
  refine ⟨m.flatten, mok, ⟨m, mst.le, rfl⟩, ?_, mt, fun ψ => by simpa using mact ψ⟩
  rw [mdep]
  change 0 + cdepth p + mixedClocks p ≤ cdepth p + mixedClocks p
  omega

/-- Convenience monotonicity corollary of `magic_of_nativePhase_tight`. -/
theorem magic_of_nativePhase_tight_le {W : Type} [DecidableEq W]
    (p : CProgram W) (ok : NativePhase p) {k d : ℕ}
    (hk : nonCliffordClocks p ≤ k) (hd : cdepth p + mixedClocks p ≤ d) :
    ∃ q : CProgram W, NativePhase q ∧
      MagicLevel q k ∧
      cdepth q ≤ d ∧
      MagicNormalization.nativeTDepth q = MagicNormalization.nativeTDepth p ∧
      ∀ ψ, crun q ψ = crun p ψ := by
  obtain ⟨q, qok, ⟨m, hm, rfl⟩, qd, qt, qact⟩ := magic_of_nativePhase_tight p ok
  exact ⟨m.flatten, qok, ⟨m, hm.trans hk, rfl⟩, qd.trans hd, qt, qact⟩

end TightMagicNormalization

/-! ## Section 3: Non-Clifford Slot Tracking (`CSlots`) & `paddedPrivatePhase` -/

section SlotTracking

def cidle {W : Type} [DecidableEq W] : CLayer W := ⟨[], by simp⟩

@[simp] theorem hasNonClifford_cidle {W : Type} [DecidableEq W] :
    hasNonClifford (cidle : CLayer W) = false := rfl

@[simp] theorem hasClifford_cidle {W : Type} [DecidableEq W] :
    hasClifford (cidle : CLayer W) = false := rfl

@[simp] theorem clockT_cidle {W : Type} [DecidableEq W] :
    MagicNormalization.clockT (cidle : CLayer W) = false := rfl

/-- `CSlots S p` asserts that every physical clock index of `p` carrying a
non-Clifford gate (`T` or `phase`) belongs to the finset `S`. -/
def CSlots {W : Type} [DecidableEq W] (S : Finset ℕ) (p : CProgram W) : Prop :=
  ∀ i, hasNonClifford (p.getD i cidle) = true → i ∈ S

private theorem filter_length_eq_range_card {α : Type} (f : α → Bool) (d : α) (l : List α) :
    (l.filter f).length =
      ((Finset.range l.length).filter (fun i => f (l.getD i d) = true)).card := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons, List.length_cons]
    have hrange : Finset.range (l.length + 1) =
        insert 0 ((Finset.range l.length).image (· + 1)) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
      cases i with
      | zero => simp
      | succ j =>
        constructor
        · intro hj
          exact Or.inr ⟨j, by omega, rfl⟩
        · rintro (h | ⟨k, hk, h⟩)
          · omega
          · omega
    have hnotmem : (0 : ℕ) ∉ (Finset.range l.length).image (· + 1) := by
      simp
    rw [hrange, Finset.filter_insert]
    have himg : ((Finset.range l.length).image (· + 1)).filter
        (fun i => f ((a :: l).getD i d) = true) =
        ((Finset.range l.length).filter (fun i => f (l.getD i d) = true)).image (· + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨k, hk, rfl⟩, hf⟩
        exact ⟨k, ⟨hk, by simpa using hf⟩, rfl⟩
      · rintro ⟨k, ⟨hk, hf⟩, rfl⟩
        exact ⟨⟨k, hk, rfl⟩, by simpa using hf⟩
    have hcard : (((Finset.range l.length).image (· + 1)).filter
        (fun i => f ((a :: l).getD i d) = true)).card =
        ((Finset.range l.length).filter (fun i => f (l.getD i d) = true)).card := by
      rw [himg, Finset.card_image_of_injective _ (fun _ _ h => Nat.succ.inj h)]
    have h0 : (a :: l).getD 0 d = a := rfl
    rw [h0]
    cases hfa : f a
    · simp only [Bool.false_eq_true, ↓reduceIte, hcard, ih]
    · simp only [↓reduceIte, List.length_cons]
      rw [Finset.card_insert_of_notMem (by
        intro hmem
        exact hnotmem (Finset.mem_of_mem_filter _ hmem)), hcard, ih]

theorem CSlots.nonCliffordClocks_le {W : Type} [DecidableEq W] {S : Finset ℕ} {p : CProgram W}
    (h : CSlots S p) : nonCliffordClocks p ≤ S.card := by
  unfold nonCliffordClocks
  rw [filter_length_eq_range_card hasNonClifford cidle p]
  apply Finset.card_le_card
  intro i hi
  exact h i (Finset.mem_filter.mp hi).2

private theorem getD_of_lt {α : Type} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD, h]

private theorem getD_of_le {α : Type} (l : List α) (i : ℕ) (d : α) (h : l.length ≤ i) :
    l.getD i d = d := by
  simp [List.getD, h]

private theorem cparallelLayer_cidle_cidle {A B : Type} [DecidableEq A] [DecidableEq B] :
    cparallelLayer (cidle : CLayer A) (cidle : CLayer B) = cidle := rfl

private theorem hasNonClifford_cparallelLayer {A B : Type} [DecidableEq A] [DecidableEq B]
    (a : CLayer A) (b : CLayer B) :
    hasNonClifford (cparallelLayer a b) = (hasNonClifford a || hasNonClifford b) := by
  unfold hasNonClifford cparallelLayer
  rw [List.any_append]
  change (hasNonClifford (a.rename (Function.Embedding.inl : A ↪ A ⊕ B)) ||
      hasNonClifford (b.rename (Function.Embedding.inr : B ↪ A ⊕ B))) = _
  rw [hasNonClifford_rename, hasNonClifford_rename]
  rfl

private theorem clockT_cparallelLayer {A B : Type} [DecidableEq A] [DecidableEq B]
    (a : CLayer A) (b : CLayer B) :
    MagicNormalization.clockT (cparallelLayer a b) =
      (MagicNormalization.clockT a || MagicNormalization.clockT b) := by
  unfold MagicNormalization.clockT cparallelLayer
  rw [List.any_append]
  change (MagicNormalization.clockT (a.rename (Function.Embedding.inl : A ↪ A ⊕ B)) ||
      MagicNormalization.clockT (b.rename (Function.Embedding.inr : B ↪ A ⊕ B))) = _
  rw [clockT_rename, clockT_rename]
  rfl

private theorem cparallel_getD {A B : Type} [DecidableEq A] [DecidableEq B]
    (p : CProgram A) (q : CProgram B) (i : ℕ) :
    (cparallel p q).getD i cidle = cparallelLayer (p.getD i cidle) (q.getD i cidle) := by
  induction p generalizing q i with
  | nil =>
    simp only [cparallel, List.getD_nil]
    by_cases hi : i < q.length
    · rw [getD_of_lt _ _ _ (by simp [hi]), List.getElem_map, getD_of_lt _ _ _ hi]
      rfl
    · have hge : q.length ≤ i := Nat.le_of_not_lt hi
      rw [getD_of_le _ _ _ (by simp [hge]), getD_of_le _ _ _ hge]
      rfl
  | cons a ps ih =>
    cases q with
    | nil =>
      change ((a :: ps).map (cparallelLayer · Exact.cidle)).getD i cidle = _
      simp only [List.getD_nil]
      by_cases hi : i < (a :: ps).length
      · rw [getD_of_lt _ _ _ (by rwa [List.length_map]), List.getElem_map, getD_of_lt _ _ _ hi]
        rfl
      · have hge : (a :: ps).length ≤ i := Nat.le_of_not_lt hi
        rw [getD_of_le _ _ _ (by rwa [List.length_map]), getD_of_le _ _ _ hge]
        rfl
    | cons b qs =>
      cases i with
      | zero => rfl
      | succ j => exact ih qs j

theorem CSlots.parallel {A B : Type} [DecidableEq A] [DecidableEq B] {S : Finset ℕ}
    {p : CProgram A} {q : CProgram B} (hp : CSlots S p) (hq : CSlots S q) :
    CSlots S (cparallel p q) := by
  intro i hi
  rw [cparallel_getD, hasNonClifford_cparallelLayer, Bool.or_eq_true] at hi
  rcases hi with hi | hi
  · exact hp i hi
  · exact hq i hi

private theorem cplace_getD {W V : Type} [DecidableEq W] [DecidableEq V]
    (e : W ↪ V) (p : CProgram W) (i : ℕ) :
    (cplace e p).getD i cidle = (p.getD i cidle).rename e := by
  by_cases hi : i < p.length
  · rw [getD_of_lt _ _ _ (by simp [cplace, hi]),
      getD_of_lt _ _ _ hi]
    simp [cplace]
  · have hge : p.length ≤ i := Nat.le_of_not_lt hi
    rw [getD_of_le _ _ _ (by simp [cplace, hge]),
      getD_of_le _ _ _ hge]
    rfl

theorem CSlots.place {W V : Type} [DecidableEq W] [DecidableEq V] {S : Finset ℕ}
    {p : CProgram W} (e : W ↪ V) (h : CSlots S p) :
    CSlots S (cplace e p) := by
  intro i hi
  rw [cplace_getD, hasNonClifford_rename] at hi
  exact h i hi

private theorem hasNonClifford_getD_ofNative_clifford {W : Type} [DecidableEq W]
    (p : Program W) (h : GeneralClifford.IsClifford p) (i : ℕ) :
    hasNonClifford ((ofNative p).getD i cidle) = false := by
  by_cases hi : i < p.length
  · rw [getD_of_lt _ _ _ (by simp [ofNative, hi])]
    simp only [ofNative, List.getElem_map]
    exact hasNonClifford_ofNative_clifford p[i] (h p[i] (List.getElem_mem hi))
  · rw [getD_of_le _ _ _ (by simp [ofNative]; omega)]
    rfl

theorem CSlots.of_native_clifford {W : Type} [DecidableEq W] {S : Finset ℕ}
    {p : Program W} (h : GeneralClifford.IsClifford p) :
    CSlots S (ofNative p) := by
  intro i hi
  rw [hasNonClifford_getD_ofNative_clifford p h i] at hi
  cases hi

theorem CSlots.mono {W : Type} [DecidableEq W] {S T : Finset ℕ} {p : CProgram W}
    (hST : S ⊆ T) (h : CSlots S p) : CSlots T p :=
  fun i hi => hST (h i hi)

private theorem getD_append {α : Type} (u v : List α) (i : ℕ) (d : α) :
    (u ++ v).getD i d = if i < u.length then u.getD i d else v.getD (i - u.length) d := by
  by_cases hi : i < u.length
  · rw [ite_eq_left hi, getD_of_lt _ _ _ (by rw [List.length_append]; omega),
      List.getElem_append_left hi, getD_of_lt _ _ _ hi]
  · rw [ite_eq_right hi]
    have hge : u.length ≤ i := Nat.le_of_not_lt hi
    by_cases hv : i - u.length < v.length
    · rw [getD_of_lt _ _ _ (by rw [List.length_append]; omega),
        List.getElem_append_right hge, getD_of_lt _ _ _ hv]
    · rw [getD_of_le _ _ _ (by rw [List.length_append]; omega),
        getD_of_le _ _ _ (by omega)]

private theorem getD_replicate_self {α : Type} (k i : ℕ) (d : α) :
    (List.replicate k d).getD i d = d := by
  by_cases hi : i < k
  · rw [getD_of_lt _ _ _ (by simp [hi]), List.getElem_replicate]
  · rw [getD_of_le _ _ _ (by simp; omega)]

theorem CSlots.padLeft {W : Type} [DecidableEq W] {S : Finset ℕ} {p : CProgram W}
    (k : ℕ) (h : CSlots S p) :
    CSlots (S.image (· + k)) (List.replicate k cidle ++ p) := by
  intro i hi
  rw [getD_append, List.length_replicate] at hi
  by_cases hik : i < k
  · rw [ite_eq_left hik, getD_replicate_self, hasNonClifford_cidle] at hi
    cases hi
  · rw [ite_eq_right hik] at hi
    exact Finset.mem_image.mpr ⟨i - k, h (i - k) hi, Nat.sub_add_cancel (Nat.le_of_not_lt hik)⟩

theorem CSlots.padRight {W : Type} [DecidableEq W] {S : Finset ℕ} {p : CProgram W}
    (k : ℕ) (h : CSlots S p) :
    CSlots S (p ++ List.replicate k cidle) := by
  intro i hi
  rw [getD_append] at hi
  by_cases hip : i < p.length
  · rw [ite_eq_left hip] at hi
    exact h i hi
  · rw [ite_eq_right hip, getD_replicate_self, hasNonClifford_cidle] at hi
    cases hi

theorem CSlots.singleton_phase {W : Type} [DecidableEq W] {l : CLayer W}
    (_ : ∀ g ∈ l.gates, g.PhaseOnly) : CSlots {0} [l] := by
  intro i hi
  cases i with
  | zero => exact Finset.mem_singleton_self 0
  | succ j =>
    rw [getD_of_le _ _ _ (by simp)] at hi
    cases hi

theorem CSlots.append_clifford_left {W : Type} [DecidableEq W] {S : Finset ℕ}
    {c : Program W} {p : CProgram W}
    (hc : GeneralClifford.IsClifford c) (hp : CSlots S p) :
    CSlots (S.image (· + c.length)) (ofNative c ++ p) := by
  intro i hi
  rw [getD_append, show (ofNative c).length = c.length from List.length_map _] at hi
  by_cases hic : i < c.length
  · rw [ite_eq_left hic, hasNonClifford_getD_ofNative_clifford c hc i] at hi
    cases hi
  · rw [ite_eq_right hic] at hi
    exact Finset.mem_image.mpr ⟨i - c.length, hp (i - c.length) hi,
      Nat.sub_add_cancel (Nat.le_of_not_lt hic)⟩

theorem CSlots.append_clifford_right {W : Type} [DecidableEq W] {S : Finset ℕ}
    {c : Program W} {p : CProgram W}
    (hc : GeneralClifford.IsClifford c) (hp : CSlots S p) :
    CSlots S (p ++ ofNative c) := by
  intro i hi
  rw [getD_append] at hi
  by_cases hip : i < p.length
  · rw [ite_eq_left hip] at hi
    exact hp i hi
  · rw [ite_eq_right hip, hasNonClifford_getD_ofNative_clifford c hc _] at hi
    cases hi

theorem nativeTDepth_cplace {W V : Type} [DecidableEq W] [DecidableEq V]
    (e : W ↪ V) (p : CProgram W) :
    MagicNormalization.nativeTDepth (cplace e p) = MagicNormalization.nativeTDepth p := by
  unfold MagicNormalization.nativeTDepth cplace
  rw [List.filter_map, List.length_map]
  have h : MagicNormalization.clockT ∘ CLayer.rename e = MagicNormalization.clockT := by
    funext l
    exact clockT_rename e l
  rw [h]

theorem nativeTDepth_cparallel_of_noT {A B : Type} [DecidableEq A] [DecidableEq B]
    (p : CProgram A) (q : CProgram B)
    (hq : ∀ l ∈ q, ∀ g ∈ l.gates, MagicNormalization.nativeT g = false) :
    MagicNormalization.nativeTDepth (cparallel p q) = MagicNormalization.nativeTDepth p := by
  have noT_clock : ∀ l ∈ q, MagicNormalization.clockT l = false := by
    intro l hl
    unfold MagicNormalization.clockT
    apply List.any_eq_false.mpr
    intro g hg
    rw [hq l hl g hg]
    decide
  induction p generalizing q with
  | nil =>
    unfold MagicNormalization.nativeTDepth cparallel
    rw [List.filter_map, List.length_map]
    have hnil : q.filter (MagicNormalization.clockT ∘ cparallelLayer (Exact.cidle : CLayer A)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro l hl
      change ¬ MagicNormalization.clockT (cparallelLayer (cidle : CLayer A) l) = true
      rw [clockT_cparallelLayer, clockT_cidle, noT_clock l hl]
      decide
    rw [hnil]
    rfl
  | cons a ps ih =>
    cases q with
    | nil =>
      change MagicNormalization.nativeTDepth ((a :: ps).map (cparallelLayer · Exact.cidle)) = _
      unfold MagicNormalization.nativeTDepth
      rw [List.filter_map, List.length_map]
      have hfn : MagicNormalization.clockT ∘ (fun l : CLayer A => cparallelLayer l (Exact.cidle : CLayer B)) =
          MagicNormalization.clockT := by
        funext l
        change MagicNormalization.clockT (cparallelLayer l (cidle : CLayer B)) = _
        rw [clockT_cparallelLayer, clockT_cidle, Bool.or_false]
      rw [hfn]
    | cons b qs =>
      have hq' : ∀ l ∈ qs, ∀ g ∈ l.gates, MagicNormalization.nativeT g = false :=
        fun l hl => hq l (List.mem_cons_of_mem _ hl)
      have hnt' : ∀ l ∈ qs, MagicNormalization.clockT l = false :=
        fun l hl => noT_clock l (List.mem_cons_of_mem _ hl)
      have hb : MagicNormalization.clockT b = false := noT_clock b List.mem_cons_self
      have htail := ih qs hq' hnt'
      unfold MagicNormalization.nativeTDepth at htail ⊢
      change ((cparallelLayer a b :: cparallel ps qs).filter MagicNormalization.clockT).length = _
      rw [List.filter_cons, List.filter_cons, clockT_cparallelLayer, hb, Bool.or_false]
      cases MagicNormalization.clockT a <;> simp [htail]

/-- A private scalar-phase gadget padded with 3 leading idle clocks so that its
single continuous phase clock sits at slot index `7` and its total depth is `12`. -/
def paddedPrivatePhase (θ : ℝ) : CProgram Unit :=
  List.replicate 3 cidle ++ Select.privatePhase θ

private theorem xGate_clifford (q : Unit) :
    GeneralClifford.IsClifford (serial (xGate q)) := by
  intro l hl g hg i
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl
  obtain rfl := List.mem_singleton.mp hg
  simp only [xGate, zGate, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl <;> intro h <;> cases h

private theorem crun_replicate_cidle {W : Type} [DecidableEq W] (k : ℕ) (ψ : Ket W) :
    crun (List.replicate k cidle) ψ = ψ := by
  induction k generalizing ψ with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    exact ih ψ

theorem paddedPrivatePhase_nativePhase (θ : ℝ) :
    NativePhase (paddedPrivatePhase θ) := by
  unfold paddedPrivatePhase
  apply nativePhase_append _ (Select.privatePhase_native θ)
  intro l hl g hg
  have heq := List.eq_of_mem_replicate hl
  subst heq
  exact False.elim (List.not_mem_nil hg)

theorem paddedPrivatePhase_depth (θ : ℝ) :
    cdepth (paddedPrivatePhase θ) = 12 := rfl

theorem paddedPrivatePhase_noT (θ : ℝ) :
    ∀ l ∈ paddedPrivatePhase θ, ∀ g ∈ l.gates, MagicNormalization.nativeT g = false := by
  intro l hl g hg
  unfold paddedPrivatePhase Select.privatePhase at hl
  rcases List.mem_append.mp hl with hl | hl
  · have heq := List.eq_of_mem_replicate hl
    subst heq
    exact False.elim (List.not_mem_nil hg)
  · rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hg
        have hnotT := xGate_clifford () c hc u hu
        cases u with
        | T i => exact False.elim (hnotT i rfl)
        | H _ | S _ | cnot _ _ _ | fanout _ _ _ => rfl
      · obtain rfl := List.mem_singleton.mp hl
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg
        rfl
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hg
      have hnotT := xGate_clifford () c hc u hu
      cases u with
      | T i => exact False.elim (hnotT i rfl)
      | H _ | S _ | cnot _ _ _ | fanout _ _ _ => rfl

theorem paddedPrivatePhase_slots (θ : ℝ) :
    CSlots {7} (paddedPrivatePhase θ) := by
  unfold paddedPrivatePhase Select.privatePhase
  have hph : CSlots {0} [Select.phaseClock (fun _ : Unit => θ)] :=
    CSlots.singleton_phase (by
      intro g hg
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg
      trivial)
  have h1 := CSlots.append_clifford_left (xGate_clifford ()) hph
  have h2 := CSlots.append_clifford_right (xGate_clifford ()) h1
  have h3 := CSlots.padLeft 3 h2
  have hset : (({0} : Finset ℕ).image (· + (serial (xGate ())).length)).image (· + 3) = {7} := by
    have hlen : (serial (xGate ())).length = 4 := rfl
    rw [hlen]
    decide
  simpa only [hset] using h3

theorem paddedPrivatePhase_action (θ : ℝ) :
    crun (paddedPrivatePhase θ) (NativeBank.basis fun _ => false) =
      Complex.exp (Complex.I * (θ : ℂ)) • NativeBank.basis (fun _ => false) := by
  unfold paddedPrivatePhase
  rw [crun_append, crun_replicate_cidle, Select.privatePhase_action]

theorem paddedPrivatePhase_mixedClocks (θ : ℝ) :
    mixedClocks (paddedPrivatePhase θ) = 0 := by
  unfold paddedPrivatePhase Select.privatePhase
  rw [mixedClocks_append, mixedClocks_append, mixedClocks_append,
    mixedClocks_ofNative_clifford _ (xGate_clifford ()),
    mixedClocks_of_phaseOnly [Select.phaseClock (fun _ : Unit => θ)] (by
      intro l hl g hg
      obtain rfl := List.mem_singleton.mp hl
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg
      trivial)]
  rfl

end SlotTracking

/-! ## Section 4: Structured Phase Hoisting -/

section StructuredHoisting

def IsHadamardLayer {W : Type} [DecidableEq W] (l : Layer W) : Prop :=
  ∀ g ∈ l.gates, ∃ q, g = .H q

def IsPhaseLayer {W : Type} [DecidableEq W] (l : CLayer W) : Prop :=
  ∀ g ∈ l.gates, g.PhaseOnly

/-- Invert a phase-only clock by reversing its gate list and negating each phase angle. -/
def invPhaseLayer {W : Type} [DecidableEq W] (l : CLayer W) : CLayer W :=
  invertPhaseClock l

theorem invPhaseLayer_isPhaseLayer {W : Type} [DecidableEq W] {l : CLayer W}
    (h : IsPhaseLayer l) : IsPhaseLayer (invPhaseLayer l) := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
  have hp := h g' (List.mem_reverse.mp hg')
  cases g' with
  | phase _ _ => trivial
  | native _ | «local» _ _ _ | mcx _ _ _ | cnz _ _ _ => exact False.elim hp

theorem invPhaseLayer_invPhaseLayer {W : Type} [DecidableEq W] (l : CLayer W) :
    invPhaseLayer (invPhaseLayer l) = l := by
  cases l with
  | mk gs dis =>
    simp only [invPhaseLayer, invertPhaseClock, CLayer.mk.injEq, List.map_reverse,
      List.reverse_reverse, List.map_map]
    have hid : (CGate.negateAngle (W := W)) ∘ CGate.negateAngle = id := by
      funext g
      cases g with
      | phase q θ => simp [CGate.negateAngle]
      | _ => rfl
    simp [hid]

theorem IsPhaseLayer.shortExterior {W : Type} [DecidableEq W] {l : CLayer W}
    (h : IsPhaseLayer l) : ShortExterior [l] := by
  intro m hm g hg
  obtain rfl := List.mem_singleton.mp hm
  have hp := h g hg
  cases g with
  | phase _ _ => trivial
  | native _ | «local» _ _ _ | mcx _ _ _ | cnz _ _ _ => exact False.elim hp

theorem invPhaseLayer_cancel_left {W : Type} [DecidableEq W] {l : CLayer W}
    (h : IsPhaseLayer l) (ψ : Ket W) :
    crun [invPhaseLayer l] (crun [l] ψ) = ψ :=
  exteriorInverse_cancel [l] h.shortExterior ψ

theorem invPhaseLayer_cancel_right {W : Type} [DecidableEq W] {l : CLayer W}
    (h : IsPhaseLayer l) (ψ : Ket W) :
    crun [l] (crun [invPhaseLayer l] ψ) = ψ := by
  have hinv := invPhaseLayer_cancel_left (invPhaseLayer_isPhaseLayer h) ψ
  rwa [invPhaseLayer_invPhaseLayer] at hinv

theorem IsPhaseLayer.nativePhase {W : Type} [DecidableEq W] {l : CLayer W}
    (h : IsPhaseLayer l) : NativePhase [l] :=
  shortExterior_nativePhase h.shortExterior

theorem IsPhaseLayer.mixedClocks {W : Type} [DecidableEq W] {l : CLayer W}
    (h : IsPhaseLayer l) : mixedClocks [l] = 0 :=
  mixedClocks_of_phaseOnly [l] (fun _ hm => (List.mem_singleton.mp hm) ▸ h)

theorem IsPhaseLayer.nonCliffordClocks_le {W : Type} [DecidableEq W] {l : CLayer W}
    (_ : IsPhaseLayer l) : nonCliffordClocks [l] ≤ 1 :=
  nonCliffordClocks_singleton l

theorem IsPhaseLayer.nativeTDepth {W : Type} [DecidableEq W] {l : CLayer W}
    (h : IsPhaseLayer l) : MagicNormalization.nativeTDepth [l] = 0 :=
  nativeTDepth_of_phaseOnly [l] (fun _ hm => (List.mem_singleton.mp hm) ▸ h)

theorem IsPhaseLayer.rename {W V : Type} [DecidableEq W] [DecidableEq V]
    (e : W ↪ V) {l : CLayer W} (h : IsPhaseLayer l) : IsPhaseLayer (l.rename e) := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
  have hp := h g' hg'
  cases g' with
  | phase _ _ => trivial
  | native _ | «local» _ _ _ | mcx _ _ _ | cnz _ _ _ => exact False.elim hp

theorem IsHadamardLayer.rename {W V : Type} [DecidableEq W] [DecidableEq V]
    (e : W ↪ V) {l : Layer W} (h : IsHadamardLayer l) : IsHadamardLayer (l.rename e) := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
  obtain ⟨q, rfl⟩ := h g' hg'
  exact ⟨e q, rfl⟩

theorem IsHadamardLayer.clifford {W : Type} [DecidableEq W] {l : Layer W}
    (h : IsHadamardLayer l) : GeneralClifford.IsClifford [l] := by
  intro m hm g hg i
  obtain rfl := List.mem_singleton.mp hm
  obtain ⟨q, rfl⟩ := h g hg
  intro heq
  cases heq

theorem IsHadamardLayer.shortExterior {W : Type} [DecidableEq W] {l : Layer W}
    (h : IsHadamardLayer l) : ShortExterior [CLayer.ofNative l] := by
  intro m hm g hg
  obtain rfl := List.mem_singleton.mp hm
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
  obtain ⟨q, rfl⟩ := h g' hg'
  trivial

private theorem hadamard_gate_twice {W : Type} [DecidableEq W] (q : W) (ψ : Ket W) :
    (Gate.H q).act ((Gate.H q).act ψ) = ψ := by
  funext x
  have eq := congrFun (Slots.H_twice (fun b => ψ (Function.update x q b))) (x q)
  simpa [Gate.act, Function.update_self, Function.update_idem] using eq

private theorem native_sweep_gate_comm {W : Type} [DecidableEq W]
    (gs : List (Gate W)) (b : Gate W)
    (hd : ∀ g ∈ gs, Disjoint g.support b.support) (ψ : Ket W) :
    Circuit.sweep gs (b.act ψ) = b.act (Circuit.sweep gs ψ) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change Circuit.sweep gs (g.act (b.act ψ)) = b.act (Circuit.sweep gs (g.act ψ))
    rw [ExtractionOrdering.gate_commute g b (hd _ List.mem_cons_self),
      ih (fun a ha => hd a (List.mem_cons_of_mem _ ha))]

private theorem hadamard_sweep_twice {W : Type} [DecidableEq W]
    (gs : List (Gate W)) (dis : gs.Pairwise (fun a b => Disjoint a.support b.support))
    (h : ∀ g ∈ gs, ∃ q, g = .H q) (ψ : Ket W) :
    Circuit.sweep gs (Circuit.sweep gs ψ) = ψ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨hd, hp⟩ := List.pairwise_cons.mp dis
    obtain ⟨q, rfl⟩ := h g List.mem_cons_self
    change Circuit.sweep gs ((Gate.H q).act (Circuit.sweep gs ((Gate.H q).act ψ))) = ψ
    rw [← native_sweep_gate_comm gs (Gate.H q) (fun a ha => (hd a ha).symm),
      hadamard_gate_twice q ψ]
    exact ih hp (fun a ha => h a (List.mem_cons_of_mem _ ha)) ψ

theorem IsHadamardLayer.run_twice {W : Type} [DecidableEq W] {l : Layer W}
    (h : IsHadamardLayer l) (ψ : Ket W) :
    run [l] (run [l] ψ) = ψ :=
  hadamard_sweep_twice l.gates l.disjoint h ψ

theorem IsHadamardLayer.crun_twice {W : Type} [DecidableEq W] {l : Layer W}
    (h : IsHadamardLayer l) (ψ : Ket W) :
    crun [CLayer.ofNative l] (crun [CLayer.ofNative l] ψ) = ψ := by
  change crun (ofNative [l]) (crun (ofNative [l]) ψ) = ψ
  rw [crun_ofNative, crun_ofNative]
  exact h.run_twice ψ

private theorem uniformLayer_isHadamard (k : ℕ) :
    IsHadamardLayer (SignedCube.uniformLayer : Layer (Fin k)) := by
  intro g hg
  have h : g ∈ ((Finset.univ : Finset (Fin k)).toList).map (NativePauli.Kind.gate .H) := hg
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
  exact ⟨i, rfl⟩

private theorem gradientLayer_isPhase (k : ℕ) (θ : ℝ) :
    IsPhaseLayer (PhaseGradientBlock.gradientLayer k θ) := by
  intro g hg
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
  trivial

private theorem ofNative_layer_rename {W V : Type} [DecidableEq W] [DecidableEq V]
    (e : W ↪ V) (l : Layer W) :
    CLayer.ofNative (l.rename e) = (CLayer.ofNative l).rename e := by
  simp only [CLayer.ofNative, CLayer.rename, Layer.rename, CLayer.mk.injEq, List.map_map]
  rfl

private theorem ofNative_map_rename {W V : Type} [DecidableEq W] [DecidableEq V]
    (e : W ↪ V) (p : Program W) :
    ofNative (p.map (Layer.rename e)) = cplace e (ofNative p) := by
  simp only [ofNative, cplace, List.map_map]
  apply List.map_congr_left
  intro l _
  exact ofNative_layer_rename e l

/-- A hoisted block with certified 2-layer exterior structure:
`pre = [CLayer.ofNative preH, prePh]` (Hadamard-only, then PhaseOnly),
a purely native middle `mid : Program`, and
`post = [postPh, CLayer.ofNative postH]` (PhaseOnly, then Hadamard-only). -/
structure StructuredPieces {W : Type} [DecidableEq W] (S : Finset W) (R : Register) where
  preH : Layer (W ⊕ R.Wire)
  prePh : CLayer (W ⊕ R.Wire)
  mid : Program (W ⊕ R.Wire)
  postPh : CLayer (W ⊕ R.Wire)
  postH : Layer (W ⊕ R.Wire)
  preH_had : IsHadamardLayer preH
  prePh_phase : IsPhaseLayer prePh
  postPh_phase : IsPhaseLayer postPh
  postH_had : IsHadamardLayer postH
  preOn : OnWires [CLayer.ofNative preH, prePh] (workspace ∅ R.Wire)
  midOn : OnWires (ofNative mid) (workspace S R.Wire)
  postOn : OnWires [postPh, CLayer.ofNative postH] (workspace ∅ R.Wire)

def StructuredPieces.program {W : Type} [DecidableEq W] {S : Finset W} {R : Register}
    (s : StructuredPieces S R) : CProgram (W ⊕ R.Wire) :=
  [CLayer.ofNative s.preH, s.prePh] ++ ofNative s.mid ++ [s.postPh, CLayer.ofNative s.postH]

theorem StructuredPieces.pre_short {W : Type} [DecidableEq W] {S : Finset W} {R : Register}
    (s : StructuredPieces S R) : ShortExterior [CLayer.ofNative s.preH, s.prePh] := by
  intro l hl
  rcases List.mem_cons.mp hl with rfl | hl
  · exact s.preH_had.shortExterior _ List.mem_cons_self
  · obtain rfl := List.mem_singleton.mp hl
    exact s.prePh_phase.shortExterior _ List.mem_cons_self

theorem StructuredPieces.post_short {W : Type} [DecidableEq W] {S : Finset W} {R : Register}
    (s : StructuredPieces S R) : ShortExterior [s.postPh, CLayer.ofNative s.postH] := by
  intro l hl
  rcases List.mem_cons.mp hl with rfl | hl
  · exact s.postPh_phase.shortExterior _ List.mem_cons_self
  · obtain rfl := List.mem_singleton.mp hl
    exact s.postH_had.shortExterior _ List.mem_cons_self

theorem StructuredPieces.pre_supported {W : Type} [DecidableEq W] {S : Finset W} {R : Register}
    (s : StructuredPieces S R) : NativePhase [CLayer.ofNative s.preH, s.prePh] :=
  shortExterior_nativePhase s.pre_short

theorem StructuredPieces.post_supported {W : Type} [DecidableEq W] {S : Finset W} {R : Register}
    (s : StructuredPieces S R) : NativePhase [s.postPh, CLayer.ofNative s.postH] :=
  shortExterior_nativePhase s.post_short

theorem StructuredPieces.supported {W : Type} [DecidableEq W] {S : Finset W} {R : Register}
    (s : StructuredPieces S R) : NativePhase s.program :=
  nativePhase_append (nativePhase_append s.pre_supported (nativePhase_ofNative s.mid)) s.post_supported

def StructuredPieces.toPieces {W : Type} [DecidableEq W] [Fintype W] {S : Finset W} {R : Register}
    (s : StructuredPieces S R) : PhaseHoist.Pieces S R where
  pre := [CLayer.ofNative s.preH, s.prePh]
  mid := ofNative s.mid
  post := [s.postPh, CLayer.ofNative s.postH]
  preOn := s.preOn
  midOn := s.midOn
  postOn := s.postOn
  preOK := s.pre_supported
  midOK := PhaseHoist.test_ofNative s.mid
  postOK := s.post_supported
  preDepth := Nat.le_refl 2
  postDepth := Nat.le_refl 2
  preShort := s.pre_short
  postShort := s.post_short

private theorem append_on_wires {X : Type} [DecidableEq X] {p q : CProgram X} {S T : Finset X}
    (hp : OnWires p S) (hq : OnWires q T) : OnWires (p ++ q) (S ∪ T) := by
  intro l hl g hg
  rcases List.mem_append.mp hl with hl | hl
  · exact (hp l hl g hg).trans Finset.subset_union_left
  · exact (hq l hl g hg).trans Finset.subset_union_right

private theorem zip_two_clocks_action {X : Type} [DecidableEq X]
    (a1 a2 b1 b2 : CLayer X) (P Q : Finset X) (dis : Disjoint P Q)
    (h1 : CLayer X) (h2 : CLayer X)
    (eg1 : h1.gates = a1.gates ++ b1.gates) (eg2 : h2.gates = a2.gates ++ b2.gates)
    (ha : OnWires [a1, a2] P) (hb : OnWires [b1, b2] Q)
    (oka : NativePhase [a1, a2]) (okb : NativePhase [b1, b2]) (ψ : Ket X) :
    crun [h1, h2] ψ = crun [b1, b2] (crun [a1, a2] ψ) := by
  have ha2 : OnWires [a2] P := fun l hl =>
    ha l (List.mem_cons_of_mem _ hl)
  have hb1 : OnWires [b1] Q := fun l hl =>
    hb l (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hl)))
  have oka2 : NativePhase [a2] := fun l hl =>
    oka l (List.mem_cons_of_mem _ hl)
  have okb1 : NativePhase [b1] := fun l hl =>
    okb l (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hl)))
  change csweep h2.gates (csweep h1.gates ψ) =
    csweep b2.gates (csweep b1.gates (csweep a2.gates (csweep a1.gates ψ)))
  rw [eg1, eg2]
  have hfold : ∀ (u v : List (CGate X)) (χ : Ket X),
      csweep (u ++ v) χ = csweep v (csweep u χ) := fun _ _ _ => List.foldl_append
  rw [hfold, hfold]
  have hcomm : csweep a2.gates (csweep b1.gates (csweep a1.gates ψ)) =
      csweep b1.gates (csweep a2.gates (csweep a1.gates ψ)) :=
    LocalParallel.commute [a2] [b1] P Q ha2 hb1 dis oka2 okb1 (csweep a1.gates ψ)
  rw [hcomm]

/-- Combine two structured hoisted blocks on one logical register, preserving the
exact 2-layer exterior structure (`[H, Phase]` / `[Phase, H]`) by merging each
exterior layer directly on disjoint work summands. -/
theorem StructuredPieces.combine {W : Type} [DecidableEq W] [Fintype W]
    {S T : Finset W} {R U : Register}
    (p : StructuredPieces S R) (q : StructuredPieces T U)
    (par : Bool) (dis : par = true → Disjoint S T) :
    ∃ r : StructuredPieces (S ∪ T) (R.sum U),
      depth r.mid ≤
        (if par then max (depth p.mid) (depth q.mid) else depth p.mid + depth q.mid) ∧
      ∀ ψ, crun r.program ψ = crun (cserial p.program q.program) ψ := by
  let f : W ⊕ R.Wire ↪ W ⊕ (R.Wire ⊕ U.Wire) := leftWork
  let g : W ⊕ U.Wire ↪ W ⊕ (R.Wire ⊕ U.Wire) := rightWork
  let P := (workspace (∅ : Finset W) R.Wire).map f
  let Q := (workspace (∅ : Finset W) U.Wire).map g
  have disExt : Disjoint P Q := PhaseHoist.workspace_disjoint (∅ : Finset W) (∅ : Finset W) (by simp)
  have subExt : P ∪ Q ⊆ workspace (∅ : Finset W) (R.Wire ⊕ U.Wire) := by
    simpa using PhaseHoist.workspace_union (∅ : Finset W) (∅ : Finset W) (A := R.Wire) (B := U.Wire)
  have mergeNative (a : Layer (W ⊕ R.Wire)) (b : Layer (W ⊕ U.Wire))
      (ha : OnWires [CLayer.ofNative a] (workspace ∅ R.Wire))
      (hb : OnWires [CLayer.ofNative b] (workspace ∅ U.Wire))
      (hda : IsHadamardLayer a) (hdb : IsHadamardLayer b) :
      ∃ c : Layer (W ⊕ (R.Wire ⊕ U.Wire)),
        IsHadamardLayer c ∧
        (CLayer.ofNative c).gates =
          ((CLayer.ofNative a).rename f).gates ++ ((CLayer.ofNative b).rename g).gates ∧
        OnWires [CLayer.ofNative c] (workspace ∅ (R.Wire ⊕ U.Wire)) := by
    have cdis : ((a.rename f).gates ++ (b.rename g).gates).Pairwise
        (fun x y => Disjoint x.support y.support) := by
      apply List.pairwise_append.mpr
      refine ⟨(a.rename f).disjoint, (b.rename g).disjoint, fun x hx y hy => ?_⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
      have huP : (u.rename f).support ⊆ P := by
        rw [Gate.support_rename]
        exact Finset.map_subset_map.mpr
          (ha _ List.mem_cons_self (.native u) (List.mem_map_of_mem hu))
      have hvQ : (v.rename g).support ⊆ Q := by
        rw [Gate.support_rename]
        exact Finset.map_subset_map.mpr
          (hb _ List.mem_cons_self (.native v) (List.mem_map_of_mem hv))
      exact disExt.mono huP hvQ
    let c : Layer (W ⊕ (R.Wire ⊕ U.Wire)) := ⟨(a.rename f).gates ++ (b.rename g).gates, cdis⟩
    have hc_gates : (CLayer.ofNative c).gates =
        ((CLayer.ofNative a).rename f).gates ++ ((CLayer.ofNative b).rename g).gates := by
      change ((a.rename f).gates ++ (b.rename g).gates).map CGate.native = _
      rw [List.map_append]
      congr 1
      · exact congrArg CLayer.gates (ofNative_layer_rename f a)
      · exact congrArg CLayer.gates (ofNative_layer_rename g b)
    refine ⟨c, ?_, hc_gates, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hda.rename f x hx
      · exact hdb.rename g x hx
    · intro l hl x hx
      obtain rfl := List.mem_singleton.mp hl
      rw [hc_gates] at hx
      rcases List.mem_append.mp hx with hx | hx
      · have hsub := placed_on f [CLayer.ofNative a] _ ha _ List.mem_cons_self x hx
        exact (hsub.trans Finset.subset_union_left).trans subExt
      · have hsub := placed_on g [CLayer.ofNative b] _ hb _ List.mem_cons_self x hx
        exact (hsub.trans Finset.subset_union_right).trans subExt
  have mergePhase (a : CLayer (W ⊕ R.Wire)) (b : CLayer (W ⊕ U.Wire))
      (ha : OnWires [a] (workspace ∅ R.Wire))
      (hb : OnWires [b] (workspace ∅ U.Wire))
      (hpa : IsPhaseLayer a) (hpb : IsPhaseLayer b) :
      ∃ c : CLayer (W ⊕ (R.Wire ⊕ U.Wire)),
        IsPhaseLayer c ∧
        c.gates = (a.rename f).gates ++ (b.rename g).gates ∧
        OnWires [c] (workspace ∅ (R.Wire ⊕ U.Wire)) := by
    have cdis : ((a.rename f).gates ++ (b.rename g).gates).Pairwise
        (fun x y => Disjoint x.support y.support) := by
      apply List.pairwise_append.mpr
      refine ⟨(a.rename f).disjoint, (b.rename g).disjoint, fun x hx y hy => ?_⟩
      have huP : x.support ⊆ P :=
        placed_on f [a] _ ha _ List.mem_cons_self x hx
      have hvQ : y.support ⊆ Q :=
        placed_on g [b] _ hb _ List.mem_cons_self y hy
      exact disExt.mono huP hvQ
    let c : CLayer (W ⊕ (R.Wire ⊕ U.Wire)) := ⟨(a.rename f).gates ++ (b.rename g).gates, cdis⟩
    refine ⟨c, ?_, rfl, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hpa.rename f x hx
      · exact hpb.rename g x hx
    · intro l hl x hx
      obtain rfl := List.mem_singleton.mp hl
      rcases List.mem_append.mp hx with hx | hx
      · have hsub := placed_on f [a] _ ha _ List.mem_cons_self x hx
        exact (hsub.trans Finset.subset_union_left).trans subExt
      · have hsub := placed_on g [b] _ hb _ List.mem_cons_self x hx
        exact (hsub.trans Finset.subset_union_right).trans subExt
  obtain ⟨preH, preH_had, preH_gates, preH_on⟩ :=
    mergeNative p.preH q.preH
      (fun l hl => p.preOn l (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hl))))
      (fun l hl => q.preOn l (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hl))))
      p.preH_had q.preH_had
  obtain ⟨prePh, prePh_phase, prePh_gates, prePh_on⟩ :=
    mergePhase p.prePh q.prePh
      (fun l hl => p.preOn l (List.mem_cons_of_mem _ hl))
      (fun l hl => q.preOn l (List.mem_cons_of_mem _ hl))
      p.prePh_phase q.prePh_phase
  obtain ⟨postPh, postPh_phase, postPh_gates, postPh_on⟩ :=
    mergePhase p.postPh q.postPh
      (fun l hl => p.postOn l (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hl))))
      (fun l hl => q.postOn l (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hl))))
      p.postPh_phase q.postPh_phase
  obtain ⟨postH, postH_had, postH_gates, postH_on⟩ :=
    mergeNative p.postH q.postH
      (fun l hl => p.postOn l (List.mem_cons_of_mem _ hl))
      (fun l hl => q.postOn l (List.mem_cons_of_mem _ hl))
      p.postH_had q.postH_had
  have preOn : OnWires [CLayer.ofNative preH, prePh] (workspace ∅ (R.Wire ⊕ U.Wire)) := by
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact preH_on _ List.mem_cons_self
    · exact prePh_on l hl
  have postOn : OnWires [postPh, CLayer.ofNative postH] (workspace ∅ (R.Wire ⊕ U.Wire)) := by
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact postPh_on _ List.mem_cons_self
    · exact postH_on l hl
  have preAct (ψ : Ket (W ⊕ (R.Wire ⊕ U.Wire))) :
      crun [CLayer.ofNative preH, prePh] ψ =
        crun (cplace g [CLayer.ofNative q.preH, q.prePh])
          (crun (cplace f [CLayer.ofNative p.preH, p.prePh]) ψ) :=
    zip_two_clocks_action
      ((CLayer.ofNative p.preH).rename f) (p.prePh.rename f)
      ((CLayer.ofNative q.preH).rename g) (q.prePh.rename g)
      P Q disExt (CLayer.ofNative preH) prePh preH_gates prePh_gates
      (placed_on f _ _ p.preOn) (placed_on g _ _ q.preOn)
      (nativePhase_place f p.pre_supported) (nativePhase_place g q.pre_supported) ψ
  have postAct (ψ : Ket (W ⊕ (R.Wire ⊕ U.Wire))) :
      crun [postPh, CLayer.ofNative postH] ψ =
        crun (cplace g [q.postPh, CLayer.ofNative q.postH])
          (crun (cplace f [p.postPh, CLayer.ofNative p.postH]) ψ) :=
    zip_two_clocks_action
      (p.postPh.rename f) ((CLayer.ofNative p.postH).rename f)
      (q.postPh.rename g) ((CLayer.ofNative q.postH).rename g)
      P Q disExt postPh (CLayer.ofNative postH) postPh_gates postH_gates
      (placed_on f _ _ p.postOn) (placed_on g _ _ q.postOn)
      (nativePhase_place f p.post_supported) (nativePhase_place g q.post_supported) ψ
  have middle :
      ∃ m : Program (W ⊕ (R.Wire ⊕ U.Wire)),
        OnWires (ofNative m) (workspace (S ∪ T) (R.Wire ⊕ U.Wire)) ∧
        depth m ≤ (if par then max (depth p.mid) (depth q.mid) else depth p.mid + depth q.mid) ∧
        ∀ ψ, crun (ofNative m) ψ =
          crun (cplace g (ofNative q.mid)) (crun (cplace f (ofNative p.mid)) ψ) := by
    cases hp : par
    · let m := p.mid.map (Layer.rename f) ++ q.mid.map (Layer.rename g)
      have hof : ofNative m = cplace f (ofNative p.mid) ++ cplace g (ofNative q.mid) := by
        rw [show ofNative m = ofNative (p.mid.map (Layer.rename f)) ++
            ofNative (q.mid.map (Layer.rename g)) from List.map_append,
          ofNative_map_rename, ofNative_map_rename]
      refine ⟨m, ?_, ?_, fun ψ => by rw [hof, crun_append]⟩
      · rw [hof]
        intro l hl a ha
        exact (append_on_wires (placed_on f _ _ p.midOn) (placed_on g _ _ q.midOn) l hl a ha).trans
          (PhaseHoist.workspace_union S T)
      · simp only [m, depth, List.length_append, List.length_map, Bool.false_eq_true, ↓reduceIte,
          le_refl]
    · obtain ⟨mc, mo, _, mt, md, ma⟩ :=
        PhaseHoist.parallel_placed PhaseHoist.isNative (ofNative p.mid) (ofNative q.mid) S T
          p.midOn q.midOn (dis hp) (nativePhase_ofNative _) (nativePhase_ofNative _)
          (PhaseHoist.test_place _ (PhaseHoist.test_ofNative _))
          (PhaseHoist.test_place _ (PhaseHoist.test_ofNative _))
      obtain ⟨m, hm⟩ := PhaseHoist.native_extract mc mt
      refine ⟨m, hm.symm ▸ mo, ?_, fun ψ => by rw [hm]; exact ma ψ⟩
      rw [← cdepth_ofNative, hm, md, cdepth_ofNative, cdepth_ofNative]
      simp
  obtain ⟨mid, midOn, midD, midAct⟩ := middle
  let r : StructuredPieces (S ∪ T) (R.sum U) :=
    ⟨preH, prePh, mid, postPh, postH, preH_had, prePh_phase, postPh_phase, postH_had,
      preOn, midOn, postOn⟩
  refine ⟨r, midD, fun ψ => ?_⟩
  rw [cserial_eq]
  have commutePre (a : CProgram (W ⊕ R.Wire)) (V : Finset W)
      (hs : OnWires a (workspace V R.Wire)) (ok : NativePhase a)
      (χ : Ket (W ⊕ (R.Wire ⊕ U.Wire))) :
      crun (cplace f a) (crun (cplace g [CLayer.ofNative q.preH, q.prePh]) χ) =
        crun (cplace g [CLayer.ofNative q.preH, q.prePh]) (crun (cplace f a) χ) :=
    commute _ _ _ _ (placed_on f a _ hs) (placed_on g _ _ q.preOn)
      (PhaseHoist.workspace_disjoint V ∅ (by simp)) (nativePhase_place _ ok)
      (nativePhase_place _ q.pre_supported) χ
  have commutePost (χ : Ket (W ⊕ (R.Wire ⊕ U.Wire))) :
      crun (cplace g (ofNative q.mid)) (crun (cplace f [p.postPh, CLayer.ofNative p.postH]) χ) =
        crun (cplace f [p.postPh, CLayer.ofNative p.postH]) (crun (cplace g (ofNative q.mid)) χ) :=
    commute _ _ _ _ (placed_on g _ _ q.midOn) (placed_on f _ _ p.postOn)
      (PhaseHoist.workspace_disjoint ∅ T (by simp)).symm
      (nativePhase_place _ (nativePhase_ofNative _))
      (nativePhase_place _ p.post_supported) χ
  change crun ([CLayer.ofNative preH, prePh] ++ ofNative mid ++ [postPh, CLayer.ofNative postH]) ψ = _
  simp only [StructuredPieces.program, place_append, crun_append, preAct, midAct, postAct]
  conv_rhs =>
    rw [← commutePre [p.postPh, CLayer.ofNative p.postH] ∅ p.postOn p.post_supported,
      ← commutePre (ofNative p.mid) S p.midOn (nativePhase_ofNative _),
      commutePost]

/-- A zero-sector block packaged with a `StructuredPieces` realization. -/
structure StructuredBlock {W : Type} [DecidableEq W]
    (S : Finset W) (u : Ket W →ₗ[ℂ] Ket W) (a : ℂ) where
  work : Register
  parts : StructuredPieces S work
  zero : ∀ ψ, FreshBlocks.block (crun parts.program) ψ = a • u ψ

def StructuredBlock.toModule {W : Type} [DecidableEq W] [Fintype W]
    {S : Finset W} {u : Ket W →ₗ[ℂ] Ket W} {a : ℂ} (b : StructuredBlock S u a) :
    PhysicalBlocks.Module W :=
  ⟨⟨b.work, crun b.parts.program,
    fun z ψ => by simpa only [crunLinear_apply] using (crunLinear b.parts.program).map_smul z ψ,
    u, fun z ψ => u.map_smul z ψ, a, b.zero⟩, b.parts.program, b.parts.supported, fun _ => rfl⟩

theorem StructuredBlock.combine {W : Type} [DecidableEq W] [Fintype W]
    {S T : Finset W} {u v : Ket W →ₗ[ℂ] Ket W} {a b : ℂ}
    (p : StructuredBlock S u a) (q : StructuredBlock T v b)
    (par : Bool) (dis : par = true → Disjoint S T) :
    ∃ r : StructuredBlock (S ∪ T) (v.comp u) (b * a),
      Fintype.card r.work.Wire = Fintype.card p.work.Wire + Fintype.card q.work.Wire ∧
      depth r.parts.mid ≤
        (if par then max (depth p.parts.mid) (depth q.parts.mid)
         else depth p.parts.mid + depth q.parts.mid) := by
  obtain ⟨r, d, h⟩ := p.parts.combine q.parts par dis
  refine ⟨⟨p.work.sum q.work, r, ?_⟩, by
    change Fintype.card (p.work.Wire ⊕ q.work.Wire) = _
    rw [Fintype.card_sum], d⟩
  intro ψ
  let m := p.toModule.then q.toModule
  have cmp : crun r.program = m.spec.apply := by
    funext x
    rw [h]
    exact m.realizes x
  rw [cmp]
  exact m.spec.correct ψ

private def emptyLayer {X : Type} [DecidableEq X] : Layer X := ⟨[], by simp⟩

private theorem emptyLayer_had {X : Type} [DecidableEq X] :
    IsHadamardLayer (emptyLayer : Layer X) := by
  intro g hg
  cases hg

private theorem cidle_phase {X : Type} [DecidableEq X] :
    IsPhaseLayer (cidle : CLayer X) := by
  intro g hg
  cases hg

private theorem empty_ext_on {X : Type} [DecidableEq X] (S : Finset X) :
    OnWires [CLayer.ofNative (emptyLayer : Layer X), cidle] S := by
  intro l hl g hg
  rcases List.mem_cons.mp hl with rfl | hl
  · cases hg
  · obtain rfl := List.mem_singleton.mp hl
    cases hg

private theorem empty_post_on {X : Type} [DecidableEq X] (S : Finset X) :
    OnWires [cidle, CLayer.ofNative (emptyLayer : Layer X)] S := by
  intro l hl g hg
  rcases List.mem_cons.mp hl with rfl | hl
  · cases hg
  · obtain rfl := List.mem_singleton.mp hl
    cases hg

theorem StructuredBlock.empty {W : Type} [DecidableEq W] [Fintype W] (a : Finset W) :
    ∃ r : StructuredBlock a (LinearMap.id : Ket W →ₗ[ℂ] Ket W) 1,
      Fintype.card r.work.Wire = 0 ∧ depth r.parts.mid = 0 := by
  let R : Register := ⟨Empty, inferInstance, inferInstance⟩
  have blank (s : Finset (W ⊕ Empty)) : OnWires (ofNative ([] : Program (W ⊕ Empty))) s := by
    intro l h
    cases h
  let p : StructuredPieces a R :=
    ⟨emptyLayer, cidle, [], cidle, emptyLayer,
      emptyLayer_had, cidle_phase, cidle_phase, emptyLayer_had,
      empty_ext_on _, blank _, empty_post_on _⟩
  refine ⟨⟨R, p, ?_⟩, by change Fintype.card Empty = 0; simp, rfl⟩
  intro ψ
  funext x
  change cleanInput (A := Empty) ψ (Sum.elim x (fun _ => false)) = _
  simp [cleanInput]

theorem native_structured_block {W : Type} [DecidableEq W] [Fintype W] (g : Gate W) :
    ∃ r : StructuredBlock g.support (CGate.native g).linear 1,
      Fintype.card r.work.Wire = 0 ∧ depth r.parts.mid ≤ 1 := by
  let R : Register := ⟨Empty, inferInstance, inferInstance⟩
  let e : W ↪ W ⊕ Empty := Function.Embedding.inl
  let m : Program (W ⊕ Empty) := [Layer.rename e ⟨[g], by simp⟩]
  have hmid : ofNative m = cplace e (ofNative [⟨[g], by simp⟩]) :=
    ofNative_map_rename e [⟨[g], by simp⟩]
  have h : OnWires (ofNative [⟨[g], by simp⟩]) g.support := by
    intro l hl a ha
    obtain rfl := List.mem_singleton.mp hl
    obtain rfl := List.mem_singleton.mp ha
    exact Finset.Subset.rfl
  let r : StructuredPieces g.support R :=
    ⟨emptyLayer, cidle, m, cidle, emptyLayer,
      emptyLayer_had, cidle_phase, cidle_phase, emptyLayer_had,
      empty_ext_on _,
      by
        rw [hmid]
        exact fun l hl a ha => (placed_on e _ _ h l hl a ha).trans Finset.subset_union_left,
      empty_post_on _⟩
  refine ⟨⟨R, r, ?_⟩, by change Fintype.card Empty = 0; simp, Nat.le_refl 1⟩
  intro ψ
  funext x
  change crun r.program (cleanInput ψ) (Sum.elim x (fun _ => false)) = _
  have hact : crun r.program (cleanInput ψ) =
      crun (cplace e (ofNative [⟨[g], by simp⟩])) (cleanInput ψ) := by
    simp only [StructuredPieces.program, r, crun_append, hmid]
    rfl
  rw [hact, crun_idle_clean (ofNative [⟨[g], by simp⟩]) (nativePhase_ofNative _)]
  change cleanInput (A := Empty) (g.act ψ) (Sum.elim x (fun _ => false)) = (1 : ℂ) * g.act ψ x
  simp [cleanInput]

open PhaseGradientBlock AmbientPhaseBlock in
theorem gate_structured_block_uniform :
    ∃ C E A B : ℕ, ∀ {W : Type} [DecidableEq W] [Fintype W],
      ∀ (k : ℕ) (g : CGate W), g.NativePhase →
        ∃ r : StructuredBlock g.support g.linear (PhaseHoist.amplitude k ^ PhaseHoist.gatePhases g),
          Fintype.card r.work.Wire ≤ PhaseHoist.gatePhases g *
            (2 + k + (k + C * (k + 5) ^ E) + Arithmetic.incrementWidth A B k) ∧
          depth r.parts.mid ≤ PhaseHoist.middleDepth := by
  obtain ⟨C, E, A, B, H⟩ := ambient_phase_block_uniform
  refine ⟨C, E, A, B, fun {W} _ _ k g ok => ?_⟩
  cases g with
  | native g =>
    obtain ⟨r, w, d⟩ := native_structured_block g
    exact ⟨r, by simp [w, PhaseHoist.gatePhases], d.trans (by unfold PhaseHoist.middleDepth; omega)⟩
  | phase i θ =>
    obtain ⟨R, p, w, h⟩ := H (W := W) k
    obtain ⟨on, _, d, act⟩ := h i θ
    let A' := Workspace k R.Wire
    let S : Register := ⟨Workspace k R.Wire, inferInstance, inferInstance⟩
    let f : Unit ⊕ A' ↪ W ⊕ A' := includeWork (port i)
    let e : Fin k ↪ Unit ⊕ A' := Function.Embedding.inl.trans (exteriorLayout k R.Wire).toEmbedding
    let ef : Fin k ↪ W ⊕ A' := e.trans f
    let preH : Layer (W ⊕ A') := (SignedCube.uniformLayer : Layer (Fin k)).rename ef
    let prePh : CLayer (W ⊕ A') := (gradientLayer k θ).rename ef
    let postPh : CLayer (W ⊕ A') := (gradientLayer k (-θ)).rename ef
    let postH : Layer (W ⊕ A') := (SignedCube.uniformLayer : Layer (Fin k)).rename ef
    let mid : Program (W ⊕ A') :=
      (p.map (Layer.rename (middleLayout k R.Wire).toEmbedding)).map (Layer.rename f)
    have hpre : [CLayer.ofNative preH, prePh] = cplace f (exterior (prepare k θ)) := by
      change [CLayer.ofNative ((SignedCube.uniformLayer : Layer (Fin k)).rename ef),
        (gradientLayer k θ).rename ef] = cplace f (cplace e (prepare k θ))
      rw [cplace_comp]
      simp only [prepare, cplace, List.map_cons, List.map_nil, ef]
      rw [ofNative_layer_rename]
    have hpost : [postPh, CLayer.ofNative postH] = cplace f (exterior (unprepare k θ)) := by
      change [(gradientLayer k (-θ)).rename ef,
        CLayer.ofNative ((SignedCube.uniformLayer : Layer (Fin k)).rename ef)] =
        cplace f (cplace e (unprepare k θ))
      rw [cplace_comp]
      simp only [unprepare, cplace, List.map_cons, List.map_nil, ef]
      rw [ofNative_layer_rename]
    have hmid : ofNative mid =
        cplace f (ofNative (p.map (Layer.rename (middleLayout k R.Wire).toEmbedding))) :=
      ofNative_map_rename f _
    have site : Finset.univ.map (port i) ⊆ {i} := by
      intro j hj
      obtain ⟨⟨⟩, _, rfl⟩ := Finset.mem_map.mp hj
      exact Finset.mem_singleton_self _
    have extOn (q : CProgram (Fin k)) :
        OnWires (cplace f (exterior q)) (workspace ∅ A') := by
      change OnWires (cplace f (cplace e q)) _
      rw [cplace_comp]
      intro l hl g hg
      apply (onWires_place _ q l hl g hg).trans
      intro j hj
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hj
      exact workspace_inr ∅ (Sum.inl j)
    let r : StructuredPieces {i} S :=
      ⟨preH, prePh, mid, postPh, postH,
        (uniformLayer_isHadamard k).rename ef,
        (gradientLayer_isPhase k θ).rename ef,
        (gradientLayer_isPhase k (-θ)).rename ef,
        (uniformLayer_isHadamard k).rename ef,
        hpre ▸ extOn (prepare k θ),
        hmid ▸ onWires_include _ _ _ site,
        hpost ▸ extOn (unprepare k θ)⟩
    refine ⟨⟨S, r, fun ψ => ?_⟩, ?_, ?_⟩
    · rw [show (CGate.phase i θ).linear ψ = (CGate.phase i θ).act ψ from rfl]
      simpa only [StructuredPieces.program, r, hpre, hmid, hpost, f, physical, place_append,
        PhaseHoist.gatePhases, pow_one, PhaseHoist.amplitude] using act ψ
    · change Fintype.card (Workspace k R.Wire) ≤ 1 * _
      rwa [one_mul]
    · change depth mid ≤ _
      have hdm : depth mid = depth p := by
        simp only [mid, depth, List.length_map]
      rw [hdm]
      rw [cplace_depth, physical_depth] at d
      unfold PhaseHoist.middleDepth
      omega
  | «local» | mcx | cnz => exact False.elim ok

/-- Structured phase hoisting for an arbitrary native/phase program.
Matches the width and middle-depth bounds of `PhaseHoist.hoist_program_uniform`,
while additionally certifying the exact 2-layer exterior decomposition
`pre = [H, Phase]` and `post = [Phase, H]`. -/
theorem hoist_program_structured :
    ∃ C E A B : ℕ, ∀ {W : Type} [DecidableEq W] [Fintype W],
      ∀ k (p : CProgram W), NativePhase p →
        ∃ r : StructuredBlock Finset.univ (crunLinear p)
            (PhaseHoist.amplitude k ^ PhaseHoist.circuitPhases p),
          Fintype.card r.work.Wire ≤ PhaseHoist.circuitPhases p *
            (2 + k + (k + C * (k + 5) ^ E) + Arithmetic.incrementWidth A B k) ∧
          depth r.parts.mid ≤ PhaseHoist.middleDepth * cdepth p := by
  obtain ⟨C, E, A, B, H⟩ := gate_structured_block_uniform
  refine ⟨C, E, A, B, fun {W} _ _ k p ok => ?_⟩
  let M := 2 + k + (k + C * (k + 5) ^ E) + Arithmetic.incrementWidth A B k
  have makeLayer (gs : List (CGate W))
      (dis : gs.Pairwise (fun a b => Disjoint a.support b.support))
      (ok : ∀ g ∈ gs, g.NativePhase) :
      ∃ r : StructuredBlock (gateWires gs) (csweepLinear gs)
          (PhaseHoist.amplitude k ^ PhaseHoist.phases gs),
        Fintype.card r.work.Wire ≤ PhaseHoist.phases gs * M ∧
        depth r.parts.mid ≤ PhaseHoist.middleDepth := by
    induction gs with
    | nil =>
      obtain ⟨r, w, d⟩ := StructuredBlock.empty (W := W) ∅
      exact ⟨r, by rw [w]; exact Nat.zero_le _, by rw [d]; exact Nat.zero_le _⟩
    | cons g gs ih =>
      obtain ⟨dg, ds⟩ := List.pairwise_cons.mp dis
      obtain ⟨a, aw, ad⟩ := H k g (ok _ List.mem_cons_self)
      obtain ⟨b, bw, bd⟩ := ih ds (fun t ht => ok t (List.mem_cons_of_mem _ ht))
      obtain ⟨r, rw', rd⟩ := a.combine b true (fun _ => disjoint_foldr g gs dg)
      have ea : PhaseHoist.amplitude k ^ PhaseHoist.phases (g :: gs) =
          PhaseHoist.amplitude k ^ PhaseHoist.phases gs *
            PhaseHoist.amplitude k ^ PhaseHoist.gatePhases g := by
        change PhaseHoist.amplitude k ^ (PhaseHoist.gatePhases g + PhaseHoist.phases gs) = _
        rw [pow_add, mul_comm]
      rw [ea]
      refine ⟨r, ?_, rd.trans (max_le ad bd)⟩
      rw [rw']
      change _ ≤ (PhaseHoist.gatePhases g + PhaseHoist.phases gs) * M
      rw [Nat.add_mul]
      exact Nat.add_le_add aw bw
  induction p with
  | nil =>
    obtain ⟨r, w, d⟩ := StructuredBlock.empty (W := W) Finset.univ
    exact ⟨r, by rw [w]; exact Nat.zero_le _, by rw [d]; exact Nat.zero_le _⟩
  | cons l p ih =>
    obtain ⟨a, aw, ad⟩ := makeLayer l.gates l.disjoint (ok _ List.mem_cons_self)
    obtain ⟨b, bw, bd⟩ := ih (fun l hl => ok l (List.mem_cons_of_mem _ hl))
    obtain ⟨r, rw', rd⟩ := a.combine b false (by simp)
    have ea : PhaseHoist.amplitude k ^ PhaseHoist.circuitPhases (l :: p) =
        PhaseHoist.amplitude k ^ PhaseHoist.circuitPhases p *
          PhaseHoist.amplitude k ^ PhaseHoist.phases l.gates := by
      change PhaseHoist.amplitude k ^ (PhaseHoist.phases l.gates + PhaseHoist.circuitPhases p) = _
      rw [pow_add, mul_comm]
    have eS : gateWires l.gates ∪ (Finset.univ : Finset W) = Finset.univ :=
      Finset.union_eq_right.mpr (Finset.subset_univ _)
    rw [ea, ← eS]
    refine ⟨r, ?_, ?_⟩
    · rw [rw']
      change _ ≤ (PhaseHoist.phases l.gates + PhaseHoist.circuitPhases p) * M
      rw [Nat.add_mul]
      exact Nat.add_le_add aw bw
    · change depth r.parts.mid ≤ PhaseHoist.middleDepth * (p.length + 1)
      rw [Nat.mul_succ, add_comm]
      exact rd.trans (Nat.add_le_add ad bd)

/-- One-wire attenuation packaged as a `StructuredBlock` with a 1-clock native
middle, a `[H, Phase]` pre-exterior, and an empty `[cidle, emptyLayer]` post-exterior. -/
theorem attenuation_block_structured {W : Type} [Fintype W] [DecidableEq W]
    (p : ℝ) (hp : (1 / 2 : ℝ) ≤ p) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      ∃ b : StructuredBlock (∅ : Finset W) LinearMap.id (z * ((1 / (2 * p) : ℝ) : ℂ)),
        Fintype.card b.work.Wire = 1 ∧ depth b.parts.mid = 1 := by
  obtain ⟨t, z, hz, coeff⟩ := attenuation_coefficient p hp
  let R : Register := ⟨Fin 1, inferInstance, inferInstance⟩
  let e : Fin 1 ↪ W ⊕ Fin 1 := Function.Embedding.inr
  let preH : Layer (W ⊕ Fin 1) := (SignedCube.uniformLayer : Layer (Fin 1)).rename e
  let prePh : CLayer (W ⊕ Fin 1) := (PhaseGradientBlock.gradientLayer 1 (-t)).rename e
  let mid : Program (W ⊕ Fin 1) := [(SignedCube.uniformLayer : Layer (Fin 1)).rename e]
  have hpre : [CLayer.ofNative preH, prePh] = cplace e (PhaseGradientBlock.prepare 1 (-t)) := by
    simp only [PhaseGradientBlock.prepare, cplace, List.map_cons, List.map_nil, preH, prePh]
    rw [ofNative_layer_rename]
  have hmid : ofNative mid = cplace e (ofNative ([SignedCube.uniformLayer] : Program (Fin 1))) := by
    simp only [mid, ofNative, cplace, List.map_cons, List.map_nil]
    rw [ofNative_layer_rename]
  have on (q : CProgram (Fin 1)) : OnWires (cplace e q) (workspace ∅ R.Wire) := by
    intro l hl g hg
    apply (onWires_place e q l hl g hg).trans
    intro j hj
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hj
    exact workspace_inr ∅ j
  let parts : StructuredPieces (∅ : Finset W) R :=
    ⟨preH, prePh, mid, cidle, emptyLayer,
      (uniformLayer_isHadamard 1).rename e,
      (gradientLayer_isPhase 1 (-t)).rename e,
      cidle_phase, emptyLayer_had,
      hpre ▸ on _, hmid ▸ on _, empty_post_on _⟩
  refine ⟨z, hz, ⟨R, parts, ?_⟩, ?_, ?_⟩
  · intro ψ
    have hact (χ : Ket (W ⊕ Fin 1)) : crun parts.program χ = crun (Attenuation.onWork (L := W) t) χ := by
      have ee : Function.Embedding.inl.trans (Equiv.sumComm (Fin 1) W).toEmbedding = e :=
        Function.Embedding.ext (fun _ => rfl)
      have heq : [CLayer.ofNative preH, prePh] ++ ofNative mid = Attenuation.onWork (L := W) t := by
        unfold Attenuation.onWork Attenuation.sandwich
        rw [ee, place_append, hpre, hmid]
      simp only [StructuredPieces.program, parts, crun_append, heq]
      rfl
    have hblock : FreshBlocks.block (crun parts.program) ψ =
        FreshBlocks.block (crun (Attenuation.onWork (L := W) t)) ψ := by
      unfold FreshBlocks.block
      rw [hact]
    rw [hblock, Attenuation.onWork_block, coeff]
    rfl
  · simp [R]
  · rfl

end StructuredHoisting

end
end DepthReduction.Exact.TightMagic

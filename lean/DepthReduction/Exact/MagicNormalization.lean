module

public import DepthReduction.Exact.LocalParallel

/-! # Exact Clifford/local partition and magic-depth accounting -/

@[expose] public section

namespace DepthReduction.Exact.MagicNormalization

open Circuit LocalParallel

noncomputable section

variable {W : Type} [DecidableEq W]

private def cliffordGate : CGate W → Bool
  | .native (.T _) => false
  | .native _ => true
  | _ => false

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
    (gs.filterMap cliffordPart).map CGate.native = gs.filter cliffordGate := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.filterMap_cons,List.filter_cons]
    cases g with
    | native a => cases a <;> simp [cliffordPart,cliffordGate,ih]
    | _ => simpa [cliffordPart,cliffordGate] using ih

private theorem residual_site {g : CGate W} (ok : g.NativePhase) (h : cliffordGate g = false) :
    g.NativePhase ∧ g.support.card ≤ 2 := by
  refine ⟨ok,?_⟩
  cases g with
  | native a =>
    cases a <;> simp_all [cliffordGate,CGate.support,Gate.support]
  | phase w t => simp [CGate.support]
  | «local» | mcx | cnz => exact False.elim ok

private def cliffClock (l : CLayer W) : Layer W :=
  ⟨l.gates.filterMap cliffordPart,by
    have h : ((l.gates.filterMap cliffordPart).map CGate.native).Pairwise
        (fun a b => Disjoint a.support b.support) := by
      rw [cliffordPart_filter]
      exact l.disjoint.filter _
    have hp := List.pairwise_map.mp h
    exact hp⟩

private def localClock (l : CLayer W) : CLayer W :=
  ⟨l.gates.filter (fun g => !cliffordGate g),l.disjoint.filter _⟩

private theorem cliffClock_ok (l : CLayer W) : GeneralClifford.IsClifford [cliffClock l] := by
  intro t ht g hg
  obtain rfl := List.mem_singleton.mp ht
  obtain ⟨a,_,eq⟩ := List.mem_filterMap.mp hg
  exact (cliffordPart_sound eq).2

private theorem localClock_ok (l : CLayer W) (ok : ∀ g ∈ l.gates, g.NativePhase) :
    (localClock l).Local 2 := by
  intro g hg
  obtain ⟨hm,hc⟩ := List.mem_filter.mp hg
  exact (residual_site (ok g hm) (by simpa using hc)).2

/-- A native/phase circuit can be rearranged into a Clifford/local
presentation with one magic stage per clock. Its action is exactly
unchanged and the new depth is twice the old depth. -/
theorem magic_of_nativePhase (p : CProgram W) (ok : NativePhase p) :
    ∃ q : CProgram W, NativePhase q ∧ MagicLevel q (cdepth p) ∧ cdepth q ≤ 2*cdepth p ∧
      ∀ ψ, crun q ψ = crun p ψ := by
  let m : MagicPresentation W :=
    ⟨p.map (fun l => ([cliffClock l],localClock l)),[],by
      intro s hs
      obtain ⟨l,_,rfl⟩ := List.mem_map.mp hs
      exact cliffClock_ok l,
      by
        intro s hs
        obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hs
        exact localClock_ok l (ok l hl),by simp [GeneralClifford.IsClifford]⟩
  have clock (l : CLayer W) (h : ∀ g ∈ l.gates, g.NativePhase) (ψ : Ket W) :
      crun (ofNative [cliffClock l] ++ [localClock l]) ψ = csweep l.gates ψ := by
    change csweep (l.gates.filter fun g => !cliffordGate g)
      (csweep ((l.gates.filterMap cliffordPart).map CGate.native) ψ) = _
    rw [cliffordPart_filter]
    exact (sweep_partition _ _ l.disjoint h ψ).symm
  have spec (ls : CProgram W) (h : NativePhase ls) :
      let q := ls.flatMap (fun l => ofNative [cliffClock l] ++ [localClock l])
      NativePhase q ∧ cdepth q = 2*cdepth ls ∧ ∀ ψ, crun q ψ = crun ls ψ := by
    induction ls with
    | nil => exact ⟨nativePhase_ofNative [],rfl,fun _ => rfl⟩
    | cons l ls ih =>
      have ht := fun a ha => h a (List.mem_cons_of_mem _ ha)
      obtain ⟨ok,d,a⟩ := ih ht
      have loc : NativePhase [localClock l] := by
        intro t ht g hg
        obtain rfl := List.mem_singleton.mp ht
        exact h l List.mem_cons_self g (List.mem_of_mem_filter hg)
      refine ⟨nativePhase_append (nativePhase_append (nativePhase_ofNative _) loc) ok,?_,?_⟩
      · rw [List.flatMap_cons]
        rw [show ∀ (u v : CProgram W), cdepth (u++v) = cdepth u+cdepth v from fun _ _ => List.length_append]
        change 2+cdepth (List.flatMap (fun l => ofNative [cliffClock l] ++ [localClock l]) ls) =
          2*(ls.length+1)
        rw [d]
        simp only [cdepth]
        omega
      · intro ψ
        rw [List.flatMap_cons,crun_append,clock l (h _ List.mem_cons_self),a]
        rfl
  have e : m.flatten = p.flatMap (fun l => ofNative [cliffClock l] ++ [localClock l]) := by
    simp [m,MagicPresentation.flatten,List.flatMap_map,ofNative]
  obtain ⟨qok,d,a⟩ := spec p ok
  exact ⟨m.flatten,e ▸ qok,⟨m,by simp [m,cdepth],rfl⟩,by rw [e,d],by rwa [e]⟩

def nativeT : CGate W → Bool
  | .native (.T _) => true
  | _ => false

def clockT (l : CLayer W) : Bool := l.gates.any nativeT

/-- Number of physical clocks containing a native T gate. This is a
syntactic T-depth bound even in the presence of explicit phases. -/
def nativeTDepth (p : CProgram W) : ℕ := (p.filter clockT).length

theorem nativeTDepth_le (p : CProgram W) : nativeTDepth p ≤ cdepth p :=
  List.length_filter_le _ _

theorem nativeTDepth_append (p q : CProgram W) :
    nativeTDepth (p++q) = nativeTDepth p+nativeTDepth q := by
  simp [nativeTDepth,List.filter_append]

theorem nativeTDepth_of_clifford (p : Program W) (h : GeneralClifford.IsClifford p) :
    nativeTDepth (ofNative p) = 0 := by
  induction p with
  | nil => rfl
  | cons l p ih =>
    have e : clockT (CLayer.ofNative l) = false := by
      unfold clockT
      apply List.any_eq_false.mpr
      intro g hg
      obtain ⟨g,hm,rfl⟩ := List.mem_map.mp hg
      cases g with
      | T q => exact False.elim (h l List.mem_cons_self _ hm q rfl)
      | _ => change ¬ false = true; decide
    have et := ih (fun l hl => h l (List.mem_cons_of_mem _ hl))
    change (List.filter clockT (CLayer.ofNative l :: ofNative p)).length = 0
    simpa only [nativeTDepth,List.filter_cons,e,Bool.false_eq_true,ite_false] using et

/-- The Clifford separators contain no native T clocks. Only the
local clocks can contribute to native T-depth. -/
theorem nativeTDepth_le_magicLevel (p : CProgram W) (k : ℕ) (h : MagicLevel p k) :
    nativeTDepth p ≤ k := by
  obtain ⟨m,hm,rfl⟩ := h
  have bound (ss : List (Program W × CLayer W))
      (hs : ∀ s ∈ ss, GeneralClifford.IsClifford s.1) :
      nativeTDepth (ss.flatMap (fun s => ofNative s.1 ++ [s.2])) ≤ ss.length := by
    induction ss with
    | nil => exact Nat.le_refl 0
    | cons s ss ih =>
      rw [List.flatMap_cons,nativeTDepth_append,nativeTDepth_append,
        nativeTDepth_of_clifford _ (hs _ List.mem_cons_self),zero_add,List.length_cons]
      have one := nativeTDepth_le [s.2]
      have tail := ih (fun a ha => hs a (List.mem_cons_of_mem _ ha))
      change nativeTDepth [s.2] ≤ 1 at one
      omega
  rw [MagicPresentation.flatten,nativeTDepth_append,nativeTDepth_of_clifford _ m.tailClifford,add_zero]
  exact (bound _ m.clifford).trans hm

/-- In a flattened presentation, a clock with a native T gate must
itself be a local stage. A Clifford separator cannot contribute it. -/
theorem local_of_magicLevel_of_T {p : CProgram W} {k : ℕ} (h : MagicLevel p k)
    {l : CLayer W} (hl : l ∈ p) {i : W} (ht : CGate.native (.T i) ∈ l.gates) :
    l.Local 2 := by
  obtain ⟨m, _, rfl⟩ := h
  have notCliff (r : Program W) (hr : GeneralClifford.IsClifford r)
      (hm : l ∈ ofNative r) : False := by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
    obtain ⟨g, hg, eg⟩ := List.mem_map.mp ht
    exact hr c hc g hg i (CGate.native.inj eg)
  rw [MagicPresentation.flatten, List.mem_append] at hl
  rcases hl with hl | hl
  · obtain ⟨stage, hs, hl⟩ := List.mem_flatMap.mp hl
    rcases List.mem_append.mp hl with hc | hlocal
    · exact (notCliff _ (m.clifford _ hs) hc).elim
    · obtain rfl := List.mem_singleton.mp hlocal
      exact m.localLayer _ hs
  · exact (notCliff _ m.tailClifford hl).elim

/-- Physical clocks can contain disjoint Clifford fanout and a T gate.
Already one such clock fails the literal separated-list predicate. -/
theorem mixed_clock_not_magicLevel :
    ∃ p : CProgram (Fin 4), NativePhase p ∧ cdepth p = 1 ∧ ∀ k, ¬ MagicLevel p k := by
  let f : CGate (Fin 4) := .native (.fanout 0 {1, 2} (by decide))
  let t : CGate (Fin 4) := .native (.T 3)
  let l : CLayer (Fin 4) :=
    ⟨[f, t], by
      have h : Disjoint f.support t.support := by decide
      simpa using h⟩
  refine ⟨[l], ?_, rfl, fun k hk => ?_⟩
  · intro c hc g hg
    obtain rfl := List.mem_singleton.mp hc
    change g ∈ [f, t] at hg
    rcases List.mem_cons.mp hg with rfl | hg
    · trivial
    · obtain rfl := List.mem_singleton.mp hg
      trivial
  · have hh := local_of_magicLevel_of_T hk List.mem_cons_self (i := (3 : Fin 4))
      (show t ∈ l.gates from by simp [l])
    have hf := hh f (show f ∈ l.gates from by simp [l])
    exact (by decide : ¬ f.support.card ≤ 2) hf

/-- A fixed-depth program in the admitted syntax has an ancilla-free
exact implementation and a fixed magic-level presentation. -/
theorem normalize_with_magic [Fintype W] (p : CProgram W) (h : Normalizable p) :
    ∃ (q : CProgram W) (z : ℂ), NativePhase q ∧ ‖z‖ = 1 ∧
      MagicLevel q (replacementDepth*cdepth p) ∧ cdepth q ≤ 2*(replacementDepth*cdepth p) ∧
      nativeTDepth q ≤ replacementDepth*cdepth p ∧
      ∀ ψ, crun q ψ = z • crun p ψ := by
  obtain ⟨v,z,ok,hz,d,e⟩ := normalize_program p h
  obtain ⟨q,qo,hm,qd,eq⟩ := magic_of_nativePhase v ok
  have mag : MagicLevel q (replacementDepth*cdepth p) := by
    obtain ⟨m,hm,eq⟩ := hm
    exact ⟨m,hm.trans d,eq⟩
  exact ⟨q,z,qo,hz,mag,qd.trans (Nat.mul_le_mul_left 2 d),nativeTDepth_le_magicLevel _ _ mag,
    fun ψ => (eq ψ).trans (e ψ)⟩

end
end DepthReduction.Exact.MagicNormalization

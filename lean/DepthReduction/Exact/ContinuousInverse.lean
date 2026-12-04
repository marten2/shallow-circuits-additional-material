module

public import DepthReduction.Exact.ContinuousIsometry
public import DepthReduction.CircuitInverse

/-! # Depth-bounded inverses of native and phase clocks -/

@[expose] public section

namespace DepthReduction.Exact

open Circuit

noncomputable section

variable {W V : Type} [DecidableEq W] [DecidableEq V]

def CGate.PhaseOnly : CGate W → Prop
  | .phase .. => True
  | _ => False

/-- Each clock is either native or a parallel clock of arbitrary
single-wire phase gates. Native gates include fanout. -/
def SeparatedClocks (p : CProgram W) : Prop :=
  ∀ l ∈ p, (∃ q : Layer W, CLayer.ofNative q = l) ∨ ∀ g ∈ l.gates, g.PhaseOnly

theorem separated_ofNative (p : Program W) : SeparatedClocks (ofNative p) := by
  intro l hl
  obtain ⟨q,_,h⟩ := List.mem_map.mp hl
  exact Or.inl ⟨q,h⟩

theorem separated_append {p q : CProgram W} (hp : SeparatedClocks p) (hq : SeparatedClocks q) :
    SeparatedClocks (p++q) := fun l hl => (List.mem_append.mp hl).elim (hp l) (hq l)

theorem separated_nativePhase {p : CProgram W} (hp : SeparatedClocks p) : NativePhase p := by
  intro l hl g hg
  rcases hp l hl with ⟨q,rfl⟩ | h
  · obtain ⟨g,_,rfl⟩ := List.mem_map.mp hg
    trivial
  · have hh := h g hg
    cases g <;> trivial

theorem separated_place (e : W ↪ V) {p : CProgram W} (hp : SeparatedClocks p) :
    SeparatedClocks (cplace e p) := by
  intro l hl
  change l ∈ p.map (CLayer.rename e) at hl
  obtain ⟨l,hl',rfl⟩ := List.mem_map.mp hl
  rcases hp l hl' with ⟨q,rfl⟩ | h
  · left
    refine ⟨q.rename e,?_⟩
    simp only [CLayer.ofNative,CLayer.rename,Circuit.Layer.rename,CLayer.mk.injEq,List.map_map]
    rfl
  · right
    intro g hg
    change g ∈ l.gates.map (CGate.rename e) at hg
    obtain ⟨g,hg',rfl⟩ := List.mem_map.mp hg
    have hh := h g hg'
    cases g <;> exact hh

def CGate.negateAngle (g : CGate W) : CGate W :=
  match g with
  | .phase q θ => .phase q (-θ)
  | _ => g

theorem CGate.negateAngle_support (g : CGate W) : g.negateAngle.support = g.support := by
  cases g <;> rfl

def invertPhaseClock (l : CLayer W) : CLayer W :=
  ⟨l.gates.reverse.map CGate.negateAngle,
    (List.pairwise_reverse.mpr (l.disjoint.imp fun h => h.symm)).map _
      (by intro a b h; simpa only [CGate.negateAngle_support] using h)⟩

/-- Gates in a phase-gradient exterior invert in one clock. -/
def CGate.HadamardOrPhase : CGate W → Prop
  | .native (.H _) | .phase .. => True
  | _ => False

def ShortExterior (p : CProgram W) : Prop :=
  ∀ l ∈ p, ∀ g ∈ l.gates, g.HadamardOrPhase

theorem shortExterior_nativePhase {p : CProgram W} (h : ShortExterior p) : NativePhase p := by
  intro l hl g hg
  have ok := h l hl g hg
  cases g <;> trivial

theorem shortExterior_place (e : W ↪ V) {p : CProgram W} (h : ShortExterior p) :
    ShortExterior (cplace e p) := by
  intro l hl g hg
  obtain ⟨l,hl',rfl⟩ := List.mem_map.mp hl
  obtain ⟨g,hg',rfl⟩ := List.mem_map.mp hg
  have ok := h l hl' g hg'
  cases g with
  | native t => cases t <;> exact ok
  | _ => exact ok

private theorem exterior_gate_cancel (g : CGate W) (h : g.HadamardOrPhase) (ψ : Ket W) :
    g.negateAngle.act (g.act ψ) = ψ := by
  cases g with
  | phase q θ =>
    funext x
    by_cases px : x q
    · simp only [CGate.negateAngle,CGate.act,px,ite_true,← mul_assoc,← Complex.exp_add]
      rw [show Complex.I * ((-θ : ℝ) : ℂ) + Complex.I * (θ : ℂ) = 0 by push_cast; ring]
      simp
    · simp [CGate.negateAngle,CGate.act,px]
  | native g =>
    cases g with
    | H q =>
      change (Gate.H q).act ((Gate.H q).act ψ) = ψ
      funext x
      have eq := congrFun (Slots.H_twice (fun b => ψ (Function.update x q b))) (x q)
      simpa [Gate.act,Function.update_self,Function.update_idem] using eq
    | _ => exact False.elim h
  | «local» | mcx | cnz => exact False.elim h

private theorem exterior_clock_cancel (gs : List (CGate W)) (h : ∀ g ∈ gs, g.HadamardOrPhase)
    (ψ : Ket W) : csweep (gs.reverse.map CGate.negateAngle) (csweep gs ψ) = ψ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons,List.map_append]
    unfold csweep
    rw [List.foldl_append]
    change g.negateAngle.act (csweep (gs.reverse.map CGate.negateAngle) (csweep gs (g.act ψ))) = _
    rw [ih (fun g hg => h g (List.mem_cons_of_mem _ hg)),exterior_gate_cancel g (h g List.mem_cons_self)]

def exteriorInverse (p : CProgram W) : CProgram W := p.reverse.map invertPhaseClock

theorem exteriorInverse_depth (p : CProgram W) : cdepth (exteriorInverse p) = cdepth p := by
  simp only [exteriorInverse,cdepth,List.length_map,List.length_reverse]

theorem exteriorInverse_short {p : CProgram W} (h : ShortExterior p) :
    ShortExterior (exteriorInverse p) := by
  intro l hl g hg
  obtain ⟨l,hl',rfl⟩ := List.mem_map.mp hl
  obtain ⟨g,hg',rfl⟩ := List.mem_map.mp hg
  have ok := h l (List.mem_reverse.mp hl') g (List.mem_reverse.mp hg')
  cases g with
  | native t => cases t <;> exact ok
  | _ => exact ok

theorem exteriorInverse_cancel (p : CProgram W) (h : ShortExterior p) (ψ : Ket W) :
    crun (exteriorInverse p) (crun p ψ) = ψ := by
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih =>
    simp only [exteriorInverse,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,crun_append]
    change csweep (invertPhaseClock l).gates
      (crun (exteriorInverse p) (crun p (csweep l.gates ψ))) = _
    rw [ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    exact exterior_clock_cancel l.gates (h l List.mem_cons_self) ψ

/-- Reverse a clock schedule without serializing its parallel phase
gates. The fourfold factor is the native inversion bound. -/
theorem inverse_separated (p : CProgram W) (ok : SeparatedClocks p) :
    ∃ r : CProgram W, SeparatedClocks r ∧ cdepth r ≤ 4*cdepth p ∧
      ∀ ψ, crun r (crun p ψ) = ψ := by
  induction p with
  | nil => exact ⟨[],by simp [SeparatedClocks],by simp [cdepth],fun _ => rfl⟩
  | cons l p ih =>
    obtain ⟨r,rs,rd,re⟩ := ih (fun q hq => ok q (List.mem_cons_of_mem _ hq))
    rcases ok l List.mem_cons_self with ⟨q,rfl⟩ | hs
    · let i := ofNative (Inverse.program [q])
      refine ⟨r++i,separated_append rs (separated_ofNative _),?_,fun ψ => ?_⟩
      · have d : cdepth i = 4 := by rw [cdepth_ofNative,Inverse.depth_program]; rfl
        simp only [cdepth,List.length_append,List.length_cons] at rd d ⊢
        omega
      · have eq := Inverse.cancel [q] ψ
        rw [crun_append]
        change crun i (crun r (crun p (crun (ofNative [q]) ψ))) = _
        rw [re,crun_ofNative,crun_ofNative]
        exact eq
    · let i : CProgram W := [invertPhaseClock l]
      have si : SeparatedClocks i := by
        intro q hq
        obtain rfl := List.mem_singleton.mp hq
        right
        intro g hg
        obtain ⟨g,hm,rfl⟩ := List.mem_map.mp hg
        have h := hs g (List.mem_reverse.mp hm)
        cases g <;> exact h
      refine ⟨r++i,separated_append rs si,?_,fun ψ => ?_⟩
      · have d : cdepth i = 1 := rfl
        simp only [cdepth,List.length_append,List.length_cons] at rd d ⊢
        omega
      · rw [crun_append]
        change crun i (crun r (crun p (csweep l.gates ψ))) = _
        rw [re]
        apply exterior_clock_cancel l.gates _ ψ
        intro g hg
        have ok := hs g hg
        cases g <;> trivial

end
end DepthReduction.Exact

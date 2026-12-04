module

public import DepthReduction.Exact.FixedArchitecture
public import DepthReduction.Exact.ProgrammableFanout
public import DepthReduction.Exact.FastCollapse

/-! # Joint placement of programmed gates and programmable fanout -/

@[expose] public section

namespace DepthReduction.Exact.Select

open Circuit
open Paper.Composition (Register)

noncomputable section

/-- Apply an operator on every slice of the independent spectator
register. This also specifies the action on entangled kets. -/
def spectatorAction {L S : Type} (f : Ket L → Ket L) (ψ : Ket (L ⊕ S)) : Ket (L ⊕ S) :=
  fun x => f (Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl)

private theorem with_spectator {L S R : Type} [Fintype S] [Fintype R]
    [DecidableEq L] [DecidableEq S] [DecidableEq R]
    (q : Program (L ⊕ R)) (f : Ket L → Ket L) (valid : Ket L → Prop)
    (h : ∀ ψ, valid ψ → run q (cleanInput ψ) = cleanInput (f ψ))
    (ψ : Ket (L ⊕ S)) (hv : ∀ s, valid (Spectator.slice ψ s)) :
    let e := branchWorkLayout L R S
    run ((parallel q ([] : Program S)).map (Layer.rename e.toEmbedding)) (cleanInput ψ) =
      cleanInput (spectatorAction f ψ) := by
  let e := branchWorkLayout L R S
  let χ := relabel e.symm (cleanInput (A := R) ψ)
  have put : relabel e χ = cleanInput (A := R) ψ := by
    funext x
    simp [χ,relabel,Function.comp_def]
  have slots (s : S → Bool) : Spectator.slice χ s = cleanInput (Spectator.slice ψ s) := by
    funext x
    simp only [χ,e,branchWorkLayout,Spectator.slice,cleanInput,relabel,Function.comp_def,
      Equiv.symm_mk,Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr]
    have chart : (fun j : L ⊕ S => Sum.elim x s
        (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr j)) =
        Sum.elim (fun i : L => x (.inl i)) s := by
      funext j
      cases j <;> rfl
    rw [chart]
    by_cases h : ∀ a : R, x (.inr a) = false <;> simp [h]
  change run ((parallel q ([] : Program S)).map (Layer.rename e.toEmbedding)) (cleanInput ψ) = _
  rw [← put,rename_run]
  funext x
  let s := fun j : S => x (.inl (.inr j))
  let y := Sum.elim (fun i : L => x (.inl (.inl i))) (x ∘ Sum.inr)
  have chart : x ∘ e = Sum.elim y s := by
    funext j
    rcases j with (j|j)|j <;> rfl
  have act := congrFun (Spectator.parallel_slice q χ s) y
  rw [slots,h _ (hv s)] at act
  change run (parallel q ([] : Program S)) χ (x ∘ e) = _
  rw [chart]
  by_cases h : ∀ a : R, x (.inr a) = false <;>
    simpa [Spectator.slice,cleanInput,spectatorAction,y,s,Function.comp_def,h] using act

private theorem clean_relabel {L V R : Type} [Fintype R] (e : L ≃ V) (ψ : Ket L) :
    relabel (Equiv.sumCongr e (Equiv.refl R)) (cleanInput ψ) =
      cleanInput (A := R) (relabel e ψ) := rfl

private theorem transport {L V R : Type} [Fintype R] [DecidableEq L] [DecidableEq V] [DecidableEq R]
    (e : L ≃ V) (p : Program (L ⊕ R)) (ψ φ : Ket L)
    (h : run p (cleanInput ψ) = cleanInput φ) :
    run (p.map (Layer.rename (Equiv.sumCongr e (Equiv.refl R)).toEmbedding))
      (cleanInput (relabel e ψ)) = cleanInput (relabel e φ) := by
  rw [← clean_relabel,rename_run,h,clean_relabel]

private theorem clean_swap_work {L A B : Type} [Fintype A] [Fintype B]
    (ψ : Ket L) :
    relabel (Equiv.sumCongr (Equiv.refl L) (Equiv.sumComm A B)) (cleanInput (A := A ⊕ B) ψ) =
      cleanInput (A := B ⊕ A) ψ := by
  funext x
  simp [cleanInput,relabel,Function.comp_def,Sum.forall,and_comm]

private theorem shared_exact_at {L A B : Type} [Fintype A] [Fintype B]
    [DecidableEq L] [DecidableEq A] [DecidableEq B]
    (p : Program (L ⊕ A)) (q : Program (L ⊕ B)) (ψ φ ξ : Ket L)
    (hp : run p (cleanInput ψ) = cleanInput φ) (hq : run q (cleanInput φ) = cleanInput ξ) :
    run (onSharedData p q) (cleanInput ψ) = cleanInput ξ := by
  have extra {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
      (p : Program (L ⊕ A)) (ψ φ : Ket L) (h : run p (cleanInput ψ) = cleanInput φ) :
      run (appendWork (B := B) p) (cleanInput ψ) = cleanInput φ := by
    rw [appendWork,← nested_input (A := A) (B := B) ψ,rename_run,clean_tensor (A := B),
      parallel_run,run_nil,h,← clean_tensor,nested_input]
  rw [onSharedData,run_append,extra p ψ φ hp,← clean_swap_work (A := B) (B := A) φ,
    swapWork,rename_run,extra q φ ξ hq,clean_swap_work]

/-- Exchange the edge-description bank and the local gate-code bank. -/
def programmableLayout (I A : Type) : (I ⊕ A) ⊕ FanoutCode I ≃ FanoutData I ⊕ A :=
  ((Equiv.sumAssoc I A (FanoutCode I)).trans
    (Equiv.sumCongr (Equiv.refl I) (Equiv.sumComm A (FanoutCode I)))).trans
      (Equiv.sumAssoc I (FanoutCode I) A).symm

/-- The fixed sites can carry distinct H, S and T instructions at
each active data wire. The entire edge register is a spectator. -/
def programmableLocalAction {I A : Type} (l : FixedClock (I ⊕ A))
    (ψ : Ket (FanoutData I ⊕ A)) : Ket (FanoutData I ⊕ A) :=
  let e := programmableLayout I A
  relabel e (spectatorAction l.act (relabel e.symm ψ))

/-- Put the programmable edge layer and the fixed-location gate-code
sites on the same logical registers. The phase-one action holds on
every ket supported on valid edge descriptions. -/
theorem programmable_layer :
    ∃ C K : ℕ, ∀ {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
      (l : FixedClock (I ⊕ A)),
      ∃ (R : Register) (q : Program ((FanoutData I ⊕ A) ⊕ R.Wire)),
        depth q ≤ K ∧
        Fintype.card R.Wire ≤ Fintype.card I+C*(Fintype.card I*(Fintype.card I+1))+
          C*(Fintype.card I+Fintype.card A) ∧
        ∀ ψ, (∀ a, FanoutInput (Spectator.slice ψ a)) →
          run q (cleanInput ψ) =
            cleanInput (programmableLocalAction l (spectatorAction fanoutAction ψ)) := by
  obtain ⟨F,fan⟩ := programmable_fanout
  obtain ⟨D,C,loc⟩ := fixed_architecture_ordinary
  refine ⟨max F C,2*(70*Manuscript.depthBound+246)+3+D,fun {I A} _ _ _ _ l => ?_⟩
  obtain ⟨S,s,sd,sw,sa⟩ := fan (I := I)
  obtain ⟨T,t,_,td,tw,ta⟩ := loc [l]
  let e := branchWorkLayout (FanoutData I) S.Wire A
  let f := (parallel s ([] : Program A)).map (Layer.rename e.toEmbedding)
  let g := branchWorkLayout (I ⊕ A) T.Wire (FanoutCode I)
  let V := programmableLayout I A
  let p := (parallel t ([] : Program (FanoutCode I))).map
    (Layer.rename g.toEmbedding)
  let r := p.map (Layer.rename (Equiv.sumCongr V (Equiv.refl T.Wire)).toEmbedding)
  have fd : depth f = depth s := by
    simp [f,depth,show (parallel s ([] : Program A)).length = s.length from
      (parallel_depth s ([] : Program A)).trans (max_eq_left (Nat.zero_le _))]
  have rd : depth r = depth t := by
    simp [r,p,depth,show (parallel t ([] : Program (FanoutCode I))).length = t.length from
      (parallel_depth t ([] : Program (FanoutCode I))).trans (max_eq_left (Nat.zero_le _))]
  refine ⟨S.sum T,onSharedData f r,?_,?_,fun ψ ok => ?_⟩
  · rw [onSharedData_depth,fd,rd]
    exact Nat.add_le_add sd (td.trans_eq (by simp))
  · change Fintype.card (S.Wire ⊕ T.Wire) ≤ _
    simp only [Fintype.card_sum,List.length_singleton,Nat.mul_one] at tw ⊢
    apply Nat.add_le_add
    · exact sw.trans (by gcongr; exact le_max_left _ _)
    · exact tw.trans (by gcongr; exact le_max_right _ _)
  have fa := with_spectator s fanoutAction FanoutInput sa ψ ok
  let φ := spectatorAction fanoutAction ψ
  let η := relabel V.symm φ
  have eq : relabel V η = φ := by
    funext x
    simp [V,η,relabel,Function.comp_def]
  have act (χ : Ket (I ⊕ A)) : run t (cleanInput χ) = cleanInput (l.act χ) := ta χ
  have rt : run r (cleanInput φ) = cleanInput (programmableLocalAction l φ) := by
    have raw := with_spectator t l.act (fun _ => True) (fun χ _ => act χ) η (fun _ => trivial)
    simpa only [r,p,programmableLocalAction,V,η,eq] using
      transport V p η (spectatorAction l.act η) raw
  exact shared_exact_at f r ψ φ _ fa rt

/-- A fixed layout for one layer of coherent descriptions. Spectator
wires can include the other clocks' code registers. -/
structure ProgrammableClock (W : Type) where
  data : Register
  codes : Register
  sites : FixedClock (data.Wire ⊕ codes.Wire)
  layout : FanoutData data.Wire ⊕ codes.Wire ≃ W

def ProgrammableClock.act {W : Type} (l : ProgrammableClock W) (ψ : Ket W) : Ket W :=
  relabel l.layout (programmableLocalAction l.sites
    (spectatorAction fanoutAction (relabel l.layout.symm ψ)))

def ProgrammableClock.valid {W : Type} (l : ProgrammableClock W) (ψ : Ket W) : Prop :=
  ∀ a, FanoutInput (Spectator.slice (relabel l.layout.symm ψ) a)

def programmableScheduleAction {W : Type} (ls : List (ProgrammableClock W)) (ψ : Ket W) : Ket W :=
  ls.foldl (fun ψ l => l.act ψ) ψ

def ProgrammableScheduleInput {W : Type} : List (ProgrammableClock W) → Ket W → Prop
  | [], _ => True
  | l :: ls, ψ => l.valid ψ ∧ ProgrammableScheduleInput ls (l.act ψ)

private theorem place_programmable {W : Type} [Fintype W] [DecidableEq W] (l : ProgrammableClock W)
    (C K : ℕ) (H : ∀ {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
      (l : FixedClock (I ⊕ A)),
      ∃ (R : Register) (q : Program ((FanoutData I ⊕ A) ⊕ R.Wire)),
        depth q ≤ K ∧
        Fintype.card R.Wire ≤ Fintype.card I+C*(Fintype.card I*(Fintype.card I+1))+
          C*(Fintype.card I+Fintype.card A) ∧
        ∀ ψ, (∀ a, FanoutInput (Spectator.slice ψ a)) →
          run q (cleanInput ψ) =
            cleanInput (programmableLocalAction l (spectatorAction fanoutAction ψ))) :
    ∃ (R : Register) (p : Program (W ⊕ R.Wire)),
      depth p ≤ K ∧ Fintype.card R.Wire ≤
        Fintype.card W+C*(Fintype.card W*(Fintype.card W+1))+C*Fintype.card W ∧
      ∀ ψ, l.valid ψ → run p (cleanInput ψ) = cleanInput (l.act ψ) := by
  obtain ⟨R,p,pd,pw,pa⟩ := H l.sites
  let e := Equiv.sumCongr l.layout (Equiv.refl R.Wire)
  refine ⟨R,p.map (Layer.rename e.toEmbedding),(List.length_map _).le.trans pd,?_,fun ψ ok => ?_⟩
  · have card := Fintype.card_congr l.layout
    simp only [Fintype.card_sum] at card
    have data : Fintype.card l.data.Wire ≤ Fintype.card W := by omega
    have sites : Fintype.card l.data.Wire+Fintype.card l.codes.Wire ≤ Fintype.card W := by omega
    exact pw.trans (by gcongr)
  · have eq : relabel l.layout (relabel l.layout.symm ψ) = ψ := by
      funext x
      simp [relabel,Function.comp_def]
    have h := transport l.layout p _ _ (pa (relabel l.layout.symm ψ) ok)
    change run (p.map (Layer.rename e.toEmbedding)) (cleanInput (relabel l.layout (relabel l.layout.symm ψ))) =
      cleanInput (l.act ψ) at h
    simpa only [eq] using h

/-- A tape of physically supplied descriptions executes coherently,
with the legality predicate stated on the reachable program slices. -/
theorem programmable_schedule :
    ∃ C K : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (ls : List (ProgrammableClock W)),
      let n := Fintype.card W
      ∃ (R : Register) (p : Program (W ⊕ R.Wire)),
        depth p ≤ K*ls.length ∧ Fintype.card R.Wire ≤ ls.length*(n+C*(n*(n+1))+C*n) ∧
        ∀ ψ, ProgrammableScheduleInput ls ψ →
          run p (cleanInput ψ) = cleanInput (programmableScheduleAction ls ψ) := by
  obtain ⟨C,K,H⟩ := programmable_layer
  refine ⟨C,K,fun {W} _ _ ls => ?_⟩
  induction ls with
  | nil => exact ⟨⟨Empty,inferInstance,inferInstance⟩,[],Nat.zero_le _,by simp,fun _ _ => rfl⟩
  | cons l ls ih =>
    obtain ⟨A,p,pd,pw,pa⟩ := place_programmable l C K H
    obtain ⟨B,q,qd,qw,qa⟩ := ih
    refine ⟨A.sum B,onSharedData p q,?_,?_,fun ψ h => ?_⟩
    · rw [onSharedData_depth,List.length_cons,Nat.mul_succ]
      exact (Nat.add_le_add pd qd).trans_eq (Nat.add_comm ..)
    · change Fintype.card (A.Wire ⊕ B.Wire) ≤ _
      rw [Fintype.card_sum,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add pw qw).trans_eq (Nat.add_comm ..)
    · obtain ⟨ok,tail⟩ := h
      exact shared_exact_at p q ψ (l.act ψ) _ (pa ψ ok) (qa _ tail)

open AbsoluteCollapse in
/-- A constant number of supplied programmable clocks compiles to the
144-clock native endpoint. The entire program register is retained,
and the one compression phase is common across its valid words. -/
theorem programmable_schedule_144 (D : ℕ) :
    ∃ C E : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (ls : List (ProgrammableClock W)),
      ls.length ≤ D →
      ∃ (R : Register) (p : Program (W ⊕ R.Wire)) (z : ℂ), ‖z‖ = 1 ∧ depth p ≤ 144 ∧
        Fintype.card (W ⊕ R.Wire) ≤ C*(Fintype.card W+4)^E ∧
        ∀ ψ, ProgrammableScheduleInput ls ψ →
          run p (cleanInput ψ) = z • cleanInput (programmableScheduleAction ls ψ) := by
  obtain ⟨A,K,build⟩ := programmable_schedule
  obtain ⟨P,Q,fast⟩ := FastCollapse.compile_middle Manuscript.DepthCompiler.direct144 (K*D)
  let w (n : ℕ) := n+D*(n+A*(n*(n+1))+A*n)
  have poly : PolynomialWidth w := by unfold w; crt_poly
  have ppoly : PolynomialWidth (fun n => P*(n+4)^Q) := ⟨P,Q,fun _ => le_rfl⟩
  obtain ⟨C,E,cap⟩ := ppoly.comp poly
  refine ⟨C,E,fun {W} _ _ ls len => ?_⟩
  obtain ⟨R,p,pd,pw,pa⟩ := build ls
  obtain ⟨T,q,⟨z,hz,qa⟩,qd,qw⟩ := fast p (pd.trans (Nat.mul_le_mul_left _ len))
  let e := Equiv.sumAssoc W R.Wire T.Wire
  refine ⟨R.sum T,q.map (Layer.rename e.toEmbedding),z,hz,(List.length_map _).le.trans qd,?_,fun ψ h => ?_⟩
  · change Fintype.card (W ⊕ (R.Wire ⊕ T.Wire)) ≤ _
    rw [← Fintype.card_congr e]
    have size : Fintype.card (W ⊕ R.Wire) ≤ w (Fintype.card W) := by
      rw [Fintype.card_sum]
      exact Nat.add_le_add_left (pw.trans (Nat.mul_le_mul_right _ len)) _
    exact qw.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right size 4) _)).trans (cap _))
  · rw [← nested_input (A := R.Wire) (B := T.Wire) ψ,rename_run,qa,pa ψ h]
    change z • relabel e (cleanInput (cleanInput (programmableScheduleAction ls ψ))) = _
    rw [nested_input]

end
end DepthReduction.Exact.Select

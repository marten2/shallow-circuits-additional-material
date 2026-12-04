module

public import DepthReduction.Exact.SelectTDepth
public import DepthReduction.Exact.LocalSynthesis

/-! # Phase-one control of a continuous phase clock -/

@[expose] public section

namespace DepthReduction.Exact.Select

open Circuit SmallRegister
open SmallRegister.GuardedNative (Bit)

noncomputable section

def angleValue {W : Type} [Fintype W] (θ : W → ℝ) (x : W → Bool) : ℝ :=
  ∑ i, if x i then θ i else 0

def phaseClock {W : Type} [Fintype W] [DecidableEq W] (θ : W → ℝ) : CLayer W :=
  ⟨Finset.univ.toList.map (fun i => .phase i (θ i)),by
    apply List.Pairwise.map _ _ (Finset.nodup_toList _)
    intro a b h
    simpa [CGate.support,Finset.disjoint_singleton] using h⟩

theorem phaseClock_action {W : Type} [Fintype W] [DecidableEq W]
    (θ : W → ℝ) (ψ : Ket W) (x : W → Bool) :
    crun [phaseClock θ] ψ x = Complex.exp (Complex.I*(angleValue θ x : ℂ))*ψ x := by
  have list (is : List W) (φ : Ket W) : csweep (is.map fun i => .phase i (θ i)) φ x =
      Complex.exp (Complex.I*((is.map fun i => if x i then θ i else 0).sum : ℝ))*φ x := by
    induction is generalizing φ with
    | nil => simp [csweep]
    | cons i is ih =>
      change csweep _ ((CGate.phase i (θ i)).act φ) x = _
      rw [ih]
      simp only [List.map_cons,List.sum_cons,Complex.ofReal_add,mul_add,Complex.exp_add,CGate.act]
      cases x i <;> simp; ring
  change csweep (Finset.univ.toList.map (fun i => CGate.phase i (θ i))) ψ x = _
  rw [list]
  simp [angleValue,Finset.sum_map_toList]

def flagBroadcast {W : Type} [Fintype W] [DecidableEq W] : Gate (W ⊕ Bit) :=
  .fanout (.inr 0) (Finset.univ.map Function.Embedding.inl) (by simp)

private def guardMove {W : Type} (x : W ⊕ Bit → Bool) : W ⊕ Bit → Bool :=
  Sum.elim (fun i => xor (x (.inl i)) (x (.inr 0))) (x ∘ Sum.inr)

private theorem flagBroadcast_action {W : Type} [Fintype W] [DecidableEq W]
    (ψ : Ket (W ⊕ Bit)) : flagBroadcast.act ψ = ψ ∘ guardMove := by
  funext y
  apply congrArg ψ
  funext i
  rcases i with i|i
  · simp [flipTargets,guardMove]
  · simp [flipTargets,guardMove]

private theorem guardMove_twice {W : Type} (x : W ⊕ Bit → Bool) :
    guardMove (guardMove x) = x := by
  funext i
  rcases i with i|i
  · change xor (xor (x (.inl i)) (x (.inr 0))) (x (.inr 0)) = _
    cases x (.inl i) <;> cases x (.inr 0) <;> rfl
  · rfl

def halfPre {W : Type} [Fintype W] (θ : W → ℝ) : W ⊕ Bit → ℝ :=
  Sum.elim (fun i => θ i/2) (fun _ => ∑ i, θ i/2)

def halfPost {W : Type} (θ : W → ℝ) : W ⊕ Bit → ℝ :=
  Sum.elim (fun i => -θ i/2) (fun _ => 0)

private theorem half_controlled_angle {W : Type} [Fintype W] (θ : W → ℝ) (x : W ⊕ Bit → Bool) :
    angleValue (halfPre θ) x + angleValue (halfPost θ) (guardMove x) =
      if x (.inr 0) then angleValue θ (x ∘ Sum.inl) else 0 := by
  unfold angleValue
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fin.sum_univ_one,Fin.sum_univ_one]
  simp only [halfPre,halfPost,Sum.elim_inl,Sum.elim_inr,guardMove,Function.comp_apply]
  by_cases h : x (.inr 0) = true
  · simp only [h,ite_true,Bool.xor_true,add_zero]
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : x (.inl i) = true
    · simp [hi]
    · simp [Bool.eq_false_of_not_eq_true hi]; ring
  · simp only [Bool.eq_false_of_not_eq_true h,Bool.false_eq_true,ite_false,Bool.xor_false,add_zero]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero (fun i _ => by split <;> ring)

/-- Control a full continuous phase clock in four clocks with no new
work. The flag phase carries the sum of the half-angles. -/
def controlledPhaseClock {W : Type} [Fintype W] [DecidableEq W] (θ : W → ℝ) : CProgram (W ⊕ Bit) :=
  [phaseClock (halfPre θ)] ++ ofNative (serial [flagBroadcast]) ++
    [phaseClock (halfPost θ)] ++ ofNative (serial [flagBroadcast])

theorem controlledPhaseClock_resources {W : Type} [Fintype W] [DecidableEq W] (θ : W → ℝ) :
    NativePhase (controlledPhaseClock θ) ∧ cdepth (controlledPhaseClock θ) = 4 := by
  have ph (θ' : W ⊕ Bit → ℝ) : NativePhase [phaseClock θ'] := by
    intro l hl g hg
    obtain rfl := List.mem_singleton.mp hl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    trivial
  exact ⟨nativePhase_append (nativePhase_append (nativePhase_append (ph _) (nativePhase_ofNative _))
    (ph _)) (nativePhase_ofNative _),rfl⟩

theorem controlledPhaseClock_action {W : Type} [Fintype W] [DecidableEq W] (θ : W → ℝ)
    (ψ : Ket (W ⊕ Bit)) :
    crun (controlledPhaseClock θ) ψ = ControlledPauliBlock.controlledMap (crunLinear [phaseClock θ]) ψ := by
  unfold controlledPhaseClock
  rw [crun_append,crun_append,crun_append,crun_ofNative,crun_ofNative,run_serial,run_serial]
  simp only [sweep_cons,sweep_nil,flagBroadcast_action]
  funext x
  change crun [phaseClock (halfPost θ)] (crun [phaseClock (halfPre θ)] ψ ∘ guardMove) (guardMove x) = _
  simp only [phaseClock_action,Function.comp_apply,guardMove_twice]
  rw [← mul_assoc,← Complex.exp_add,← mul_add,← Complex.ofReal_add,add_comm _ (angleValue (halfPre θ) x),
    half_controlled_angle]
  change _ = if x (.inr 0) then crunLinear [phaseClock θ] (Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl) else ψ x
  have chart : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
    funext i
    cases i <;> rfl
  by_cases h : x (.inr 0) = true
  · simp [h,crunLinear_apply,phaseClock_action,Spectator.slice,chart,angleValue]
  · simp [h]

private def nativePart {W : Type} [DecidableEq W] : CGate W → Option (Gate W)
  | .native g => some g
  | _ => none

private theorem part_filter {W : Type} [DecidableEq W] (gs : List (CGate W)) :
    (gs.filterMap nativePart).map CGate.native = gs.filter (fun g => (nativePart g).isSome) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.filterMap_cons,List.filter_cons]
    cases g <;> simp only [nativePart,Option.isSome,Bool.false_eq_true,ite_true,ite_false,List.map_cons,ih]

private def nativeSubclock {W : Type} [DecidableEq W] (l : CLayer W) : Layer W :=
  ⟨l.gates.filterMap nativePart,by
    have h := l.disjoint.filter (fun g => (nativePart g).isSome)
    rw [← part_filter,List.pairwise_map] at h
    exact h⟩

private def angleAt {W : Type} [DecidableEq W] (i : W) : CGate W → ℝ
  | .phase q θ => if i = q then θ else 0
  | _ => 0

private def angles {W : Type} [DecidableEq W] (ls : List (CGate W)) (i : W) : ℝ :=
  (ls.map (angleAt i)).sum

private theorem angleValue_add {W : Type} [Fintype W] (θ η : W → ℝ) (x : W → Bool) :
    angleValue (θ+η) x = angleValue θ x + angleValue η x := by
  unfold angleValue
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases x i <;> simp

private theorem remaining_phases {W : Type} [Fintype W] [DecidableEq W]
    (ls : List (CGate W)) (ok : ∀ g ∈ ls, g.NativePhase)
    (no : ∀ g ∈ ls, nativePart g = none) (ψ : Ket W) (x : W → Bool) :
    csweep ls ψ x = Complex.exp (Complex.I*(angleValue (angles ls) x : ℂ))*ψ x := by
  induction ls generalizing ψ with
  | nil => simp [angleValue,angles,csweep]
  | cons g ls ih =>
    have hg := ok g List.mem_cons_self
    have hn := no g List.mem_cons_self
    have tail (φ : Ket W) := ih (fun g h => ok g (List.mem_cons_of_mem _ h))
      (fun g h => no g (List.mem_cons_of_mem _ h)) φ
    cases g with
    | native g => simp [nativePart] at hn
    | phase q θ =>
      change csweep ls ((CGate.phase q θ).act ψ) x = _
      rw [tail,show angles (.phase q θ :: ls) = (fun i => angleAt i (.phase q θ)) + angles ls from rfl,angleValue_add]
      have part : angleValue (fun i => angleAt i (.phase q θ)) x = if x q then θ else 0 := by
        unfold angleValue
        rw [Finset.sum_eq_single q]
        · simp [angleAt]
        · intro i _ hi
          simp [angleAt,hi]
        · simp
      rw [part]
      simp only [CGate.act,Complex.ofReal_add,mul_add,Complex.exp_add]
      by_cases h : x q = true <;> simp [h]; ring
    | «local» | mcx | cnz => exact False.elim hg

private theorem split_clock {W : Type} [Fintype W] [DecidableEq W]
    (l : CLayer W) (ok : ∀ g ∈ l.gates, g.NativePhase) :
    ∃ θ : W → ℝ, ∀ ψ, crun [l] ψ =
      crun [phaseClock θ] (run [nativeSubclock l] ψ) := by
  let ls := l.gates.filter (fun g => !(nativePart g).isSome)
  refine ⟨angles ls,fun ψ => ?_⟩
  have norm : ∀ g ∈ ls, g.NativePhase := fun g h => ok g (List.mem_of_mem_filter h)
  have no : ∀ g ∈ ls, nativePart g = none := by
    intro g hg
    have q := (List.mem_filter.mp hg).2
    cases h : nativePart g <;> simp_all
  change csweep l.gates ψ = _
  rw [LocalParallel.sweep_partition _ (fun g => (nativePart g).isSome) l.disjoint ok]
  funext x
  rw [remaining_phases ls norm no,phaseClock_action,← part_filter]
  change _ * crun (ofNative [nativeSubclock l]) ψ x = _
  rw [crun_ofNative]

theorem cserial_exact_at {W A B : Type} [Fintype W] [Fintype A] [Fintype B]
    [DecidableEq W] [DecidableEq A] [DecidableEq B]
    (p : CProgram (W ⊕ A)) (q : CProgram (W ⊕ B)) (hp : NativePhase p) (hq : NativePhase q)
    (ψ φ ξ : Ket W) (ap : crun p (cleanInput ψ) = cleanInput φ)
    (aq : crun q (cleanInput φ) = cleanInput ξ) :
    crun (cserial p q) (cleanInput ψ) = cleanInput ξ := by
  let E := Equiv.sumAssoc W A B
  let S := PhysicalBlocks.secondLayout W A B
  have swap (χ : Ket W) : relabel S (cleanInput (A := A) (cleanInput (A := B) χ)) =
      cleanInput (A := B) (cleanInput (A := A) χ) := by
    funext x
    change (if ∀ a : A, x (.inl (.inr a)) = false then
      (if ∀ b : B, x (.inr b) = false then χ (fun w => x (.inl (.inl w))) else 0) else 0) =
      (if ∀ b : B, x (.inr b) = false then
      (if ∀ a : A, x (.inl (.inr a)) = false then χ (fun w => x (.inl (.inl w))) else 0) else 0)
    split_ifs <;> rfl
  unfold cserial
  rw [← nested_input ψ,crun_place_equiv _ _
    (nativePhase_append (nativePhase_place _ hp) (nativePhase_place _ hq)),crun_append,crun_idle_clean _ hp,ap]
  rw [← swap,← cplace_comp,crun_place_equiv _ _ (nativePhase_place _ hq),crun_idle_clean _ hq,aq,swap,nested_input]

/-- A guarded native/phase clock. The phase part is controlled by the
exact four-clock diagonal circuit and the native part by the existing
parallel gate-control compiler. -/
theorem controlled_nativePhase_clock :
    ∃ C K : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (l : CLayer W),
      (∀ g ∈ l.gates, g.NativePhase) →
      ∃ (R : Paper.Composition.Register) (q : CProgram ((W ⊕ Bit) ⊕ R.Wire)),
        NativePhase q ∧ cdepth q ≤ K ∧
        Fintype.card R.Wire ≤ Fintype.card W*(Fintype.card W*C+2) ∧
        ∀ ψ, crun q (cleanInput ψ) =
          cleanInput (ControlledPauliBlock.controlledMap (crunLinear [l]) ψ) := by
  obtain ⟨C,build⟩ := NSYReplacement.compile_exact_native_program
  let K := max 36 (max (2*toffoliDepth+1) (70*Manuscript.depthBound+246)) + 6
  refine ⟨C,K,fun {W} _ _ l ok => ?_⟩
  let p := [nativeSubclock l]
  obtain ⟨R,a,da,wa,ha⟩ := build p
  obtain ⟨θ,split⟩ := split_clock l ok
  let b := controlledPhaseClock θ
  have bo := (controlledPhaseClock_resources θ).1
  let q := ofNative a ++ cplace Function.Embedding.inl b
  refine ⟨R,q,nativePhase_append (nativePhase_ofNative a) (nativePhase_place _ bo),?_,?_,fun ψ => ?_⟩
  · have db := (controlledPhaseClock_resources θ).2
    have len : cdepth q = depth a+cdepth b := by
      unfold q
      rw [show cdepth (_ ++ _) = cdepth (ofNative a)+cdepth (cplace Function.Embedding.inl b) from List.length_append,
        cdepth_ofNative,cplace_depth]
    rw [len,show cdepth b = 4 from db]
    have single : depth p = 1 := rfl
    rw [single,one_mul] at da
    dsimp [K]
    omega
  · have single : depth p = 1 := rfl
    exact wa.trans (Nat.mul_le_mul_right _ (by simpa only [single,one_mul] using
      CatalyticQFT.native_gate_count_le_depth_width p))
  · have op : (crunLinear [phaseClock θ]).comp (linearRun p) = crunLinear [l] := by
      apply LinearMap.ext
      intro v
      simpa only [LinearMap.comp_apply,linearRun_apply,crunLinear_apply,p] using (split v).symm
    rw [show q = _ from rfl,crun_append,crun_ofNative,ha,crun_idle_clean b bo,controlledPhaseClock_action,
      GuardedNative.controlled_map_comp,op]

/-- Phase-exact control of a native/phase program, with one cleaned work
bank per layer. -/
theorem controlled_nativePhase_program :
    ∃ C K : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (p : CProgram W), NativePhase p →
      ∃ (R : Paper.Composition.Register) (q : CProgram ((W ⊕ Bit) ⊕ R.Wire)),
        NativePhase q ∧ cdepth q ≤ cdepth p*K ∧
        Fintype.card R.Wire ≤ cdepth p*Fintype.card W*(Fintype.card W*C+2) ∧
        ∀ ψ, crun q (cleanInput ψ) =
          cleanInput (ControlledPauliBlock.controlledMap (crunLinear p) ψ) := by
  obtain ⟨C,K,build⟩ := controlled_nativePhase_clock
  refine ⟨C,K,fun {W} _ _ p ok => ?_⟩
  induction p with
  | nil =>
    let R : Paper.Composition.Register := ⟨Empty,inferInstance,inferInstance⟩
    refine ⟨R,[],nativePhase_ofNative [],by simp [cdepth],by simp [R,cdepth],fun ψ => ?_⟩
    change cleanInput (A := R.Wire) ψ = cleanInput (ControlledPauliBlock.controlledMap LinearMap.id ψ)
    congr 1
    funext x
    have word : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext i; cases i <;> rfl
    simp [ControlledPauliBlock.controlledMap,Spectator.slice]
  | cons l p ih =>
    obtain ⟨A,a,oa,da,wa,aa⟩ := build l (ok l List.mem_cons_self)
    obtain ⟨B,b,ob,db,wb,ab⟩ := ih (fun t ht => ok t (List.mem_cons_of_mem _ ht))
    refine ⟨A.sum B,cserial a b,cserial_supported a b oa ob,?_,?_,fun ψ => ?_⟩
    · rw [cserial_depth]
      change cdepth a+cdepth b ≤ (cdepth p+1)*K
      rw [Nat.add_mul,one_mul,Nat.add_comm]
      omega
    · change Fintype.card (A.Wire ⊕ B.Wire) ≤ _
      rw [Fintype.card_sum]
      change _ ≤ (cdepth p+1)*Fintype.card W*(Fintype.card W*C+2)
      rw [Nat.add_mul,one_mul,Nat.add_mul]
      omega
    · rw [cserial_exact_at _ _ oa ob _ _ _ (aa ψ) (ab _),GuardedNative.controlled_map_comp]
      have op : (crunLinear p).comp (crunLinear [l]) = crunLinear (l::p) := rfl
      rw [op]

end

end DepthReduction.Exact.Select

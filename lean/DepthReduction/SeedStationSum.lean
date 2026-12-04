module

public import DepthReduction.SeedFourierReadout
public import DepthReduction.SeedStationPorts

/-! # Surviving station coordinates of the physical seed Fourier sum -/

@[expose] public section
namespace DepthReduction.Seed.Native.Spatial
open Circuit Bank Circuit.CutKernel NativeBank Slots

private noncomputable def joinBits {I C : Type} (e : I ↪ C) (a : Bits I) (b : Bits (Outside e)) : Bits C :=
  Sum.elim a b ∘ (complete e).symm

private theorem join_at {I C : Type} (e : I ↪ C) (a b) (q : I ⊕ Outside e) :
    joinBits e a b (complete e q) = Sum.elim a b q := by simp [joinBits]

private noncomputable def splitBits {I C : Type} (e : I ↪ C) : (Bits I × Bits (Outside e)) ≃ Bits C where
  toFun z := joinBits e z.1 z.2
  invFun x := (x ∘ e,fun q => x q.val)
  left_inv z := Prod.ext (funext fun i => join_at e z.1 z.2 (.inl i)) (funext fun i => join_at e z.1 z.2 (.inr i))
  right_inv x := by
    funext w; obtain ⟨q,rfl⟩ := (complete e).surjective w
    change joinBits e (x ∘ e) (fun i => x i.val) (complete e q) = _
    rw [join_at]; cases q <;> rfl

/-- Summing a row of parallel Hadamards fixes every spectator coordinate
through its Kronecker delta. The input function can depend on every wire. -/
private theorem sum_partial_H {I C : Type} [Fintype I] [Fintype C] [DecidableEq C] [DecidableEq I]
    (e : I ↪ C) (S : Finset C) (rangeH : ∀ w, w ∈ S ↔ w ∈ Set.range e)
    (F : Ket C) (y : Bits C) :
    (∑ x, F x * ∏ w, element S x y w) =
      ∑ a : Bits I, F (overwrite e y a) * (∏ i, scale * Slots.phase (a i && y (e i))) := by
  classical
  have matrix (a : Bits I) (b : Bits (Outside e)) :
      (∏ w, element S (joinBits e a b) y w) =
        (∏ i, scale * Slots.phase (a i && y (e i))) * (if (fun j : Outside e => y j.val) = b then 1 else 0) := by
    rw [←(complete e).prod_comp (element S (joinBits e a b) y),Fintype.prod_sum_type]
    have act (i : I) : element S (joinBits e a b) y (complete e (.inl i)) =
        scale * Slots.phase (a i && y (e i)) := by
      have hx := join_at e a b (.inl i)
      exact (ite_eq_left ((rangeH (e i)).2 ⟨i,rfl⟩)).trans (by rw [hx]; rfl)
    have idle (i : Outside e) : element S (joinBits e a b) y (complete e (.inr i)) =
        if y i.val = b i then 1 else 0 := by
      have hx := join_at e a b (.inr i)
      exact (ite_eq_right (fun h => i.2 ((rangeH i.val).1 h))).trans (by rw [hx]; rfl)
    simp only [act,idle,Finset.prod_ite_zero,Finset.mem_univ,true_implies,Finset.prod_const_one,funext_iff]
  rw [← Equiv.sum_comp (splitBits e),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a _
  change (∑ b, F (joinBits e a b) * ∏ w, element S (joinBits e a b) y w) = _
  simp only [matrix,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rfl

variable (p : Program (Fin n))

def coreBell (q : Fin n) : Bool → Bool → Bool → CoreStage n
  | false,true,false => .inl (.inr q)
  | false,true,true => .inr (.inr (.inl q))
  | false,false,r => .inr (.inl (q,.inl (.inl (rail r))))
  | true,true,r => .inr (.inl (q,.inl (.inr (rail r))))
  | true,false,r => .inr (.inl (q,.inr (.inl (rail r))))

private theorem core_bell (q : Fin n) (u s r : Bool) : coreStage (coreBell q u s r) = bell q u s r := by
  cases u <;> cases s <;> cases r <;> rfl

def coreEndpoint (s : Bool) (g : GraphPair p) : Core n p.length :=
  .inr (g.1.val.1,coreBell g.1.val.2 g.2.1 s g.2.2)

private theorem core_endpoint (s : Bool) (g : GraphPair p) :
    corePort (coreEndpoint p s g) = Sum.inr (stationPort p s g) := by
  simp [corePort,coreEndpoint,stationPort,core_bell]

def stationIndices : GraphPair p ⊕ GraphPair p ↪ Core n p.length where
  toFun := Sum.elim (coreEndpoint p true) (coreEndpoint p false)
  inj' := by
    intro a b h; apply (graphPorts p).injective
    have ev := congrArg corePort h
    cases a <;> cases b <;> simp only [Sum.elim_inl,Sum.elim_inr,core_endpoint,Sum.inr.injEq] at ev <;> exact ev

noncomputable def hCore : Finset (Core n p.length) :=
  Finset.univ.filter (fun w => corePort w ∈ crossed (transition p) (p.length+1))

private theorem core_on (g : GraphPair p) (s : Bool) : coreEndpoint p s g ∈ hCore p := by
  have hit := (transition_at p g.1.val.1.val (.inr (stationPort p s g))).2 (by rw [physicalCut_station]; simp)
  have lim := g.1.val.1.isLt
  simp only [hCore,Finset.mem_filter,Finset.mem_univ,true_and,core_endpoint,crossed,hit]
  simp

private theorem core_hits_bell (j : Fin p.length) (q : Fin n) (u s r : Bool)
    (hit : (Sum.inr (j,coreBell q u s r) : Core n p.length) ∈ hCore p) :
    (Sum.inr (j,coreBell q u s r) : Core n p.length) ∈ Set.range (stationIndices p) := by
  have name : unname _ (.inl (j,bell q u s r)) = some (.bell j.val q u s r) := by
    cases u <;> cases s <;> cases r <;> rfl
  have rot : (ofPhysical (p.get j)).rotation q ≠ .identity := by
    by_contra eq
    change (ofPhysical p[j.val]).rotation q = .identity at eq
    simp [hCore,corePort,core_bell,crossed,transition,name,rotates,eq] at hit
  let g : GraphPair p := (⟨(j,q),rot⟩,u,r)
  cases s
  · exact ⟨.inr g,rfl⟩
  · exact ⟨.inl g,rfl⟩

theorem hCore_range (w : Core n p.length) : w ∈ hCore p ↔ w ∈ Set.range (stationIndices p) := by
  constructor
  · intro hit
    rcases w with q|⟨j,(a| (⟨q,rr⟩ | (q | c)))⟩
    · simp [hCore,crossed,transition,corePort] at hit
    · rcases a with q|q
      · simp [hCore,crossed,transition,corePort,coreStage,unname] at hit
      · exact core_hits_bell p j q false true false hit
    · rcases rr with (b|b)|(b|b)
      · fin_cases b <;> first | exact core_hits_bell p j q false false false hit | exact core_hits_bell p j q false false true hit
      · fin_cases b <;> first | exact core_hits_bell p j q true true false hit | exact core_hits_bell p j q true true true hit
      · fin_cases b <;> first | exact core_hits_bell p j q true false false hit | exact core_hits_bell p j q true false true hit
      · simp [hCore,crossed,transition,corePort,coreStage,unname] at hit
    · exact core_hits_bell p j q false true true hit
    · simp [hCore,crossed,transition,corePort,coreStage,unname] at hit
  · rintro ⟨g|g,rfl⟩ <;> exact core_on p g _

private theorem core_entries_eq (c y) :
    coreEntries p c y = ∏ w : Core n p.length, element (hCore p) c (y ∘ corePort) w := by
  unfold coreEntries; apply Finset.prod_congr rfl; intro w _
  simp [hCore,element,base]

private theorem set_core (a b) (y) :
    overwrite (stationIndices p) (y ∘ corePort) (Sum.elim a b) =
      setStations p y a b ∘ corePort := by
  funext w
  by_cases hit : w ∈ Set.range (stationIndices p)
  · obtain ⟨g|g,rfl⟩ := hit
    · rw [overwrite_at]; change a g = setStations p y a b (corePort (coreEndpoint p true g))
      rw [core_endpoint]; exact (setStations_at p y a b true g).symm
    · rw [overwrite_at]; change b g = setStations p y a b (corePort (coreEndpoint p false g))
      rw [core_endpoint]; exact (setStations_at p y a b false g).symm
  · rw [overwrite_else _ _ _ _ hit]
    rcases w with q|⟨j,r⟩
    · rfl
    · change _ = overwrite (graphPorts p) _ _ (.inl (j,coreStage r))
      rw [overwrite_else]
      · rfl
      · rintro ⟨g,hg⟩; apply hit; refine ⟨g,?_⟩
        have inj : Function.Injective (@corePort n p.length) := by
          intro u v h
          have eq : (splitRegister n p.length) (.inl u) = (splitRegister n p.length) (.inl v) := h
          exact Sum.inl.inj ((splitRegister n p.length).injective eq)
        apply inj
        cases g <;> simpa only [stationIndices,Function.Embedding.coeFn_mk,Sum.elim_inl,Sum.elim_inr,core_endpoint] using! congrArg (Sum.inr (α := Fin n)) hg

/-- A full sum over the core register leaves exactly the two arrays of
station endpoints, with the same normalization as the physical H gates. -/
theorem sum_core_entries (F : Ket (Core n p.length)) (y) :
    (∑ c, F c * coreEntries p c y) =
      ∑ a : GraphPair p → Bool, ∑ b : GraphPair p → Bool,
        F (setStations p y a b ∘ corePort) * stationWeight p y a b := by
  classical
  simp only [core_entries_eq]
  rw [sum_partial_H (stationIndices p) (hCore p) (hCore_range p)]
  let e := Equiv.sumArrowEquivProdArrow (GraphPair p) (GraphPair p) Bool
  rw [← e.symm.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  change F (overwrite _ _ (Sum.elim a b)) * _ = _
  rw [set_core]
  congr 1
  rw [Fintype.prod_sum_type]
  simp [stationIndices,core_endpoint,stationWeight,chi,stationBits,Finset.prod_mul_distrib,e]



private theorem ownWrites (y : Bits (Physical n p.length)) :
    withWrites p (base p (y ∘ corePort)) (extendWrites (written p y)) (terminalBits p y) = y := by
  rw [assemble_inputs]; exact (wordSplit n p.length).right_inv y

private theorem graph_base (x y) (j : Fin p.length) :
    graphSign p (base p (x ∘ corePort)) y j = graphSign p x y j := by
  have bellBits (q : Fin n) (u s r : Bool) : values p (base p (x ∘ corePort)) (.bell j q u s r) =
      values p x (.bell j q u s r) := by
    let w := Wire.bell j.val q u s r
    have hv : Valid p.length w := by simp [w,Valid,clock]
    have loc : Sum.inr (locate _ w hv) = corePort (.inr (j,coreBell q u s r)) := by
      simp [w,locate,corePort,core_bell]
    simp only [← show w = .bell j q u s r from rfl,values,loc,base,assemble_core,Function.comp_apply]
  simp only [graphSign,Seed.difference,stationGraph,bellBits]

open scoped Classical in
/-- Actual prepared seed through its final Fourier readout. The only
remaining matrix summation is over the two station endpoint registers. -/
theorem native_station_sum (ψ : Ket (Fin n)) (y) :
    run (placed (outputTargets n p.length) (plus n))
      (TerminalChain.execute (scheduledSteps p) (run (entrance p) (tensor ψ (resource p)))) y =
      if (∀ j, labelsAgree p y j) ∧ terminalBits p y = (fun i => eval (prior p p.length i) (values p y)) then
        ∑ a, ∑ b, entranceCore p ψ (setStations p y a b) * (∏ j, graphSign p (setStations p y a b) y j) *
          stationWeight p y a b
      else 0 := by
  classical
  let C : Ket (Core n p.length) := fun c => entranceCore p ψ (base p c)
  have uniform (c t o) := entrance_prefactor p ψ (assemble c t o)
  rw [fourier_elimination p _ C (fun c t o => by
    rw [uniform,←assemble_inputs,core_withWrites])]
  split
  · let F := fun c => C c * ∏ j, graphSign p (base p c) y j
    calc _ = ∑ c, F c * coreEntries p c y := by
             apply Finset.sum_congr rfl; intro c _; unfold F; ring
         _ = _ := by
             rw [sum_core_entries]
             apply Finset.sum_congr rfl; intro a _
             apply Finset.sum_congr rfl; intro b _
             let z := setStations p y a b
             have w := core_withWrites p ψ (base p (z ∘ corePort)) (extendWrites (written p z)) (terminalBits p z)
             rw [ownWrites] at w
             simp only [F,C,graph_base,←w,z]
  · simp

end DepthReduction.Seed.Native.Spatial

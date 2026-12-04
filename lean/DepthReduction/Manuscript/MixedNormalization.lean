module

public import DepthReduction.Manuscript.ApproxMagic
public import DepthReduction.Manuscript.LocalCollection
public import DepthReduction.Manuscript.MixedInterleave

/-! # Recovering the wire partition of a supported continuous circuit -/

@[expose] public section

namespace DepthReduction.Manuscript

open Circuit Exact Assembly FanoutExpansion
open scoped Nat
open ObliviousAA (RegisterKet cleanEmbedding)
open Paper.Composition (Register)

noncomputable section

variable {W : Type} [DecidableEq W] [Fintype W]

/-- The gate alphabet handled by bounded synthesis. Native gates include
CNOT and fanout, and local replacements have one qubit. -/
inductive BoundedGate : CGate W → Prop
  | native (g : Gate W) : BoundedGate (.native g)
  | rotation (s : OneSite W) : BoundedGate s.gate

def BoundedProgram (p : CProgram W) : Prop :=
  ∀ l ∈ p, ∀ g ∈ l.gates, BoundedGate g

private def rawGate : OneSite W ⊕ Gate W → CGate W :=
  Sum.elim OneSite.gate CGate.native

omit [Fintype W] in
private theorem raw_exists (gs : List (CGate W)) (h : ∀ g ∈ gs, BoundedGate g) :
    ∃ qs : ClockInterleave W W, qs.map rawGate = gs := by
  induction gs with
  | nil => exact ⟨[],rfl⟩
  | cons g gs ih =>
    obtain ⟨qs,hqs⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases h g List.mem_cons_self with
    | native a => exact ⟨.inr a :: qs,by exact congrArg (_ :: ·) hqs⟩
    | rotation s => exact ⟨.inl s :: qs,by exact congrArg (_ :: ·) hqs⟩

omit [Fintype W] in
private theorem raw_disjoint (qs : ClockInterleave W W)
    (h : (qs.map rawGate).Pairwise (fun a b => Disjoint a.support b.support)) :
    let ss := ClockInterleave.localList qs
    let ns := ClockInterleave.nativeList qs
    ss.Pairwise (fun a b => Disjoint a.gate.support b.gate.support) ∧
    ns.Pairwise (fun a b => Disjoint a.support b.support) ∧
    ∀ a ∈ ss, ∀ b ∈ ns, Disjoint a.gate.support b.support := by
  induction qs with
  | nil => simp [ClockInterleave.localList,ClockInterleave.nativeList]
  | cons q qs ih =>
    obtain ⟨hd,hp⟩ := List.pairwise_cons.mp h
    obtain ⟨hl,hn,hcross⟩ := ih hp
    cases q with
    | inl s =>
      change (s :: ClockInterleave.localList qs).Pairwise _ ∧ _ ∧ _
      have hlocal (a : OneSite W) (ha : a ∈ ClockInterleave.localList qs) :
          rawGate (.inl a) ∈ qs.map rawGate := by
        obtain ⟨r,hr,he⟩ := List.mem_filterMap.mp ha
        cases r with
        | inl b =>
          have he' : b = a := Option.some.inj he
          exact List.mem_map.mpr ⟨.inl b,hr,congrArg (fun z => rawGate (.inl z)) he'⟩
        | inr b => cases he
      refine ⟨List.pairwise_cons.mpr ⟨fun a ha => hd _ (hlocal a ha),hl⟩,hn,?_⟩
      intro a ha b hb
      rcases List.mem_cons.mp ha with rfl | ha
      · change b ∈ ClockInterleave.nativeList qs at hb
        obtain ⟨r,hr,he⟩ := List.mem_filterMap.mp hb
        cases r with
        | inl a => cases he
        | inr g =>
          have he' : g = b := Option.some.inj he
          subst b
          exact hd _ (List.mem_map.mpr ⟨.inr g,hr,rfl⟩)
      · exact hcross a ha b hb
    | inr g =>
      change _ ∧ (g :: ClockInterleave.nativeList qs).Pairwise _ ∧ _
      have hnative (a : Gate W) (ha : a ∈ ClockInterleave.nativeList qs) :
          rawGate (.inr a) ∈ qs.map rawGate := by
        obtain ⟨r,hr,he⟩ := List.mem_filterMap.mp ha
        cases r with
        | inl b => cases he
        | inr b =>
          have he' : b = a := Option.some.inj he
          exact List.mem_map.mpr ⟨.inr b,hr,congrArg (fun z => rawGate (.inr z)) he'⟩
      refine ⟨hl,List.pairwise_cons.mpr ⟨fun a ha => hd _ (hnative a ha),hn⟩,?_⟩
      intro a ha b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · change a ∈ ClockInterleave.localList qs at ha
        obtain ⟨r,hr,he⟩ := List.mem_filterMap.mp ha
        cases r with
        | inl s =>
          have he' : s = a := Option.some.inj he
          subst a
          exact (hd _ (List.mem_map.mpr ⟨.inl s,hr,rfl⟩)).symm
        | inr s => cases he
      · exact hcross a ha b hb

omit [Fintype W] in
private theorem lift_native_list {B : Type} [DecidableEq B] (e : B ↪ W) (gs : List (Gate W))
    (h : ∀ g ∈ gs, ∀ w ∈ g.support, w ∈ Set.range e) :
    ∃ ys : List (Gate B), ys.map (Gate.rename e) = gs := by
  induction gs with
  | nil => exact ⟨[],rfl⟩
  | cons g gs ih =>
    obtain ⟨y,hy⟩ := native_rename_exists e g (h g List.mem_cons_self)
    obtain ⟨ys,e⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    exact ⟨y::ys,by simp [hy,e]⟩

omit [Fintype W] in
private theorem lift_interleave {A B : Type} [DecidableEq B]
    (eL : A ↪ W) (eR : B ↪ W) (qs : ClockInterleave W W)
    (ls : List (OneSite A)) (rs : List (Gate B))
    (hl : ls.map (OneSite.move eL) = ClockInterleave.localList qs)
    (hr : rs.map (Gate.rename eR) = ClockInterleave.nativeList qs) :
    ∃ ps : ClockInterleave A B, ClockInterleave.localList ps = ls ∧ ClockInterleave.nativeList ps = rs ∧
      ps.map (Sum.elim (fun s => Sum.inl (s.move eL)) (fun g => Sum.inr (g.rename eR))) = qs := by
  induction qs generalizing ls rs with
  | nil =>
    cases ls <;> cases rs <;> simp_all [ClockInterleave.localList,ClockInterleave.nativeList]
  | cons s qs ih =>
    cases s with
    | inl s =>
      cases ls with
      | nil => simp [ClockInterleave.localList] at hl
      | cons a ls =>
        have hl' : a.move eL :: ls.map (OneSite.move eL) = s :: ClockInterleave.localList qs := hl
        obtain ⟨he,hls⟩ := List.cons.inj hl'
        obtain ⟨ps,hlp,hrp,hp⟩ := ih ls rs hls hr
        exact ⟨.inl a :: ps,congrArg (a :: ·) hlp,hrp,by exact congrArg₂ List.cons (congrArg Sum.inl he) hp⟩
    | inr g =>
      cases rs with
      | nil => simp [ClockInterleave.nativeList] at hr
      | cons a rs =>
        have hr' : a.rename eR :: rs.map (Gate.rename eR) = g :: ClockInterleave.nativeList qs := hr
        obtain ⟨he,hrs⟩ := List.cons.inj hr'
        obtain ⟨ps,hlp,hrp,hp⟩ := ih ls rs hl hrs
        exact ⟨.inr a :: ps,hlp,congrArg (a :: ·) hrp,by exact congrArg₂ List.cons (congrArg Sum.inr he) hp⟩

omit [Fintype W] in
private theorem raw_sites (qs : ClockInterleave W W) :
    ((qs.map rawGate).map CGate.synthesisSite).sum = (ClockInterleave.localList qs).length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases q with
    | inl a =>
      change 1 + ((qs.map rawGate).map CGate.synthesisSite).sum =
        (ClockInterleave.localList qs).length+1
      rw [ih,Nat.add_comm]
    | inr b =>
      change 0 + ((qs.map rawGate).map CGate.synthesisSite).sum =
        (ClockInterleave.localList qs).length
      rw [zero_add,ih]

/-- The native subalphabet in a supported circuit is bounded arity. -/
def OrdinaryNative (l : CLayer W) : Prop :=
  ∀ g : Gate W, CGate.native g ∈ l.gates → IsOrdinary g

/-- Recover a partition from any supported clock, including arbitrary
interleavings of native and single-qubit gates. -/
theorem partition_clock_with (l : CLayer W) (h : ∀ g ∈ l.gates, BoundedGate g)
    (test : ∀ {V : Type} [DecidableEq V], Gate V → Prop)
    (reflect : ∀ {V : Type} [DecidableEq V] (f : V ↪ W) (g : Gate V), test (g.rename f) → test g) :
    ∃ b : PartitionedLayer W, b.singles = synthesisSites [l] ∧
      (∀ ψ : RegisterKet W, csweep l.gates ψ.ofLp = (b.ideal ψ).ofLp) ∧
      ((∀ g : Gate W, CGate.native g ∈ l.gates → test g) →
        ∀ l' ∈ b.native, ∀ g ∈ l'.gates, test g) := by
  classical
  obtain ⟨qs,raw⟩ := raw_exists l.gates h
  have dis := l.disjoint
  rw [← raw] at dis
  obtain ⟨hl,hn,hcross⟩ := raw_disjoint qs dis
  let ss := ClockInterleave.localList qs
  let ns := ClockInterleave.nativeList qs
  obtain ⟨e,U,collect,image⟩ := collect_local_sites ss hl
  let P := Set.range e
  let B := {w : W // w ∉ P}
  let R : Register := ⟨B,Fintype.ofFinite B,inferInstance⟩
  let ε : B ↪ W := Function.Embedding.subtype _
  let f : (localWires ss.length).Wire ⊕ B ≃ W :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl B)).trans (Equiv.Set.sumCompl P)
  have fL : Function.Embedding.inl.trans f.toEmbedding = e :=
    Function.Embedding.ext (fun _ => rfl)
  have fR : Function.Embedding.inr.trans f.toEmbedding = ε :=
    Function.Embedding.ext (fun _ => rfl)
  have ns_support (g : Gate W) (hg : g ∈ ns) (w : W) (hw : w ∈ g.support) : w ∈ Set.range ε := by
    have hc : w ∉ P := by
      intro hh
      obtain ⟨s,hs,hsw⟩ := (image w).mp hh
      exact Finset.disjoint_left.mp (hcross s hs g hg) hsw hw
    exact ⟨⟨w,hc⟩,rfl⟩
  obtain ⟨rs,hr⟩ := lift_native_list ε ns ns_support
  have hd : rs.Pairwise (fun a b => Disjoint a.support b.support) := by
    have hn' := hn
    change ns.Pairwise _ at hn'
    rw [← hr,List.pairwise_map] at hn'
    apply hn'.imp
    intro a b hh
    simpa only [Gate.support_rename,Finset.disjoint_map] using hh
  let b : PartitionedLayer W := ⟨ss.length,U,R,[⟨rs,hd⟩],by simp [depth],f⟩
  obtain ⟨ps,hpl,hpr,hp⟩ := lift_interleave e ε qs (localSites ss.length U) rs collect hr
  have place : ClockInterleave.place ps f = l.gates := by
    rw [← raw,← hp,List.map_map]
    unfold ClockInterleave.place
    rw [fL,fR]
    apply List.map_congr_left
    rintro (a|a) _ <;> rfl
  refine ⟨b,?_,?_,?_⟩
  · have c := raw_sites qs
    rw [raw] at c
    simpa [b,synthesisSites,ss] using c.symm
  · intro ψ
    rw [← place]
    exact b.interleave_action ps hpl hpr ψ

  · intro hn l' hl' g hg
    have eq : l' = ⟨rs,hd⟩ := List.mem_singleton.mp hl'
    subst l'
    have hm : g.rename ε ∈ ns := by
      rw [← hr]
      exact List.mem_map.mpr ⟨g,hg,rfl⟩
    obtain ⟨u,hu,he⟩ := List.mem_filterMap.mp hm
    cases u with
    | inl a => cases he
    | inr a =>
      have ea : a = g.rename ε := Option.some.inj he
      have hh : CGate.native (g.rename ε) ∈ l.gates := by
        rw [← raw]
        exact List.mem_map.mpr ⟨.inr a,hu,congrArg CGate.native ea⟩
      exact reflect ε g (hn _ hh)

theorem partition_clock (l : CLayer W) (h : ∀ g ∈ l.gates, BoundedGate g) :
    ∃ b : PartitionedLayer W, b.singles = synthesisSites [l] ∧
      (∀ ψ : RegisterKet W, csweep l.gates ψ.ofLp = (b.ideal ψ).ofLp) ∧
      (OrdinaryNative l → OrdinaryProgram b.native) := by
  exact partition_clock_with l h IsOrdinary (by intro V _ f g hg; cases g <;> exact hg)

/-- Supported continuous circuits lower to a list of partitioned clocks
with exact depth, synthesis site count and arbitrary-ket semantics. -/
theorem partition_bounded_with (p : CProgram W) (h : BoundedProgram p)
    (test : ∀ {V : Type} [DecidableEq V], Gate V → Prop)
    (reflect : ∀ {V : Type} [DecidableEq V] (f : V ↪ W) (g : Gate V), test (g.rename f) → test g) :
    ∃ bs : List (PartitionedLayer W), bs.length = cdepth p ∧
      PartitionedLayer.gateCount bs = synthesisSites p ∧
      (∀ ψ : RegisterKet W, crun p ψ.ofLp = (PartitionedLayer.idealRun bs ψ).ofLp) ∧
      ((∀ l ∈ p, ∀ g : Gate W, CGate.native g ∈ l.gates → test g) →
        ∀ b ∈ bs, ∀ l ∈ b.native, ∀ g ∈ l.gates, test g) := by
  induction p with
  | nil => exact ⟨[],rfl,rfl,fun _ => rfl,by simp⟩
  | cons l p ih =>
    obtain ⟨b,bc,be,bo⟩ := partition_clock_with l (h l List.mem_cons_self) test reflect
    obtain ⟨bs,hd,hc,he,ho⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    refine ⟨b::bs,?_,?_,?_,?_⟩
    · simp [cdepth] at hd ⊢
      exact hd
    · change b.singles + PartitionedLayer.gateCount bs = synthesisSites [l] + synthesisSites p
      rw [bc,hc]
    · intro ψ
      change crun p (csweep l.gates ψ.ofLp) = _
      rw [be,he]
      rfl
    · intro h bad hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact bo (h l List.mem_cons_self)
      · exact ho (fun c hc => h c (List.mem_cons_of_mem _ hc)) _ hb

theorem partition_bounded (p : CProgram W) (h : BoundedProgram p) :
    ∃ bs : List (PartitionedLayer W), bs.length = cdepth p ∧
      PartitionedLayer.gateCount bs = synthesisSites p ∧
      (∀ ψ : RegisterKet W, crun p ψ.ofLp = (PartitionedLayer.idealRun bs ψ).ofLp) ∧
      ((∀ l ∈ p, OrdinaryNative l) → ∀ b ∈ bs, OrdinaryProgram b.native) := by
  exact partition_bounded_with p h IsOrdinary (by intro V _ f g hg; cases g <;> exact hg)

/-- The recovered partition and its exact interpretation. -/
def BoundedProgram.clocks {p : CProgram W} (h : BoundedProgram p) : List (PartitionedLayer W) :=
  Classical.choose (partition_bounded p h)

theorem BoundedProgram.partition_spec {p : CProgram W} (h : BoundedProgram p) :
    h.clocks.length = cdepth p ∧ PartitionedLayer.gateCount h.clocks = synthesisSites p ∧
    (∀ ψ : RegisterKet W, crun p ψ.ofLp = (PartitionedLayer.idealRun h.clocks ψ).ofLp) ∧
    ((∀ l ∈ p, OrdinaryNative l) → ∀ b ∈ h.clocks, OrdinaryProgram b.native) :=
  Classical.choose_spec (partition_bounded p h)

/-- There is at most one single-qubit synthesis site per wire per clock. -/
theorem BoundedProgram.sites_le {p : CProgram W} (s : BoundedProgram p) :
    synthesisSites p ≤ cdepth p * Fintype.card W := by
  rw [← s.partition_spec.1, ← s.partition_spec.2.1]
  unfold PartitionedLayer.gateCount
  have bound (b : PartitionedLayer W) : b.singles ≤ Fintype.card W := by
    have eq := Fintype.card_congr b.layout
    rw [Fintype.card_sum,localWires_card] at eq
    omega
  simpa using List.sum_le_length_nsmul (s.clocks.map PartitionedLayer.singles) _
    (by simpa using fun b (_ : b ∈ s.clocks) => bound b)

theorem BoundedProgram.synthesize (vas : VasconcelosBounded)
    {p : CProgram W} (h : BoundedProgram p) (δ : ℝ) (hp : 0 < δ) (hs : δ < 1) :
    ∃ (R : Register) (q : Program (W ⊕ R.Wire)),
      CleanApprox q (PartitionedLayer.idealRun h.clocks).toContinuousLinearMap (synthesisSites p*δ) ∧
      depth q ≤ mixedDepth vas p δ ∧ Fintype.card R.Wire ≤ synthesisSites p*(vas.ancillaryConstant*(synthesisPrecision δ+1)) ∧
      ((∀ l ∈ p, OrdinaryNative l) → OrdinaryProgram q) := by
  obtain ⟨R,q,a,d,w,o⟩ := vas.synthesize_partitioned h.clocks δ hp hs
  rw [h.partition_spec.1] at d
  change CleanApprox q _ (PartitionedLayer.gateCount h.clocks*δ) at a
  change Fintype.card R.Wire ≤ PartitionedLayer.gateCount h.clocks*_ at w
  rw [h.partition_spec.2.1] at a w
  exact ⟨R,q,a,d,w,fun ho => o (h.partition_spec.2.2.2 ho)⟩

private theorem BoundedProgram.depth_eq {p : CProgram W} (s : BoundedProgram p)
    (vas : VasconcelosBounded) (δ : ℝ) : mixedDepth vas p δ = vas.sourceDepth s.clocks δ := by
  simp only [mixedDepth,VasconcelosBounded.sourceDepth,s.partition_spec.1]

private theorem BoundedProgram.width_eq {p : CProgram W} (s : BoundedProgram p)
    (vas : VasconcelosBounded) (δ : ℝ) : mixedWidth vas p δ = vas.sourceWidth s.clocks δ := by
  simp only [mixedWidth,VasconcelosBounded.sourceWidth,s.partition_spec.2.1]

/-- The shallow bound for the continuous syntax, witnessed by an
exact interpretation of that source on every logical ket. -/
theorem BoundedProgram.shallow (vas : VasconcelosBounded)
    {p : CProgram W} (s : BoundedProgram p) (δ : ℝ) (hp : 0 < δ) (hs : δ < 1)
    (ord : ∀ l ∈ p, OrdinaryNative l) {K : ℕ}
    (h : (mixedDepth vas p δ+1)^2 ≤ K*(Fintype.card W+2).log2) :
    ∃ (R a : Register) (q : Program (Fin (Fintype.card (W ⊕ R.Wire)) ⊕ a.Wire))
      (U : RegisterKet W →ₗᵢ[ℂ] RegisterKet W),
      (∀ ψ, (U ψ).ofLp = crun p ψ.ofLp) ∧
      ApproxOn ((cleanEmbedding _ a.Wire).comp
        ((wireIsometry (Fintype.equivFin (W ⊕ R.Wire))).comp (cleanEmbedding W R.Wire)))
        q U.toContinuousLinearMap (synthesisSites p*δ) ∧
      depth q ≤ depthBound ∧
      Fintype.card (Fin (Fintype.card (W ⊕ R.Wire)) ⊕ a.Wire) ≤
        widthConstant*K^8*(mixedWidth vas p δ+2)^(16+ordinaryExponent*K) := by
  rw [s.depth_eq] at h
  obtain ⟨R,a,q,hq,d,w⟩ := vas.shallow_partitioned s.clocks δ hp hs (s.partition_spec.2.2.2 ord) h
  rw [s.width_eq,← s.partition_spec.2.1]
  exact ⟨R,a,q,PartitionedLayer.idealRun s.clocks,fun ψ => (s.partition_spec.2.2.1 ψ).symm,hq,d,w⟩

/-- Both NC tradeoffs with the continuous source as the ideal action.
The common synthesis work register indexes the two compiler outputs. -/
theorem BoundedProgram.nc (vas : VasconcelosBounded)
    {p : CProgram W} (s : BoundedProgram p) (δ : ℝ) (hp : 0 < δ) (hs : δ < 1)
    (ord : ∀ l ∈ p, OrdinaryNative l) :
    ∃ (R : Register) (U : RegisterKet W →ₗᵢ[ℂ] RegisterKet W),
      (∀ ψ, (U ψ).ofLp = crun p ψ.ofLp) ∧ Fintype.card (W ⊕ R.Wire) ≤ mixedWidth vas p δ ∧
      let n := Fintype.card (W ⊕ R.Wire)
      let J := (wireIsometry (Fintype.equivFin (W ⊕ R.Wire))).comp (cleanEmbedding W R.Wire)
      let ε : ℝ := synthesisSites p*δ
      (∃ (a : Register) (q : Program (Fin n ⊕ a.Wire)),
        ApproxOn ((cleanEmbedding (Fin n) a.Wire).comp J) q U.toContinuousLinearMap ε ∧
        depth q ≤ (mixedDepth vas p δ ⌈/⌉ (n+2).log2.sqrt)*depthBound ∧
        Fintype.card (Fin n ⊕ a.Wire) ≤ widthConstant*4^8*(n+2)^(16+ordinaryExponent*4)) ∧
      (∃ (a : Register) (q : Program (Fin n ⊕ a.Wire)),
        ApproxOn ((cleanEmbedding (Fin n) a.Wire).comp J) q U.toContinuousLinearMap ε ∧
        depth q ≤ depthBound ∧
        Fintype.card (Fin n ⊕ a.Wire) ≤ ordinaryPolynomial n (mixedDepth vas p δ) *
          2^(ordinaryExponent*(mixedDepth vas p δ+1)^2)) := by
  rw [s.width_eq,s.depth_eq,← s.partition_spec.2.1]
  obtain ⟨R,w,h⟩ := vas.nc_partitioned s.clocks δ hp hs (s.partition_spec.2.2.2 ord)
  exact ⟨R,PartitionedLayer.idealRun s.clocks,fun ψ => (s.partition_spec.2.2.1 ψ).symm,w,h⟩

/-- Fixed-depth collapse for a supported source after independent
compression of each synthesis module. Native fanout is allowed.
The error is a uniform clean-ket estimate. -/
theorem BoundedProgram.collapse (vas : VasconcelosBounded)
    {p : CProgram W} (s : BoundedProgram p) (δ : ℝ) (hp : 0 < δ) (hs : δ < 1) :
    ∃ (R a : Register) (q : Program (Fin (Fintype.card (W ⊕ R.Wire)) ⊕ a.Wire))
      (U : RegisterKet W →ₗᵢ[ℂ] RegisterKet W),
      let n := Fintype.card (W ⊕ R.Wire)
      let N := Fintype.card W + synthesisSites p*vas.moduleWidth δ
      let d := cdepth p*depthBound
      (∀ ψ, (U ψ).ofLp = crun p ψ.ofLp) ∧
      ApproxOn ((cleanEmbedding (Fin n) a.Wire).comp
        ((wireIsometry (Fintype.equivFin (W ⊕ R.Wire))).comp (cleanEmbedding W R.Wire)))
        q U.toContinuousLinearMap (synthesisSites p*δ) ∧
      depth q ≤ depthBound ∧
      Fintype.card (Fin n ⊕ a.Wire) ≤ mainPolynomial N d * (2*N+2)^(mainExponent*(d+1)^2) := by
  obtain ⟨R,a,q,hq,dq,wq⟩ := vas.collapse_partitioned s.clocks δ hp hs
  rw [← s.partition_spec.1,← s.partition_spec.2.1]
  exact ⟨R,a,q,PartitionedLayer.idealRun s.clocks,fun ψ => (s.partition_spec.2.2.1 ψ).symm,hq,dq,wq⟩

end
end DepthReduction.Manuscript

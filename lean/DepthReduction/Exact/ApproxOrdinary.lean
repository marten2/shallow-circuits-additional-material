module

public import DepthReduction.Exact.ApproxFamilies

/-! # The ordinary bounded-arity front end for the arXiv v1 consequences -/

@[expose] public section

namespace DepthReduction.Exact.ApproxOrdinary

open Circuit Manuscript ObliviousAA ApproxFamilies LocalNormalization LocalParallel
open Paper.Composition (Register)
open scoped Nat

noncomputable section

/-- The gatewise target alphabet for the ordinary depth bound.
A continuous one-port phase is handled as a bounded synthesis site. -/
def OrdinaryPhase {W : Type} [DecidableEq W] (g : CGate W) : Prop :=
  match g with
  | .native f => FanoutExpansion.IsOrdinary f
  | .phase .. => True
  | _ => False

/-- A fixed-arity exact local decomposition on the gate's own wires.
The checked placement theorem derives at most `k*clocks` native or
one-qubit phase occurrences per input gate. The one-qubit gates and
CNOTs of a local decomposition can be supplied in this form after
one-qubit Euler normalization. -/
structure LocalDecomposition (k : ℕ) where
  clocks : ℕ
  decompose : ∀ {W : Type} [Fintype W] [DecidableEq W] (g : CGate W), g.support.card ≤ k →
    ∃ (q : CProgram W) (z : ℂ), OnWires q g.support ∧ NativePhase q ∧ Gatewise OrdinaryPhase q ∧
      ‖z‖ = 1 ∧ cdepth q ≤ clocks ∧ ∀ x, crun q x = z • g.act x

variable {W : Type} [Fintype W] [DecidableEq W]

private theorem ordinary_after_normalization (p : CProgram W) (ok : NativePhase p)
    (ar : ∀ l ∈ p, l.Local 2) (S : Finset W) (within : OnWires p S) :
    ∃ (q : CProgram W) (z : ℂ), OnWires q S ∧
      NativePhase q ∧ Gatewise OrdinaryPhase q ∧ ‖z‖ = 1 ∧ cdepth q ≤ 3*cdepth p ∧
      ∀ ψ, crun q ψ = z • crun p ψ := by
  have lower (g : CGate W) (np : g.NativePhase) (size : g.support.card ≤ 2) :
      ∃ (q : CProgram W) (z : ℂ), OnWires q g.support ∧ NativePhase q ∧ Gatewise OrdinaryPhase q ∧
        ‖z‖ = 1 ∧ cdepth q ≤ 3 ∧ ∀ x, crun q x = z • g.act x := by
    cases g with
    | native f =>
      obtain ⟨q,d,ports,_,act⟩ := FanoutExpansion.replacement f 2 size
      have lift (l : CLayer W) (hl : l ∈ ofNative q) (t : CGate W) (ht : t ∈ l.gates) :
          OrdinaryPhase t ∧ t.support ⊆ (CGate.native f).support := by
        change l ∈ q.map CLayer.ofNative at hl
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
        change t ∈ a.gates.map CGate.native at ht
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
        exact ports a ha b hb
      refine ⟨ofNative q,1,fun l hl t ht => (lift l hl t ht).2,nativePhase_ofNative _,
        fun l hl t ht => (lift l hl t ht).1,by simp,?_,?_⟩
      · rw [cdepth_ofNative]
        exact d.trans (by decide)
      · intro x
        rw [crun_ofNative,act]
        simp [CGate.act]
    | phase w θ =>
      let l : CLayer W := ⟨[.phase w θ],by simp⟩
      refine ⟨[l],1,?_,?_,?_,by simp,by simp [cdepth],fun x => ?_⟩
      · intro t ht f hf
        simp only [List.mem_singleton] at ht
        subst t
        have eq : f = .phase w θ := List.mem_singleton.mp hf
        subst f
        exact Finset.Subset.rfl
      · intro t ht f hf
        simp only [List.mem_singleton] at ht
        subst t
        have eq : f = .phase w θ := List.mem_singleton.mp hf
        subst f
        trivial
      · intro t ht f hf
        simp only [List.mem_singleton] at ht
        subst t
        have eq : f = .phase w θ := List.mem_singleton.mp hf
        subst f
        trivial
      · simp [l,crun,csweep]
    | «local» | mcx | cnz => exact False.elim np
  obtain ⟨q,z,np,hd,hz,dep,_,eq⟩ := normalize_local_with p 2 3
    (fun g => g.NativePhase ∧ g.support ⊆ S)
    (fun g => OrdinaryPhase g ∧ g.support ⊆ S)
    (fun g hg size => by
      obtain ⟨r,z,ports,np,or,hz,dep,eq⟩ := lower g hg.1 size
      exact ⟨r,z,ports,np,fun l hl t ht => ⟨or l hl t ht,(ports l hl t ht).trans hg.2⟩,hz,dep,eq⟩)
    (fun l hl g hg => ⟨ok l hl g hg,within l hl g hg⟩) ar
  exact ⟨q,z,fun l hl g hg => (hd l hl g hg).2,np,
    fun l hl g hg => (hd l hl g hg).1,hz,dep,eq⟩

/-- The exact one- and two-qubit normalizers discharge the local
decomposition interface at arity two. Lowering a binary native
fanout adds at most a factor of three to the clock cap. -/
theorem local_decomposition_two : Nonempty (LocalDecomposition 2) := by
  refine ⟨⟨3*replacementDepth,?_⟩⟩
  intro W _ _ g size
  have ok : NormalizableGate g := normalizable_of_local ⟨[g],by simp⟩
    (fun t ht => by rwa [List.mem_singleton.mp ht]) g (List.mem_singleton_self g)
  obtain ⟨p,z,ports,np,hz,dep,eq⟩ := normalize_gate g ok
  have ar : ∀ l ∈ p, l.Local 2 := fun l hl t ht =>
    (Finset.card_le_card (ports l hl t ht)).trans size
  obtain ⟨q,w,hw,nq,ord,uw,dd,act⟩ := ordinary_after_normalization p np ar _ ports
  refine ⟨q,w*z,hw,nq,ord,
    by rw [norm_mul,uw,hz,mul_one],dd.trans (Nat.mul_le_mul_left 3 dep),?_⟩
  intro x
  rw [act,eq,smul_smul]

/-- The alphabet of the usual local decomposition into one-qubit
unitaries and CNOT. -/
def OneQubitCnot {W : Type} [DecidableEq W] (g : CGate W) : Prop :=
  match g with
  | .local j _ _ => j = 1
  | .native (.cnot ..) => True
  | _ => False

/-- Turn an external gatewise decomposition into the form used by the
ordinary compiler. The required one-qubit normalization is internal. -/
theorem local_decomposition_of_one_qubit_cnot (k d : ℕ)
    (decompose : ∀ {V : Type} [Fintype V] [DecidableEq V] (g : CGate V), g.support.card ≤ k →
      ∃ (q : CProgram V) (z : ℂ), OnWires q g.support ∧ Gatewise OneQubitCnot q ∧
        ‖z‖ = 1 ∧ cdepth q ≤ d ∧ ∀ x, crun q x = z • g.act x) :
    Nonempty (LocalDecomposition k) := by
  obtain ⟨two⟩ := local_decomposition_two
  refine ⟨⟨two.clocks*d,?_⟩⟩
  intro V _ _ g size
  obtain ⟨p,z,ports,alphabet,hz,dp,act⟩ := decompose g size
  have twoLocal : ∀ l ∈ p, l.Local 2 := by
    intro l hl t ht
    have mem := alphabet l hl t ht
    cases t with
    | «local» j e u =>
      change j = 1 at mem
      subst j
      simp [CGate.support]
    | native a =>
      cases a <;> simp_all [OneQubitCnot,CGate.support,Gate.support]
    | phase | mcx | cnz => exact False.elim mem
  obtain ⟨q,w,np,out,hw,dq,_,eq⟩ := normalize_local_with p 2 two.clocks
    (fun t => t.support ⊆ g.support)
    (fun t => OrdinaryPhase t ∧ t.support ⊆ g.support)
    (fun t subset ht => by
      obtain ⟨m,y,ms,mp,mo,hy,dm,sem⟩ := two.decompose t ht
      exact ⟨m,y,ms,mp,fun l hl f hf => ⟨mo l hl f hf,(ms l hl f hf).trans subset⟩,hy,dm,sem⟩)
    ports twoLocal
  refine ⟨q,w*z,fun l hl t ht => (out l hl t ht).2,np,
    fun l hl t ht => (out l hl t ht).1,by rw [norm_mul,hw,hz,mul_one],
    dq.trans (Nat.mul_le_mul_left _ dp),?_⟩
  intro x
  rw [eq,act,smul_smul]

private theorem partition_ordinary_phase (p : CProgram W) (np : NativePhase p)
    (ordinary : Gatewise OrdinaryPhase p) :
    ∃ bs : List (PartitionedLayer W), bs.length = cdepth p ∧
      PartitionedLayer.gateCount bs ≤ cdepth p*Fintype.card W ∧
      (∀ l ∈ bs, FanoutExpansion.OrdinaryProgram l.native) ∧
      ∀ x : RegisterKet W, (PartitionedLayer.idealRun bs x).ofLp = crun p x.ofLp := by
  let h := asSites_bounded p np
  obtain ⟨bs,len,sites,act,ord⟩ := partition_bounded_with (asSites p) h
    (fun g => FanoutExpansion.IsOrdinary g) (by intro V _ f g h; cases g <;> exact h)
  have lengthEq : cdepth (asSites p) = cdepth p := List.length_map _
  refine ⟨bs,len.trans lengthEq,?_,?_,?_⟩
  · rw [sites,← lengthEq]
    exact h.sites_le
  · apply ord
    intro l hl g hg
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hl
    obtain ⟨t,ht,e⟩ := List.mem_map.mp hg
    have eq : t = .native g := by cases t <;> cases e; rfl
    subst t
    exact ordinary m hm (.native g) ht
  · intro x
    rw [← act,asSites_exact]

theorem partition_local (cert : LocalDecomposition k) (p : CProgram W) (arity : ∀ l ∈ p, l.Local k) :
    ∃ (bs : List (PartitionedLayer W)) (z : ℂ), ‖z‖ = 1 ∧
      bs.length ≤ cert.clocks*cdepth p ∧
      PartitionedLayer.gateCount bs ≤ cert.clocks*cdepth p*Fintype.card W ∧
      (∀ l ∈ bs, FanoutExpansion.OrdinaryProgram l.native) ∧
      ∀ x : RegisterKet W, (PartitionedLayer.idealRun bs x).ofLp = z • crun p x.ofLp := by
  obtain ⟨q,z,np,ord,hz,dep,_,act⟩ := normalize_local_with p k cert.clocks
    (fun _ => True) OrdinaryPhase (fun g _ h => cert.decompose g h) (by simp [Gatewise]) arity
  obtain ⟨bs,len,sites,ho,he⟩ := partition_ordinary_phase q np ord
  exact ⟨bs,z,hz,len.trans_le dep,sites.trans (Nat.mul_le_mul_right _ dep),ho,
    fun x => (he x).trans (act x.ofLp)⟩

/-- The circuit approximates the logical source with its work
initialized to zero. The same source isometry controls the joint and
reduced diamond bounds and the clean-ket estimate. -/
def Compiles {A : Type} [Fintype A] [DecidableEq A] (p : CProgram W)
    (q : Program (W ⊕ A)) (ε : ℝ) : Prop :=
  ∃ U : RegisterKet W →ₗᵢ[ℂ] RegisterKet W,
    (∀ x, (U x).ofLp = crun p x.ofLp) ∧
    CleanApprox q U.toContinuousLinearMap (ε/2) ∧ CleanChannelApprox q U ε

private theorem compiles_of_phase {A : Type} [Fintype A] [DecidableEq A] (p : CProgram W)
    (q : Program (W ⊕ A)) (ε : ℝ) (U : RegisterKet W →ₗᵢ[ℂ] RegisterKet W) (z : ℂ)
    (hz : ‖z‖ = 1) (act : ∀ x, (U x).ofLp = z • crun p x.ofLp)
    (h : CleanApprox q U.toContinuousLinearMap (ε/2)) :
    Compiles p q ε := by
  have ne : z ≠ 0 := by intro e; simp [e] at hz
  let V : RegisterKet W →ₗᵢ[ℂ] RegisterKet W := ⟨z⁻¹ • U.toLinearMap,fun x => by
    change ‖z⁻¹ • U x‖ = ‖x‖
    rw [norm_smul,norm_inv,hz,inv_one,one_mul,U.norm_map]⟩
  have shift (x : RegisterKet W) : U x = z • V x := by
    change U x = z • (z⁻¹ • U x)
    rw [smul_smul,mul_inv_cancel₀ ne,one_smul]
  have app : CleanApprox q V.toContinuousLinearMap (ε/2) := by
    obtain ⟨phase,hphase,point⟩ := h.pointwise
    apply cleanApprox_of_pointwise ((norm_nonneg _).trans h.choose_spec.2)
      (phase*z) (by rw [norm_mul,hphase,hz,one_mul])
    intro x
    let J := cleanEmbedding W A
    have e := point x
    change ‖nativeIsometry q (J x) - phase • J (U x)‖ ≤ (ε/2)*‖x‖ at e
    rw [shift x,map_smul,smul_smul] at e
    exact e
  refine ⟨V,fun x => ?_,app,cleanApprox_channels q V _ ε app (by linarith)⟩
  change z⁻¹ • (U x).ofLp = crun p x.ofLp
  rw [act,smul_smul,inv_mul_cancel₀ ne,one_smul]

private theorem sites_polynomial (n s A K e w D M : ℕ)
    (sites : s ≤ A*D*M) (dep : D ≤ K*(n+2)^e) (width : M ≤ (n+2)^w) :
    (s : ℝ)+1 ≤ ((n : ℝ)+2)^(A*K+1+e+w) := by
  let c := A*K+1
  have two : 2 ≤ n+2 := by omega
  have h : s ≤ (A*K)*(n+2)^(e+w) := by
    refine sites.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left A dep) width).trans_eq ?_)
    rw [pow_add]
    ac_rfl
  have he : 1 ≤ (n+2)^(e+w) := Nat.succ_le_of_lt (by positivity)
  have hc : c ≤ (n+2)^c := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left two c)
  have hh : s+1 ≤ (n+2)^(A*K+1+e+w) := by
    calc
      _ ≤ c*(n+2)^(e+w) := by
        rw [show c = A*K+1 from rfl,Nat.add_mul (A*K) 1,Nat.one_mul]
        exact Nat.add_le_add h he
      _ ≤ (n+2)^c*(n+2)^(e+w) := Nat.mul_le_mul_right _ hc
      _ = _ := by rw [← pow_add]; congr 1; omega
  exact_mod_cast hh

/-- Manuscript lem:synth with the polynomial synthesis-site premise
used by its proof, and a per-site logarithmic work budget. -/
theorem arbitrary_one_qubit_family (vas : VasconcelosBounded) (a b w : ℕ) :
    ∃ C D : ℕ, ∀ n : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (p : CProgram W) (_s : BoundedProgram p) (ε : ℝ),
      0 < ε → ε < 1 → ε⁻¹ ≤ ((n : ℝ)+2)^a →
      (synthesisSites p : ℝ)+1 ≤ ((n : ℝ)+2)^b → Fintype.card W ≤ (n+2)^w →
      ∃ (R : Register) (q : Program (W ⊕ R.Wire)),
        Compiles p q ε ∧ depth q ≤ C*cdepth p*loglog n ∧
        Fintype.card R.Wire ≤ synthesisSites p*(D*(n+2).log2) ∧
        Fintype.card (W ⊕ R.Wire) ≤ (D+1)*(n+2)^(max w (b+1)) := by
  obtain ⟨C,D,H⟩ := synthesize_family vas a b
  refine ⟨C,D,?_⟩
  intro n W _ _ p s ε ep es ei sites logical
  obtain ⟨len,sc,act,_⟩ := s.partition_spec
  obtain ⟨R,q,h,hc,d,w,_⟩ := H n s.clocks ε ep es ei (sc.symm ▸ sites)
  have work : Fintype.card R.Wire ≤ synthesisSites p*(D*(n+2).log2) := sc ▸ w
  have sCap : synthesisSites p ≤ (n+2)^b := by
    exact_mod_cast (show (synthesisSites p : ℝ) ≤ ((n : ℝ)+2)^b by linarith)
  refine ⟨R,q,⟨PartitionedLayer.idealRun s.clocks,fun x => (act x).symm,h,hc⟩,len ▸ d,work,?_⟩
  rw [Fintype.card_sum]
  exact synth_width n _ b D _ _ logical (work.trans (Nat.mul_le_mul_right _ sCap))

/-- Manuscript cor:shallow(ii). The fixed local decomposition can
depend on the arity, while the output depth cap is absolute. -/
theorem shallow_local_family (vas : VasconcelosBounded) (cert : LocalDecomposition k) (a w K : ℕ) :
    ∃ C E : ℕ, ∀ n : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (p : CProgram W) (ε : ℝ), (∀ l ∈ p, l.Local k) →
      0 < ε → ε < 1 → ε⁻¹ ≤ ((n : ℝ)+2)^a → Fintype.card W ≤ (n+2)^w →
      ((cdepth p+1)*loglog n)^2 ≤ K*(n+2).log2 →
      ∃ (R : Register) (q : Program (W ⊕ R.Wire)),
        Compiles p q ε ∧ depth q ≤ Assembly.depthBound ∧ Fintype.card (W ⊕ R.Wire) ≤ C*(n+2)^E := by
  let A := cert.clocks
  let b := A*K+1+1+w
  obtain ⟨C,E,H⟩ := shallow_family vas a b w ((A+1)^2*K)
  refine ⟨C,E,?_⟩
  intro n W _ _ p ε ar ep es ei width small
  obtain ⟨bs,z,hz,dep,sites,ord,act⟩ := partition_local cert p ar
  have lp : 1 ≤ loglog n := by unfold loglog; omega
  have dd : cdepth p ≤ K*(n+2)^1 := by
    have d : cdepth p ≤ (cdepth p+1)*loglog n :=
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ lp)
    have h : (cdepth p+1)*loglog n ≤ ((cdepth p+1)*loglog n)^2 := by
      rw [pow_two]
      exact Nat.le_mul_self _
    rw [pow_one]
    exact d.trans (h.trans (small.trans (Nat.mul_le_mul_left _ (Nat.log2_le_self _))))
  have budget := sites_polynomial n _ A K 1 w _ _ sites dd width
  have fits : ((bs.length+1)*loglog n)^2 ≤ ((A+1)^2*K)*(n+2).log2 := by
    have h : bs.length+1 ≤ (A+1)*(cdepth p+1) := by
      have h' : bs.length ≤ A*cdepth p := dep
      rw [Nat.add_mul A 1,Nat.one_mul,Nat.mul_add A,Nat.mul_one]
      omega
    apply (Nat.pow_le_pow_left (Nat.mul_le_mul_right (loglog n) h) 2).trans
    rw [Nat.mul_assoc,mul_pow,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ small
  obtain ⟨R,q,h,_,dq,wq⟩ := H n bs ε ep es ei budget width ord fits
  exact ⟨R,q,compiles_of_phase p q ε _ z hz act h,dq,wq⟩

private theorem nc_sites (n d L s A K k w : ℕ)
    (sites : s ≤ A*d*L) (depth : d ≤ K*((n+2).log2+1)^k) (width : L ≤ (n+2)^w) :
    (s : ℝ)+1 ≤ ((n : ℝ)+2)^(A*K+1+2*k+w) := by
  apply sites_polynomial n s A K (2*k) w d L sites _ width
  apply depth.trans
  rw [pow_mul]
  have log : (n+2).log2+1 ≤ (n+2)^2 :=
    (Nat.add_le_add_right (Nat.log2_le_self _) 1).trans (by nlinarith)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left log k)

/-- Manuscript cor:nc1(iii), with the serial and fixed-depth choices
on the same arbitrary bounded-arity circuit and target tolerance. -/
theorem nc_local_family (vas : VasconcelosBounded) (cert : LocalDecomposition k)
    (a w j K : ℕ) (jp : 1 ≤ j) :
    ∃ H C E F : ℕ, ∀ n : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (p : CProgram W) (ε : ℝ), (∀ l ∈ p, l.Local k) →
      0 < ε → ε < 1 → ε⁻¹ ≤ ((n : ℝ)+2)^a → Fintype.card W ≤ (n+2)^w →
      cdepth p ≤ K*((n+2).log2+1)^j →
      (∃ (R : Register) (q : Program (W ⊕ R.Wire)),
        Compiles p q ε ∧
        depth q ≤ (H*((n+2).log2+1)^j*loglog n ⌈/⌉ (n+2).log2.sqrt)*Assembly.depthBound ∧
        Fintype.card (W ⊕ R.Wire) ≤ C*(n+2)^E) ∧
      (∃ (R : Register) (q : Program (W ⊕ R.Wire)),
        Compiles p q ε ∧ depth q ≤ Assembly.depthBound ∧
        Fintype.card (W ⊕ R.Wire) ≤ Assembly.widthConstant*2^(F*(((n+2).log2+1)^j*loglog n)^2)) := by
  let A := cert.clocks
  let b := A*K+1+2*j+w
  obtain ⟨H,C,E,serial⟩ := serial_family vas a b w
  obtain ⟨F,fixed⟩ := nc_fixed_family vas a b w j (A*K) jp
  refine ⟨H*(A*K),C,E,F,?_⟩
  intro n W _ _ p ε ar ep es ei width small
  obtain ⟨bs,z,hz,dep,sites,ord,act⟩ := partition_local cert p ar
  have budget := nc_sites n _ _ _ A K j w sites small width
  have bound : bs.length ≤ (A*K)*((n+2).log2+1)^j :=
    (dep.trans (Nat.mul_le_mul_left A small)).trans_eq (Nat.mul_assoc _ _ _).symm
  obtain ⟨R,q,hq,_,dq,wq⟩ := serial n bs ε ep es ei budget width ord
  obtain ⟨S,u,hu,_,du,wu⟩ := fixed n bs ε ep es ei budget width ord bound
  refine ⟨⟨R,q,compiles_of_phase p q ε _ z hz act hq,dq.trans ?_,wq⟩,⟨S,u,compiles_of_phase p u ε _ z hz act hu,du,wu⟩⟩
  apply Nat.mul_le_mul_right
  have tp : 0 < (n+2).log2.sqrt := Nat.sqrt_pos.mpr
    ((Nat.le_log2 (by omega)).2 (by omega : 2^1 ≤ n+2))
  apply (gc_smul_ceilDiv tp).monotone_l
  exact ((Nat.mul_le_mul_right (loglog n) (Nat.mul_le_mul_left H bound))).trans_eq
    (congrArg (· * loglog n) (Nat.mul_assoc _ _ _).symm)


/-- The reverse tradeoff at the end of cor:nc1. The source depth
times the synthesis overhead fits (K\log^j(n)\sqrt{\log(n)}),
so the serial output fits (O(\log^j(n))) clocks. -/
theorem nc_reverse_family (vas : VasconcelosBounded) (cert : LocalDecomposition k)
    (a w j K : ℕ) :
    ∃ H C E : ℕ, ∀ n : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (p : CProgram W) (ε : ℝ), (∀ l ∈ p, l.Local k) →
      0 < ε → ε < 1 → ε⁻¹ ≤ ((n : ℝ)+2)^a → Fintype.card W ≤ (n+2)^w →
      cdepth p*loglog n ≤ K*((n+2).log2+1)^j*(n+2).log2.sqrt →
      ∃ (R : Register) (q : Program (W ⊕ R.Wire)),
        Compiles p q ε ∧ depth q ≤ H*((n+2).log2+1)^j ∧ Fintype.card (W ⊕ R.Wire) ≤ C*(n+2)^E := by
  let A := cert.clocks
  let b := A*K+1+2*(j+1)+w
  obtain ⟨H,C,E,serial⟩ := serial_family vas a b w
  refine ⟨H*(A*K)*Assembly.depthBound,C,E,?_⟩
  intro n W _ _ p ε ar ep es ei width small
  obtain ⟨bs,z,hz,dep,sites,ord,act⟩ := partition_local cert p ar
  let T := (n+2).log2+1
  let t := (n+2).log2.sqrt
  have lp : 1 ≤ loglog n := by unfold loglog; omega
  have tp : 0 < t := Nat.sqrt_pos.mpr
    ((Nat.le_log2 (by omega)).2 (by omega : 2^1 ≤ n+2))
  have dd : cdepth p ≤ K*T^(j+1) := by
    refine (Nat.le_mul_of_pos_right _ lp).trans (small.trans ?_)
    rw [pow_succ,← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.sqrt_le_self _).trans (Nat.le_succ _))
  have budget := nc_sites n _ _ _ A K (j+1) w sites dd width
  obtain ⟨R,q,h,_,dq,wq⟩ := serial n bs ε ep es ei budget width ord
  have lim : H*bs.length*loglog n ⌈/⌉ t ≤ H*(A*K)*T^j := by
    apply (ceilDiv_le_iff_le_smul tp).2
    change H*bs.length*loglog n ≤ t*(H*(A*K)*T^j)
    calc
      _ ≤ H*(A*cdepth p)*loglog n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ dep)
      _ = (H*A)*(cdepth p*loglog n) := by ac_rfl
      _ ≤ (H*A)*(K*T^j*t) := Nat.mul_le_mul_left _ small
      _ = _ := by ac_rfl
  refine ⟨R,q,compiles_of_phase p q ε _ z hz act h,dq.trans ?_,wq⟩
  exact (Nat.mul_le_mul_right Assembly.depthBound lim).trans_eq
    (Nat.mul_right_comm (H*(A*K)) (T^j) Assembly.depthBound)

end
end DepthReduction.Exact.ApproxOrdinary

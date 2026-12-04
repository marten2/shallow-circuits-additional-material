module

public import DepthReduction.Exact.AmbientPhaseBlock

/-! # Hoisting phase-gradient preparations on private work registers -/

@[expose] public section

namespace DepthReduction.Exact.PhaseHoist

open Circuit LocalParallel GeneralizedParallel
open Paper.Composition (Register)

noncomputable section

variable {W A B : Type} [DecidableEq W] [DecidableEq A] [DecidableEq B]
  [Fintype W] [Fintype A] [Fintype B]

def isNative : CGate W → Prop
  | .native _ => True
  | _ => False

theorem native_of_test {p : CProgram W} (h : Gatewise isNative p) : NativePhase p := by
  intro l hl g hg
  have t := h l hl g hg
  cases g <;> first | trivial | exact t

theorem test_ofNative (p : Program W) : Gatewise isNative (ofNative p) := by
  intro l hl g hg
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hl
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hg
  trivial

theorem test_place {X : Type} [DecidableEq X] (e : X ↪ W) {p : CProgram X}
    (h : Gatewise isNative p) : Gatewise isNative (cplace e p) := by
  intro l hl g hg
  obtain ⟨l,hl',rfl⟩ := List.mem_map.mp hl
  obtain ⟨g,hg',rfl⟩ := List.mem_map.mp hg
  have t := h l hl' g hg'
  cases g <;> exact t

theorem test_append {p q : CProgram W} (hp : Gatewise isNative p) (hq : Gatewise isNative q) :
    Gatewise isNative (p++q) := fun l hl => (List.mem_append.mp hl).elim (hp l) (hq l)

theorem native_extract (p : CProgram W) (h : Gatewise isNative p) :
    ∃ r : Program W, ofNative r = p := by
  have clock (l : CLayer W) (ok : ∀ g ∈ l.gates, isNative g) :
      ∃ r : Layer W, CLayer.ofNative r = l := by
    have gates (gs : List (CGate W)) (ok : ∀ g ∈ gs, isNative g) :
        ∃ hs : List (Gate W), hs.map CGate.native = gs := by
      induction gs with
      | nil => exact ⟨[],rfl⟩
      | cons g gs ih =>
        obtain ⟨hs,e⟩ := ih (fun g hg => ok g (List.mem_cons_of_mem _ hg))
        have t := ok g List.mem_cons_self
        cases g with
        | native g => exact ⟨g::hs,by rw [List.map_cons,e]⟩
        | _ => exact False.elim t
    obtain ⟨gs,e⟩ := gates l.gates ok
    have d : gs.Pairwise (fun a b => Disjoint a.support b.support) := by
      have h := l.disjoint
      rw [← e] at h
      have hh := List.pairwise_map.mp h
      exact hh
    refine ⟨⟨gs,d⟩,?_⟩
    cases l with
    | mk l d' => cases e; rfl
  induction p with
  | nil => exact ⟨[],rfl⟩
  | cons l p ih =>
    obtain ⟨r,er⟩ := ih (fun l hl => h l (List.mem_cons_of_mem _ hl))
    obtain ⟨c,ec⟩ := clock l (h _ List.mem_cons_self)
    exact ⟨c::r,by change CLayer.ofNative c :: ofNative r = _; rw [ec,er]⟩

omit [Fintype W] in
theorem workspace_disjoint (S T : Finset W) (dis : Disjoint S T) :
    Disjoint ((workspace S A).map (leftWork (B := B)))
      ((workspace T B).map (rightWork (A := A))) := by
  rw [Finset.disjoint_left]
  intro i hi hj
  have hl := (workspace_left_mem S i).mp hi
  have hr := (workspace_right_mem T i).mp hj
  rcases i with x | (a|b)
  · exact Finset.disjoint_left.mp dis hl hr
  · exact hr
  · exact hl

omit [Fintype W] in
theorem workspace_union (S T : Finset W) :
    (workspace S A).map (leftWork (B := B)) ∪ (workspace T B).map (rightWork (A := A)) ⊆
      workspace (S ∪ T) (A ⊕ B) := by
  intro i hi
  rcases Finset.mem_union.mp hi with hi | hi
  · have h := (workspace_left_mem S i).mp hi
    rcases i with x | (a|b)
    · exact (workspace_inl (S∪T) x).mpr (Finset.mem_union_left _ h)
    · exact workspace_inr (S∪T) (Sum.inl a)
    · exact h.elim
  · have h := (workspace_right_mem T i).mp hi
    rcases i with x | (a|b)
    · exact (workspace_inl (S∪T) x).mpr (Finset.mem_union_right _ h)
    · exact h.elim
    · exact workspace_inr (S∪T) (Sum.inr b)

omit [Fintype W] in
theorem parallel_placed (test : CGate (W ⊕ (A ⊕ B)) → Prop)
    (p : CProgram (W ⊕ A)) (q : CProgram (W ⊕ B)) (S T : Finset W)
    (ps : OnWires p (workspace S A)) (qs : OnWires q (workspace T B)) (dis : Disjoint S T)
    (po : NativePhase p) (qo : NativePhase q)
    (pt : Gatewise test (cplace leftWork p)) (qt : Gatewise test (cplace rightWork q)) :
    ∃ r : CProgram (W ⊕ (A ⊕ B)), OnWires r (workspace (S ∪ T) (A ⊕ B)) ∧
      NativePhase r ∧ Gatewise test r ∧ cdepth r = max (cdepth p) (cdepth q) ∧
      ∀ ψ, crun r ψ = crun (cplace rightWork q) (crun (cplace leftWork p) ψ) := by
  obtain ⟨r,rw,ro,rt,rd,ra⟩ := zip_gatewise test _ _ _ _
    (placed_on leftWork p _ ps) (placed_on rightWork q _ qs)
    (workspace_disjoint S T dis) (nativePhase_place _ po) (nativePhase_place _ qo) pt qt
  exact ⟨r,fun l hl g hg => (rw l hl g hg).trans (workspace_union S T),
    ro,rt,by simpa only [cplace_depth] using rd,ra⟩

private theorem uniform_short (k : ℕ) :
    ∀ g ∈ (CLayer.ofNative (SignedCube.uniformLayer : Layer (Fin k))).gates, g.HadamardOrPhase := by
  intro g hg
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hg
  have h : t ∈ ((Finset.univ : Finset (Fin k)).toList).map (NativePauli.Kind.gate .H) := ht
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  trivial

private theorem gradient_short (k : ℕ) (θ : ℝ) :
    ∀ g ∈ (PhaseGradientBlock.gradientLayer k θ).gates, g.HadamardOrPhase := by
  intro g hg
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
  trivial

open PhaseGradientBlock in
theorem prepare_short (k : ℕ) (θ : ℝ) : ShortExterior (prepare k θ) := by
  intro l hl
  simp only [prepare,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl
  · exact uniform_short k
  · exact gradient_short k θ

open PhaseGradientBlock in
theorem unprepare_short (k : ℕ) (θ : ℝ) : ShortExterior (unprepare k θ) := by
  intro l hl
  simp only [unprepare,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl
  · exact gradient_short k (-θ)
  · exact uniform_short k

/-- An endpoint block with its two exteriors confined to its own
private work, and a purely native middle. -/
structure Pieces (S : Finset W) (R : Register) where
  pre : CProgram (W ⊕ R.Wire)
  mid : CProgram (W ⊕ R.Wire)
  post : CProgram (W ⊕ R.Wire)
  preOn : OnWires pre (workspace ∅ R.Wire)
  midOn : OnWires mid (workspace S R.Wire)
  postOn : OnWires post (workspace ∅ R.Wire)
  preOK : NativePhase pre
  midOK : Gatewise isNative mid
  postOK : NativePhase post
  preDepth : cdepth pre ≤ 2
  postDepth : cdepth post ≤ 2
  preShort : ShortExterior pre
  postShort : ShortExterior post

def Pieces.program {S : Finset W} {R : Register} (s : Pieces S R) : CProgram (W ⊕ R.Wire) :=
  s.pre ++ s.mid ++ s.post

theorem Pieces.supported {S : Finset W} {R : Register} (s : Pieces S R) : NativePhase s.program :=
  nativePhase_append (nativePhase_append s.preOK (native_of_test s.midOK)) s.postOK

omit [Fintype W] in
private theorem append_on {X : Type} [DecidableEq X] {p q : CProgram X} {S T : Finset X}
    (hp : OnWires p S) (hq : OnWires q T) : OnWires (p++q) (S∪T) := by
  intro l hl g hg
  rcases List.mem_append.mp hl with hl | hl
  · exact (hp l hl g hg).trans Finset.subset_union_left
  · exact (hq l hl g hg).trans Finset.subset_union_right

/-- Combine two blocks on one logical register. Both private exteriors
zip to two clocks, while the middle can run serially or, for disjoint
logical supports, in parallel. The full ambient action is preserved. -/
theorem Pieces.combine {S T : Finset W} {R U : Register} (p : Pieces S R) (q : Pieces T U)
    (par : Bool) (dis : par = true → Disjoint S T) :
    ∃ r : Pieces (S ∪ T) (R.sum U),
      cdepth r.mid ≤ (if par then max (cdepth p.mid) (cdepth q.mid) else cdepth p.mid+cdepth q.mid) ∧
      ∀ ψ, crun r.program ψ = crun (cserial p.program q.program) ψ := by
  let f : W ⊕ R.Wire ↪ W ⊕ (R.Wire ⊕ U.Wire) := leftWork
  let g : W ⊕ U.Wire ↪ W ⊕ (R.Wire ⊕ U.Wire) := rightWork
  obtain ⟨pre,preOn,preOK,preShort,preD,preAct⟩ :=
    parallel_placed CGate.HadamardOrPhase p.pre q.pre ∅ ∅ p.preOn q.preOn (by simp) p.preOK q.preOK
      (shortExterior_place _ p.preShort) (shortExterior_place _ q.preShort)
  obtain ⟨post,postOn,postOK,postShort,postD,postAct⟩ :=
    parallel_placed CGate.HadamardOrPhase p.post q.post ∅ ∅ p.postOn q.postOn (by simp) p.postOK q.postOK
      (shortExterior_place _ p.postShort) (shortExterior_place _ q.postShort)
  have middle :
      ∃ m : CProgram (W ⊕ (R.Wire ⊕ U.Wire)), OnWires m (workspace (S ∪ T) (R.Wire ⊕ U.Wire)) ∧
        Gatewise isNative m ∧
        cdepth m ≤ (if par then max (cdepth p.mid) (cdepth q.mid) else cdepth p.mid+cdepth q.mid) ∧
        ∀ ψ, crun m ψ = crun (cplace g q.mid) (crun (cplace f p.mid) ψ) := by
    cases hp : par
    · refine ⟨cplace f p.mid ++ cplace g q.mid,?_,test_append (test_place _ p.midOK) (test_place _ q.midOK),?_,crun_append _ _⟩
      · intro l hl a ha
        exact (append_on (placed_on f p.mid _ p.midOn) (placed_on g q.mid _ q.midOn) l hl a ha).trans
          (workspace_union S T)
      · rw [show cdepth (cplace f p.mid ++ cplace g q.mid) =
          cdepth (cplace f p.mid)+cdepth (cplace g q.mid) from List.length_append,cplace_depth,cplace_depth]
        simp
    · obtain ⟨m,mo,_,mt,md,ma⟩ := parallel_placed isNative p.mid q.mid S T p.midOn q.midOn
        (dis hp) (native_of_test p.midOK) (native_of_test q.midOK) (test_place _ p.midOK) (test_place _ q.midOK)
      exact ⟨m,mo,mt,by simp [md],ma⟩
  obtain ⟨mid,midOn,midOK,midD,midAct⟩ := middle
  refine ⟨⟨pre,mid,post,by simpa using preOn,midOn,by simpa using postOn,preOK,midOK,postOK,
    preD.le.trans (max_le p.preDepth q.preDepth),postD.le.trans (max_le p.postDepth q.postDepth),
    preShort,postShort⟩,midD,?_⟩
  intro ψ
  rw [cserial_eq]
  have commutePre (a : CProgram (W ⊕ R.Wire)) (V : Finset W)
      (hs : OnWires a (workspace V R.Wire)) (ok : NativePhase a) (ψ : Ket (W ⊕ (R.Wire ⊕ U.Wire))) :
      crun (cplace f a) (crun (cplace g q.pre) ψ) = crun (cplace g q.pre) (crun (cplace f a) ψ) :=
    commute _ _ _ _ (placed_on f a _ hs) (placed_on g q.pre _ q.preOn)
      (workspace_disjoint V ∅ (by simp)) (nativePhase_place _ ok) (nativePhase_place _ q.preOK) ψ
  have commutePost (ψ : Ket (W ⊕ (R.Wire ⊕ U.Wire))) :
      crun (cplace g q.mid) (crun (cplace f p.post) ψ) = crun (cplace f p.post) (crun (cplace g q.mid) ψ) :=
    commute _ _ _ _ (placed_on g q.mid _ q.midOn) (placed_on f p.post _ p.postOn)
      (workspace_disjoint ∅ T (by simp)).symm (nativePhase_place _ (native_of_test q.midOK))
      (nativePhase_place _ p.postOK) ψ
  change crun (pre++mid++post) ψ = _
  simp only [Pieces.program,place_append,crun_append,preAct,midAct,postAct]
  conv_rhs =>
    rw [← commutePre p.post ∅ p.postOn p.postOK,← commutePre p.mid S p.midOn (native_of_test p.midOK),commutePost]

structure Block (S : Finset W) (u : Ket W →ₗ[ℂ] Ket W) (a : ℂ) where
  work : Register
  parts : Pieces S work
  zero : ∀ ψ, FreshBlocks.block (crun parts.program) ψ = a • u ψ

def Block.toModule {S : Finset W} {u : Ket W →ₗ[ℂ] Ket W} {a : ℂ} (b : Block S u a) :
    PhysicalBlocks.Module W :=
  ⟨⟨b.work,crun b.parts.program,
    fun z ψ => by simpa only [crunLinear_apply] using (crunLinear b.parts.program).map_smul z ψ,
    u,fun z ψ => u.map_smul z ψ,a,b.zero⟩,b.parts.program,b.parts.supported,fun _ => rfl⟩

theorem Block.combine {S T : Finset W} {u v : Ket W →ₗ[ℂ] Ket W} {a b : ℂ}
    (p : Block S u a) (q : Block T v b) (par : Bool) (dis : par = true → Disjoint S T) :
    ∃ r : Block (S∪T) (v.comp u) (b*a),
      Fintype.card r.work.Wire = Fintype.card p.work.Wire+Fintype.card q.work.Wire ∧
      cdepth r.parts.mid ≤
        (if par then max (cdepth p.parts.mid) (cdepth q.parts.mid) else cdepth p.parts.mid+cdepth q.parts.mid) := by
  obtain ⟨r,d,h⟩ := p.parts.combine q.parts par dis
  refine ⟨⟨p.work.sum q.work,r,?_⟩,by
    change Fintype.card (p.work.Wire ⊕ q.work.Wire) = _
    rw [Fintype.card_sum],d⟩
  intro ψ
  let m := p.toModule.then q.toModule
  have cmp : crun r.program = m.spec.apply := by
    funext x
    rw [h]
    exact m.realizes x
  rw [cmp]
  exact m.spec.correct ψ

theorem Block.empty (a : Finset W) :
    ∃ r : Block a (LinearMap.id : Ket W →ₗ[ℂ] Ket W) 1,
      Fintype.card r.work.Wire = 0 ∧ cdepth r.parts.mid = 0 := by
  let R : Register := ⟨Empty,inferInstance,inferInstance⟩
  have blank (s : Finset (W ⊕ Empty)) : OnWires [] s := by intro l h; cases h
  let p : Pieces a R := ⟨[],[],[],blank _,blank _,blank _,nativePhase_ofNative [],
    test_ofNative [],nativePhase_ofNative [],Nat.zero_le _,Nat.zero_le _,by simp [ShortExterior],by simp [ShortExterior]⟩
  refine ⟨⟨R,p,?_⟩,by change Fintype.card Empty = 0; simp,rfl⟩
  intro ψ
  funext x
  change cleanInput (A := Empty) ψ (Sum.elim x (fun _ => false)) = _
  simp [cleanInput]

theorem native_block (g : Gate W) :
    ∃ r : Block g.support (CGate.native g).linear 1,
      Fintype.card r.work.Wire = 0 ∧ cdepth r.parts.mid ≤ 1 := by
  let R : Register := ⟨Empty,inferInstance,inferInstance⟩
  let p : CProgram W := ofNative [⟨[g],by simp⟩]
  let e : W ↪ W ⊕ Empty := Function.Embedding.inl
  have blank (s : Finset (W ⊕ Empty)) : OnWires [] s := by intro l h; cases h
  have h : OnWires p g.support := by
    intro l hl a ha
    obtain rfl := List.mem_singleton.mp hl
    obtain rfl := List.mem_singleton.mp ha
    exact Finset.Subset.rfl
  let r : Pieces g.support R := ⟨[],cplace e p,[],blank _,
    fun l hl g hg => (placed_on e p _ h l hl g hg).trans Finset.subset_union_left,blank _,
    nativePhase_ofNative [],test_place _ (test_ofNative _),nativePhase_ofNative [],
    Nat.zero_le _,Nat.zero_le _,by simp [ShortExterior],by simp [ShortExterior]⟩
  refine ⟨⟨R,r,?_⟩,by change Fintype.card Empty = 0; simp,Nat.le_refl 1⟩
  intro ψ
  funext x
  change crun (cplace e p) (cleanInput ψ) (Sum.elim x (fun _ => false)) = _
  rw [crun_idle_clean p (nativePhase_ofNative _)]
  change cleanInput (A := Empty) (g.act ψ) (Sum.elim x (fun _ => false)) = (1 : ℂ) * g.act ψ x
  simp [cleanInput]

def middleDepth : ℕ := 35*Manuscript.depthBound+123+Arithmetic.incrementDepth

def amplitude (k : ℕ) : ℂ := 1-((2 : ℂ)^k)⁻¹

def gatePhases (g : CGate W) : ℕ :=
  match g with
  | .phase .. => 1
  | _ => 0

def phases (gs : List (CGate W)) : ℕ := (gs.map gatePhases).sum

def circuitPhases (p : CProgram W) : ℕ := (p.map fun l => phases l.gates).sum

open PhaseGradientBlock AmbientPhaseBlock in
theorem gate_block_uniform :
    ∃ C E A B : ℕ, ∀ {W : Type} [DecidableEq W] [Fintype W], ∀ (k : ℕ) (g : CGate W), g.NativePhase →
      ∃ r : Block g.support g.linear (amplitude k ^ gatePhases g),
        Fintype.card r.work.Wire ≤ gatePhases g *
          (2+k + (k+C*(k+5)^E) + Arithmetic.incrementWidth A B k) ∧
        cdepth r.parts.mid ≤ middleDepth := by
  obtain ⟨C,E,A,B,H⟩ := ambient_phase_block_uniform
  refine ⟨C,E,A,B,fun {W} _ _ k g ok => ?_⟩
  cases g with
  | native g =>
    obtain ⟨r,w,d⟩ := native_block g
    exact ⟨r,by simp [w,gatePhases],d.trans (by unfold middleDepth; omega)⟩
  | phase i θ =>
    obtain ⟨R,p,w,h⟩ := H (W := W) k
    obtain ⟨on,_,d,act⟩ := h i θ
    let A' := Workspace k R.Wire
    let S : Register := ⟨Workspace k R.Wire,inferInstance,inferInstance⟩
    let f : Unit ⊕ A' ↪ W ⊕ A' := includeWork (port i)
    let e : Fin k ↪ Unit ⊕ A' := Function.Embedding.inl.trans (exteriorLayout k R.Wire).toEmbedding
    let pre := cplace f (exterior (prepare k θ))
    let post := cplace f (exterior (unprepare k θ))
    let mid := cplace f (ofNative (p.map (Layer.rename (middleLayout k R.Wire).toEmbedding)))
    have site : Finset.univ.map (port i) ⊆ {i} := by
      intro j hj
      obtain ⟨⟨⟩,_,rfl⟩ := Finset.mem_map.mp hj
      exact Finset.mem_singleton_self _
    have extOn (q : CProgram (Fin k)) :
        OnWires (cplace f (exterior q)) (workspace ∅ A') := by
      change OnWires (cplace f (cplace e q)) _
      rw [cplace_comp]
      intro l hl g hg
      apply (onWires_place _ q l hl g hg).trans
      intro j hj
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hj
      exact workspace_inr ∅ (Sum.inl j)
    let r : Pieces {i} S :=
      ⟨pre,mid,post,extOn _,onWires_include _ _ _ site,extOn _,
        nativePhase_place _ (nativePhase_place _ (prepare_nativePhase _ _)),
        test_place _ (test_ofNative _),
        nativePhase_place _ (nativePhase_place _ (unprepare_nativePhase _ _)),
        by change cdepth (cplace f (cplace e (prepare k θ))) ≤ 2
           rw [cplace_depth,cplace_depth]; exact Nat.le_refl 2,
        by change cdepth (cplace f (cplace e (unprepare k θ))) ≤ 2
           rw [cplace_depth,cplace_depth]; exact Nat.le_refl 2,
        shortExterior_place f (shortExterior_place e (prepare_short k θ)),
        shortExterior_place f (shortExterior_place e (unprepare_short k θ))⟩
    have eq : r.program = cplace f (physical θ p) := by
      simp only [Pieces.program,r,pre,mid,post,physical,place_append]
    refine ⟨⟨S,r,fun ψ => ?_⟩,?_,?_⟩
    · rw [show (CGate.phase i θ).linear ψ = (CGate.phase i θ).act ψ from rfl]
      simpa only [Pieces.program,r,pre,mid,post,f,physical,place_append,gatePhases,pow_one,amplitude] using act ψ
    · change Fintype.card (Workspace k R.Wire) ≤ 1*_
      rwa [one_mul]
    · change cdepth (cplace f (ofNative (p.map (Layer.rename (middleLayout k R.Wire).toEmbedding)))) ≤ _
      rw [cplace_depth,cdepth_ofNative,show depth (p.map (Layer.rename (middleLayout k R.Wire).toEmbedding)) =
          depth p from List.length_map _]
      rw [cplace_depth,physical_depth] at d
      unfold middleDepth
      omega
  | «local» | mcx | cnz => exact False.elim ok

theorem phases_le_length (gs : List (CGate W)) : phases gs ≤ gs.length := by
  induction gs with
  | nil => exact Nat.le_refl 0
  | cons g gs ih =>
    have h : gatePhases g ≤ 1 := by cases g <;> simp [gatePhases]
    exact Nat.add_le_add h ih |>.trans (by simp [Nat.add_comm])

theorem circuitPhases_le (p : CProgram W) (ok : NativePhase p) :
    circuitPhases p ≤ cdepth p*Fintype.card W := by
  have layer (gs : List (CGate W)) (dis : gs.Pairwise (fun a b => Disjoint a.support b.support))
      (ok : ∀ g ∈ gs, g.NativePhase) : phases gs ≤ (gateWires gs).card := by
    induction gs with
    | nil => exact Nat.le_refl 0
    | cons g gs ih =>
      obtain ⟨dg,ds⟩ := List.pairwise_cons.mp dis
      have d : Disjoint g.support (gateWires gs) := disjoint_foldr g gs dg
      have hp : gatePhases g ≤ g.support.card := by
        cases g <;> simp [gatePhases,CGate.support]
      have ht := ih ds (fun a ha => ok a (List.mem_cons_of_mem _ ha))
      change gatePhases g+phases gs ≤ (g.support ∪ gateWires gs).card
      rw [Finset.card_union_of_disjoint d]
      exact Nat.add_le_add hp ht
  induction p with
  | nil => simp [circuitPhases,cdepth]
  | cons l p ih =>
    have hs := (layer l.gates l.disjoint (ok _ List.mem_cons_self)).trans (Finset.card_le_univ _)
    have ht := ih (fun l hl => ok l (List.mem_cons_of_mem _ hl))
    change phases l.gates + circuitPhases p ≤ (p.length+1)*Fintype.card W
    rw [Nat.succ_mul,add_comm]
    exact Nat.add_le_add ht hs

/-- Hoisted common layout for an arbitrary native/phase program.
Preparations are zipped across all occurrences, and native
replacements are zipped within each source clock. -/
theorem hoist_program_uniform :
    ∃ C E A B : ℕ, ∀ {W : Type} [DecidableEq W] [Fintype W], ∀ k (p : CProgram W), NativePhase p →
      ∃ r : Block Finset.univ (crunLinear p) (amplitude k ^ circuitPhases p),
        Fintype.card r.work.Wire ≤ circuitPhases p *
          (2+k + (k+C*(k+5)^E) + Arithmetic.incrementWidth A B k) ∧
        cdepth r.parts.mid ≤ middleDepth*cdepth p := by
  obtain ⟨C,E,A,B,H⟩ := gate_block_uniform
  refine ⟨C,E,A,B,fun {W} _ _ k p ok => ?_⟩
  let M := 2+k + (k+C*(k+5)^E) + Arithmetic.incrementWidth A B k
  have makeLayer (gs : List (CGate W))
      (dis : gs.Pairwise (fun a b => Disjoint a.support b.support))
      (ok : ∀ g ∈ gs, g.NativePhase) :
      ∃ r : Block (gateWires gs) (csweepLinear gs) (amplitude k ^ phases gs),
        Fintype.card r.work.Wire ≤ phases gs*M ∧ cdepth r.parts.mid ≤ middleDepth := by
    induction gs with
    | nil =>
      obtain ⟨r,w,d⟩ := Block.empty (W := W) ∅
      exact ⟨r,by rw [w]; exact Nat.zero_le _,by rw [d]; exact Nat.zero_le _⟩
    | cons g gs ih =>
      obtain ⟨dg,ds⟩ := List.pairwise_cons.mp dis
      obtain ⟨a,aw,ad⟩ := H k g (ok _ List.mem_cons_self)
      obtain ⟨b,bw,bd⟩ := ih ds (fun t ht => ok t (List.mem_cons_of_mem _ ht))
      obtain ⟨r,rw,rd⟩ := a.combine b true (fun _ => disjoint_foldr g gs dg)
      have ea : amplitude k ^ phases (g::gs) = amplitude k ^ phases gs * amplitude k ^ gatePhases g := by
        change amplitude k ^ (gatePhases g+phases gs) = _
        rw [pow_add,mul_comm]
      rw [ea]
      refine ⟨r,?_,rd.trans (max_le ad bd)⟩
      rw [rw]
      change _ ≤ (gatePhases g+phases gs)*M
      rw [Nat.add_mul]
      exact Nat.add_le_add aw bw
  induction p with
  | nil =>
    obtain ⟨r,w,d⟩ := Block.empty (W := W) Finset.univ
    exact ⟨r,by rw [w]; exact Nat.zero_le _,by rw [d]; exact Nat.zero_le _⟩
  | cons l p ih =>
    obtain ⟨a,aw,ad⟩ := makeLayer l.gates l.disjoint (ok _ List.mem_cons_self)
    obtain ⟨b,bw,bd⟩ := ih (fun l hl => ok l (List.mem_cons_of_mem _ hl))
    obtain ⟨r,rw,rd⟩ := a.combine b false (by simp)
    have ea : amplitude k ^ circuitPhases (l::p) = amplitude k ^ circuitPhases p * amplitude k ^ phases l.gates := by
      change amplitude k ^ (phases l.gates+circuitPhases p) = _
      rw [pow_add,mul_comm]
    have eS : gateWires l.gates ∪ (Finset.univ : Finset W) = Finset.univ :=
      Finset.union_eq_right.mpr (Finset.subset_univ _)
    rw [ea,← eS]
    refine ⟨r,?_,?_⟩
    · rw [rw]
      change _ ≤ (phases l.gates+circuitPhases p)*M
      rw [Nat.add_mul]
      exact Nat.add_le_add aw bw
    · change cdepth r.parts.mid ≤ middleDepth*(p.length+1)
      rw [Nat.mul_succ,add_comm]
      exact rd.trans (Nat.add_le_add ad bd)

def isNativeB : CGate W → Bool
  | .native _ => true
  | _ => false

/-- Split mixed clocks into separated native and continuous phase clocks. -/
theorem separate (p : CProgram W) (ok : NativePhase p) :
    ∃ q : CProgram W, SeparatedClocks q ∧ cdepth q ≤ 2*cdepth p ∧ ∀ ψ, crun q ψ = crun p ψ := by
  induction p with
  | nil => exact ⟨[],separated_ofNative [],Nat.zero_le _,fun _ => rfl⟩
  | cons l p ih =>
    obtain ⟨q,qs,qd,eq⟩ := ih (fun m hm => ok m (List.mem_cons_of_mem _ hm))
    let l1 : CLayer W := ⟨l.gates.filter isNativeB,l.disjoint.filter _⟩
    let l2 : CLayer W := ⟨l.gates.filter (fun g => !isNativeB g),l.disjoint.filter _⟩
    have h1 : Gatewise isNative [l1] := by
      intro m hm g hg
      obtain rfl := List.mem_singleton.mp hm
      have r : isNativeB g = true := (List.mem_filter.mp hg).2
      cases g <;> simp_all [isNativeB,isNative]
    obtain ⟨r,er⟩ := native_extract [l1] h1
    have s1 : SeparatedClocks [l1] := er ▸ separated_ofNative r
    have s2 : SeparatedClocks [l2] := by
      intro m hm
      obtain rfl := List.mem_singleton.mp hm
      right
      intro g hg
      obtain ⟨mem,phase⟩ := List.mem_filter.mp hg
      have ng := ok l List.mem_cons_self _ mem
      cases g <;> simp_all [isNativeB,CGate.PhaseOnly,CGate.NativePhase]
    refine ⟨[l1,l2]++q,separated_append (separated_append s1 s2) qs,?_,?_⟩
    · change q.length+2 ≤ 2*(p.length+1)
      change q.length ≤ 2*p.length at qd
      omega
    · intro ψ
      rw [crun_append,eq]
      change crun p (csweep l2.gates (csweep l1.gates ψ)) = crun p (csweep l.gates ψ)
      rw [sweep_partition l.gates isNativeB l.disjoint (ok _ List.mem_cons_self)]

end
end DepthReduction.Exact.PhaseHoist

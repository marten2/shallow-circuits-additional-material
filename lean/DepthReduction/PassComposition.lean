module

public import DepthReduction.DirtyToClean

/-! # Composing physical pairing passes

A pass certificate describes the old and new operators on arbitrary inputs,
including all registers retained from earlier passes. Each pass adds a fresh
register with a native preparation. Composition moves both preparations to
the front and tensors their transcript states.
-/

@[expose] public section

namespace DepthReduction.Paper.Composition
open Circuit NativeBank

structure Register where
  Wire : Type
  finite : Fintype Wire
  decidable : DecidableEq Wire

attribute [instance] Register.finite Register.decidable

abbrev Register.sum (a b : Register) : Register :=
  ⟨a.Wire ⊕ b.Wire,inferInstance,inferInstance⟩

structure Active extends Register where
  op : Ket Wire → Ket Wire

/-- One native exterior circuit on each side of a logical replacement. The
common transcript may contain record-dependent phases. -/
structure Pass (old new : Active) where
  resource : Register
  layout : old.Wire ⊕ resource.Wire ≃ new.Wire
  prep : Program resource.Wire
  before : Program new.Wire
  after : Program new.Wire
  transcript : Ket resource.Wire
  correct : ∀ ψ, run after (new.op (run before
    (relabel layout (tensor ψ (run prep (basis fun _ => false)))))) =
    relabel layout (tensor (old.op ψ) transcript)
  /-- A program returning the prepared register to zero. The default
  reverses the preparation gate by gate. -/
  unprep : Program resource.Wire := Inverse.program prep
  restores : run unprep (run prep (basis fun _ => false)) = basis fun _ => false := by
    exact Inverse.cancel _ _

def combinedLayout {A B C R S : Type} (e : A ⊕ R ≃ B) (f : B ⊕ S ≃ C) : A ⊕ (R ⊕ S) ≃ C :=
  (((Equiv.sumAssoc A R S).symm).trans (Equiv.sumCongr e (Equiv.refl S))).trans f

theorem combined_tensor {A B C R S : Type} (e : A ⊕ R ≃ B) (f : B ⊕ S ≃ C)
    (x : Ket A) (v : Ket R) (w : Ket S) :
    relabel (combinedLayout e f) (tensor x (tensor v w)) =
      relabel f (tensor (relabel e (tensor x v)) w) := by
  funext y
  change _ * (_ * _) = (_ * _) * _
  exact (mul_assoc ..).symm

noncomputable def Pass.append {x y z : Active} (u : Pass x y) (v : Pass y z) : Pass x z where
  resource := u.resource.sum v.resource
  layout := combinedLayout u.layout v.layout
  prep := parallel u.prep v.prep
  before := (parallel u.before ([] : Program v.resource.Wire)).map (Layer.rename v.layout.toEmbedding) ++ v.before
  after := v.after ++ (parallel u.after ([] : Program v.resource.Wire)).map (Layer.rename v.layout.toEmbedding)
  transcript := tensor u.transcript v.transcript
  correct := by
    intro ψ
    let r := u.resource.Wire
    let s := v.resource.Wire
    have vacuum : basis (fun _ : r ⊕ s => false) =
        tensor (basis (fun _ : r => false)) (basis (fun _ : s => false)) := by
      rw [← tensor_basis]
      congr 1
      funext j; cases j <;> rfl
    change run (_ ++ _) (z.op (run (_ ++ _) (relabel (combinedLayout u.layout v.layout)
      (tensor ψ (run (parallel u.prep v.prep) (basis (fun _ : r ⊕ s => false))))))) = _
    rw [vacuum,parallel_run,combined_tensor,run_append,run_append,rename_run,parallel_run,run_nil,
      v.correct,rename_run,parallel_run,run_nil,u.correct]
    exact (combined_tensor u.layout v.layout (x.op ψ) u.transcript v.transcript).symm
  unprep := parallel u.unprep v.unprep
  restores := by
    have vacuum : basis (fun _ : u.resource.Wire ⊕ v.resource.Wire => false) =
        tensor (basis (fun _ : u.resource.Wire => false)) (basis (fun _ : v.resource.Wire => false)) := by
      rw [← tensor_basis]
      congr 1
      funext j; cases j <;> rfl
    rw [vacuum,parallel_run,parallel_run,u.restores,v.restores]

/-- A finite nonempty sequence of checked replacements, in execution order. -/
inductive Chain (x : Active) : Active → Type 1 where
  | first {y : Active} (u : Pass x y) : Chain x y
  | snoc {y z : Active} (s : Chain x y) (v : Pass y z) : Chain x z

noncomputable def Chain.fold {x y : Active} : Chain x y → Pass x y
  | .first u => u
  | .snoc s v => s.fold.append v

def Chain.prepDepths {x y : Active} : Chain x y → List ℕ
  | .first u => [depth u.prep]
  | .snoc s v => depth v.prep :: s.prepDepths

def Chain.unprepDepths {x y : Active} : Chain x y → List ℕ
  | .first u => [depth u.unprep]
  | .snoc s v => depth v.unprep :: s.unprepDepths

theorem Chain.unprep_depth {x y : Active} (s : Chain x y) :
    depth s.fold.unprep = s.unprepDepths.foldr max 0 := by
  induction s with
  | first u => simp [Chain.fold,Chain.unprepDepths]; rfl
  | snoc s v ih =>
    change depth (parallel s.fold.unprep v.unprep) = max (depth v.unprep) (s.unprepDepths.foldr max 0)
    rw [Circuit.parallel_depth,ih,max_comm]

theorem Chain.parallel_depth {x y : Active} (s : Chain x y) :
    depth s.fold.prep = s.prepDepths.foldr max 0 := by
  induction s with
  | first u => simp [Chain.fold,Chain.prepDepths]; rfl
  | snoc s v ih =>
    change depth (parallel s.fold.prep v.prep) = max (depth v.prep) (s.prepDepths.foldr max 0)
    rw [Circuit.parallel_depth,ih,max_comm]

def Chain.resourceWidths {x y : Active} : Chain x y → List ℕ
  | .first u => [Fintype.card u.resource.Wire]
  | .snoc s v => Fintype.card v.resource.Wire :: s.resourceWidths

theorem Chain.resource_width {x y : Active} (s : Chain x y) :
    Fintype.card s.fold.resource.Wire = s.resourceWidths.sum := by
  induction s with
  | first u => simp [Chain.fold,Chain.resourceWidths]; rfl
  | snoc s v ih =>
    change Fintype.card (s.fold.resource.Wire ⊕ v.resource.Wire) = _ + _
    rw [Fintype.card_sum,ih,Nat.add_comm]; rfl

/-- Recognize the native Clifford gate alphabet of an exterior. -/
def CliffordProgram {I : Type} [DecidableEq I] (p : Program I) : Prop :=
  ∀ l ∈ p, ∀ g ∈ l.gates, FlagEncoding.tWire g = none

private theorem rename_clifford {I J : Type} [DecidableEq I] [DecidableEq J]
    (e : I ↪ J) {g : Gate I} (h : FlagEncoding.tWire g = none) :
    FlagEncoding.tWire (g.rename e) = none := by
  cases g <;> simp_all [FlagEncoding.tWire,Gate.rename]

theorem CliffordProgram.rename {I J : Type} [DecidableEq I] [DecidableEq J] {p : Program I}
    (h : CliffordProgram p) (e : I ↪ J) : CliffordProgram (p.map (Layer.rename e)) := by
  intro l hl g hg
  obtain ⟨l,hsrc,rfl⟩ := List.mem_map.mp hl
  obtain ⟨g,hgate,rfl⟩ := List.mem_map.mp hg
  exact rename_clifford e (h l hsrc g hgate)

theorem CliffordProgram.pad {I J : Type} [DecidableEq I] [DecidableEq J] {p : Program I}
    (h : CliffordProgram p) : CliffordProgram (parallel p ([] : Program J)) := by
  have eq : parallel p ([] : Program J) = p.map (parallelLayer · idle) := by cases p <;> rfl
  rw [eq]; intro l hl g hg
  obtain ⟨l,hsrc,rfl⟩ := List.mem_map.mp hl
  simp only [parallelLayer,Layer.rename,idle,List.map_nil,List.append_nil] at hg
  obtain ⟨g,hgate,rfl⟩ := List.mem_map.mp hg
  exact rename_clifford _ (h l hsrc g hgate)

theorem CliffordProgram.append {I : Type} [DecidableEq I] {p q : Program I}
    (h : CliffordProgram p) (h' : CliffordProgram q) : CliffordProgram (p++q) := by
  intro l hl
  exact (List.mem_append.mp hl).elim (h l) (h' l)

def Pass.cliffords {x y : Active} (s : Pass x y) : Prop :=
  CliffordProgram s.before ∧ CliffordProgram s.after

theorem Pass.append_cliffords {x y z : Active} (u : Pass x y) (v : Pass y z)
    (hu : u.cliffords) (hv : v.cliffords) : (u.append v).cliffords :=
  ⟨(hu.1.pad.rename _).append hv.1,hv.2.append (hu.2.pad.rename _)⟩

def Chain.cliffords {x y : Active} : Chain x y → Prop
  | .first u => u.cliffords
  | .snoc s v => s.cliffords ∧ v.cliffords

theorem Chain.fold_cliffords {x y : Active} (s : Chain x y) (h : s.cliffords) : s.fold.cliffords := by
  induction s with
  | first u => exact h
  | snoc s v ih => exact Pass.append_cliffords _ _ (ih h.1) h.2

/-- Execute a verified terminal native program and return to the initial
logical naming. The physical output includes all accumulated transcripts. -/
noncomputable def Pass.program {x y : Active} (s : Pass x y) (mid : Program y.Wire) :
    Program (x.Wire ⊕ s.resource.Wire) :=
  parallel [] s.prep ++ (s.before ++ mid ++ s.after).map (Layer.rename s.layout.symm.toEmbedding)

theorem Pass.program_exact {x y : Active} (s : Pass x y) (mid : Program y.Wire)
    (terminal : ∀ φ, run mid φ = y.op φ) (ψ : Ket x.Wire) :
    run (s.program mid) (cleanInput ψ) = tensor (x.op ψ) s.transcript := by
  rw [Pass.program,run_append,clean_tensor,parallel_run,run_nil]
  let st := tensor ψ (run s.prep (basis fun _ => false))
  have eq (χ : Ket (x.Wire ⊕ s.resource.Wire)) : relabel s.layout.symm (relabel s.layout χ) = χ := by
    funext v
    apply congrArg χ
    funext j
    simp [Function.comp_def]
  change run _ st = _
  conv_lhs => arg 2; rw [← eq st]
  rw [rename_run,run_append,run_append,terminal,s.correct,eq]

theorem Pass.program_depth {x y : Active} (s : Pass x y) (mid : Program y.Wire) :
    depth (s.program mid) = depth s.prep + depth s.before + depth mid + depth s.after := by
  have h := parallel_depth ([] : Program x.Wire) s.prep
  simp only [Pass.program,depth,List.length_append,List.length_map,List.length_nil,Nat.zero_max] at *
  omega

/-- Undo the exteriors and the terminal gate by gate, then return the
fresh register to zero with the pass's own program. -/
noncomputable def Pass.unprogram {x y : Active} (s : Pass x y) (mid : Program y.Wire) :
    Program (x.Wire ⊕ s.resource.Wire) :=
  Inverse.program ((s.before ++ mid ++ s.after).map (Layer.rename s.layout.symm.toEmbedding)) ++
    parallel [] s.unprep

theorem Pass.unprogram_exact {x y : Active} (s : Pass x y) (mid : Program y.Wire) (ψ : Ket x.Wire) :
    run (s.unprogram mid) (run (s.program mid) (cleanInput ψ)) = cleanInput ψ := by
  rw [Pass.program,Pass.unprogram,run_append,run_append,Inverse.cancel,clean_tensor,parallel_run,
    parallel_run,run_nil,run_nil,s.restores]

theorem Pass.unprogram_depth {x y : Active} (s : Pass x y) (mid : Program y.Wire) :
    depth (s.unprogram mid) =
      4*(depth s.before + depth mid + depth s.after) + depth s.unprep := by
  have h := parallel_depth ([] : Program x.Wire) s.unprep
  have inv := Inverse.depth_program
    ((s.before ++ mid ++ s.after).map (Layer.rename s.layout.symm.toEmbedding))
  simp only [Pass.unprogram,depth,List.length_append,List.length_map,List.length_nil,Nat.zero_max] at *
  omega

/-- Replace each full exterior by an equivalent native program after the
passes have been combined. -/
def Pass.exteriors {x y : Active} (s : Pass x y) (before after : Program y.Wire)
    (hin : ∀ φ, run before φ = run s.before φ) (hout : ∀ φ, run after φ = run s.after φ) :
    Pass x y :=
  {s with
    before := before
    after := after
    correct := fun ψ => by rw [hin,hout,s.correct]}

noncomputable def physical (a : Register) (p : Program a.Wire) : Active := {a with op := run p}

/-- The final active bank compiler may use new private workspace. It becomes a
last pass whose preparation and exteriors all have depth zero. -/
noncomputable def terminal (y : Active) (a : Register) (mid : Program (y.Wire ⊕ a.Wire))
    (h : ∀ ψ, run mid (cleanInput ψ) = cleanInput (y.op ψ)) :
    Pass y (physical (y.toRegister.sum a) mid) where
  resource := a
  layout := Equiv.refl _
  prep := []
  before := []
  after := []
  transcript := basis fun _ => false
  correct := by
    intro ψ
    change run mid (tensor ψ (basis fun _ => false)) = tensor (y.op ψ) (basis fun _ => false)
    rw [← clean_tensor,h,clean_tensor]

/-- Move the two collected exteriors into the operator supplied to a
terminal native implementation. Its surrounding pass retains only preparation. -/
noncomputable abbrev Pass.core {x y : Active} (s : Pass x y) : Active :=
  { y with op := fun φ => run s.after (y.op (run s.before φ)) }

noncomputable def Pass.preparation {x y : Active} (s : Pass x y) : Pass x s.core where
  resource := s.resource
  layout := s.layout
  prep := s.prep
  before := []
  after := []
  transcript := s.transcript
  correct := s.correct
  unprep := s.unprep
  restores := s.restores

/-- Native synthesis of the two exteriors and terminal with private,
disjoint zero workspace for each of the three compilers. -/
def compiledCore {I A B C : Type} [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (l : Program (I ⊕ A)) (m : Program (I ⊕ B)) (r : Program (I ⊕ C)) :=
  onSharedData l (onSharedData m r)

theorem compiledCore_exact {x y : Active} (s : Pass x y) (a b c : Register)
    (l : Program (y.Wire ⊕ a.Wire)) (m : Program (y.Wire ⊕ b.Wire)) (r : Program (y.Wire ⊕ c.Wire))
    (hl : ∀ φ, run l (cleanInput φ) = cleanInput (run s.before φ))
    (hm : ∀ φ, run m (cleanInput φ) = cleanInput (y.op φ))
    (hr : ∀ φ, run r (cleanInput φ) = cleanInput (run s.after φ))
    (φ : Ket y.Wire) :
    run (compiledCore l m r) (cleanInput φ) = cleanInput (s.core.op φ) :=
  onSharedData_exact _ _ _ _ hl (onSharedData_exact _ _ _ _ hm hr) φ

theorem compiledCore_depth {I A B C : Type} [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (l : Program (I ⊕ A)) (m : Program (I ⊕ B)) (r : Program (I ⊕ C)) :
    depth (compiledCore l m r) = depth l + depth m + depth r := by
  rw [compiledCore,onSharedData_depth,onSharedData_depth,Nat.add_assoc]

private theorem clean_smul {I A : Type} [Fintype A] (z : ℂ) (ψ : Ket I) :
    cleanInput (A := A) (z • ψ) = z • cleanInput ψ := by
  funext v; simp [cleanInput,smul_eq_mul,mul_ite]

private theorem clean_inj {I A : Type} [Fintype A] :
    Function.Injective (cleanInput (L := I) (A := A)) := by
  intro ψ φ h; funext v
  simpa [cleanInput,Function.comp_def] using congrFun h (Sum.elim v (fun _ => false))

private theorem clean_scaled {I A : Type} [Fintype A] [DecidableEq I] [DecidableEq A]
    (p : Program (I ⊕ A)) (U : Ket I → Ket I)
    (h : ∀ ψ, run p (cleanInput ψ) = cleanInput (U ψ)) (z : ℂ) (ψ : Ket I) :
    U (z • ψ) = z • U ψ := by
  apply clean_inj (A := A)
  rw [← h,clean_smul,clean_smul,← linearRun_apply,map_smul,linearRun_apply,h]

theorem compiledCore_phase {x y : Active} (s : Pass x y) (a b c : Register)
    (l : Program (y.Wire ⊕ a.Wire)) (m : Program (y.Wire ⊕ b.Wire)) (r : Program (y.Wire ⊕ c.Wire))
    (z t : ℂ)
    (hl : ∀ φ, run l (cleanInput φ) = z • cleanInput (run s.before φ))
    (hm : ∀ φ, run m (cleanInput φ) = cleanInput (y.op φ))
    (hr : ∀ φ, run r (cleanInput φ) = t • cleanInput (run s.after φ)) (φ : Ket y.Wire) :
    run (compiledCore l m r) (cleanInput φ) = (t*z) • cleanInput (s.core.op φ) := by
  have left (ψ) := (hl ψ).trans (clean_smul ..).symm
  have right (ψ) := (hr ψ).trans (clean_smul ..).symm
  rw [compiledCore,onSharedData_exact _ _ _ _ left (onSharedData_exact _ _ _ _ hm right),
    clean_scaled m _ hm,← linearRun_apply s.after,map_smul,linearRun_apply,smul_smul,clean_smul]

noncomputable def terminalPhase (y : Active) (a : Register) (mid : Program (y.Wire ⊕ a.Wire))
    (z : ℂ) (h : ∀ ψ, run mid (cleanInput ψ) = z • cleanInput (y.op ψ)) :
    Pass y (physical (y.toRegister.sum a) mid) where
  resource := a
  layout := Equiv.refl _
  prep := []
  before := []
  after := []
  transcript := z • basis fun _ => false
  correct := by
    intro ψ
    change run mid (tensor ψ (basis fun _ => false)) = tensor (y.op ψ) (z • basis fun _ => false)
    rw [← clean_tensor,h,clean_tensor]
    funext x
    simp [tensor,smul_eq_mul,mul_left_comm]

/-- The global phases from the two exterior Clifford compilers are absorbed
into the fresh transcript, then removed along with it in restoration. -/
noncomputable def Pass.lower {x y : Active} (s : Pass x y) (a b c : Register)
    (l : Program (y.Wire ⊕ a.Wire)) (m : Program (y.Wire ⊕ b.Wire)) (r : Program (y.Wire ⊕ c.Wire))
    (hl : Clean l (run s.before))
    (hm : ∀ φ, run m (cleanInput φ) = cleanInput (y.op φ))
    (hr : Clean r (run s.after)) :
    Pass x (physical (y.toRegister.sum (a.sum (b.sum c))) (compiledCore l m r)) :=
  s.preparation.append (terminalPhase s.core (a.sum (b.sum c)) (compiledCore l m r)
    (hr.choose * hl.choose) (compiledCore_phase s a b c l m r _ _ hl.choose_spec.2 hm hr.choose_spec.2))

theorem Pass.lower_depth {x y : Active} (s : Pass x y) (a b c : Register)
    (l : Program (y.Wire ⊕ a.Wire)) (m : Program (y.Wire ⊕ b.Wire)) (r : Program (y.Wire ⊕ c.Wire))
    (hl : Clean l (run s.before))
    (hm : ∀ φ, run m (cleanInput φ) = cleanInput (y.op φ))
    (hr : Clean r (run s.after)) :
    depth ((s.lower a b c l m r hl hm hr).program (compiledCore l m r)) =
      depth s.prep + depth l + depth m + depth r := by
  apply ((s.lower a b c l m r hl hm hr).program_depth (compiledCore l m r)).trans
  change depth (parallel s.prep ([] : Program (a.Wire ⊕ b.Wire ⊕ c.Wire))) + 0 + depth (compiledCore l m r) + 0 = _
  rw [compiledCore_depth]
  have pad := parallel_depth s.prep ([] : Program (a.Wire ⊕ b.Wire ⊕ c.Wire))
  simp only [depth,List.length_nil,Nat.max_zero,Nat.add_zero] at *
  omega

theorem Pass.lower_undepth {x y : Active} (s : Pass x y) (a b c : Register)
    (l : Program (y.Wire ⊕ a.Wire)) (m : Program (y.Wire ⊕ b.Wire)) (r : Program (y.Wire ⊕ c.Wire))
    (hl : Clean l (run s.before))
    (hm : ∀ φ, run m (cleanInput φ) = cleanInput (y.op φ))
    (hr : Clean r (run s.after)) :
    depth ((s.lower a b c l m r hl hm hr).unprogram (compiledCore l m r)) =
      4*(depth l + depth m + depth r) + depth s.unprep := by
  apply ((s.lower a b c l m r hl hm hr).unprogram_depth (compiledCore l m r)).trans
  change 4*(0 + depth (compiledCore l m r) + 0) +
    depth (parallel s.unprep ([] : Program (a.Wire ⊕ b.Wire ⊕ c.Wire))) = _
  rw [compiledCore_depth]
  have pad := parallel_depth s.unprep ([] : Program (a.Wire ⊕ b.Wire ⊕ c.Wire))
  simp only [depth,List.length_nil,Nat.max_zero,Nat.add_zero] at *
  omega

/-- Apply an inverse for the compiled core on its own wires and then return
the fresh registers to zero with the pass's supplied unpreparation. -/
noncomputable def Pass.lower_unprogramWith {x y : Active} (s : Pass x y) (a b c : Register)
    (l : Program (y.Wire ⊕ a.Wire)) (m : Program (y.Wire ⊕ b.Wire)) (r : Program (y.Wire ⊕ c.Wire))
    (hl : Clean l (run s.before))
    (hm : ∀ φ, run m (cleanInput φ) = cleanInput (y.op φ))
    (hr : Clean r (run s.after))
    (undo : Program (y.Wire ⊕ (a.Wire ⊕ b.Wire ⊕ c.Wire))) :=
  let lowered := s.lower a b c l m r hl hm hr
  undo.map (Layer.rename lowered.layout.symm.toEmbedding) ++ parallel [] lowered.unprep

theorem Pass.lower_unprogramWith_exact {x y : Active} (s : Pass x y) (a b c : Register)
    (l : Program (y.Wire ⊕ a.Wire)) (m : Program (y.Wire ⊕ b.Wire)) (r : Program (y.Wire ⊕ c.Wire))
    (hl : Clean l (run s.before))
    (hm : ∀ φ, run m (cleanInput φ) = cleanInput (y.op φ))
    (hr : Clean r (run s.after))
    (undo : Program (y.Wire ⊕ (a.Wire ⊕ b.Wire ⊕ c.Wire)))
    (cancel : ∀ φ, run undo (run (compiledCore l m r) (cleanInput φ)) = cleanInput φ)
    (ψ : Ket x.Wire) :
    run (s.lower_unprogramWith a b c l m r hl hm hr undo)
      (run ((s.lower a b c l m r hl hm hr).program (compiledCore l m r)) (cleanInput ψ)) =
      cleanInput ψ := by
  let W := a.Wire ⊕ (b.Wire ⊕ c.Wire)
  let e := combinedLayout s.layout (Equiv.refl (y.Wire ⊕ W))
  let η := run s.prep (basis fun _ => false)
  have empty : (basis (fun _ : s.resource.Wire ⊕ W => false)) =
      tensor (basis (fun _ : s.resource.Wire => false)) (basis (fun _ : W => false)) := by
    rw [← tensor_basis]
    congr 1
    funext i; cases i <;> rfl
  have input : relabel e.symm
      (cleanInput (A := W) (relabel s.layout (tensor ψ η))) =
      tensor ψ (tensor η (basis fun _ : W => false)) := by
    rw [clean_tensor]
    change relabel e.symm (relabel (Equiv.refl _) (tensor _ _)) = _
    rw [← combined_tensor]
    funext z
    simp [e,relabel,Function.comp_def]
  unfold Pass.lower_unprogramWith Pass.program Pass.lower
  dsimp only [Pass.append,Pass.preparation,Pass.core,physical,terminalPhase,Inverse.program]
  change run (undo.map (Layer.rename e.symm.toEmbedding) ++
      parallel ([] : Program x.Wire) (parallel s.unprep ([] : Program W)))
    (run (parallel ([] : Program x.Wire) (parallel s.prep ([] : Program W)) ++
      (compiledCore l m r ++ []).map (Layer.rename e.symm.toEmbedding))
      (cleanInput (A := s.resource.Wire ⊕ W) ψ)) = cleanInput ψ
  simp only [List.append_nil]
  rw [run_append,run_append,clean_tensor,empty,parallel_run,parallel_run,run_nil,run_nil,
    ← show η = run s.prep (basis fun _ => false) from rfl,← input,rename_run,rename_run,cancel,
    input,parallel_run,parallel_run,run_nil,run_nil,s.restores,← empty]

theorem Pass.lower_unprogramWith_depth {x y : Active} (s : Pass x y) (a b c : Register)
    (l : Program (y.Wire ⊕ a.Wire)) (m : Program (y.Wire ⊕ b.Wire)) (r : Program (y.Wire ⊕ c.Wire))
    (hl : Clean l (run s.before))
    (hm : ∀ φ, run m (cleanInput φ) = cleanInput (y.op φ))
    (hr : Clean r (run s.after))
    (undo : Program (y.Wire ⊕ (a.Wire ⊕ b.Wire ⊕ c.Wire))) :
    depth (s.lower_unprogramWith a b c l m r hl hm hr undo) = depth undo + depth s.unprep := by
  let W := a.Wire ⊕ (b.Wire ⊕ c.Wire)
  let e := combinedLayout s.layout (Equiv.refl (y.Wire ⊕ W))
  change (undo.map (Layer.rename e.symm.toEmbedding) ++
    parallel ([] : Program x.Wire) (parallel s.unprep ([] : Program W))).length =
      undo.length + s.unprep.length
  rw [List.length_append,List.length_map]
  apply congrArg (undo.length + ·)
  have h := parallel_depth ([] : Program x.Wire) (parallel s.unprep ([] : Program W))
  rw [parallel_depth s.unprep] at h
  simpa only [depth,List.length_nil,Nat.zero_max,Nat.max_zero] using h

section Source
open Restoration
variable {L F A : Type} [DecidableEq L] [Fintype L] [DecidableEq F] [Fintype F]
  [DecidableEq A] [Fintype A]

noncomputable def flagged (label : L → Flags F) (p : Program L) : Active where
  Wire := L ⊕ Flags F
  finite := inferInstance
  decidable := inferInstance
  op := FlagEncoding.action label p

/-- Compose per-pass branch identities on the actual source, run a native
terminal and use the common transcript to clean the entire resource register.
The boundary implementation may use its own scratch and global phase. -/
theorem restore_source {y : Active} (label : L → Flags F) (p : Program L)
    (s : Chain (flagged label p) y) (mid : Program y.Wire) (ht : ∀ φ, run mid φ = y.op φ)
    (C : Program (L ⊕ A)) (hc : Clean C (run (cliffordPart p))) :
    let w := s.fold.program mid
    Clean (withBoundary w C) (run p) ∧
      depth (withBoundary w C) =
        6 + 5*(s.prepDepths.foldr max 0 + depth s.fold.before + depth mid + depth s.fold.after) +
          max (depth C) 6 := by
  let w := s.fold.program mid
  have hd : Dilation w label p s.fold.transcript := fun ψ => s.fold.program_exact mid ht ψ
  refine ⟨hd.clean_with_work C hc,?_⟩
  apply (withBoundary_depth (L := L) (F := F) (R := s.fold.resource.Wire) w C).trans
  have dep := s.fold.program_depth mid
  rw [s.parallel_depth] at dep
  exact congrArg (fun n => 6+5*n+max (depth C) 6) dep

/-- Compose the checked forward and inverse core on the same private scratch,
using each pass's own program to unprepare its fresh registers. -/
theorem restore_compiled {y : Active} (label : L → Flags F) (p : Program L)
    (s : Chain (flagged label p) y) (a b c : Register)
    (l : Program (y.Wire ⊕ a.Wire)) (m : Program (y.Wire ⊕ b.Wire)) (r : Program (y.Wire ⊕ c.Wire))
    (hl : Clean l (run s.fold.before))
    (hm : ∀ φ, run m (cleanInput φ) = cleanInput (y.op φ))
    (hr : Clean r (run s.fold.after))
    (undo : Program (y.Wire ⊕ (a.Wire ⊕ b.Wire ⊕ c.Wire)))
    (cancel : ∀ ψ, run undo (run (compiledCore l m r) (cleanInput ψ)) = cleanInput ψ)
    (C : Program (L ⊕ A)) (hc : Clean C (run (cliffordPart p))) :
    let pass := s.fold.lower a b c l m r hl hm hr
    let w := pass.program (compiledCore l m r)
    let v := s.fold.lower_unprogramWith a b c l m r hl hm hr undo
    Clean (withInverse w v C) (run p) ∧
      depth (withInverse w v C) = 6 + s.prepDepths.foldr max 0 + s.unprepDepths.foldr max 0 +
        depth l + depth m + depth r + depth undo + max (depth C) 6 ∧
      Fintype.card (L ⊕ (A ⊕ (Flags F ⊕ pass.resource.Wire))) =
        Fintype.card L + Fintype.card A + Fintype.card F + 1 +
        s.resourceWidths.sum + Fintype.card a.Wire + Fintype.card b.Wire + Fintype.card c.Wire := by
  let pass := s.fold.lower a b c l m r hl hm hr
  let w := pass.program (compiledCore l m r)
  let v := s.fold.lower_unprogramWith a b c l m r hl hm hr undo
  have hd : Dilation w label p pass.transcript :=
    fun ψ => pass.program_exact _ (fun _ => rfl) ψ
  refine ⟨hd.clean_with_inverse
    (s.fold.lower_unprogramWith_exact a b c l m r hl hm hr undo cancel) C hc,?_,?_⟩
  · apply (withInverse_depth (L := L) (F := F) (R := pass.resource.Wire) w v C).trans
    have dep := s.fold.lower_depth a b c l m r hl hm hr
    have und := s.fold.lower_unprogramWith_depth a b c l m r hl hm hr undo
    rw [s.parallel_depth] at dep
    rw [s.unprep_depth] at und
    change 6 + depth ((s.fold.lower a b c l m r hl hm hr).program (compiledCore l m r)) + max (depth C) 6 +
      depth (s.fold.lower_unprogramWith a b c l m r hl hm hr undo) = _
    rw [dep,und]
    omega
  · change Fintype.card (L ⊕ (A ⊕ ((Unit ⊕ F) ⊕ (s.fold.resource.Wire ⊕
      (a.Wire ⊕ (b.Wire ⊕ c.Wire)))))) = _
    simp only [Fintype.card_sum,Fintype.card_unit,s.resource_width]
    omega

end Source
end DepthReduction.Paper.Composition

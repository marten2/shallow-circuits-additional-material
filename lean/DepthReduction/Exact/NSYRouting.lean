module

public import DepthReduction.Exact.NSYBranches
public import DepthReduction.CircuitInverseCompact

/-! # Exact selector routing for physical NSY blocks -/

@[expose] public section

namespace DepthReduction.Exact.SmallRegister.NSYRouting

open Circuit GuardedNative NSYBranches

noncomputable section

/-- Exact named X, by placing the one-wire phase-one Pauli program. -/
theorem native_toggle {V : Type} [Fintype V] [DecidableEq V] (w : V) :
    ∃ r : Program V, depth r ≤ 6 ∧
      ∀ ψ x, run r ψ x = ψ (Function.update x w (!(x w))) := by
  classical
  let i : Bit ↪ V := ⟨fun _ => w,fun _ _ _ => Subsingleton.elim _ _⟩
  let D := {j : V // j ∉ Set.range i}
  let e : Bit ⊕ D ≃ V :=
    (Equiv.sumCongr (Equiv.ofInjective i i.injective) (Equiv.refl D)).trans
      (Equiv.sumCompl (· ∈ Set.range i))
  let p := NativePauli.program (fun _ : Bit => true) (fun _ => false)
  let raw := parallel p ([] : Program D)
  refine ⟨raw.map (Layer.rename e.toEmbedding),?_,?_⟩
  · have dp : depth p ≤ 6 := by decide
    have d := parallel_depth p ([] : Program D)
    change (raw.map _).length ≤ 6
    rw [List.length_map]
    have dr : depth raw = depth p := by
      simpa only [raw,depth,List.length_nil,Nat.max_zero] using d
    exact dr.trans_le dp
  · intro ψ x
    let u := relabel e.symm ψ
    have eq : relabel e u = ψ := by
      funext y
      apply congrArg ψ
      funext j
      exact congrArg y (e.apply_symm_apply j)
    conv_lhs => rw [← eq]
    rw [rename_run]
    let y := x ∘ e
    have slice := congrFun (Spectator.parallel_slice p u (y ∘ Sum.inr)) (y ∘ Sum.inl)
    have cfg : Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) = y := by
      funext j
      cases j <;> rfl
    rw [Spectator.slice,cfg] at slice
    have flip (φ : Ket Bit) : run p φ = φ ∘ fun z j => !(z j) := by
      rw [show p = NativePauli.program (fun _ : Bit => true) (fun _ => false) from rfl,
        NativePauli.exact_action]
      funext z
      have shift : PauliRigidity.shift (fun _ : Bit => true) z = fun j => !(z j) := by
        funext j
        cases h : z j <;> simp [PauliRigidity.shift,h]
      simp [PauliRigidity.pauli,PauliRigidity.weight,shift,Slots.phase]
    rw [flip] at slice
    have coords : Sum.elim (fun j => !(y (.inl j))) (y ∘ Sum.inr) =
        Function.update x w (!(x w)) ∘ e := by
      funext j
      rcases j with j|j
      · change (!(x w)) = Function.update x w (!(x w)) w
        rw [Function.update_self]
      · have nw : j.val ≠ w := fun h => j.property ⟨0,h.symm⟩
        change x j.val = Function.update x w (!(x w)) j.val
        rw [Function.update_of_ne nw]
    change run raw u y = _
    rw [slice]
    change ψ (Sum.elim (fun j => !(y (.inl j))) (y ∘ Sum.inr) ∘ e.symm) = _
    rw [coords]
    apply congrArg ψ
    funext j
    exact congrArg (Function.update x w (!(x w))) (e.apply_symm_apply j)

/-- Compute a conjunction of arbitrary polarities into one flag. -/
theorem native_polarized_toffoli {V : Type} [Fintype V] [DecidableEq V]
    (a b t : V) (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t) (α β : Bool) :
    ∃ r : Program V, depth r ≤ toffoliDepth+24 ∧
      ∀ ψ x, run r ψ x =
        ψ (Function.update x t (xor (x t) ((x a == α) && (x b == β)))) := by
  obtain ⟨pa,da,ha⟩ := native_toggle a
  obtain ⟨pb,db,hb⟩ := native_toggle b
  let qa : Program V := if α then [] else pa
  let qb : Program V := if β then [] else pb
  let ma (x : V → Bool) := if α then x else Function.update x a (!(x a))
  let mb (x : V → Bool) := if β then x else Function.update x b (!(x b))
  have ea ψ x : run qa ψ x = ψ (ma x) := by cases α <;> simp [qa,ma,ha]
  have eb ψ x : run qb ψ x = ψ (mb x) := by cases β <;> simp [qb,mb,hb]
  have da' : depth qa ≤ 6 := by
    cases α
    · exact da
    · simp [qa,depth]
  have db' : depth qb ≤ 6 := by
    cases β
    · exact db
    · simp [qb,depth]
  let cc := toffoliLayers a b t ab at' bt
  refine ⟨qa++qb++cc++qb++qa,?_,?_⟩
  · have d : depth cc = toffoliDepth := toffoliLayers_depth _ _ _ _ _ _
    simp only [depth,List.length_append] at *
    omega
  · intro ψ x
    simp only [run_append,ea,eb,cc,toffoliLayers_act]
    apply congrArg ψ
    funext j
    by_cases hj : j = t
    · subst j
      cases α <;> cases β <;> cases ha : x a <;> cases hb : x b <;>
        simp [ma,mb,ha,hb,ab,ab.symm,at'.symm,bt,bt.symm]
    · by_cases hja : j = a
      · subst j
        cases α <;> cases β <;> simp [ma,mb,ab,ab.symm,at',bt,Function.update_apply]
      · by_cases hjb : j = b
        · subst j
          cases α <;> cases β <;> simp [ma,mb,ab,ab.symm,hj,Function.update_apply]
        · cases α <;> cases β <;> simp [ma,mb,hj,hja,hjb,Function.update_apply]

/-- Restrict the inner NSY selector to its active basis word, before
and after applying the selected block. -/
def pinnedMap {L : Type} (P : Ket (L ⊕ Unit) →ₗ[ℂ] Ket (L ⊕ Unit)) : Ket L →ₗ[ℂ] Ket L :=
  { toFun := fun ψ x => P (fun z => if z (.inr ()) then ψ (z ∘ Sum.inl) else 0)
      (Sum.elim x (fun _ => true))
    map_add' := by
      intro ψ φ
      funext x
      have h : (fun z : (L ⊕ Unit) → Bool => if z (.inr ()) then (ψ+φ) (z ∘ Sum.inl) else 0) =
          (fun z => if z (.inr ()) then ψ (z ∘ Sum.inl) else 0) +
            (fun z => if z (.inr ()) then φ (z ∘ Sum.inl) else 0) := by
        funext z
        cases h : z (.inr ()) <;> simp [h]
      rw [h,map_add]
      rfl
    map_smul' := by
      intro c ψ
      funext x
      have h : (fun z : (L ⊕ Unit) → Bool => if z (.inr ()) then (c • ψ) (z ∘ Sum.inl) else 0) =
          c • (fun z => if z (.inr ()) then ψ (z ∘ Sum.inl) else 0) := by
        funext z
        cases h : z (.inr ()) <;> simp [h]
      rw [h,map_smul]
      rfl }

/-- The physical layout retains named spectator bits and groups both
selectors with the branch's private zero-block workspace. -/
def armLayout (L R S : Type) :
    ((((L ⊕ Unit) ⊕ Bit) ⊕ R) ⊕ S) ≃ (L ⊕ S) ⊕ ((Unit ⊕ Bit) ⊕ R) where
  toFun := Sum.elim
    (Sum.elim (Sum.elim (Sum.elim (fun l => .inl (.inl l)) (fun c => .inr (.inl (.inl c))))
      (fun c => .inr (.inl (.inr c)))) (fun r => .inr (.inr r)))
    (fun s => .inl (.inr s))
  invFun := Sum.elim (Sum.elim (fun l => .inl (.inl (.inl (.inl l)))) Sum.inr)
    (Sum.elim (Sum.elim (fun c => .inl (.inl (.inl (.inr c)))) (fun c => .inl (.inl (.inr c))))
      (fun r => .inl (.inr r)))
  left_inv := by rintro ((((l|i)|o)|r)|s) <;> rfl
  right_inv := by rintro ((l|s)|((i|o)|r)) <;> rfl

/-- Pin the inner NSY selector, compute the outer selector from the
spectators, execute the physical branch, and reverse the preparation.
The zero block is exact even when the branch leaks out of private work. -/
private theorem native_routed_arm_of_guard {L R S : Type} [Fintype L] [Fintype R] [Fintype S]
    [DecidableEq L] [DecidableEq R] [DecidableEq S]
    (p : Program (((L ⊕ Unit) ⊕ Bit) ⊕ R)) (P : Ket (L ⊕ Unit) →ₗ[ℂ] Ket (L ⊕ Unit))
    (hp : ∀ ψ, FreshBlocks.block (run p) ψ = ControlledPauliBlock.controlledMap P ψ)
    (f : (S → Bool) → Bool) (C : ℕ)
    (pf : Program ((((L ⊕ Unit) ⊕ Bit) ⊕ R) ⊕ S))
    (df : depth pf ≤ C)
    (hf : ∀ ψ x, run pf ψ x =
      ψ (Function.update x (.inl (.inl (.inr 0)))
        (xor (x (.inl (.inl (.inr 0)))) (f (x ∘ Sum.inr))))) :
    ∃ r : Program ((L ⊕ S) ⊕ ((Unit ⊕ Bit) ⊕ R)),
      depth r ≤ depth p + 2*(C+6) ∧
      ∀ ψ x, FreshBlocks.block (run r) ψ x =
        if f (x ∘ Sum.inr) then
          pinnedMap P (Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl) else ψ x := by
  let V := ((((L ⊕ Unit) ⊕ Bit) ⊕ R) ⊕ S)
  let inner : V := .inl (.inl (.inl (.inr ())))
  let outer : V := .inl (.inl (.inr 0))
  let e := armLayout L R S
  obtain ⟨px,dx,hx⟩ := native_toggle inner
  change ∀ ψ x, run pf ψ x =
    ψ (Function.update x outer (xor (x outer) (f (x ∘ Sum.inr)))) at hf
  let raw := parallel p ([] : Program S)
  let r := (px++pf++raw++pf++px).map (Layer.rename e.toEmbedding)
  let move (y : V → Bool) := Function.update (Function.update y outer
    (xor (y outer) (f (y ∘ Sum.inr)))) inner (!(y inner))
  have spectator (y : V → Bool) (v : Bool) :
      Function.update y inner v ∘ Sum.inr = y ∘ Sum.inr := by
    funext j
    change Function.update y inner v (.inr j) = y (.inr j)
    exact Function.update_of_ne (show (Sum.inr j : V) ≠ inner by simp [inner]) v y
  have ne : outer ≠ inner := by
    intro h
    have impossible : (Sum.inr 0 : (L ⊕ Unit) ⊕ Bit) = Sum.inl (Sum.inr ()) :=
      Sum.inl.inj (Sum.inl.inj (show (Sum.inl (Sum.inl (Sum.inr 0)) : V) =
        Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))) from h))
    cases impossible
  have prep (χ : Ket V) (y : V → Bool) : run (px++pf) χ y = χ (move y) := by
    rw [run_append,hf,hx]
    simp only [move,Function.update_of_ne ne.symm]
  have unprep (χ : Ket V) (y : V → Bool) : run (pf++px) χ y = χ (move y) := by
    rw [run_append,hx,hf,spectator,Function.update_of_ne ne]
    congr 1
    exact Function.update_comm ne.symm _ _ _
  refine ⟨r,?_,?_⟩
  · have d : depth raw = depth p := by
      simpa only [raw,depth,List.length_nil,Nat.max_zero] using parallel_depth p ([] : Program S)
    simp only [r,depth,List.length_map,List.length_append] at d dx df ⊢
    omega
  · intro ψ x
    let s := x ∘ Sum.inr
    let a' := x ∘ Sum.inl
    let input := relabel e.symm (cleanInput ψ)
    let out := Sum.elim x (fun _ : (Unit ⊕ Bit) ⊕ R => false)
    let y := out ∘ e
    let core : ((L ⊕ Unit) ⊕ Bit) → Bool := Sum.elim (Sum.elim a' (fun _ => true)) (fun _ => f s)
    have packed : relabel e input = cleanInput ψ := by
      funext z
      apply congrArg (cleanInput ψ)
      funext j
      exact congrArg z (e.apply_symm_apply j)
    change run r (cleanInput ψ) out = _
    conv_lhs => rw [← packed]
    rw [show r = ((px++pf)++raw++(pf++px)).map (Layer.rename e.toEmbedding) by
      simp [r,List.append_assoc],rename_run]
    change run ((px++pf)++raw++(pf++px)) input y = _
    rw [run_append,unprep,run_append]
    have route : move y = Sum.elim (Sum.elim core (fun _ : R => false)) s := by
      funext j
      rcases j with ((((j|j)|j)|j)|j)
      · rfl
      · cases j
        simp [move,inner,outer,y,out,e,armLayout,core]
      · have z : j = 0 := Subsingleton.elim _ _
        subst j
        change move y outer = f s
        rw [show move y outer = xor (y outer) (f (y ∘ Sum.inr)) by
          simp only [move,Function.update_of_ne ne,Function.update_self]]
        change xor false (f s) = f s
        cases f s <;> rfl
      · rfl
      · rfl
    rw [route]
    let φ : Ket ((L ⊕ Unit) ⊕ Bit) := fun z =>
      if z (.inl (.inr ())) = true ∧ z (.inr 0) = f s then
        ψ (Sum.elim (z ∘ Sum.inl ∘ Sum.inl) s) else 0
    have slice : Spectator.slice (run (px++pf) input) s = cleanInput φ := by
      funext z
      change run (px++pf) input (Sum.elim z s) = _
      rw [prep]
      let u := move (Sum.elim z s)
      have logical : (u ∘ e.symm) ∘ Sum.inl = Sum.elim (z ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl) s := by
        funext j
        cases j <;> rfl
      have innerVal (i : Unit) : u (e.symm (.inr (.inl (.inl i)))) = !(z (.inl (.inl (.inr ())))) := by
        cases i
        simp [u,move,inner,outer,e,armLayout]
      have outerVal (i : Bit) : u (e.symm (.inr (.inl (.inr i)))) = xor (z (.inl (.inr 0))) (f s) := by
        have eq : i = 0 := Subsingleton.elim _ _
        subst i
        change move (Sum.elim z s) outer = _
        simp only [move,Function.update_of_ne ne,Function.update_self]
        rfl
      have flags : (∀ j, (u ∘ e.symm) (.inr j) = false) ↔
          (z (.inl (.inl (.inr ()))) = true ∧ z (.inl (.inr 0)) = f s) ∧ ∀ j : R, z (.inr j) = false := by
        constructor
        · intro h
          have hi := h (.inl (.inl ()))
          have ho := h (.inl (.inr 0))
          change u (e.symm (.inr (.inl (.inl ())))) = false at hi
          change u (e.symm (.inr (.inl (.inr 0)))) = false at ho
          rw [innerVal] at hi
          rw [outerVal] at ho
          refine ⟨⟨by simpa using hi,?_⟩,fun j => h (.inr j)⟩
          cases hv : z (.inl (.inr 0)) <;> cases hf' : f s <;> simp_all only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true]
        · rintro ⟨⟨hi,ho⟩,hr⟩ ((j|j)|j)
          · exact (innerVal j).trans (by rw [hi]; rfl)
          · exact (outerVal j).trans (by rw [ho]; cases f s <;> rfl)
          · exact hr j
      change (if ∀ j, (u ∘ e.symm) (.inr j) = false then ψ ((u ∘ e.symm) ∘ Sum.inl) else 0) = _
      simp only [flags,logical,cleanInput,φ]
      by_cases hi : z (.inl (.inl (.inr ()))) = true ∧ z (.inl (.inr 0)) = f s <;>
        by_cases hr : ∀ j : R, z (.inr j) = false <;> simp [hi,hr,Function.comp_assoc]
    have step := congrFun (Spectator.parallel_slice p (run (px++pf) input) s)
      (Sum.elim core (fun _ : R => false))
    change run raw (run (px++pf) input) (Sum.elim (Sum.elim core (fun _ : R => false)) s) =
      run p (Spectator.slice (run (px++pf) input) s) (Sum.elim core (fun _ => false)) at step
    rw [step,slice]
    change FreshBlocks.block (run p) φ core = _
    rw [hp]
    change (if f s then P (Spectator.slice φ (fun _ => f s)) (Sum.elim a' (fun _ => true))
      else φ core) = _
    have φs : Spectator.slice φ (fun _ => f s) = fun z =>
        if z (.inr ()) then Spectator.slice ψ s (z ∘ Sum.inl) else 0 := by
      funext z
      change (if z (.inr ()) = true ∧ f s = f s then ψ (Sum.elim (z ∘ Sum.inl) s) else 0) = _
      simp [Spectator.slice]
    rw [φs]
    have base : Sum.elim a' s = x := by
      funext j
      cases j <;> rfl
    have coreAct : φ core = ψ x := by
      change (if true = true ∧ f s = f s then ψ (Sum.elim a' s) else 0) = _
      simp [base]
    rw [coreAct]
    rfl

theorem native_routed_arm {L R S : Type} [Fintype L] [Fintype R] [Fintype S]
    [DecidableEq L] [DecidableEq R] [DecidableEq S]
    (p : Program (((L ⊕ Unit) ⊕ Bit) ⊕ R)) (P : Ket (L ⊕ Unit) →ₗ[ℂ] Ket (L ⊕ Unit))
    (hp : ∀ ψ, FreshBlocks.block (run p) ψ = ControlledPauliBlock.controlledMap P ψ)
    (a b : S) (ab : a ≠ b) (α β : Bool) :
    ∃ r : Program ((L ⊕ S) ⊕ ((Unit ⊕ Bit) ⊕ R)),
      depth r ≤ depth p+2*(toffoliDepth+30) ∧
      ∀ ψ x, FreshBlocks.block (run r) ψ x =
        if (x (.inr a) == α) && (x (.inr b) == β) then
          pinnedMap P (Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl) else ψ x := by
  let V := ((((L ⊕ Unit) ⊕ Bit) ⊕ R) ⊕ S)
  let outer : V := .inl (.inl (.inr 0))
  obtain ⟨pf,df,hf⟩ := native_polarized_toffoli (Sum.inr a : V) (.inr b) outer
    (fun h => ab (Sum.inr.inj h)) (by simp [outer]) (by simp [outer]) α β
  obtain ⟨r,d,h⟩ := native_routed_arm_of_guard p P hp
    (fun s => (s a == α) && (s b == β)) _ pf df hf
  exact ⟨r,by omega,h⟩

/-- Extract the active branch of a selected source by pinning both selectors.
The two selectors are private wires in the resulting clean block. -/
theorem native_pinned_active {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R]
    (p : Program (((L ⊕ Unit) ⊕ Bit) ⊕ R))
    (P : Ket (L ⊕ Unit) →ₗ[ℂ] Ket (L ⊕ Unit))
    (hp : ∀ ψ, FreshBlocks.block (run p) ψ = ControlledPauliBlock.controlledMap P ψ) :
    ∃ r : Program (L ⊕ ((Unit ⊕ Bit) ⊕ R)), depth r ≤ depth p + 24 ∧
      ∀ ψ, FreshBlocks.block (run r) ψ = pinnedMap P ψ := by
  let V := ((((L ⊕ Unit) ⊕ Bit) ⊕ R) ⊕ Empty)
  let outer : V := .inl (.inl (.inr 0))
  obtain ⟨px,dx,hx⟩ := native_toggle outer
  have act (ψ : Ket V) (x : V → Bool) :
      run px ψ x = ψ (Function.update x outer (xor (x outer) true)) := by
    rw [hx]
    cases x outer <;> rfl
  obtain ⟨q,dq,hq⟩ := native_routed_arm_of_guard p P hp (S := Empty)
    (fun _ => true) 6 px dx act
  let e := Equiv.sumEmpty L Empty
  let E := Equiv.sumCongr e (Equiv.refl ((Unit ⊕ Bit) ⊕ R))
  refine ⟨q.map (Layer.rename E.toEmbedding),by simpa [depth] using dq,?_⟩
  intro ψ
  funext x
  let χ := relabel e.symm ψ
  have cin : relabel E (cleanInput χ) = cleanInput ψ := by
    funext y
    have data : ((y ∘ E) ∘ Sum.inl) ∘ e.symm = y ∘ Sum.inl := by
      funext j
      exact congrArg (y ∘ Sum.inl) (e.apply_symm_apply j)
    change (if ∀ j, (y ∘ E) (.inr j) = false then
      ψ (((y ∘ E) ∘ Sum.inl) ∘ e.symm) else 0) = _
    rw [data]
    rfl
  change run (q.map (Layer.rename E.toEmbedding)) (cleanInput ψ)
    (Sum.elim x (fun _ => false)) = _
  rw [← cin,rename_run]
  have coords : Sum.elim x (fun _ : (Unit ⊕ Bit) ⊕ R => false) ∘ E =
      Sum.elim (x ∘ e) (fun _ => false) := by
    funext j
    cases j <;> rfl
  change run q (cleanInput χ)
    (Sum.elim x (fun _ => false) ∘ E) = _
  rw [coords]
  change FreshBlocks.block (run q) χ (x ∘ e) = _
  rw [hq]
  change pinnedMap P (Spectator.slice χ (fun z : Empty => z.elim)) x = _
  congr 1

/-- Place a routed arm in the common logical order expected by the HTH
majority compiler. The majority polarity is the only branch choice. -/
theorem native_hth_arm_of_selected {L R W : Type}
    [Fintype L] [Fintype R] [Fintype W] [DecidableEq L] [DecidableEq R] [DecidableEq W]
    (p : Program (((L ⊕ Unit) ⊕ Bit) ⊕ R)) (P : Ket (L ⊕ Unit) →ₗ[ℂ] Ket (L ⊕ Unit))
    (hp : ∀ ψ, FreshBlocks.block (run p) ψ = ControlledPauliBlock.controlledMap P ψ)
    (b : Bool) :
    ∃ r : Program ((((L ⊕ Bit) ⊕ W) ⊕ Unit) ⊕ ((Unit ⊕ Bit) ⊕ R)),
      depth r ≤ depth p+2*(toffoliDepth+30) ∧
      ∀ ψ, FreshBlocks.block (run r) ψ =
        HTHProjection.flagDispatch (fun c => if c = b then
          HTHProjection.approximationDispatch (pinnedMap P) else LinearMap.id) ψ := by
  let S := (Bit ⊕ W) ⊕ Unit
  let G := ((L ⊕ Bit) ⊕ W) ⊕ Unit
  let F := (Unit ⊕ Bit) ⊕ R
  let e : L ⊕ S ≃ G :=
    (Equiv.sumAssoc L (Bit ⊕ W) Unit).symm.trans
      (Equiv.sumCongr (Equiv.sumAssoc L Bit W).symm (Equiv.refl Unit))
  let a : S := .inl (.inl 0)
  let c : S := .inr ()
  obtain ⟨r,d,h⟩ := native_routed_arm p P hp a c (by simp [a,c]) false b
  let E := Equiv.sumCongr e (Equiv.refl F)
  refine ⟨r.map (Layer.rename E.toEmbedding),by simpa only [depth,List.length_map] using d,?_⟩
  intro ψ
  let φ := relabel e.symm ψ
  have move (χ : Ket (L ⊕ S)) : relabel E (cleanInput χ) = cleanInput (relabel e χ) := by
    funext x
    rfl
  have back : relabel e φ = ψ := by
    funext x
    apply congrArg ψ
    funext j
    exact congrArg x (e.apply_symm_apply j)
  have inp := move φ
  rw [back] at inp
  funext x
  change run (r.map (Layer.rename E.toEmbedding)) (cleanInput ψ)
    (Sum.elim x (fun _ : F => false)) = _
  rw [← inp,rename_run]
  let z := x ∘ e
  have pos : Sum.elim x (fun _ : F => false) ∘ E = Sum.elim z (fun _ : F => false) := by
    funext j
    cases j <;> rfl
  change run r (cleanInput φ) (Sum.elim x (fun _ : F => false) ∘ E) = _
  rw [pos]
  change FreshBlocks.block (run r) φ z = _
  rw [h]
  let δ := x (.inl (.inl (.inr 0)))
  let flag := x ∘ Sum.inr
  let transcript := x ∘ Sum.inl ∘ Sum.inr
  let data := x ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl
  let locψ : Ket L := fun y => ψ (Sum.elim (Sum.elim (Sum.elim y (x ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr)) transcript) flag)
  have sl : Spectator.slice φ (z ∘ Sum.inr) = locψ := by
    funext y
    apply congrArg ψ
    funext j
    rcases j with (((j|j)|j)|j) <;> rfl
  change (if (δ == false) && (flag () == b) then pinnedMap P (Spectator.slice φ (z ∘ Sum.inr)) data
    else relabel e φ x) = _
  rw [sl,back]
  have idle : Sum.elim (Sum.elim (x ∘ Sum.inl ∘ Sum.inl) transcript) flag = x := by
    funext j
    rcases j with ((j|j)|j) <;> rfl
  by_cases hb : flag () = b
  · rw [show (flag () == b) = true by simp [hb],Bool.and_true]
    change _ = (if flag () = b then HTHProjection.approximationDispatch (pinnedMap P)
      else LinearMap.id) (fun y => ψ (Sum.elim (Sum.elim y transcript) flag)) (x ∘ Sum.inl ∘ Sum.inl)
    rw [ite_eq_left hb]
    change _ = (if δ then LinearMap.id else pinnedMap P) locψ data
    have same : locψ data = ψ x := by
      change ψ (Sum.elim (Sum.elim (Sum.elim data (x ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr)) transcript) flag) = _
      apply congrArg ψ
      funext j
      rcases j with (((j|j)|j)|j) <;> rfl
    cases δ <;> simp [same]
  · rw [show (flag () == b) = false by simp [hb],Bool.and_false]
    change _ = (if flag () = b then HTHProjection.approximationDispatch (pinnedMap P)
      else LinearMap.id) (fun y => ψ (Sum.elim (Sum.elim y transcript) flag)) (x ∘ Sum.inl ∘ Sum.inl)
    rw [ite_eq_right hb]
    change ψ x = ψ (Sum.elim (Sum.elim (x ∘ Sum.inl ∘ Sum.inl) transcript) flag)
    rw [idle]

/-- Two instantiated phase-corrected sources supply the exact HTH
majority dispatcher, with complementary majority polarities and a
common untouched transcript. -/
theorem budgeted_hth_middle (vas : Manuscript.VasconcelosBounded)
    (nsy : NSYControlled) (m k : ℕ) (U₀ U₁ : LocalUnitary m) :
    let L := Fin m
    let D := 8*(GeneralizedParallel.generalizedDepth*nsy.depthCap)
    let D' := max (5*Manuscript.depthBound+22)
      (max 36 (max (2*toffoliDepth+1) (70*Manuscript.depthBound+246)))
    ∃ (R₀ R₁ : Paper.Composition.Register)
      (p₀ : Program (((L ⊕ Unit) ⊕ Bit) ⊕ R₀.Wire))
      (p₁ : Program (((L ⊕ Unit) ⊕ Bit) ⊕ R₁.Wire))
      (mid : Program ((((L ⊕ Bit) ⊕ Fin (2*k+1)) ⊕ Unit) ⊕
        (((Unit ⊕ Bit) ⊕ R₀.Wire) ⊕ ((Unit ⊕ Bit) ⊕ R₁.Wire)))),
      depth mid ≤ 2*(D*(D'+2)+2*(toffoliDepth+30)) ∧
      (∀ ψ, FreshBlocks.block (run mid) ψ =
        HTHProjection.flagDispatch (fun b => if b then
          HTHProjection.approximationDispatch (pinnedMap (activeBlock p₀))
          else HTHProjection.approximationDispatch (pinnedMap (activeBlock p₁))) ψ) ∧
      (let J := (ObliviousAA.cleanEmbedding ((L ⊕ Unit) ⊕ Bit) R₀.Wire).toContinuousLinearMap
       let T := NSYTransport.selectorOp (ContinuousLinearMap.id ℂ _) (NSYTransport.registerOp (innerControlled U₀))
       ‖(Manuscript.nativeIsometry p₀).toContinuousLinearMap.comp J - J.comp T‖ ≤ branchBudget m) ∧
      (let J := (ObliviousAA.cleanEmbedding ((L ⊕ Unit) ⊕ Bit) R₁.Wire).toContinuousLinearMap
       let T := NSYTransport.selectorOp (ContinuousLinearMap.id ℂ _) (NSYTransport.registerOp (innerControlled U₁))
       ‖(Manuscript.nativeIsometry p₁).toContinuousLinearMap.comp J - J.comp T‖ ≤ branchBudget m) := by
  dsimp only
  obtain ⟨_,_,_,compile⟩ := budgeted_nsy_branch_with_inactive vas nsy
  obtain ⟨_,R₀,M₀,p₀,d₀,_,_,e₀,i₀⟩ := compile m U₀
  obtain ⟨_,R₁,M₁,p₁,d₁,_,_,e₁,i₁⟩ := compile m U₁
  obtain ⟨r₀,d₀',h₀⟩ := native_hth_arm_of_selected (W := Fin (2*k+1)) p₀ _ (zero_block_of_inactive p₀ i₀) true
  obtain ⟨r₁,d₁',h₁⟩ := native_hth_arm_of_selected (W := Fin (2*k+1)) p₁ _ (zero_block_of_inactive p₁ i₁) false
  let A := pinnedMap (activeBlock p₀)
  let B := pinnedMap (activeBlock p₁)
  have hc₀ ψ : FreshBlocks.block (run r₀) ψ =
      HTHProjection.flagDispatch (fun c => if c then HTHProjection.approximationDispatch A else LinearMap.id) ψ :=
    h₀ ψ
  have hc₁ ψ : FreshBlocks.block (run r₁) ψ =
      HTHProjection.flagDispatch (fun c => if c then LinearMap.id else HTHProjection.approximationDispatch B) ψ := by
    rw [h₁]
    congr 1
    funext c
    cases c <;> rfl
  -- Compose in source order; both banks remain fresh.
  obtain ⟨r,d,h⟩ := native_hth_flag_dispatch r₀ r₁ A B hc₀ hc₁
  refine ⟨R₀.sum M₀,R₁.sum M₁,p₀,p₁,r,?_,?_,e₀,e₁⟩
  · rw [d]
    exact (Nat.add_le_add (d₀'.trans (Nat.add_le_add_right d₀ _))
      (d₁'.trans (Nat.add_le_add_right d₁ _))).trans_eq (two_mul _).symm
  · intro ψ
    rw [h]
    congr 1
    funext b
    cases b <;> rfl

private def flipSelect {V : Type} [DecidableEq V] (ψ : Ket (V ⊕ Bit)) : Ket (V ⊕ Bit) :=
  fun x => ψ (Function.update x (.inr 0) (!(x (.inr 0))))

private theorem flipSelect_slice {V : Type} [DecidableEq V] (ψ : Ket (V ⊕ Bit)) (b : Bit → Bool) :
    Spectator.slice (flipSelect ψ) b = Spectator.slice ψ (fun i => !(b i)) := by
  classical
  funext x
  apply congrArg ψ
  funext j
  rcases j with j|j
  · simp [Function.update]
  · have eq : j = 0 := Subsingleton.elim _ _
    subst j
    simp

private theorem selector_action {V : Type} (P : Ket V →ₗ[ℂ] Ket V)
    (ψ : Ket (V ⊕ Bit)) (b : Bit → Bool) :
    Spectator.slice (ControlledPauliBlock.controlledMap P ψ) b =
      if b 0 then P (Spectator.slice ψ b) else Spectator.slice ψ b := by
  funext x
  change (if b 0 then P (Spectator.slice ψ b) x else Spectator.slice ψ b x) = _
  split <;> rfl

private theorem binary_dispatch_control {V : Type} [DecidableEq V] (P Q : Ket V →ₗ[ℂ] Ket V)
    (ψ : Ket (V ⊕ Bit)) :
    ControlledPauliBlock.controlledMap Q (flipSelect (ControlledPauliBlock.controlledMap P (flipSelect ψ))) =
      IntervalSelect.dispatch (fun w => if w 0 then Q else P) ψ := by
  funext w
  let b := w ∘ Sum.inr
  let x := w ∘ Sum.inl
  have cfg : Sum.elim x b = w := by funext j; cases j <;> rfl
  change ControlledPauliBlock.controlledMap Q
    (flipSelect (ControlledPauliBlock.controlledMap P (flipSelect ψ))) w =
      (if b 0 then Q else P) (Spectator.slice ψ b) x
  conv_lhs => rw [← cfg]
  change Spectator.slice (ControlledPauliBlock.controlledMap Q
    (flipSelect (ControlledPauliBlock.controlledMap P (flipSelect ψ)))) b x = _
  rw [selector_action,flipSelect_slice,selector_action,flipSelect_slice]
  cases h : b 0 <;> simp [h]

private theorem toggle_on_clean_selector {V W : Type} [Fintype W]
    [DecidableEq V] [DecidableEq W] (p : Program ((V ⊕ Bit) ⊕ W))
    (h : ∀ ψ x, run p ψ x =
      ψ (Function.update x (.inl (.inr 0)) (!(x (.inl (.inr 0)))))) (ψ : Ket (V ⊕ Bit)) :
    run p (cleanInput ψ) = cleanInput (flipSelect ψ) := by
  funext x
  rw [h]
  let w := Function.update x (.inl (.inr 0)) (!(x (.inl (.inr 0))))
  have rest (i : W) : w (.inr i) = x (.inr i) := by simp [w,Function.update]
  have data : w ∘ Sum.inl =
      Function.update (x ∘ Sum.inl) (.inr 0) (!((x ∘ Sum.inl) (.inr 0))) := by
    funext j
    by_cases hj : j = .inr 0
    · subst j
      simp [w]
    · have h' : (Sum.inl j : (V ⊕ Bit) ⊕ W) ≠ .inl (.inr 0) := fun eq => hj (Sum.inl.inj eq)
      simp [w,Function.update,hj,h']
  change cleanInput ψ w = cleanInput (flipSelect ψ) x
  simp only [cleanInput,rest,data,flipSelect]

/-- Compile two native programs on a common register into an exact
binary SELECT. Both branches use clean guard flags and preserve
absolute phase, with no restriction on the data or branch work. -/
theorem native_binary_select :
    ∃ C : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (p q : Program V),
      ∃ (F : Paper.Composition.Register) (u : Program ((V ⊕ Bit) ⊕ F.Wire)),
        depth u ≤ (depth p + depth q) *
          (max 36 (max (2*toffoliDepth+1) (70*Manuscript.depthBound+246)) + 2) + 12 ∧
        Fintype.card F.Wire ≤ ((p.map fun l => l.gates.length).sum + (q.map fun l => l.gates.length).sum) *
          (Fintype.card V*C+2) ∧
        (∀ ψ, run u (cleanInput ψ) = cleanInput (IntervalSelect.dispatch
          (fun w => if w 0 then linearRun q else linearRun p) ψ)) ∧
        (∀ ψ, run (Inverse.compact u) (cleanInput ψ) = cleanInput (IntervalSelect.dispatch
          (fun w => if w 0 then linearRun (Inverse.compact q) else linearRun (Inverse.compact p)) ψ)) := by
  obtain ⟨C,compile⟩ := NSYReplacement.compile_exact_native_program
  refine ⟨C,?_⟩
  intro V _ _ p q
  obtain ⟨A,u,du,wu,hu⟩ := compile p
  obtain ⟨B,v,dv,wv,hv⟩ := compile q
  obtain ⟨flip,dflip,hflip⟩ := native_toggle (V := (V ⊕ Bit) ⊕ A.Wire) (.inl (.inr 0))
  let p₀ := flip ++ u ++ flip
  let F : Paper.Composition.Register := ⟨A.Wire ⊕ B.Wire,inferInstance,inferInstance⟩
  let out := onSharedData p₀ v
  have forward (ψ : Ket (V ⊕ Bit)) :
      run out (cleanInput ψ) = cleanInput (IntervalSelect.dispatch
        (fun w => if w 0 then linearRun q else linearRun p) ψ) := by
    have low (χ : Ket (V ⊕ Bit)) :
        run p₀ (cleanInput χ) =
          cleanInput (flipSelect (ControlledPauliBlock.controlledMap (linearRun p) (flipSelect χ))) := by
      simp only [p₀,run_append,toggle_on_clean_selector flip hflip,hu]
    rw [show out = onSharedData p₀ v from rfl,onSharedData_exact _ _ _ _ low hv,binary_dispatch_control]
  refine ⟨F,out,?_,?_,forward,?_⟩
  · change depth (onSharedData p₀ v) ≤ _
    rw [onSharedData_depth,Nat.add_mul]
    change depth (flip ++ u ++ flip) + depth v ≤ _
    simp only [depth,List.length_append] at du dv dflip ⊢
    omega
  · change Fintype.card (A.Wire ⊕ B.Wire) ≤ _
    rw [Fintype.card_sum,Nat.add_mul]
    exact Nat.add_le_add wu wv
  · intro ψ
    let und := IntervalSelect.dispatch (fun w => if w 0 then
      linearRun (Inverse.compact q) else linearRun (Inverse.compact p)) ψ
    have inverseWord (w : Bit → Bool) :
        Spectator.slice und w =
          (if w 0 then linearRun (Inverse.compact q) else linearRun (Inverse.compact p))
            (Spectator.slice ψ w) := by
      funext x
      rfl
    have cancel : IntervalSelect.dispatch (fun w => if w 0 then linearRun q else linearRun p) und = ψ := by
      funext x
      change (if (x ∘ Sum.inr) 0 then linearRun q else linearRun p)
        (Spectator.slice und (x ∘ Sum.inr)) (x ∘ Sum.inl) = _
      rw [inverseWord]
      have merge : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext j; cases j <;> rfl
      have right (v : Program V) (χ : Ket V) : run v (run (Inverse.compact v) χ) = χ := by
        have onto : Function.Surjective (linearRun v) := by
          apply LinearMap.surjective_of_injective
          intro i j e
          simp only [linearRun_apply] at e
          simpa only [Inverse.compact_cancel] using congrArg (run (Inverse.compact v)) e
        obtain ⟨ρ,hρ⟩ := onto χ
        rw [linearRun_apply] at hρ
        rw [← hρ,Inverse.compact_cancel]
      by_cases h : (x ∘ Sum.inr) 0 = true
      · rw [if_pos h,if_pos h,linearRun_apply,linearRun_apply,right]
        exact congrArg ψ merge
      · rw [if_neg h,if_neg h,linearRun_apply,linearRun_apply,right]
        exact congrArg ψ merge
    change run (Inverse.compact out) (cleanInput ψ) = cleanInput und
    rw [← cancel,← forward,Inverse.compact_cancel]

theorem compact_rename_run {V W : Type} [Fintype V] [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (p : Program V) (ψ : Ket V) :
    run (Inverse.compact (p.map (Layer.rename e.toEmbedding))) (relabel e ψ) =
      relabel e (run (Inverse.compact p) ψ) := by
  have onto : Function.Surjective (linearRun p) := by
    apply LinearMap.surjective_of_injective
    intro a b eq
    simp only [linearRun_apply] at eq
    simpa only [Inverse.compact_cancel] using congrArg (run (Inverse.compact p)) eq
  obtain ⟨χ,hχ⟩ := onto ψ
  rw [linearRun_apply] at hχ
  rw [← hχ,← rename_run e p χ,Inverse.compact_cancel,Inverse.compact_cancel]

private theorem projected_inverse_run {V R : Type} [Fintype V] [Fintype R]
    [DecidableEq V] [DecidableEq R] (q : Program ((V ⊕ Fin 1) ⊕ R))
    (ψ : Ket (V ⊕ (Fin 1 ⊕ R))) :
    run (Inverse.compact (IntervalSelect.projectedProgram q)) ψ =
      run (IntervalSelect.projectedProgram (Inverse.compact q)) ψ := by
  let e := Equiv.sumAssoc V (Fin 1) R
  let h := parallel (parallel ([] : Program V) [SignedCube.uniformLayer (A := Fin 1)]) ([] : Program R)
  have singleton : (Finset.univ : Finset (Fin 1)) = {0} := by
    ext i
    have eq : i = 0 := Subsingleton.elim _ _
    simp [eq]
  have gates : SignedCube.uniformLayer (A := Fin 1) =
      ⟨[Gate.H 0],by simp⟩ := by
    apply Manuscript.Pair.layer_eq_of_gates
    simp [SignedCube.uniformLayer,singleton]
  have h_eq : h = [⟨[Gate.H (.inl (.inr 0))],by simp⟩] := by
    simp only [h,gates]
    congr 1
  have h_inv : Inverse.compact h = h := by
    rw [h_eq]
    rfl
  let pre := relabel e.symm ψ
  have move : relabel e pre = ψ := by funext x; simp [pre,relabel,Function.comp_def]
  rw [← move]
  change run (Inverse.compact ((h ++ q ++ h).map (Layer.rename e.toEmbedding))) (relabel e pre) =
    run ((h ++ Inverse.compact q ++ h).map (Layer.rename e.toEmbedding)) (relabel e pre)
  rw [compact_rename_run,← rename_run,Inverse.compact_append,Inverse.compact_append,h_inv,List.append_assoc]

/-- Hadamard selection of two arbitrary native circuits. The return
block of the actual compact inverse is the average of the two compact
inverses, with the same guard and selector work tested at zero. -/
theorem native_binary_average :
    ∃ C : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (p q : Program V),
      ∃ (F : Paper.Composition.Register) (u : Program (V ⊕ (Fin 1 ⊕ F.Wire))),
        depth u ≤ (depth p + depth q) *
          (max 36 (max (2*toffoliDepth+1) (70*Manuscript.depthBound+246)) + 2) + 14 ∧
        Fintype.card F.Wire ≤ ((p.map fun l => l.gates.length).sum + (q.map fun l => l.gates.length).sum) *
          (Fintype.card V*C+2) ∧
        (∀ ψ, FreshBlocks.block (run u) ψ = (2⁻¹ : ℂ) • (run p ψ + run q ψ)) ∧
        (∀ ψ, FreshBlocks.block (run (Inverse.compact u)) ψ =
          (2⁻¹ : ℂ) • (run (Inverse.compact p) ψ + run (Inverse.compact q) ψ)) := by
  obtain ⟨C,h⟩ := native_binary_select
  refine ⟨C,?_⟩
  intro V _ _ p q
  obtain ⟨F,u,du,wu,fwd,rev⟩ := h p q
  have average (r : Program ((V ⊕ Fin 1) ⊕ F.Wire)) (a b : Program V)
      (act : ∀ ψ, run r (cleanInput ψ) = cleanInput (IntervalSelect.dispatch
        (fun w => if w 0 then linearRun b else linearRun a) ψ)) :
      ∀ ψ, FreshBlocks.block (run (IntervalSelect.projectedProgram r)) ψ =
        (2⁻¹ : ℂ) • (run a ψ + run b ψ) := by
    have action (ψ : Ket (V ⊕ Fin 1)) :
        FreshBlocks.block (run r) ψ = IntervalSelect.dispatch
          (fun w => if w 0 then linearRun b else linearRun a) ψ := by
      funext x
      simp [FreshBlocks.block,FreshBlocks.projectZero,act,cleanInput]
    intro ψ
    funext x
    rw [IntervalSelect.projectedProgram_zero_block r _ action]
    let i : (Fin 1 → Bool) ≃ Bool := ⟨fun w => w 0,fun j _ => j,
      fun w => funext (fun k => congrArg w (Subsingleton.elim _ _)),fun _ => rfl⟩
    rw [← i.symm.sum_comp (fun w => (if w 0 then linearRun b else linearRun a) ψ x)]
    change _ = (2 : ℂ)⁻¹ * (run a ψ x + run b ψ x)
    simp [Fintype.sum_bool,i,linearRun_apply,add_comm]
  refine ⟨F,IntervalSelect.projectedProgram u,?_,wu,?_,?_⟩
  · rw [IntervalSelect.projectedProgram_depth]
    omega
  · exact average u p q fwd
  · intro ψ
    have revAct : run (Inverse.compact (IntervalSelect.projectedProgram u)) =
        run (IntervalSelect.projectedProgram (Inverse.compact u)) := funext (projected_inverse_run u)
    rw [revAct]
    exact average (Inverse.compact u) _ _ rev ψ

theorem nested_clean_assoc {L A B : Type} [Fintype A] [Fintype B] (ψ : Ket L) :
    relabel (Equiv.sumAssoc L A B) (cleanInput (A := B) (cleanInput (A := A) ψ)) =
      cleanInput (A := A ⊕ B) ψ := by
  funext w
  simp only [relabel,cleanInput,Function.comp_def,Equiv.sumAssoc_apply_inl_inl,
    Equiv.sumAssoc_apply_inl_inr,Equiv.sumAssoc_apply_inr]
  have z : (∀ j : A ⊕ B, w (.inr j) = false) ↔
      (∀ j : A, w (.inr (.inl j)) = false) ∧ (∀ j : B, w (.inr (.inr j)) = false) :=
    ⟨fun h => ⟨fun j => h _,fun j => h _⟩,fun h j => by
      cases j with | inl j => exact h.1 j | inr j => exact h.2 j⟩
  by_cases a : ∀ j : A, w (.inr (.inl j)) = false <;>
    by_cases b : ∀ j : B, w (.inr (.inr j)) = false <;> simp [z,a,b]

private theorem append_work_blocks {L A B : Type} [Fintype L] [Fintype A] [Fintype B]
    [DecidableEq L] [DecidableEq A] [DecidableEq B] (p : Program (L ⊕ A)) :
    FreshBlocks.block (run (appendWork (B := B) p)) = FreshBlocks.block (run p) ∧
      FreshBlocks.block (run (Inverse.compact (appendWork (B := B) p))) =
        FreshBlocks.block (run (Inverse.compact p)) := by
  have undo (χ : Ket (L ⊕ A)) (ζ : Ket B) :
      run (Inverse.compact (parallel p ([] : Program B))) (tensor χ ζ) =
        tensor (run (Inverse.compact p) χ) ζ := by
    have onto : Function.Surjective (linearRun p) := by
      apply LinearMap.surjective_of_injective
      intro a b eq
      simp only [linearRun_apply] at eq
      simpa only [Inverse.compact_cancel] using congrArg (run (Inverse.compact p)) eq
    obtain ⟨x,hx⟩ := onto χ
    rw [linearRun_apply] at hx
    rw [← hx,← run_nil (ψ := ζ),← parallel_run,
      Inverse.compact_cancel,Inverse.compact_cancel,run_nil]
  have word (x : L → Bool) : Sum.elim x (fun _ => false) ∘ Equiv.sumAssoc L A B =
      Sum.elim (Sum.elim x (fun _ => false)) (fun _ => false) := by
    funext j
    rcases j with (j|j)|j <;> rfl
  constructor
  · funext ψ x
    simp only [FreshBlocks.block,FreshBlocks.projectZero,← nested_clean_assoc ψ,
      appendWork,rename_run,clean_tensor (A := B),parallel_run,run_nil,relabel,word x]
    change run p (cleanInput ψ) (Sum.elim x (fun _ => false)) *
      NativeBank.basis (fun _ : B => false) (fun _ => false) = _
    simp [NativeBank.basis]
  · funext ψ x
    simp only [FreshBlocks.block,FreshBlocks.projectZero,← nested_clean_assoc ψ,
      appendWork,compact_rename_run,clean_tensor (A := B),undo,relabel,word x]
    change run (Inverse.compact p) (cleanInput ψ) (Sum.elim x (fun _ => false)) *
      NativeBank.basis (fun _ : B => false) (fun _ => false) = _
    simp [NativeBank.basis]

private theorem swap_work_blocks {L A B : Type} [Fintype L] [Fintype A] [Fintype B]
    [DecidableEq L] [DecidableEq A] [DecidableEq B] (p : Program (L ⊕ (B ⊕ A))) :
    let q := p.map (Layer.rename (swapWork (L := L) (A := B) (B := A)).toEmbedding)
    FreshBlocks.block (run q) = FreshBlocks.block (run p) ∧
      FreshBlocks.block (run (Inverse.compact q)) = FreshBlocks.block (run (Inverse.compact p)) := by
  let e := swapWork (L := L) (A := B) (B := A)
  have init (ψ : Ket L) : relabel e (cleanInput (A := B ⊕ A) ψ) = cleanInput (A := A ⊕ B) ψ := by
    funext w
    change (if ∀ j : B ⊕ A, w (.inr j.swap) = false then ψ (w ∘ Sum.inl) else 0) = _
    have z : (∀ j : B ⊕ A, w (.inr j.swap) = false) ↔ ∀ j : A ⊕ B, w (.inr j) = false :=
      ⟨fun h j => by simpa using h j.swap,fun h j => h j.swap⟩
    simp only [z,cleanInput]
  have word (x : L → Bool) : Sum.elim x (fun _ => false) ∘ e = Sum.elim x (fun _ => false) := by
    funext j
    rcases j with j|(j|j) <;> rfl
  dsimp only
  constructor
  · funext ψ x
    change run (p.map (Layer.rename e.toEmbedding)) (cleanInput ψ) _ = _
    rw [← init ψ,rename_run e p,show relabel e (run p (cleanInput ψ)) _ = _ from
      congrArg (run p (cleanInput ψ)) (word x)]
    rfl
  · funext ψ x
    change run (Inverse.compact (p.map (Layer.rename e.toEmbedding))) (cleanInput ψ) _ = _
    rw [← init ψ,compact_rename_run e p,show relabel e (run (Inverse.compact p) (cleanInput ψ)) _ = _ from
      congrArg (run (Inverse.compact p) (cleanInput ψ)) (word x)]
    rfl

/-- The selected arms use one shared data bank and disjoint private
work. The zero-work block averages the two arms in each direction. -/
theorem native_binary_average_disjoint :
    ∃ C : ℕ, ∀ {L A B : Type} [Fintype L] [Fintype A] [Fintype B]
      [DecidableEq L] [DecidableEq A] [DecidableEq B]
      (p : Program (L ⊕ A)) (q : Program (L ⊕ B)),
      ∃ (F : Paper.Composition.Register) (u : Program (L ⊕ ((A ⊕ B) ⊕ (Fin 1 ⊕ F.Wire)))),
        depth u ≤ (depth p + depth q) *
          (max 36 (max (2*toffoliDepth+1) (70*Manuscript.depthBound+246)) + 2) + 14 ∧
        Fintype.card F.Wire ≤ ((p.map fun l => l.gates.length).sum + (q.map fun l => l.gates.length).sum) *
          (Fintype.card (L ⊕ (A ⊕ B))*C+2) ∧
        (∀ ψ, FreshBlocks.block (run u) ψ =
          (2⁻¹ : ℂ) • (FreshBlocks.block (run p) ψ + FreshBlocks.block (run q) ψ)) ∧
        (∀ ψ, FreshBlocks.block (run (Inverse.compact u)) ψ =
          (2⁻¹ : ℂ) • (FreshBlocks.block (run (Inverse.compact p)) ψ +
            FreshBlocks.block (run (Inverse.compact q)) ψ)) := by
  obtain ⟨C,h⟩ := native_binary_average
  refine ⟨C,?_⟩
  intro L A B _ _ _ _ _ _ p q
  let P := appendWork (B := B) p
  let Q := (appendWork (B := A) q).map (Layer.rename (swapWork (L := L) (A := B) (B := A)).toEmbedding)
  obtain ⟨F,u,du,wu,fwd,rev⟩ := h P Q
  let e := Equiv.sumAssoc L (A ⊕ B) (Fin 1 ⊕ F.Wire)
  let r := u.map (Layer.rename e.toEmbedding)
  have depthP : depth P = depth p := by simp [P,appendWork,depth,Manuscript.Pair.parallel_nil_eq]
  have depthQ : depth Q = depth q := by simp [Q,appendWork,depth,Manuscript.Pair.parallel_nil_eq]
  have counts {I J : Type} [DecidableEq I] [DecidableEq J] (e : I ↪ J) (p : Program I) :
      ((p.map (Layer.rename e)).map fun l => l.gates.length).sum = (p.map fun l => l.gates.length).sum := by
    simp [List.map_map,Function.comp_def,Layer.rename]
  have countP : (P.map fun l => l.gates.length).sum = (p.map fun l => l.gates.length).sum := by
    simp only [P,appendWork,Manuscript.Pair.parallel_nil_eq,counts]
  have countQ : (Q.map fun l => l.gates.length).sum = (q.map fun l => l.gates.length).sum := by
    simp only [Q,appendWork,Manuscript.Pair.parallel_nil_eq,counts]
  have hp := append_work_blocks (B := B) p
  have hq := append_work_blocks (B := A) q
  have hs := swap_work_blocks (B := B) (A := A) (appendWork (B := A) q)
  change FreshBlocks.block (run P) = FreshBlocks.block (run p) ∧
    FreshBlocks.block (run (Inverse.compact P)) = FreshBlocks.block (run (Inverse.compact p)) at hp
  change FreshBlocks.block (run Q) = _ ∧ FreshBlocks.block (run (Inverse.compact Q)) = _ at hs
  have lift (T : Ket ((L ⊕ (A ⊕ B)) ⊕ (Fin 1 ⊕ F.Wire)) → Ket ((L ⊕ (A ⊕ B)) ⊕ (Fin 1 ⊕ F.Wire)))
      (U : Ket (L ⊕ ((A ⊕ B) ⊕ (Fin 1 ⊕ F.Wire))) → Ket (L ⊕ ((A ⊕ B) ⊕ (Fin 1 ⊕ F.Wire))))
      (act : ∀ χ, U (relabel e χ) = relabel e (T χ)) (ψ : Ket L) :
      FreshBlocks.block U ψ = FreshBlocks.block (FreshBlocks.block T) ψ := by
    funext x
    simp only [FreshBlocks.block,FreshBlocks.projectZero]
    have init : cleanInput (A := (A ⊕ B) ⊕ (Fin 1 ⊕ F.Wire)) ψ =
        relabel e (cleanInput (A := Fin 1 ⊕ F.Wire) (cleanInput (A := A ⊕ B) ψ)) :=
      (nested_clean_assoc ψ).symm
    rw [init,act]
    have word : Sum.elim x (fun _ => false) ∘ e =
        Sum.elim (Sum.elim x (fun _ => false)) (fun _ => false) := by
      funext j
      rcases j with (j|j)|j <;> rfl
    exact congrArg (T (cleanInput (cleanInput ψ))) word
  have applySums (T R : Ket (L ⊕ (A ⊕ B)) → Ket (L ⊕ (A ⊕ B))) (ψ : Ket L) :
      FreshBlocks.block (fun χ => (2⁻¹ : ℂ) • (T χ + R χ)) ψ =
        (2⁻¹ : ℂ) • (FreshBlocks.block T ψ + FreshBlocks.block R ψ) := rfl
  refine ⟨F,r,?_,?_,?_,?_⟩
  · change depth r ≤ _
    rw [show depth r = depth u from List.length_map _,← depthP,← depthQ]
    exact du
  · simpa only [countP,countQ] using wu
  · intro ψ
    rw [lift (run u) (run r) (rename_run e u)]
    change FreshBlocks.block (fun χ => FreshBlocks.block (run u) χ) ψ = _
    simp only [fwd,applySums,hp.1,hs.1,hq.1]
  · intro ψ
    rw [lift (run (Inverse.compact u)) (run (Inverse.compact r)) (compact_rename_run e u)]
    change FreshBlocks.block (fun χ => FreshBlocks.block (run (Inverse.compact u)) χ) ψ = _
    simp only [rev,applySums,hp.2,hs.2,hq.2]

end
end DepthReduction.Exact.SmallRegister.NSYRouting

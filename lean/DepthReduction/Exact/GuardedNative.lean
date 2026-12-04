module

public import DepthReduction.Exact.ControlledKernelError
public import DepthReduction.Exact.ArithmeticBank
public import DepthReduction.LayeredToffoli
public import DepthReduction.NativePauli

/-! # Exact guards for native phase and fanout kernels -/

@[expose] public section

namespace DepthReduction.Exact.SmallRegister.GuardedNative

open Circuit

noncomputable section

/-- Each target uses a coherent copy of the selector and its source
bit. One degree-two XOR bank implements the entire clock and erases its
workspace. Arbitrarily many targets may share either input. -/
theorem controlled_fanout_bank :
    ∃ C E : ℕ, ∀ {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
      (selector source : B → A),
      ∃ (R : Paper.Composition.Register) (q : Program ((A ⊕ B) ⊕ R.Wire)),
        depth q ≤ 70 * Manuscript.depthBound + 246 ∧
        Fintype.card R.Wire ≤ Fintype.card B * (C * 8^E) ∧
        ∀ ψ, run q (cleanInput ψ) = cleanInput (fun x =>
          ψ (Sum.elim (x ∘ Sum.inl)
            (fun b => xor (x (.inr b)) (x (.inl (selector b)) && x (.inl (source b)))))) := by
  obtain ⟨C,E,H⟩ := ArithmeticBank.xor_write
  refine ⟨C,E,?_⟩
  intro A B _ _ _ _ selector source
  let ps : B → Bank.Poly A := fun b => [[selector b, source b]]
  obtain ⟨R,q,d,w,h⟩ := H ps 2 (by intro b; simp [ps,Bank.degreeLE])
  have count (bs : List B) : (CoherentWrite.polynomial ps bs).length = bs.length := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      change (CoherentWrite.row (ps b) b ++ CoherentWrite.polynomial ps bs).length = _
      simp [CoherentWrite.row,ps,ih,Nat.add_comm]
  rw [count] at w
  simp only [CoherentWrite.controls,Finset.length_toList,Finset.card_univ,Fintype.card_sum] at w
  refine ⟨R,q,d,Nat.le_of_add_le_add_left w,?_⟩
  intro ψ
  rw [h]
  congr 1
  funext x
  apply congrArg ψ
  funext j
  rcases j with a|b
  · rfl
  · simp [CoherentWrite.move,CoherentWrite.values,CoherentWrite.controls,ps,Bank.eval]

abbrev Bit := Fin 1
abbrev GuardedWires := (Bit ⊕ Bit) ⊕ (Bit ⊕ Bit)

def flagWire : GuardedWires := .inr (.inr 0)
def dataWire : GuardedWires := .inl (.inl 0)
def selectorWire : GuardedWires := .inl (.inr 0)

private def guard : Program GuardedWires :=
  toffoliLayers dataWire selectorWire flagWire
    (by decide) (by decide) (by decide)

private def guardedMove (x : GuardedWires → Bool) : GuardedWires → Bool :=
  Function.update x flagWire (xor (x flagWire) (x dataWire && x selectorWire))

private theorem guard_action (ψ : Ket GuardedWires) : run guard ψ = ψ ∘ guardedMove := by
  funext x
  exact toffoliLayers_act _ _ _ _ _ _ ψ x

private theorem guarded_move_twice (x : GuardedWires → Bool) :
    guardedMove (guardedMove x) = x := by
  funext j
  by_cases h : j = flagWire
  · subst j
    simp only [guardedMove,Function.update_self]
    have a : flagWire ≠ dataWire := by decide
    have b : flagWire ≠ selectorWire := by decide
    simp only [Function.update_of_ne a.symm,Function.update_of_ne b.symm]
    cases x flagWire <;> cases (x dataWire && x selectorWire) <;> rfl
  · simp [guardedMove,Function.update_of_ne h]

/-- Guard an arbitrary reference operation on the conjunction of the
data bit and independent selector. The temporary conjunction is
returned to zero even when the active reference leaks. -/
theorem native_guarded_phase_pair (v : Program Bit) :
    ∃ q : Program GuardedWires, depth q ≤ 5*depth v+22 ∧
      ∀ ψ : Ket ((Bit ⊕ Bit) ⊕ Bit),
        run q (fun x => if x flagWire then 0 else
          ψ (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl))) =
        fun x => if x flagWire then 0 else
          if x dataWire && x selectorWire then
            ((linearRun (Inverse.program v)).comp (ControlledKernelError.flipRef.comp
              ((linearRun v).comp ControlledKernelError.flipRef)))
              (fun y => ψ (Sum.elim (x ∘ Sum.inl) y)) (x ∘ Sum.inr ∘ Sum.inl)
          else ψ (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl)) := by
  obtain ⟨p,d,h⟩ := ControlledKernelError.native_phase_pair v
  let mid := parallel ([] : Program (Bit ⊕ Bit)) p
  refine ⟨guard++mid++guard,?_,?_⟩
  · have g : depth guard = 10 := toffoliLayers_depth _ _ _ _ _ _
    have m : depth mid = depth p := by
      simpa [mid,depth] using parallel_depth ([] : Program (Bit ⊕ Bit)) p
    have len : depth (guard++mid++guard) = depth guard+depth mid+depth guard := by
      simp [depth,Nat.add_assoc]
    omega
  · intro ψ
    let ψ₀ : Ket GuardedWires := fun x => if x flagWire then 0 else
      ψ (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl))
    let op := (linearRun (Inverse.program v)).comp (ControlledKernelError.flipRef.comp
      ((linearRun v).comp ControlledKernelError.flipRef))
    rw [run_append,run_append,guard_action,guard_action]
    funext x
    let z := guardedMove x
    let a := x ∘ Sum.inl
    let b := z ∘ Sum.inr
    have cfg : Sum.elim a b = z := by
      funext j
      rcases j with j|j
      · change x (.inl j) = guardedMove x (.inl j)
        simp [guardedMove,flagWire]
      · rfl
    have step := congrFun (Spectator.parallel_right_slice p (ψ₀ ∘ guardedMove) a) b
    change run mid (ψ₀ ∘ guardedMove) (Sum.elim a b) =
      run p (Spectator.rightSlice (ψ₀ ∘ guardedMove) a) b at step
    change run mid (ψ₀ ∘ guardedMove) z = _
    rw [← cfg,step,h]
    let c := b ∘ Sum.inr
    let t := b ∘ Sum.inl
    have tg : t = x ∘ Sum.inr ∘ Sum.inl := by
      funext i
      change guardedMove x (.inr (.inl i)) = x (.inr (.inl i))
      simp [guardedMove,flagWire]
    have cs : c 0 = xor (x flagWire) (x dataWire && x selectorWire) := by
      change guardedMove x flagWire = _
      exact Function.update_self _ _ _
    let χ := Spectator.rightSlice (ψ₀ ∘ guardedMove) a
    have sl : Spectator.slice χ c =
        if x flagWire then 0 else fun y => ψ (Sum.elim a y) := by
      funext y
      let w : GuardedWires → Bool := Sum.elim a (Sum.elim y c)
      have wf : guardedMove w flagWire = x flagWire := by
        change xor (c 0) (x dataWire && x selectorWire) = x flagWire
        rw [cs]
        cases x flagWire <;> cases (x dataWire && x selectorWire) <;> rfl
      have wa : guardedMove w ∘ Sum.inl = a := by
        funext j
        change Function.update w flagWire (xor (w flagWire) (w dataWire && w selectorWire)) (.inl j) = a j
        rw [Function.update_of_ne (by simp [flagWire])]
        rfl
      have wy : guardedMove w ∘ Sum.inr ∘ Sum.inl = y := by
        funext i
        change Function.update w flagWire (xor (w flagWire) (w dataWire && w selectorWire)) (.inr (.inl i)) = y i
        rw [Function.update_of_ne (by simp [flagWire])]
        rfl
      change (if guardedMove w flagWire then 0 else
          ψ (Sum.elim (guardedMove w ∘ Sum.inl) (guardedMove w ∘ Sum.inr ∘ Sum.inl))) = _
      rw [wf,wa,wy]
      cases x flagWire <;> rfl
    have recover : Sum.elim t c = b := by funext j; cases j <;> rfl
    have off : χ b = Spectator.slice χ c t := by
      change χ b = χ (Sum.elim t c)
      rw [recover]
    change (if c 0 then op (Spectator.slice χ c) t else χ b) = _
    rw [off,sl,tg,cs]
    cases xf : x flagWire <;> cases k : (x dataWire && x selectorWire) <;>
      simp [xf,k,op,Function.comp_def,a]

def bitWord (b : Bool) : Bit → Bool := fun _ => b

private theorem update_bit (x : Bit → Bool) (b : Bool) :
    Function.update x 0 b = bitWord b := by
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp [bitWord]

private def hBasis : Program Bit :=
  serial [.S 0,.S 0,.S 0,.H 0,.T 0,.H 0,.S 0]

def hadMap : Ket Bit →ₗ[ℂ] Ket Bit := linearRun [⟨[.H 0],by simp⟩]

theorem hadMap_apply (ψ : Ket Bit) (x : Bit → Bool) :
    hadMap ψ x = Slots.H (fun b => ψ (bitWord b)) (x 0) := by
  simp [hadMap,linearRun_apply,run_singleton,sweep_cons,Gate.act,update_bit]

private theorem hBasis_matrix (ψ : Ket Bit) (b : Bool) :
    run hBasis ψ (bitWord b) =
      let A := (1+eighthRoot)/2
      let B := Complex.I*(1-eighthRoot)/2
      if b then B*ψ (bitWord false)+A*ψ (bitWord true)
      else A*ψ (bitWord false)-B*ψ (bitWord true) := by
  rw [hBasis,run_serial]
  have s2 : Slots.scale^2 = (1/2 : ℂ) := by rw [pow_two,Slots.scale_sq]
  have i3 : Complex.I^3 = -Complex.I := by rw [pow_succ,Complex.I_sq]; simp
  have i4 : Complex.I^4 = 1 := by rw [pow_succ,i3,neg_mul,Complex.I_mul_I]; simp
  cases b <;>
    simp [sweep_cons,Gate.act,update_bit,Slots.H,Slots.phase,bitWord] <;>
    (try simp only [bitWord]) <;> ring_nf <;> rw [s2] <;>
    simp only [i3,i4] <;> ring

private theorem hBasis_intertwines (ψ : Ket Bit) :
    run hBasis (hadMap ψ) = ControlledKernelError.flipRef (run hBasis ψ) := by
  funext x
  have hx : x = bitWord (x 0) := by
    funext j
    have e : j = 0 := Subsingleton.elim _ _
    subst j
    rfl
  let A := (1+eighthRoot)/2
  let B := Complex.I*(1-eighthRoot)/2
  have s2 : Slots.scale^2 = (1/2 : ℂ) := by rw [pow_two,Slots.scale_sq]
  have plus : Slots.scale*(A+B) = A := by
    dsimp [A,B,eighthRoot]
    ring_nf
    simp [Complex.I_sq,s2]
    ring
  have minus : Slots.scale*(A-B) = B := by
    dsimp [A,B,eighthRoot]
    ring_nf
    simp [Complex.I_sq,s2]
    ring
  conv_lhs => rw [hx,hBasis_matrix]
  change _ = run hBasis ψ (fun i => !(x i))
  have neg : (fun i => !(x i)) = bitWord (!(x 0)) := by
    funext i
    exact congrArg Bool.not (congrFun hx i)
  rw [neg,hBasis_matrix]
  simp only [hadMap_apply]
  let a := ψ (bitWord false)
  let b := ψ (bitWord true)
  cases h : x 0
  · change A*(Slots.scale*(a+1*b))-B*(Slots.scale*(a+(-1)*b)) = B*a+A*b
    linear_combination a * minus + b * plus
  · change B*(Slots.scale*(a+1*b))+A*(Slots.scale*(a+(-1)*b)) = A*a-B*b
    linear_combination a * plus - b * minus

/-- Controlled H from a native change of basis and a single exact
controlled X. The inactive action is exact for every joint ket. -/
theorem native_controlled_h :
    ∃ p : Program (Bit ⊕ Bit), depth p ≤ 36 ∧
      ∀ ψ, run p ψ = ControlledPauliBlock.controlledMap hadMap ψ := by
  let cx : Program (Bit ⊕ Bit) := [⟨[.cnot (.inr 0) (.inl 0) (by simp)],by simp⟩]
  have hc : ∀ ψ, run cx ψ = ControlledPauliBlock.controlledMap ControlledKernelError.flipRef ψ := by
    intro ψ
    funext x
    have cfg : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext j; cases j <;> rfl
    change ψ (flipTargets (.inr 0) {(.inl 0)} x) = _
    by_cases h : x (.inr 0)
    · change _ = if x (.inr 0) then ψ (Sum.elim (fun i => !(x (.inl i))) (x ∘ Sum.inr)) else ψ x
      rw [ite_eq_left h]
      apply congrArg ψ
      funext j
      rcases j with i|i
      · have e : i = 0 := Subsingleton.elim _ _
        subst i
        simp [flipTargets,h]
      · simp [flipTargets]
    · change _ = if x (.inr 0) then ψ (Sum.elim (fun i => !(x (.inl i))) (x ∘ Sum.inr)) else ψ x
      rw [ite_eq_right h]
      apply congrArg ψ
      funext j
      simp [flipTargets,h]
  obtain ⟨p,d,e⟩ := ControlledPauliBlock.native_controlled_conjugation hBasis cx _ hc
  have size : depth hBasis = 7 := rfl
  have cd : depth cx = 1 := rfl
  refine ⟨p,by omega,?_⟩
  have op : (linearRun (Inverse.program hBasis)).comp
      (ControlledKernelError.flipRef.comp (linearRun hBasis)) = hadMap := by
    apply LinearMap.ext
    intro ψ
    simp only [LinearMap.comp_apply,linearRun_apply]
    rw [← hBasis_intertwines,Inverse.cancel]
  intro ψ
  exact (e ψ).trans (congrArg (fun U => ControlledPauliBlock.controlledMap U ψ) op)

/-- Action of a clock whose local programs retain all selector copies. -/
def copiedClock {L B : Type} (U : (B → Bool) → (Ket L →ₗ[ℂ] Ket L))
    (ψ : Ket ((L ⊕ Bit) ⊕ B)) : Ket ((L ⊕ Bit) ⊕ B) :=
  fun x =>
    let c := x ∘ Sum.inl ∘ Sum.inr
    let copies := x ∘ Sum.inr
    U copies (fun y => ψ (Sum.elim (Sum.elim y c) copies)) (x ∘ Sum.inl ∘ Sum.inl)

/-- Toggle selector copies from the retained selector bit. -/
def selectorMove {L B : Type} (x : ((L ⊕ Bit) ⊕ B) → Bool) : ((L ⊕ Bit) ⊕ B) → Bool :=
  Sum.elim (x ∘ Sum.inl) (fun b => xor (x (.inr b)) (x (.inl (.inr 0))))

/-- One native clock broadcasts the common selector to all copy wires. -/
def selectorCopy {L B : Type} [Fintype B] [DecidableEq L] [DecidableEq B] :
    Program ((L ⊕ Bit) ⊕ B) :=
  let src : (L ⊕ Bit) ⊕ B := .inl (.inr 0)
  let targets := Finset.univ.map (Function.Embedding.inr : B ↪ (L ⊕ Bit) ⊕ B)
  [⟨[Gate.fanout src targets (by simp [src,targets])],by simp⟩]

theorem selectorCopy_action {L B : Type} [Fintype B] [DecidableEq L] [DecidableEq B]
    (ψ : Ket ((L ⊕ Bit) ⊕ B)) : run selectorCopy ψ = ψ ∘ selectorMove := by
  funext x
  apply congrArg ψ
  funext j
  rcases j with j|j <;> simp [selectorCopy,run_singleton,sweep_cons,Gate.act,flipTargets,selectorMove]

theorem copiedClock_sandwich {L B : Type} [Fintype B]
    (U : (B → Bool) → (Ket L →ₗ[ℂ] Ket L)) (ψ : Ket (L ⊕ Bit)) :
    copiedClock U (cleanInput ψ ∘ selectorMove) ∘ selectorMove =
      cleanInput (fun x => U (fun _ => x (.inr 0)) (Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl)) := by
  funext x
  let w := selectorMove x
  let c := x ∘ Sum.inl ∘ Sum.inr
  let b := w ∘ Sum.inr
  let ydata := x ∘ Sum.inl ∘ Sum.inl
  have dat : (w ∘ Sum.inl) ∘ Sum.inl = ydata := by rfl
  have ctrl : (w ∘ Sum.inl) ∘ Sum.inr = c := by rfl
  have flag (y : L → Bool) :
      selectorMove (Sum.elim (Sum.elim y c) b) =
      Sum.elim (Sum.elim y c) (x ∘ Sum.inr) := by
    funext j
    rcases j with j|j
    · rfl
    · have hb : b j = xor (x (.inr j)) (c 0) := by
        change selectorMove x (.inr j) = _
        rfl
      change xor (b j) (c 0) = x (.inr j)
      rw [hb]
      cases x (.inr j) <;> cases c 0 <;> rfl
  change U b (fun y => cleanInput ψ (selectorMove (Sum.elim (Sum.elim y (w ∘ Sum.inl ∘ Sum.inr)) b)))
    ((w ∘ Sum.inl) ∘ Sum.inl) = _
  rw [dat,← Function.comp_assoc,ctrl]
  have f (y : L → Bool) : cleanInput ψ (selectorMove (Sum.elim (Sum.elim y c) b)) =
      if ∀ j : B, x (.inr j) = false then Spectator.slice ψ c y else 0 := by
    rw [flag]
    rfl
  simp only [f]
  by_cases zero : ∀ j : B, x (.inr j) = false
  · have eq : b = fun _ => c 0 := by
      funext j
      change selectorMove x (.inr j) = _
      simp [selectorMove,zero,c]
    simp [eq,zero,cleanInput,c,ydata]
    rfl
  · have off : (fun y : L → Bool =>
        if ∀ j : B, x (.inr j) = false then Spectator.slice ψ c y else 0) = 0 := by
      funext y
      exact ite_eq_right zero
    rw [off,map_zero]
    exact (ite_eq_right zero).symm

/-- Broadcast, execute the disjoint replacement programs, and erase
all selector copies in two fanout clocks. -/
theorem native_selector_copy_clock {L B : Type} [Fintype L] [Fintype B]
    [DecidableEq L] [DecidableEq B] (middle : Program ((L ⊕ Bit) ⊕ B))
    (U : (B → Bool) → (Ket L →ₗ[ℂ] Ket L))
    (act : ∀ ψ, run middle ψ = copiedClock U ψ) :
    ∃ p : Program ((L ⊕ Bit) ⊕ B), depth p = depth middle+2 ∧
      ∀ ψ, run p (cleanInput ψ) = cleanInput
        (fun x => U (fun _ => x (.inr 0)) (Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl)) := by
  refine ⟨selectorCopy ++ middle ++ selectorCopy,?_,?_⟩
  · have one : depth (selectorCopy (L := L) (B := B)) = 1 := rfl
    simp only [depth,List.length_append] at *
    omega
  · intro ψ
    rw [run_append,run_append,selectorCopy_action,act,selectorCopy_action,copiedClock_sandwich]

def allT (n : ℕ) : Layer (Fin n) :=
  ⟨(List.finRange n).map Gate.T,by
    apply List.Pairwise.map _ _ (List.nodup_finRange n)
    intro i j h
    simpa [Gate.support] using h⟩

private def tSingle (f : Bool → ℂ) (b : Bool) :=
  (if b then eighthRoot else 1) * f b

private theorem tSweep {n : ℕ} (qs : List (Fin n)) (nd : qs.Nodup)
    (f : Fin n → Bool → ℂ) :
    sweep (qs.map Gate.T) (NativePauli.product f) =
      NativePauli.product (fun i => if i ∈ qs then tSingle (f i) else f i) := by
  induction qs generalizing f with
  | nil => simp
  | cons q qs ih =>
    have site : (Gate.T q).act (NativePauli.product f) =
        NativePauli.product (Function.update f q (tSingle (f q))) := by
      funext x
      change (if x q then eighthRoot else 1) * NativePauli.product f x = _
      rw [NativePauli.product,NativePauli.product,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ q),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ q),Function.update_self]
      have rest :
          (∏ j ∈ Finset.univ.erase q, (Function.update f q (tSingle (f q))) j (x j)) =
            ∏ j ∈ Finset.univ.erase q, f j (x j) := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [rest]
      exact (mul_assoc _ _ _).symm
    rw [List.map_cons,sweep_cons,site,ih nd.of_cons]
    apply congrArg NativePauli.product
    funext j
    by_cases h : j=q
    · subst j
      simp [(List.nodup_cons.mp nd).1]
    · simp [h,Function.update_of_ne]

private def basisClock (n : ℕ) : Program (Fin n) :=
  let s := NativePauli.gates .S (fun _ => true)
  let h := NativePauli.gates .H (fun _ => true)
  [s,s,s,h,allT n,h,s]

private theorem basisClock_product {n : ℕ} (f : Fin n → Bool → ℂ) :
    run (basisClock n) (NativePauli.product f) =
      NativePauli.product (fun j b => run hBasis (fun w => f j (w 0)) (bitWord b)) := by
  simp only [basisClock,run_cons,run_nil,NativePauli.layer_product,ite_true,allT,
    tSweep _ (List.nodup_finRange n),List.mem_finRange,ite_true]
  rfl

private def allFlip {n : ℕ} : Ket (Fin n) →ₗ[ℂ] Ket (Fin n) where
  toFun ψ := fun x => ψ (fun i => !(x i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem basisClock_intertwines {n : ℕ} (ψ : Ket (Fin n)) :
    run (basisClock n) (run [NativePauli.gates .H (fun _ => true)] ψ) =
      allFlip (run (basisClock n) ψ) := by
  have product (f : Fin n → Bool → ℂ) :
      run (basisClock n) (run [NativePauli.gates .H (fun _ => true)] (NativePauli.product f)) =
        allFlip (run (basisClock n) (NativePauli.product f)) := by
    simp only [run_singleton,NativePauli.layer_product,if_true,basisClock_product]
    funext x
    apply Finset.prod_congr rfl
    intro j _
    have site : (fun w : Bit → Bool => NativePauli.Kind.single .H (f j) (w 0)) =
        hadMap (fun w => f j (w 0)) := by
      funext w
      exact (hadMap_apply (fun x => f j (x 0)) w).symm
    change run hBasis (fun w : Bit → Bool => NativePauli.Kind.single .H (f j) (w 0))
        (bitWord (x j)) = run hBasis (fun w => f j (w 0)) (bitWord (!(x j)))
    rw [site,hBasis_intertwines]
    rfl
  have expansion : ψ = ∑ y : Fin n → Bool, ψ y • NativeBank.basis y := by
    funext x
    simp [Finset.sum_apply,NativeBank.basis,Pi.smul_apply,smul_eq_mul,mul_ite]
  simp only [← linearRun_apply]
  rw [expansion]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp only [map_smul,linearRun_apply,NativePauli.basis_product,product]

/-- Compile a full Hadamard clock under one common selector using
parallel native basis changes and one controlled fanout kernel.
No extra scratch wires are needed. -/
theorem native_controlled_h_clock (n : ℕ) :
    ∃ p : Program (Fin n ⊕ Bit), depth p ≤ 36 ∧
      ∀ ψ, run p ψ = ControlledPauliBlock.controlledMap
        (linearRun [NativePauli.gates .H (fun _ => true)]) ψ := by
  let src : Fin n ⊕ Bit := .inr 0
  let dst := Finset.univ.map (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Bit)
  have separate : src ∉ dst := by simp [src,dst]
  let fan : Program (Fin n ⊕ Bit) := [⟨[.fanout src dst separate],by simp⟩]
  have action (ψ : Ket (Fin n ⊕ Bit)) : run fan ψ = ControlledPauliBlock.controlledMap allFlip ψ := by
    funext x
    change ψ (flipTargets src dst x) = _
    by_cases h : x (.inr 0)
    · change _ = if x (.inr 0) then ψ (Sum.elim (fun i => !(x (.inl i))) (x ∘ Sum.inr)) else ψ x
      rw [ite_eq_left h]
      apply congrArg ψ
      funext j
      cases j <;> simp [flipTargets,src,dst,h]
    · change _ = if x (.inr 0) then ψ (Sum.elim (fun i => !(x (.inl i))) (x ∘ Sum.inr)) else ψ x
      rw [ite_eq_right h]
      apply congrArg ψ
      funext j
      simp [flipTargets,src,dst,h]
  obtain ⟨p,d,e⟩ := ControlledPauliBlock.native_controlled_conjugation (basisClock n) fan _ action
  have size : depth (basisClock n) = 7 := rfl
  have fd : depth fan = 1 := rfl
  refine ⟨p,by omega,?_⟩
  have op : (linearRun (Inverse.program (basisClock n))).comp (allFlip.comp (linearRun (basisClock n))) =
      linearRun [NativePauli.gates .H (fun _ => true)] := by
    apply LinearMap.ext
    intro ψ
    simp only [LinearMap.comp_apply,linearRun_apply]
    rw [← basisClock_intertwines,Inverse.cancel]
  intro ψ
  exact (e ψ).trans (congrArg (fun U => ControlledPauliBlock.controlledMap U ψ) op)

open ControlledPauliBlock (controlledMap)

theorem controlled_map_comp {L : Type} (P Q : Ket L →ₗ[ℂ] Ket L)
    (ψ : Ket (L ⊕ Bit)) :
    controlledMap Q (controlledMap P ψ) = controlledMap (Q.comp P) ψ := by
  funext x
  let c := x ∘ Sum.inr
  let d := x ∘ Sum.inl
  have slice : Spectator.slice (controlledMap P ψ) c =
      if c 0 then P (Spectator.slice ψ c) else Spectator.slice ψ c := by
    funext y
    change (if c 0 then P (Spectator.slice ψ c) y else Spectator.slice ψ c y) = _
    split <;> rfl
  change (if c 0 then Q (Spectator.slice (controlledMap P ψ) c) d else controlledMap P ψ x) =
    (if c 0 then Q (P (Spectator.slice ψ c)) d else ψ x)
  rw [slice]
  cases h : c 0
  · have hc : x (.inr 0) = false := h
    simp [h,hc,controlledMap]
  · simp [h]

/-- Compose exact controlled replacement clocks on one selector.
Absolute phase and inactivity are preserved at arbitrary depth. -/
theorem native_controlled_schedule {L : Type} [DecidableEq L]
    (sites : List (Program (L ⊕ Bit) × (Ket L →ₗ[ℂ] Ket L))) (bound : ℕ)
    (d : ∀ s ∈ sites, depth s.1 ≤ bound)
    (a : ∀ s ∈ sites, ∀ ψ, run s.1 ψ = controlledMap s.2 ψ) :
    ∃ p : Program (L ⊕ Bit), depth p ≤ sites.length*bound ∧
      ∀ ψ, run p ψ = controlledMap (sites.foldr (fun s u => u.comp s.2) LinearMap.id) ψ := by
  induction sites with
  | nil =>
    refine ⟨[],by simp [depth],?_⟩
    intro ψ
    funext x
    have cfg : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
      funext j
      cases j <;> rfl
    simp [controlledMap,run_nil,Spectator.slice,cfg]
  | cons s sites ih =>
    obtain ⟨q,qd,qa⟩ := ih
      (fun j hj => d j (List.mem_cons_of_mem _ hj))
      (fun j hj => a j (List.mem_cons_of_mem _ hj))
    refine ⟨s.1++q,?_,?_⟩
    · have h := d s (by simp)
      rw [show depth (s.1++q) = depth s.1+depth q from List.length_append]
      simp only [List.length_cons,Nat.succ_mul]
      omega
    · intro ψ
      rw [run_append,a s (by simp),qa,controlled_map_comp]
      rfl

/-- Three native clocks prepare all independent HTH coins. -/
def hthClock (n : ℕ) : Program (Fin n) :=
  [NativePauli.gates .H (fun _ => true),allT n,NativePauli.gates .H (fun _ => true)]

theorem hthClock_transcript (n : ℕ) :
    run (hthClock n) (NativeBank.basis (fun _ => false)) = transcriptAmp := by
  simp only [hthClock,NativePauli.basis_product,run_cons,run_nil,NativePauli.layer_product,
    allT,tSweep _ (List.nodup_finRange n),List.mem_finRange,ite_true]
  funext w
  apply Finset.prod_congr rfl
  intro i _
  exact hth_coin (w i)

end
end DepthReduction.Exact.SmallRegister.GuardedNative

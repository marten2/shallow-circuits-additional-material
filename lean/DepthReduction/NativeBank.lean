module

public import DepthReduction.AndTreeTriple
public import DepthReduction.Scatter
public import DepthReduction.Banks

/-! # Native synthesis of an explicit polynomial phase bank

One fanout layer loads a copy for every literal occurrence. Each monomial
uses balanced AND trees on its own copies. At arities nine through twelve,
three subtree roots receive one CCZ. The final fanout unloads the copies.
-/

@[expose] public section

namespace DepthReduction.Circuit.NativeBank

open Bank
variable {α : Type*}

/-- The private wires and verified evaluation circuit of one monomial. -/
structure MonomialCircuit (t : List α) where
  Wire : Type
  [wireEq : DecidableEq Wire]
  [wireFin : Fintype Wire]
  origin : Wire → Option α
  program : Program Wire
  width_le : Fintype.card Wire ≤ 2 * t.length + 1
  depth_le : depth program ≤ max 10 (20 * (Nat.clog 2 t.length - 1) + 3)
  depth_positive : t ≠ [] → depth program ≤ 20 * (Nat.clog 2 t.length - 1) + 3
  depth_twelve : t.length ≤ 12 → depth program ≤ 49
  action : ∀ x : α → Bool,
    let v := fun i => ((origin i).map x).getD false
    run program (basis v) = Slots.phase (t.all x) • basis v

namespace MonomialCircuit

/-- Apply a constant sign and return its one scratch wire to zero. -/
def constant : MonomialCircuit ([] : List α) where
  Wire := Unit
  origin := fun _ => none
  program := serial (xGate () ++ zGate () ++ xGate ())
  width_le := Nat.le_refl 1
  depth_le := Nat.le_max_left ..
  depth_positive := fun hn => (hn rfl).elim
  depth_twelve := fun _ => by decide
  action _ := by
    dsimp only
    rw [run_serial]
    funext y
    simp only [sweep_append, xGate_act, zGate_act, Function.update_idem, Function.update_self]
    have flat : Function.update y () (!!y ()) = y := by funext j; cases j; simp
    rw [flat]
    by_cases hy : y = fun _ => false
    · subst y; simp [basis, Slots.phase]
    · simp [basis, hy]

def binary (a : α) (t : List α) (fallback : t.length + 1 ≤ 8 ∨ 12 < t.length + 1) :
    MonomialCircuit (a :: t) := by
  let tree := AndTree.ofList a t
  have height : tree.height ≤ Nat.clog 2 (t.length + 1) := by
    have h := AndTree.height_le tree (AndTree.balanced_ofList a t)
    rwa [AndTree.size_ofList] at h
  refine {
    Wire := tree.Wires
    origin := tree.origin
    program := tree.sign
    width_le := ?_
    depth_le := (AndTree.depth_sign tree).trans ?_
    depth_positive := fun _ => (AndTree.depth_sign tree).trans ?_
    depth_twelve := fun h => (AndTree.depth_sign tree).trans ?_
    action := fun x => ?_ }
  · have h := AndTree.card_wires tree
    rw [AndTree.size_ofList] at h
    simp only [List.length_cons]
    omega
  · simp only [List.length_cons]; omega
  · simp only [List.length_cons]; omega
  · simp only [List.length_cons] at h
    have small : t.length + 1 ≤ 8 := fallback.resolve_right (by omega)
    have log : Nat.clog 2 (t.length + 1) ≤ 3 := Nat.clog_le_of_le_pow small
    omega
  · change run tree.sign (basis (tree.loaded x)) = _ • basis (tree.loaded x)
    rw [AndTree.sign_basis, AndTree.all_ofList]

theorem direct_ccz_depth (a b c : α) :
    depth (AndTree.Triple.ofList a b c []).sign = 9 := by
  rw [AndTree.Triple.depth_sign]
  simp [AndTree.Triple.ofList,AndTree.ofList,AndTree.height]

def triple (a b c : α) (t : List α) (split : t = [] ∨ 6 ≤ t.length) (hi : t.length ≤ 9) :
    MonomialCircuit (a :: b :: c :: t) := by
  let tree := AndTree.Triple.ofList a b c t
  have short := AndTree.Triple.depth_small a b c t hi
  have generic : depth tree.sign ≤ 20 * (Nat.clog 2 (a :: b :: c :: t).length - 1) + 3 := by
    change depth (AndTree.Triple.ofList a b c t).sign ≤ _
    rcases split with rfl|lo
    · rw [direct_ccz_depth]
      exact (show 9 ≤ 20 * (Nat.clog 2 3 - 1) + 3 by decide)
    · have log : 3 < Nat.clog 2 (a :: b :: c :: t).length :=
        (Nat.lt_clog_iff_pow_lt (by decide)).2 (by simp only [List.length_cons]; omega)
      omega
  refine {
    Wire := tree.Wires
    origin := tree.origin
    program := tree.sign
    width_le := ?_
    depth_le := generic.trans (Nat.le_max_right ..)
    depth_positive := fun _ => generic
    depth_twelve := fun _ => short
    action := fun x => ?_ }
  · have h : Fintype.card tree.Wires + 3 = 2 * (t.length + 3) :=
      AndTree.Triple.width_ofList a b c t
    simp only [List.length_cons]
    omega
  · change run tree.sign (basis (tree.loaded x)) = _ • basis (tree.loaded x)
    rw [AndTree.Triple.sign_basis, AndTree.Triple.all_ofList]

/-- Three literals need only a CCZ. At arities nine through twelve, three
roots save one Toffoli level in each direction. -/
def ofList : (t : List α) → MonomialCircuit t
  | [] => constant
  | [a] => binary a [] (.inl (by decide : 1 ≤ 8))
  | [a,b] => binary a [b] (.inl (by decide : 2 ≤ 8))
  | [a,b,c] => triple a b c [] (Or.inl rfl) (Nat.zero_le 9)
  | a :: b :: c :: t =>
    if h : 6 ≤ t.length ∧ t.length ≤ 9 then triple a b c t (Or.inr h.1) h.2
    else binary a (b :: c :: t) (by simp only [List.length_cons]; omega)

end MonomialCircuit

abbrev Local (t : List α) : Type := (MonomialCircuit.ofList t).Wire

instance localFin (t : List α) : Fintype (Local t) := (MonomialCircuit.ofList t).wireFin
instance localEq (t : List α) : DecidableEq (Local t) := (MonomialCircuit.ofList t).wireEq

def localOrigin (t : List α) : Local t → Option α := (MonomialCircuit.ofList t).origin

abbrev Work : Poly α → Type
  | [] => Empty
  | t::p => Local t ⊕ Work p

instance workFin : (p : Poly α) → Fintype (Work p)
  | [] => inferInstanceAs (Fintype Empty)
  | t::p => letI := workFin p; inferInstanceAs (Fintype (Local t ⊕ Work p))

instance workEq : (p : Poly α) → DecidableEq (Work p)
  | [] => inferInstanceAs (DecidableEq Empty)
  | t::p => letI := workEq p; inferInstanceAs (DecidableEq (Local t ⊕ Work p))

def origin : (p : Poly α) → Work p → Option α
  | [], j => nomatch j
  | t::_, .inl i => localOrigin t i
  | _::p, .inr i => origin p i

def word (p : Poly α) (x : α → Bool) (i : Work p) := ((origin p i).map x).getD false

def localWord (t : List α) (x : α → Bool) (i : Local t) : Bool :=
  ((localOrigin t i).map x).getD false

theorem words_cons (t : List α) (p : Poly α) (x : α → Bool) :
    word (t::p) x = Sum.elim (localWord t x) (word p x) := by
  funext j
  rcases j with i|j <;> rfl

def localProgram (t : List α) : Program (Local t) := (MonomialCircuit.ofList t).program

def privateProgram : (p : Poly α) → Program (Work p)
  | [] => []
  | t::p => parallel (localProgram t) (privateProgram p)

theorem local_depth (t : List α) : depth (localProgram t) ≤
    max 10 (20 * (Nat.clog 2 t.length - 1) + 3) :=
  (MonomialCircuit.ofList t).depth_le

private theorem local_depth_positive (t : List α) (hn : t ≠ []) : depth (localProgram t) ≤
    20 * (Nat.clog 2 t.length - 1) + 3 :=
  (MonomialCircuit.ofList t).depth_positive hn

private theorem private_depth_twelve (p : Poly α) (h : degreeLE p 12) :
    depth (privateProgram p) ≤ 49 := by
  induction p with
  | nil => exact Nat.zero_le 49
  | cons t p ih =>
    rw [privateProgram, parallel_depth, max_le_iff]
    exact ⟨(MonomialCircuit.ofList t).depth_twelve (h t (by simp)),
      ih (fun s hs => h s (List.mem_cons_of_mem _ hs))⟩

private theorem private_depth_cubic (p : Poly α) (hd : degreeLE p 3)
    (hn : ∀ t ∈ p, t ≠ []) : depth (privateProgram p) ≤ 9 := by
  have localDepth (t : List α) (nonempty : t ≠ []) (small : t.length ≤ 3) :
      depth (localProgram t) ≤ 9 := by
    rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d,t⟩⟩⟩⟩
    · contradiction
    · exact (show 2 ≤ 9 by decide)
    · exact (show 3 ≤ 9 by decide)
    · exact (MonomialCircuit.direct_ccz_depth a b c).le
    · simp only [List.length_cons] at small
      omega
  induction p with
  | nil => exact Nat.zero_le 9
  | cons t p ih =>
    rw [privateProgram,parallel_depth,max_le_iff]
    exact ⟨localDepth t (hn t (by simp)) (hd t (by simp)),
      ih (fun u hu => hd u (List.mem_cons_of_mem _ hu)) (fun u hu => hn u (List.mem_cons_of_mem _ hu))⟩

/-- The Toffoli depth of a bank is logarithmic in its largest monomial. -/
theorem private_depth_tree (p : Poly α) (d : ℕ) (h : degreeLE p d) :
    depth (privateProgram p) ≤ max 10 (20 * (Nat.clog 2 d - 1) + 3) := by
  induction p with
  | nil => simp [privateProgram, depth]
  | cons t p ih =>
    rw [privateProgram, parallel_depth, max_le_iff]
    refine ⟨(local_depth t).trans (max_le_max_left 10 ?_), ih (fun s hs => h s (by simp [hs]))⟩
    have mono := Nat.clog_mono_right 2 (h t (by simp))
    omega

theorem private_depth_positive (p : Poly α) (d : ℕ) (h : degreeLE p d)
    (hn : ∀ t ∈ p, t ≠ []) : depth (privateProgram p) ≤ 20 * (Nat.clog 2 d - 1) + 3 := by
  induction p with
  | nil => simp [privateProgram, depth]
  | cons t p ih =>
    rw [privateProgram, parallel_depth, max_le_iff]
    refine ⟨(local_depth_positive t (hn t (by simp))).trans ?_,
      ih (fun s hs => h s (by simp [hs])) (fun s hs => hn s (by simp [hs]))⟩
    have mono := Nat.clog_mono_right 2 (h t (by simp))
    omega

theorem clog_le (d : ℕ) : Nat.clog 2 d ≤ d :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

theorem private_depth (p : Poly α) (d : ℕ) (h : degreeLE p d) :
    depth (privateProgram p) ≤ 74*d+10 := by
  have tree := private_depth_tree p d h
  have small := clog_le d
  omega

theorem local_width (t : List α) : Fintype.card (Local t) ≤ 2 * t.length + 1 :=
  (MonomialCircuit.ofList t).width_le

theorem work_width (p : Poly α) (d : ℕ) (h : degreeLE p d) :
    Fintype.card (Work p) ≤ p.length*(2*d+1) := by
  induction p with
  | nil => rw [List.length_nil, Nat.zero_mul]; exact (Fintype.card_eq_zero (α := Empty)).le
  | cons t p ih =>
    have ht := h t (by simp)
    have hp := ih (fun s hs => h s (by simp [hs]))
    have here := local_width t
    change Fintype.card (Local t ⊕ Work p) ≤ _
    simp only [Fintype.card_sum, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem local_action (t : List α) (x : α → Bool) :
    run (localProgram t) (basis (localWord t x)) =
      Slots.phase (t.all x) • basis (localWord t x) :=
  (MonomialCircuit.ofList t).action x

theorem private_action (p : Poly α) (x : α → Bool) :
    run (privateProgram p) (basis (word p x)) = Slots.phase (eval p x) • basis (word p x) := by
  induction p with
  | nil => simp [privateProgram,run,eval,Slots.phase]
  | cons t p ih =>
    change run (parallel _ _) _ = _
    rw [words_cons, tensor_basis (localWord t x) (word p x), parallel_run, local_action, ih]
    funext y
    change (_ * _) * (_ * _) = Slots.phase (xor (t.all x) (eval p x)) * (_ * _)
    have sign (a b : Bool) : Slots.phase (xor a b) = Slots.phase a * Slots.phase b := by
      cases a <;> cases b <;> norm_num [Slots.phase]
    rw [sign]; ring

variable [Fintype α] [DecidableEq α]

noncomputable def compile (p : Poly α) : Program (α ⊕ Work p) :=
  let fan := Scatter.layer (origin p)
  [fan] ++ parallel ([] : Program α) (privateProgram p) ++ [fan]

def action (p : Poly α) (ψ : Ket α) : Ket α := fun x => Slots.phase (eval p x) * ψ x

/-- Two fanout layers around the trees of all monomials. -/
theorem compile_depth_tree (p : Poly α) (d : ℕ) (h : degreeLE p d) :
    depth (compile p) ≤ max 10 (20 * (Nat.clog 2 d - 1) + 3) + 2 := by
  have hh := private_depth_tree p d h
  have depth_eq := parallel_depth ([] : Program α) (privateProgram p)
  simp only [depth, List.length_nil, Nat.zero_max] at *
  unfold compile
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

/-- Fourier-target writes have no empty monomials, so the constant
sign's scratch operations do not contribute to their depth. -/
theorem compile_depth_positive (p : Poly α) (d : ℕ) (hd : degreeLE p d)
    (hn : ∀ t ∈ p, t ≠ []) : depth (compile p) ≤ 20 * (Nat.clog 2 d - 1) + 5 := by
  have hh := private_depth_positive p d hd hn
  have depth_eq := parallel_depth ([] : Program α) (privateProgram p)
  simp only [depth, List.length_nil, Nat.zero_max] at *
  unfold compile
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

/-- All nonempty cubic signs take at most one nine-layer CCZ, with two
outer fanout layers for the literal copies. -/
theorem compile_depth_cubic (p : Poly α) (hd : degreeLE p 3)
    (hn : ∀ t ∈ p, t ≠ []) : depth (compile p) ≤ 11 := by
  have hh := private_depth_cubic p hd hn
  have depth_eq := parallel_depth ([] : Program α) (privateProgram p)
  simp only [depth,List.length_nil,Nat.zero_max] at *
  unfold compile
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

theorem compile_depth (p : Poly α) (d : ℕ) (h : degreeLE p d) :
    depth (compile p) ≤ 74*d+12 := by
  have tree := compile_depth_tree p d h
  have small := clog_le d
  omega

omit [Fintype α] [DecidableEq α] in
private theorem copied (p : Poly α) (x : α → Bool) :
    Scatter.copyWord (origin p) (Sum.elim x (fun _ => false)) = Sum.elim x (word p x) := by
  funext j; cases j with
  | inl a => rfl
  | inr b => simp [Scatter.copyWord,word,Function.comp_def]

private theorem scatter_basis {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (src : B → Option A) (r : A ⊕ B → Bool) :
    sweep (Scatter.layer src).gates (basis r) = basis (Scatter.copyWord src r) := by
  classical
  funext y
  have h : Scatter.copyWord src y = r ↔ y = Scatter.copyWord src r :=
    ⟨fun e => by rw [← e, Scatter.copy_twice], fun e => by rw [e, Scatter.copy_twice]⟩
  simp [Scatter.layer_act, basis, h]

private theorem compile_basis (p : Poly α) (x : α → Bool) :
    let v : α ⊕ Work p → Bool := Sum.elim x (fun _ => false)
    run (compile p) (basis v) = Slots.phase (eval p x) • basis v := by
  dsimp only
  simp only [compile, run_append, run_singleton]
  rw [scatter_basis, copied, tensor_basis x (word p x), parallel_run, private_action, run_nil]
  let c := Slots.phase (eval p x)
  have factor : tensor (basis x) (c • basis (word p x)) = c • basis (Sum.elim x (word p x)) := by
    rw [tensor_basis]; funext j; change _ * (c * _) = c * (_ * _); ring
  rw [factor, ← linearSweep_apply, map_smul, linearSweep_apply, scatter_basis, ← copied, Scatter.copy_twice]

private theorem clean_expansion (p : Poly α) (ψ : Ket α) :
    cleanInput (A := Work p) ψ =
      ∑ x : α → Bool, ψ x • basis (Sum.elim x (fun _ : Work p => false)) := by
  classical
  funext y
  have eq (x : α → Bool) : y = Sum.elim x (fun _ : Work p => false) ↔
      y ∘ Sum.inl = x ∧ ∀ j, y (.inr j) = false := by
    constructor
    · rintro rfl; exact ⟨rfl,fun _ => rfl⟩
    · rintro ⟨h,r⟩; funext j; cases j with
      | inl a => exact congrFun h a
      | inr b => exact r b
  by_cases h : ∀ j, y (.inr j) = false
  · simp [cleanInput,Finset.sum_apply,basis,eq,h,mul_ite]
  · simp [cleanInput,Finset.sum_apply,basis,eq,h]

/-- Exact native semantics on every input amplitude, with one global phase
equal to one and every prefix and copy returned to zero. -/
theorem compile_exact (p : Poly α) (ψ : Ket α) :
    run (compile p) (cleanInput ψ) = cleanInput (action p ψ) := by
  rw [clean_expansion p ψ, ← linearRun_apply, map_sum, clean_expansion p (action p ψ)]
  apply Finset.sum_congr rfl; intro x _
  rw [map_smul, linearRun_apply, compile_basis, smul_smul]
  simp [action,mul_comm]

theorem compile_clean (p : Poly α) : Clean (compile p) (action p) :=
  ⟨1, norm_one, fun ψ => by rw [one_smul, compile_exact]⟩

/-- With at most twelve literals per monomial, three roots give a
51-clock bank, including the fanouts around the parallel evaluations. -/
theorem compile_depth_twelve (p : Poly α) (h : degreeLE p 12) :
    depth (compile p) ≤ 51 := by
  have hh := private_depth_twelve p h
  have depth_eq := parallel_depth ([] : Program α) (privateProgram p)
  simp only [depth, List.length_nil, Nat.zero_max] at *
  unfold compile
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

/-- At terminal arity twelve every bank has absolute depth at most 51 and
uses at most 25 private wires per monomial occurrence. -/
theorem terminal (p : Poly α) (h : degreeLE p 12) :
    Clean (compile p) (action p) ∧ depth (compile p) ≤ 51 ∧
      Fintype.card (Work p) ≤ 25*p.length :=
  ⟨compile_clean p, compile_depth_twelve p h,
    by simpa [Nat.mul_comm] using work_width p 12 h⟩

end DepthReduction.Circuit.NativeBank

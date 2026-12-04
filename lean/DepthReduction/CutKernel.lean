module

public import DepthReduction.GeneratedMiddle
public import DepthReduction.LinearAction

/-! # Matrix elements of a bank chain with disjoint Hadamard cuts

Each wire changes basis at most once. Fixing the input and output bits
therefore fixes the bit seen by every monomial. The sole non-diagonal
factors are the ordinary normalized Hadamard entries, one per changed wire.
-/

@[expose] public section
namespace DepthReduction.Circuit.CutKernel
open Bank Slots TerminalChain NativeBank

variable {W : Type} [DecidableEq W] [Fintype W]

abbrev Bits (W : Type) := W → Bool

def mix (seen : Finset W) (x y : Bits W) : Bits W := fun i => if i ∈ seen then y i else x i

noncomputable def entries (seen : Finset W) (x y : Bits W) : ℂ :=
  ∏ i, if i ∈ seen then scale * phase (x i && y i) else if y i = x i then 1 else 0

omit [Fintype W] in
private theorem mix_update (seen : Finset W) {q : W} (fresh : q ∉ seen) (x y : Bits W) (b : Bool) :
    mix seen x (Function.update y q b) = mix seen x y := by
  funext i; by_cases h : i = q
  · simp [mix,h,fresh]
  · simp [mix,Function.update_of_ne,h]

private theorem H_entries (seen : Finset W) {q : W} (fresh : q ∉ seen) (x : Bits W) :
    (Gate.H q).act (entries seen x) = entries (insert q seen) x := by
  funext y
  let f (i : W) := if i ∈ seen then scale * phase (x i && y i) else if y i = x i then 1 else 0
  let rest := ∏ j ∈ Finset.univ.erase q, f j
  have atBit (b : Bool) : entries seen x (Function.update y q b) = (if b = x q then 1 else 0) * rest := by
    rw [entries,← Finset.mul_prod_erase _ _ (Finset.mem_univ q)]
    simp only [fresh,ite_false,Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by simp [f,Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have atOut : entries (insert q seen) x y = (scale * phase (x q && y q)) * rest := by
    rw [entries,← Finset.mul_prod_erase _ _ (Finset.mem_univ q)]
    simp only [Finset.mem_insert_self,ite_true]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by simp [f,Finset.ne_of_mem_erase hj]
  change H (fun b => entries seen x (Function.update y q b)) (y q) = _
  rw [atOut]
  cases e : x q <;> cases h : y q <;> simp [H,atBit,e,phase]

private theorem H_weight (seen : Finset W) {q : W} (fresh : q ∉ seen) (F : Ket W) (x : Bits W) :
    (Gate.H q).act (fun y => F (mix seen x y) * entries seen x y) =
      fun y => F (mix seen x y) * entries (insert q seen) x y := by
  funext y
  rw [← H_entries seen fresh]
  simp only [Gate.act,H,mix_update seen fresh]
  ring

omit [Fintype W] in
private theorem mix_union (s t : Finset W) (x y : Bits W) :
    mix s x (mix (s ∪ t) x y) = mix s x y := by
  funext i; by_cases hi : i ∈ s <;> simp [mix,hi]

theorem on_cuts (seen : Finset W) (qs : List W) (nd : qs.Nodup) (fresh : ∀ q ∈ qs, q ∉ seen)
    (F : Ket W) (x : Bits W) :
    sweep (qs.map Gate.H) (fun y => F (mix seen x y) * entries seen x y) =
      fun y => F (mix seen x y) * entries (seen ∪ qs.toFinset) x y := by
  induction qs generalizing seen F with
  | nil => simp [sweep]
  | cons q qs ih =>
    rw [List.map_cons,sweep_cons,H_weight seen (fresh q (List.mem_cons_self ..))]
    let s := insert q seen
    have keep (y : Bits W) : mix seen x (mix s x y) = mix seen x y := by
      funext i; by_cases h : i ∈ seen <;> simp [mix,s,h]
    have eq : (fun y => F (mix seen x y) * entries (insert q seen) x y) =
        fun y => (F ∘ mix seen x) (mix s x y) * entries s x y := by simp [keep,s]
    rw [eq,ih s nd.of_cons]
    · have sets : s ∪ qs.toFinset = seen ∪ (q :: qs).toFinset := by ext i; simp [s]
      simp [keep,sets]
    · intro i hi; simp only [s,Finset.mem_insert,not_or]
      exact ⟨fun e => (List.nodup_cons.mp nd).1 (e ▸ hi),fresh i (List.mem_cons_of_mem _ hi)⟩

private theorem diagonal (p : Poly W) (s : Finset W) (F : Ket W) (x : Bits W) :
    NativeBank.action p (fun y => F (mix s x y) * entries s x y) =
      fun y => (phase (eval p (mix s x y)) * F (mix s x y)) * entries s x y := by
  funext y
  by_cases e : mix s x y = y
  · simp [NativeBank.action,e,mul_assoc]
  · have bad : ∃ i, i ∉ s ∧ y i ≠ x i := by
      by_contra! h; apply e; funext i; by_cases hi : i ∈ s <;> simp_all [mix]
    obtain ⟨i,hi,hv⟩ := bad
    have zero : entries s x y = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi,hv])
    simp [NativeBank.action,zero]

structure Tick (W : Type) where
  bank : Poly W
  cut : Finset W

noncomputable def Tick.step (a : Tick W) : Step W := ⟨a.bank,boundary (fun i => decide (i ∈ a.cut))⟩

def Fresh (s : Finset W) : List (Tick W) → Prop
  | [] => True
  | a::as => Disjoint a.cut s ∧ Fresh (s ∪ a.cut) as

/-- The matrix entry is a product along the one consistent basis assignment. -/
noncomputable def entry (s : Finset W) (x y : Bits W) : List (Tick W) → ℂ
  | [] => entries s x y
  | a::as => phase (eval a.bank (mix s x y)) * entry (s ∪ a.cut) x y as

private theorem weighted (ticks : List (Tick W)) (s : Finset W) (fresh : Fresh s ticks)
    (x : Bits W) (F : Ket W) :
    execute (ticks.map Tick.step) (fun y => F (mix s x y) * entries s x y) =
      fun y => F (mix s x y) * entry s x y ticks := by
  induction ticks generalizing s F with
  | nil => rfl
  | cons a as ih =>
    let f := fun z => phase (eval a.bank z) * F z
    have front : action a.step (fun y => F (mix s x y) * entries s x y) =
        fun y => (f ∘ mix s x) (mix (s ∪ a.cut) x y) * entries (s ∪ a.cut) x y := by
      change sweep _ (NativeBank.action a.bank _) = _
      rw [diagonal]
      have qs : (Finset.univ.filter (fun i => (decide (i ∈ a.cut)) = true)) = a.cut := by ext; simp
      simp only [Tick.step,boundary,qs]
      rw [on_cuts s a.cut.toList (Finset.nodup_toList _) (by
        intro q h; exact Finset.disjoint_left.mp fresh.1 (by simpa using h)) f x]
      simp [mix_union,f]
    change execute (as.map Tick.step) (action a.step _) = _
    rw [front,ih _ fresh.2 (f ∘ mix s x)]
    funext y
    simp [f,mix_union,entry,mul_assoc,mul_left_comm]

theorem basis_entry (ticks : List (Tick W)) (fresh : Fresh ∅ ticks) (x y : Bits W) :
    execute (ticks.map Tick.step) (basis x) y = entry ∅ x y ticks := by
  have eq : (fun y => (fun _ : Bits W => (1 : ℂ)) (mix ∅ x y) * entries ∅ x y) = basis x := by
    funext z
    by_cases h : z = x
    · simp [h,entries,basis]
    · obtain ⟨i,hi⟩ : ∃ i, z i ≠ x i := by simpa [funext_iff] using h
      simp only [one_mul,basis,ite_eq_right h]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have e := congrFun (weighted ticks ∅ fresh x (fun _ => 1)) y
  rw [eq] at e
  exact (e.trans (one_mul _))

end DepthReduction.Circuit.CutKernel

namespace DepthReduction.ActiveChain
open Bank Circuit Circuit.TerminalChain Circuit.CutKernel

variable (c : ActiveChain)

def cutSet (j : ℕ) : Finset c.Register := Finset.univ.filter fun a => c.cut j a.val

/-- The numbered cuts and restricted monomial lists of the actual generator. -/
def ticks (j : ℕ) (ps : List {p // p ∈ c.banks}) : List (Tick c.Register) :=
  (ps.zipIdx j).map fun (p,k) => ⟨c.restrictBank p,c.cutSet (k+1)⟩

theorem ticks_steps : (c.ticks 0 c.banks.attach).map Tick.step = c.steps := by
  unfold ticks steps
  rw [List.map_map]
  apply List.map_congr_left
  intro ⟨p,k⟩ _
  have h : (fun i : c.Register => decide (i ∈ c.cutSet (k+1))) = (fun i => c.cut (k+1) i.val) := by
    funext i; simp [cutSet]
  simp [Tick.step,h]

private theorem ticks_fresh (unique : ∀ a i j, c.cut i a → c.cut j a → i = j)
    (j : ℕ) (ps : List {p // p ∈ c.banks}) (seen : Finset c.Register)
    (past : ∀ a ∈ seen, ∃ k ≤ j, c.cut k a.val = true) : Fresh seen (c.ticks j ps) := by
  induction ps generalizing j seen with
  | nil => trivial
  | cons p ps ih =>
    change Disjoint (c.cutSet (j+1)) seen ∧ Fresh (seen ∪ c.cutSet (j+1)) (c.ticks (j+1) ps)
    constructor
    · apply Finset.disjoint_left.mpr
      intro a hcut hseen
      obtain ⟨k,hk,bit⟩ := past a hseen
      have eq := unique a.val k (j+1) bit (by simpa [cutSet] using hcut)
      omega
    · apply ih
      intro a ha
      rcases Finset.mem_union.mp ha with old|new
      · obtain ⟨k,hk,bit⟩ := past a old; exact ⟨k,by omega,bit⟩
      · exact ⟨j+1,le_rfl,by simpa [cutSet] using new⟩

/-- Evaluate a matrix element directly along the emitted polynomial banks,
including the last outgoing cut. Both compiler tracks have unique cuts. -/
theorem steps_entry (unique : ∀ a i j, c.cut i a → c.cut j a → i = j)
    (x y : c.Register → Bool) :
    execute c.steps (NativeBank.basis x) y = entry ∅ x y (c.ticks 0 c.banks.attach) := by
  rw [← ticks_steps]
  exact basis_entry _ (c.ticks_fresh unique 0 _ ∅ (by simp)) x y

/-- The total amplitude is one sum over input words, for arbitrary input
superpositions. No path summation over intermediate record words occurs. -/
theorem steps_amplitude (unique : ∀ a i j, c.cut i a → c.cut j a → i = j)
    (ψ : Ket c.Register) (y : c.Register → Bool) :
    execute c.steps ψ y = ∑ x, ψ x * entry ∅ x y (c.ticks 0 c.banks.attach) := by
  classical
  have expansion : ψ = ∑ x, ψ x • NativeBank.basis x := by
    funext t; simp [NativeBank.basis,Finset.sum_apply,mul_ite]
  calc
    _ = (executeLinear c.steps (∑ x, ψ x • NativeBank.basis x)) y := by rw [← expansion,executeLinear_apply]
    _ = _ := by simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,executeLinear_apply,
                            steps_entry c unique]

end DepthReduction.ActiveChain

module

public import DepthReduction.CoherentWrite

/-! # Native parallel synthesis of a reversible classical change of basis

Evaluate the forward map into fresh wires, exchange the registers, and erase
the input with the inverse map. Both polynomial tables may act on superposed
inputs, since the intermediate transformation is a full unitary.
-/

@[expose] public section

namespace DepthReduction.Circuit.Reversible

open CoherentWrite Bank
variable {A : Type*} [DecidableEq A] [Fintype A]

def swapWord (x : Bits (A ⊕ A)) : Bits (A ⊕ A) := x ∘ Sum.swap

omit [DecidableEq A] [Fintype A] in
private theorem unswap (ψ : Ket (A ⊕ A)) :
    relabel (Equiv.sumComm A A) (fun z => ψ (swapWord z)) = ψ := by
  funext x; apply congrArg ψ; funext j; cases j <;> rfl

noncomputable def swapRegisters : Program (A ⊕ A) :=
  let layer := Scatter.layer (some : A → Option A)
  [layer,layer.rename (Equiv.sumComm A A).toEmbedding,layer]

theorem swap_action (ψ : Ket (A ⊕ A)) (x : Bits (A ⊕ A)) :
    run swapRegisters ψ x = ψ (swapWord x) := by
  let src := (some : A → Option A)
  let c := Scatter.copyWord src
  have fan (φ : Ket (A ⊕ A)) : sweep (Scatter.layer src).gates φ = φ ∘ c := by
    funext v; exact Scatter.layer_act src φ v
  have back (φ : Ket (A ⊕ A)) :
      sweep ((Scatter.layer src).rename (Equiv.sumComm A A).toEmbedding).gates φ =
      fun y => φ (swapWord (c (swapWord y))) := by
    conv_lhs => arg 2; rw [← unswap φ]
    rw [Layer.rename,rename_sweep,fan]; rfl
  change sweep (Scatter.layer src).gates (sweep _ (sweep _ ψ)) x = _
  rw [fan,back,fan]
  apply congrArg ψ
  funext j
  cases j <;> simp [Function.comp_def,c,src,Scatter.copyWord,swapWord,Bool.xor_comm,
    Bool.xor_left_comm]

abbrev Scratch (p : A → Poly A) := NativeBank.Work (polynomial p controls)

noncomputable def pairProgram (p q : A → Poly A) : Program ((A ⊕ A) ⊕ (Scratch p ⊕ Scratch q)) :=
  onSharedData (CoherentWrite.compile p ++ parallel swapRegisters []) (CoherentWrite.compile q)

abbrev Work (p q : A → Poly A) := A ⊕ (Scratch p ⊕ Scratch q)

noncomputable def compile (p q : A → Poly A) : Program (A ⊕ Work p q) :=
  (pairProgram p q).map (Layer.rename (Equiv.sumAssoc _ _ _).toEmbedding)

/-- The specified maps read the amplitudes in the inverse direction. -/
theorem exact_action (p q : A → Poly A) (inv : Function.LeftInverse (values q) (values p))
    (sur : Function.RightInverse (values q) (values p)) (ψ : Ket A) :
    run (compile p q) (cleanInput ψ) = cleanInput (ψ ∘ values q) := by
  let M (s : A → Poly A) := move (values s) controls
  let φ := cleanInput (A := A) ψ
  have step (χ : Ket (A ⊕ A)) : run (CoherentWrite.compile p ++ parallel swapRegisters
      ([] : Program (Scratch p))) (cleanInput χ) = cleanInput (χ ∘ M p ∘ swapWord) := by
    rw [run_append,write_exact,logical_action]
    apply congrArg cleanInput; funext x; exact swap_action _ x
  have core : run (pairProgram p q) (cleanInput φ) = cleanInput (φ ∘ M p ∘ swapWord ∘ M q) :=
    onSharedData_exact _ _ _ _ step (write_exact q) φ
  rw [compile,← nested_input (A := A) (B := Scratch p ⊕ Scratch q) ψ,rename_run,core,← nested_input (A := A) (B := Scratch p ⊕ Scratch q) (ψ ∘ values q)]
  apply congrArg (relabel _)
  apply congrArg (cleanInput (A := Scratch p ⊕ Scratch q))
  funext x
  let data := x ∘ Sum.inl
  let aux := x ∘ Sum.inr
  let old := fun a => xor (aux a) (values q data a)
  have left : (M p (swapWord (M q x))) ∘ Sum.inl = old := by
    funext a; simp [M,move,controls,old,data,aux,swapWord,Function.comp_def]
  have right (a : A) : M p (swapWord (M q x)) (.inr a) = xor (data a) (values p old a) := by
    simp [M,move,controls,swapWord,data,old,aux,Function.comp_def]
  have empty : (∀ a, M p (swapWord (M q x)) (.inr a) = false) ↔ ∀ a, aux a = false := by
    constructor
    · intro h
      have eq : values p old = data := by
        funext a; have hh := h a; rw [right] at hh
        cases h₁ : data a <;> cases h₂ : values p old a <;> simp_all
      have he : old = values q data := (inv old).symm.trans (congrArg (values q) eq)
      intro a; have hh := congrFun he a
      change xor (aux a) _ = _ at hh
      cases h₁ : aux a <;> cases h₂ : values q data a <;> simp_all
    · intro h
      have he : old = values q data := by funext a; simp [old,h]
      intro a; simp [right,he,sur data]
  change (if ∀ a, M p (swapWord (M q x)) (.inr a) = false then ψ _ else 0) =
    if ∀ a, aux a = false then ψ (values q data) else 0
  by_cases h : ∀ a, aux a = false
  · have he : old = values q data := by funext a; simp [old,h]
    simp [empty,h,left,he]
  · simp [empty,h]

theorem depth_tree (p q : A → Poly A) (d : ℕ) (hp : ∀ j, degreeLE (p j) d)
    (hq : ∀ j, degreeLE (q j) d) : depth (compile p q) ≤ 2*(20 * (Nat.clog 2 (d+1) - 1) + 7)+3 := by
  have h₁ := CoherentWrite.depth_tree p d hp
  have h₂ := CoherentWrite.depth_tree q d hq
  change ((pairProgram p q).map _).length ≤ _
  rw [List.length_map]
  change depth (onSharedData _ _) ≤ _
  rw [onSharedData_depth]
  have pad := parallel_depth (swapRegisters (A := A)) ([] : Program (Scratch p))
  simp only [depth,List.length_append,List.length_nil,Nat.max_zero] at *
  change (parallel (swapRegisters (A := A)) ([] : Program (Scratch p))).length = 3 at pad
  omega

theorem depth_linear (p q : A → Poly A) (hp : ∀ j, degreeLE (p j) 1)
    (hq : ∀ j, degreeLE (q j) 1) : depth (compile p q) ≤ 17 := by
  have dep := depth_tree p q 1 hp hq
  have log : Nat.clog 2 (1+1) ≤ 1 := Nat.clog_le_of_le_pow (by decide)
  omega

theorem depth_bound (p q : A → Poly A) (d : ℕ) (hp : ∀ j, degreeLE (p j) d)
    (hq : ∀ j, degreeLE (q j) d) : depth (compile p q) ≤ 2*(74*(d+1)+14)+3 := by
  have h₁ := (CoherentWrite.resources p d hp).1
  have h₂ := (CoherentWrite.resources q d hq).1
  change ((pairProgram p q).map _).length ≤ _
  rw [List.length_map]
  change depth (onSharedData _ _) ≤ _
  rw [onSharedData_depth]
  have pad := parallel_depth (swapRegisters (A := A)) ([] : Program (Scratch p))
  simp only [depth,List.length_append,List.length_nil,Nat.max_zero] at *
  change (parallel (swapRegisters (A := A)) ([] : Program (Scratch p))).length = 3 at pad
  omega

end DepthReduction.Circuit.Reversible

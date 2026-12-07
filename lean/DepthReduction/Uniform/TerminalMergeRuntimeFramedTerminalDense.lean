module

public import DepthReduction.Uniform.TerminalMergeRuntimeFramedTerminalBytes
public import DepthReduction.Uniform.TerminalMergeCollectedCoreBytes

/-! # Dense clean action of the source-emitted framed terminal -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver.RuntimeFramedTerminal

open Circuit CircuitCode Manuscript Manuscript.Pair ExitCompile

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- Extend across the unused ambient wires, apply the ambient operator,
and take the zero spectator slice back on the dense data register. -/
def restrictAction {B : Type} [DecidableEq B] {w : ℕ} (e : Fin w ↪ B)
    (U : Ket B → Ket B) (ψ : Ket (Fin w)) : Ket (Fin w) :=
  fun x => U (fun y => ψ (y ∘ e)) (glue e x (fun _ => false))

theorem cleanInput_slice {B : Type} [DecidableEq B] {w a : ℕ} (e : Fin w ↪ B)
    (φ : Ket B) (y : B ⊕ Fin a → Bool) (x : Fin (w+a) → Bool) :
    let E := finSumFinEquiv.symm.toEmbedding.trans (e.sumMap (Function.Embedding.refl (Fin a)))
    cleanInput φ (glue E x y) =
      cleanPrefix (Nat.le_add_right w a) (fun u => φ (glue e u (y ∘ Sum.inl))) x := by
  intro E
  let L : Fin w ⊕ Fin a ≃ Fin (w+a) := finSumFinEquiv
  have dataWord : glue E x y ∘ Sum.inl = glue e (x ∘ L ∘ Sum.inl) (y ∘ Sum.inl) := by
    funext b
    by_cases h : b ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h
      rw [show (glue E x y ∘ Sum.inl) (e i) = glue E x y (E (L (.inl i))) by
        change glue E x y (.inl (e i)) = glue E x y (Sum.map e id (L.symm (L (.inl i))))
        rw [Equiv.symm_apply_apply]
        rfl,glue_e,glue_e]
      rfl
    · have h' : (Sum.inl b : B ⊕ Fin a) ∉ Set.range E := by
        rintro ⟨z,hz⟩
        obtain ⟨t,rfl⟩ := L.surjective z
        change Sum.map e id (L.symm (L t)) = .inl b at hz
        rw [Equiv.symm_apply_apply] at hz
        cases t with
        | inl v => exact h ⟨v,Sum.inl.inj hz⟩
        | inr v => cases hz
      change glue E x y (.inl b) = glue e _ _ b
      rw [glue_out _ _ _ _ h',glue_out _ _ _ _ h]
      rfl
  have workWord (i : Fin a) : glue E x y (.inr i) = x (L (.inr i)) := by
    have port : E (L (.inr i)) = .inr i := by
      change Sum.map e id (L.symm (L (.inr i))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    rw [← port,glue_e]
  rw [← relabel_prefix_clean L (Nat.le_add_right w a) (fun _ => rfl)]
  unfold cleanInput relabel
  rw [dataWord]
  simp only [Function.comp_apply,workWord,Function.comp_assoc]

/-- Recover dense clean action from an exact arbitrary-ambient lift.
Every numerical output coefficient is read on a glued test word. -/
theorem cleanPrefix_of_ambient {B : Type} [Fintype B] [DecidableEq B] {w a : ℕ}
    (e : Fin w ↪ B) (q : Program (Fin (w+a))) (U : Ket B → Ket B)
    (action :
      let E : Fin (w+a) ↪ B ⊕ Fin a :=
        finSumFinEquiv.symm.toEmbedding.trans (e.sumMap (Function.Embedding.refl (Fin a)))
      ∀ φ : Ket B, run (q.map (Layer.rename E)) (cleanInput φ) = cleanInput (U φ))
    (ψ : Ket (Fin w)) :
    let room := Nat.le_add_right w a
    run q (cleanPrefix room ψ) = cleanPrefix room (restrictAction e U ψ) := by
  intro room
  let E := finSumFinEquiv.symm.toEmbedding.trans (e.sumMap (Function.Embedding.refl (Fin a)))
  let φ : Ket B := fun y => ψ (y ∘ e)
  funext x
  let y : B ⊕ Fin a → Bool := glue E x (fun _ => false)
  have test : y ∘ E = x := by
    funext z
    change glue E x (fun _ => false) (E z) = x z
    exact glue_e E x _ z
  have inp : (fun z => cleanInput φ (glue E z y)) = cleanPrefix room ψ := by
    funext z
    have slice := cleanInput_slice (a := a) e φ y z
    have data : (fun u => φ (glue e u (y ∘ Sum.inl))) = ψ := by
      funext u
      apply congrArg ψ
      funext i
      exact glue_e e u _ i
    simpa only [data] using slice
  have final := congrFun (action φ) y
  rw [← placeProg_eq] at final
  rw [placeProg_apply,inp,test] at final
  change run q (cleanPrefix room ψ) x = cleanInput (U φ) (glue E x (fun _ => false)) at final
  rw [final,cleanInput_slice e (U φ) (fun _ => false) x]
  rfl

/-- The actual framed output on the shared dense prefix, ready for the
source byte join. The ambient action is retained alongside the dense
operator, so the two uses share the same produced circuit. -/
theorem ordinary_dense_exact_of_fits {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (C E parent : ℕ)
    (cutoff : parent+1 = ordinaryMergeRoundCount.eval (Input.ofList (encode p).bits) 0)
    (fits : let root := Input.ofList (encode p).bits
      PaddedCompilerGraphFits (parent+1) (paddingSize C E root.length) root) :
    let root := Input.ofList (encode p).bits
    let j := parent+1
    let i : Fin j := ⟨parent,by omega⟩
    let W := ordinaryCollectedDenseWidth p ord j
    let dense := ordinaryDenseCollectedChart p ord j
    let U := ordinaryParentNamedAction p ord j i
    ∃ (A : ℕ) (q : Program (Fin (W+A))) (bytes : List Bool),
      let room := Nat.le_add_right W A
      let place := finSumFinEquiv.symm.toEmbedding.trans (dense.sumMap (Function.Embedding.refl (Fin A)))
      ExitBytes.complete (writer C E j root) bytes ∧ read bytes = some ⟨W+A,q⟩ ∧ depth q ≤ 211 ∧
      A < paddedLocalByteCapacity emitter C E root.length ∧
      (∀ ψ, run q (cleanPrefix room ψ) = cleanPrefix room (restrictAction dense U ψ)) ∧
      ∀ ξ, run (q.map (Layer.rename place)) (cleanInput ξ) = cleanInput (U ξ) := by
  intro root j i W dense U
  obtain ⟨A,q,bytes,complete,parsed,dep,width,act⟩ := ordinary_exact_of_fits p ord C E parent cutoff fits
  exact ⟨A,q,bytes,complete,parsed,dep,width,cleanPrefix_of_ambient dense q U act,act⟩

end
end DepthReduction.Uniform.TerminalMergeReceiver.RuntimeFramedTerminal

module

public import DepthReduction.Efficient.CodeSeed
public import DepthReduction.LinearWriteFast
public import DepthReduction.ResourceEncoding

/-! # Five native clocks for a coded resource's linear erasure

The one-hot read and low-plane inverse table are linear. Their composition
can toggle the seed directly, using one port for each incidence in the
resulting rows.
-/

@[expose] public section

namespace DepthReduction.Efficient.Factory.FastDecoder
open Circuit CoherentWrite Bank CodeSeed ResourceEncoding Pairing.PreparationUndo

private abbrev Homogeneous {A : Type*} (p : Poly A) := ∀ t ∈ p, t.length = 1

private theorem rename_homogeneous {A B : Type*} (f : A → B) (p : Poly A)
    (h : Homogeneous p) : Homogeneous (renamePoly f p) := by
  intro t ht
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp ht
  simpa using h m hm

private theorem eraseTable_homogeneous (k : ℕ)
    (i : Wire (Fin k) (lowPlanes k) k) :
    Homogeneous (eraseTableRows (lowPlanes k) k i) := by
  rcases i with ⟨j,t⟩ | ⟨j,s⟩
  · apply rename_homogeneous
    intro m hm
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hm
    rfl
  · simp [Homogeneous,eraseTableRows,lit]

private theorem readColumn_homogeneous (k : ℕ) (i : Column (Fin k) k) :
    Homogeneous (readColumnRows k i) := by
  intro m hm
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hm
  rfl

private theorem compose_homogeneous {A B : Type*} (rows : A → Poly B) (p : Poly A)
    (h : Homogeneous p) (hr : ∀ a, Homogeneous (rows a)) :
    Homogeneous (composeLinear rows p) := by
  intro t ht
  obtain ⟨r,hr',ht⟩ := List.mem_flatten.mp ht
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hr'
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (h m hm)
  exact hr a t ht

theorem controlled_erase_monomial (k : ℕ) (i : ControlledWire k) (m : List (ControlledColumn k))
    (hm : m ∈ controlledEraseRows k i) : m.length = 1 := by
  rcases i with i | i
  · simp [controlledEraseRows,lit] at hm
    subst m
    rfl
  · exact rename_homogeneous _ _
      (compose_homogeneous _ _ (eraseTable_homogeneous k i) (readColumn_homogeneous k)) m hm

abbrev Seed (k : ℕ) := ControlledWire k
abbrev Site (k : ℕ) := ControlledColumn k

noncomputable instance seedEq (k : ℕ) : DecidableEq (Seed k) := by
  unfold Seed ControlledWire
  infer_instance

instance siteEq (k : ℕ) : DecidableEq (Site k) := by
  unfold Site ControlledColumn PhysicalColumns
  infer_instance

noncomputable abbrev sourceRows (k : ℕ) : Seed k → List (Site k) :=
  LinearWriteFast.linearTerms ∘ controlledEraseRows k

abbrev Work (k : ℕ) := LinearWriteFast.Ports (sourceRows k)

noncomputable instance workEq (k : ℕ) : DecidableEq (Work k) := inferInstance
noncomputable instance workFinite (k : ℕ) : Fintype (Work k) := inferInstance

def layout (k : ℕ) : ((Site k ⊕ Seed k) ⊕ Work k) ≃ ((Seed k ⊕ Site k) ⊕ Work k) :=
  Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)

/-- The seed is the target of linear rows in the physical one-hot bits. -/
noncomputable def compile (k : ℕ) : Program ((Seed k ⊕ Site k) ⊕ Work k) :=
  (LinearWriteFast.compileRows (sourceRows k)).map (Layer.rename (layout k).toEmbedding)

theorem compile_depth (k : ℕ) : depth (compile k) = 5 := by
  simpa [compile,depth] using LinearWriteFast.rows_depth (sourceRows k)

theorem compile_reflection (k : ℕ) : reflectionProgram (compile k) :=
  reflection_rename _ (LinearWriteFast.rows_reflection (sourceRows k))

theorem work_card (k : ℕ) :
    Fintype.card (Work k) = ∑ i : Seed k, (sourceRows k i).length := by
  simp [Work,LinearWriteFast.Ports,Fintype.card_sigma]

/-- Exact erasure on the graph of the code, and an exact triangular write on
all other words and all dirty seeds. -/
theorem exact_action (k : ℕ) (ψ : Ket (Seed k ⊕ Site k)) :
    run (compile k) (cleanInput ψ) =
      cleanInput (ψ ∘ rightMove (values (controlledEraseRows k))) := by
  let φ := relabel (Equiv.sumComm (Seed k) (Site k)) ψ
  have split (χ : Ket (Site k ⊕ Seed k)) :
      relabel (layout k) (cleanInput χ) =
        cleanInput (relabel (Equiv.sumComm (Site k) (Seed k)) χ) := rfl
  have recover : relabel (layout k) (cleanInput φ) = cleanInput ψ := by
    rw [split]
    congr 1
    funext x
    simp [φ,relabel,Function.comp_def]
  have action : run (LinearWriteFast.compileRows (sourceRows k)) (cleanInput φ) =
      cleanInput (fun z => φ (move (values (controlledEraseRows k)) controls z)) :=
    LinearWriteFast.poly_rows_action (controlledEraseRows k) (controlled_erase_monomial k) φ
  rw [compile,← recover,rename_run,action,split]
  congr 1
  funext x
  apply congrArg ψ
  funext i
  cases i <;> simp [rightMove,move,controls,Function.comp_def]

theorem erases (k : ℕ) (x : Bits (Seed k)) :
    rightMove (values (controlledEraseRows k)) (Sum.elim x (controlledEncode k x)) =
      outputWord (controlledEncode k x) := by
  funext i
  cases i with
  | inl i =>
    have h := congrFun (controlledEraseRows_exact k x) i
    simp [rightMove,values,h,Function.comp_def]
  | inr i => rfl

private theorem erasure_involutive (k : ℕ) :
    Function.Involutive (rightMove (values (controlledEraseRows k))) := by
  intro z
  funext i
  cases i <;> simp [rightMove,Function.comp_def]

/-- The circuit resets each seed basis word when supplied its encoded one-hot row. -/
theorem erase_basis (k : ℕ) (x : Bits (Seed k)) :
    run (compile k) (cleanInput (NativeBank.basis (Sum.elim x (controlledEncode k x)))) =
      cleanInput (NativeBank.basis (outputWord (controlledEncode k x))) := by
  rw [exact_action]
  apply congrArg cleanInput
  funext z
  let e := rightMove (values (controlledEraseRows k))
  let word := Sum.elim x (controlledEncode k x)
  have h (z : Bits (Seed k ⊕ Site k)) : e (e z) = z := erasure_involutive k z
  have key : e z = word ↔ z = e word :=
    ⟨fun he => by rw [← he,h], fun he => by rw [he,h]⟩
  rw [← erases k x]
  change NativeBank.basis word (e z) = NativeBank.basis (e word) z
  by_cases he : z = e word <;> simp [NativeBank.basis,key,he,h]

theorem cancels (k : ℕ) (ψ : Ket (Seed k ⊕ Site k)) :
    run (compile k) (run (compile k) (cleanInput ψ)) = cleanInput ψ := by
  rw [exact_action,exact_action]
  congr 1
  funext x
  apply congrArg ψ
  exact erasure_involutive k x

/-- Running the same clocks restores the encoded seed without a gate inverse. -/
theorem restore_basis (k : ℕ) (x : Bits (Seed k)) :
    run (compile k) (cleanInput (NativeBank.basis (outputWord (controlledEncode k x)))) =
      cleanInput (NativeBank.basis (Sum.elim x (controlledEncode k x))) := by
  rw [← erase_basis,cancels]

end DepthReduction.Efficient.Factory.FastDecoder

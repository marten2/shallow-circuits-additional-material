module

public import DepthReduction.CoherentWrite

/-! # Simultaneous S and T phases on computed Boolean coordinates -/

@[expose] public section

namespace DepthReduction.Circuit.PhaseLayer

open Bank CoherentWrite
inductive Kind where | S | T

noncomputable def Kind.root : Kind → ℂ
  | .S => Complex.I
  | .T => eighthRoot

noncomputable def Kind.factor (k : Kind) (b : Bool) : ℂ := if b then k.root else 1

variable {A B : Type*} [DecidableEq A] [Fintype A] [DecidableEq B] [Fintype B]

def gate (k : Kind) (j : B) : Gate (A ⊕ B) :=
  match k with
  | .S => .S (.inr j)
  | .T => .T (.inr j)

omit [Fintype A] [Fintype B] in
theorem gate_support (k : Kind) (j : B) : (gate (A := A) k j).support = {.inr j} := by cases k <;> rfl

noncomputable def layer (ks : B → Kind) : Layer (A ⊕ B) :=
  ⟨(controls (B := B)).map (fun j => gate (ks j) j),by
    apply List.Pairwise.map _ _ (Finset.nodup_toList _)
    intro a b ne; simpa [gate_support] using ne⟩

omit [Fintype A] [Fintype B] in
private theorem gate_action (k : Kind) (j : B) (ψ : Ket (A ⊕ B)) (x : Bits (A ⊕ B)) :
    (gate k j).act ψ x = k.factor (x (.inr j)) * ψ x := by cases k <;> rfl

noncomputable def factor (ks : B → Kind) (v : B → Bool) :=
  ∏ j, (ks j).factor (v j)

omit [Fintype A] in
theorem layer_action (ks : B → Kind) (ψ : Ket (A ⊕ B)) (x : Bits (A ⊕ B)) :
    sweep (layer ks).gates ψ x = factor ks (x ∘ Sum.inr) * ψ x := by
  have aux (bs : List B) (χ : Ket (A ⊕ B)) :
      sweep (bs.map fun j => gate (ks j) j) χ x =
        (bs.map fun j => (ks j).factor (x (.inr j))).prod * χ x := by
    induction bs generalizing χ with
    | nil => simp
    | cons j bs ih => simp only [List.map_cons,sweep_cons,ih,gate_action,List.prod_cons]; ring
  simpa only [layer,factor,controls,Finset.prod_map_toList,Function.comp_apply] using aux controls ψ

abbrev Work (ps : B → Poly A) := B ⊕ NativeBank.Work (polynomial ps controls)

noncomputable def core (ps : B → Poly A) (ks : B → Kind) :=
  let write := CoherentWrite.compile ps
  write ++ parallel [layer ks] ([] : Program (NativeBank.Work (polynomial ps controls))) ++ write

noncomputable def compile (ps : B → Poly A) (ks : B → Kind) : Program (A ⊕ Work ps) :=
  (core ps ks).map (Layer.rename (Equiv.sumAssoc _ _ _).toEmbedding)

theorem exact_action (ps : B → Poly A) (ks : B → Kind) (ψ : Ket A) :
    run (compile ps ks) (cleanInput ψ) =
      cleanInput (fun x => factor ks (values ps x) * ψ x) := by
  rw [compile,← nested_input (A := B) (B := NativeBank.Work (polynomial ps controls)) ψ,rename_run,core,run_append,run_append,
    write_exact,logical_action,write_exact,← nested_input (A := B) (B := NativeBank.Work (polynomial ps controls)) (fun x => factor ks (values ps x) * ψ x)]
  apply congrArg (relabel _); apply congrArg (cleanInput (A := NativeBank.Work (polynomial ps controls)))
  funext x
  let M := move (values ps) controls
  change sweep (layer ks).gates (fun y => cleanInput ψ (M y)) (M x) = _
  rw [layer_action]
  have ctrl (y : Bits (A ⊕ B)) : M y ∘ Sum.inl = y ∘ Sum.inl := rfl
  have targets (y : Bits (A ⊕ B)) (j : B) : M y (.inr j) = xor (y (.inr j)) (values ps (y ∘ Sum.inl) j) := by
    simp [M,move,controls]
  have twice : M (M x) = x := by
    funext j; cases j with
    | inl a => rfl
    | inr b => simp [targets,ctrl]
  rw [twice]
  by_cases h : ∀ j, x (.inr j) = false
  · have e : M x ∘ Sum.inr = values ps (x ∘ Sum.inl) := by funext i; simp [targets,h,Function.comp_apply]
    simp [e,cleanInput,h]
  · simp [cleanInput,h]

theorem depth_bound (ps : B → Poly A) (ks : B → Kind) (hd : ∀ j, degreeLE (ps j) 1) :
    depth (compile ps ks) ≤ 15 := by
  have dep := CoherentWrite.depth_linear ps hd
  simp only [compile,core,depth,List.length_map,List.length_append,parallel,List.length_cons,List.length_nil,
    List.map_nil] at *
  omega

end DepthReduction.Circuit.PhaseLayer

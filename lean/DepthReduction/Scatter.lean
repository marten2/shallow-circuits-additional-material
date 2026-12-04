module

public import DepthReduction.Parallel

/-! # Loading and unloading a bank of private literal wires in one layer -/

@[expose] public section

namespace DepthReduction.Circuit.Scatter

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable (src : B → Option A)

def targets (a : A) : Finset (A ⊕ B) :=
  (Finset.univ.filter (fun b => src b = some a)).map Function.Embedding.inr

def gate (a : A) : Gate (A ⊕ B) :=
  .fanout (.inl a) (targets src a) (by simp [targets])

omit [Fintype A] in
theorem covers (a : A) (j : A ⊕ B) :
    j ∈ (gate src a).support ↔ Sum.elim some src j = some a := by
  cases j <;> simp [gate,Gate.support,targets]

noncomputable def layer : Layer (A ⊕ B) :=
  ⟨Finset.univ.toList.map (gate src), by
    apply List.Pairwise.map _ _ (Finset.nodup_toList Finset.univ)
    intro a b h
    exact Finset.disjoint_left.mpr fun _ ha hb =>
      h (Option.some.inj ((covers src _ _ |>.mp ha).symm.trans ((covers src _ _).mp hb)))⟩

/-- Apply all copies whose source is in the selected list of controls. -/
def toggle (controls : List A) (v : A ⊕ B → Bool) : A ⊕ B → Bool :=
  Sum.elim (v ∘ Sum.inl) fun j =>
    xor (v (.inr j)) (((src j).filter (fun a => a ∈ controls)).map (v ∘ Sum.inl) |>.getD false)

omit [Fintype A] in
theorem toggle_cons (a : A) (controls : List A) (h : a ∉ controls) (v : A ⊕ B → Bool) :
    flipTargets (.inl a) (targets src a) (toggle src controls v) = toggle src (a::controls) v := by
  funext j
  cases j with
  | inl q => simp [flipTargets,targets,toggle]
  | inr j =>
    cases e : src j with
    | none => simp [flipTargets,targets,toggle,e]
    | some b =>
      by_cases ha : b = a
      · subst b; simp [flipTargets,targets,toggle,e,Option.filter,h]
      · by_cases hb : b ∈ controls <;> simp [flipTargets,targets,toggle,e,Option.filter,ha,hb]

omit [Fintype A] in
theorem sweep_copies (cs : List A) (h : cs.Nodup) (ψ : Ket (A ⊕ B)) (v : A ⊕ B → Bool) :
    sweep (cs.map (gate src)) ψ v = ψ (toggle src cs v) := by
  induction cs generalizing ψ with
  | nil =>
    simp only [List.map_nil, sweep_nil]
    apply congrArg ψ
    funext j; cases j with
    | inl q => rfl
    | inr j => cases e : src j <;> simp [toggle,e,Option.filter]
  | cons a cs ih =>
    rw [List.map_cons,sweep_cons,ih h.of_cons]
    exact congrArg ψ (toggle_cons src a cs (List.nodup_cons.mp h).1 v)

def copyWord (v : A ⊕ B → Bool) : A ⊕ B → Bool := Sum.elim (v ∘ Sum.inl) fun j =>
  xor (v (.inr j)) (((src j).map (v ∘ Sum.inl)).getD false)

theorem layer_act (ψ : Ket (A ⊕ B)) (v : A ⊕ B → Bool) :
    sweep (layer src).gates ψ v = ψ (copyWord src v) := by
  rw [layer, sweep_copies src _ (Finset.nodup_toList _)]
  congr 1
  funext j; cases j with
  | inl a => rfl
  | inr j => cases e : src j <;> simp [copyWord,toggle,e,Option.filter]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem copy_twice (v : A ⊕ B → Bool) : copyWord src (copyWord src v) = v := by
  funext j; cases j with
  | inl a => rfl
  | inr j => simp [copyWord]

end DepthReduction.Circuit.Scatter

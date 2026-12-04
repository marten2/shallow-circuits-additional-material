module

public import DepthReduction.Efficient.ProbeSixPlacement

/-! # Matrix columns of the placed six-qubit readout family -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix.Placement

open Circuit FamilyPreparation NativeBank
open Pairing RoundLayout

noncomputable section

set_option synthInstance.maxSize 4096

variable {A : Type} [DecidableEq A] (ps : List (Bank.Poly A)) (cut : ℕ → A → Bool)

def value (x : Physical ps cut → Bool) (w : Wire) : Bool :=
  if h : w ∈ names ps cut then x (.inl (.inl ⟨w,h⟩)) else false

theorem value_port (x : Physical ps cut → Bool) (j : RoundJob ps cut) (p : Ports) :
    value ps cut x (name ps cut j p) = x (embed ps cut ⟨j,.inl (.inr p)⟩) := by
  have member := (portWire ps cut (j,p)).property
  change name ps cut j p ∈ names ps cut at member
  simp [value,member,embed_port,portWire]
  rfl

def localInput (v : Wire → Bool) (j : RoundJob ps cut) (a b : Bool) : Ket (Local ps cut j) :=
  cleanInput (readoutInput (basis (v ∘ (selectors ps cut j).get)) a b)

def localWeight (j : RoundJob ps cut) (v : Wire → Bool) (a b : Bool) : ℂ :=
  jobWeight (innerCut ps cut j.1) (leftSites ps j.1) (rightSites ps j.1) j.2 v a b

def prepared (v : Wire → Bool) (a b : RoundJob ps cut → Bool) (φ : Ket (Unused ps cut)) :
    Ket (Physical ps cut) :=
  relabel (layout ps cut) (tensor (product (Local ps cut)
    (fun j => localInput ps cut v j (a j) (b j)) (jobs ps cut)) φ)

def SelectorsAgree (x : Physical ps cut → Bool) : Prop :=
  ∀ j (p : Control ps cut j), x (embed ps cut ⟨j,.inl (.inl p)⟩) =
    value ps cut x ((selectors ps cut j).get p)

def ScratchZero (x : Physical ps cut → Bool) : Prop :=
  ∀ j (w : Work ps cut j), x (embed ps cut ⟨j,.inr w⟩) = false

theorem value_after_copy (x : Physical ps cut → Bool) :
    value ps cut (Scatter.copyWord (copySource ps cut) x) = value ps cut x := by
  funext w
  unfold value
  split <;> rfl

theorem copy_selectors_agree (x : Physical ps cut → Bool)
    (zero : ∀ j (p : Control ps cut j), x (embed ps cut ⟨j,.inl (.inl p)⟩) = false) :
    SelectorsAgree ps cut (Scatter.copyWord (copySource ps cut) x) := by
  intro j p
  rw [copy_selector_zero ps cut x j p (zero j p), value_after_copy]
  have member : (selectors ps cut j).get p ∈ names ps cut := (selectorSource ps cut j p).property
  unfold value
  rw [dite_eq_left member]
  rfl

theorem copy_keeps_zero (x : Physical ps cut → Bool) (zero : ScratchZero ps cut x) :
    ScratchZero ps cut (Scatter.copyWord (copySource ps cut) x) := by
  intro j w
  simpa [embed_work,Scatter.copyWord,copySource] using zero j w

theorem local_column (x : Physical ps cut → Bool) (j : RoundJob ps cut) (a b : Bool)
    (sel : SelectorsAgree ps cut x) (zero : ScratchZero ps cut x) :
    run (localReadout ps cut j) (localInput ps cut (value ps cut x) j a b)
      (fun p => x (embed ps cut ⟨j,p⟩)) =
      localWeight ps cut j (value ps cut x) a b := by
  let v := value ps cut x
  let t := selectors ps cut j
  let c := v ∘ t.get
  let y := fun p => v (name ps cut j p)
  have h : (fun p => x (embed ps cut ⟨j,p⟩)) =
      Sum.elim (Sum.elim c y) (fun _ => false) := by
    funext p
    rcases p with (p|p)|p
    · exact sel j p
    · exact (value_port ps cut x j p).symm
    · exact zero j p
  rw [h]
  change run (runReadout (List.finRange t.length)) (cleanInput (readoutInput (basis c) a b))
    (Sum.elim (Sum.elim c y) fun _ => false) =
      run (runReadout (List.finRange t.length)) (cleanInput (readoutInput (fun _ => 1) a b))
        (Sum.elim (Sum.elim c y) fun _ => false)
  rw [branch_action,branch_action]
  simp [basis]

private theorem product_on_names {I B : Type} (W : I → Type) (e : ((j : I) × W j) ↪ B)
    (χ : (j : I) → Ket (W j)) (js : List I) (x : B → Bool) :
    product W χ js (x ∘ e ∘ index W js) =
      (js.map fun j => χ j (fun p => x (e ⟨j,p⟩))).prod := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    change χ j (fun p => x (e ⟨j,p⟩)) *
      product W χ js (x ∘ e ∘ index W js) = _
    rw [ih]
    rfl

/-- The typed round layout evaluates the native family as exactly the
product of the six-qubit columns, with all unused coordinates retained. -/
theorem readout_column (x : Physical ps cut → Bool) (a b : RoundJob ps cut → Bool)
    (φ : Ket (Unused ps cut)) (sel : SelectorsAgree ps cut x) (zero : ScratchZero ps cut x) :
    run (readout ps cut) (prepared ps cut (value ps cut x) a b φ) x =
      ((jobs ps cut).map fun j => localWeight ps cut j (value ps cut x) (a j) (b j)).prod *
        φ (x ∘ Subtype.val) := by
  rw [prepared,readout_exact]
  change product (Local ps cut) (fun j => run (localReadout ps cut j)
    (localInput ps cut (value ps cut x) j (a j) (b j))) (jobs ps cut)
    (x ∘ embed ps cut ∘ index (Local ps cut) (jobs ps cut)) * φ (x ∘ Subtype.val) = _
  rw [product_on_names]
  have h :
      ((jobs ps cut).map fun j => run (localReadout ps cut j)
        (localInput ps cut (value ps cut x) j (a j) (b j)) (fun p => x (embed ps cut ⟨j,p⟩))) =
        (jobs ps cut).map (fun j => localWeight ps cut j (value ps cut x) (a j) (b j)) := by
    apply List.map_congr_left
    intro j _
    exact local_column ps cut x j (a j) (b j) sel zero
  rw [h]

end

end DepthReduction.Efficient.ProbeSix.Placement

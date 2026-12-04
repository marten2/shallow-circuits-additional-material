module

public import DepthReduction.CoherentWrite

/-! # Five native layers for an arbitrary list of CZ edges

Each edge gets one temporary port. Copy its second endpoint into the port,
conjugate fanout from its first endpoint by Hadamards there, and erase it.
Repeated edges and self-loops are included with their actual multiplicity.
-/

@[expose] public section

namespace DepthReduction.Circuit.GraphPhase
open CoherentWrite
variable {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]

omit [Fintype A] in
private theorem hh (q : A) (ψ : Ket A) : (Gate.H q).act ((Gate.H q).act ψ) = ψ := by
  funext x
  simpa [Gate.act,Slots.H,Function.update_idem] using
    congrFun (Slots.H_twice (fun b => ψ (Function.update x q b))) (x q)

omit [Fintype A] [Fintype B] in
private theorem had_cancel (bs : List B) (ψ : Ket (A ⊕ B)) :
    sweep (had bs.reverse) (sweep (had bs) ψ) = ψ := by
  induction bs generalizing ψ with
  | nil => rfl
  | cons q bs ih =>
    simp only [List.reverse_cons,had,List.map_append,List.map_cons,List.map_nil,sweep_append,
      sweep_cons,sweep_nil] at *
    rw [ih,hh]

def copy (fromWire : B → A) := Scatter.copyWord (some ∘ fromWire)

noncomputable def compile (u v : B → A) : Program (A ⊕ B) :=
  let bs := controls (B := B)
  let nd := Finset.nodup_toList (Finset.univ : Finset B)
  let load := Scatter.layer (some ∘ v)
  [load, boundary bs.reverse (List.nodup_reverse.mpr nd),Scatter.layer (some ∘ u),
   boundary bs nd, load]

noncomputable def phase (u v : B → A) (x : Bits A) :=
  ∏ j, Slots.phase (x (v j) && x (u j))

private theorem kick (u : B → A) (ψ : Ket (A ⊕ B)) :
    sweep (had controls) (sweep (Scatter.layer (some ∘ u)).gates
      (sweep (had (controls (B := B)).reverse) ψ)) =
      fun x => signs (fun y j => y (u j)) controls x * ψ x := by
  let bs := controls (B := B)
  let f := fun (y : Bits A) (j : B) => y (u j)
  have eq (x : Bits (A ⊕ B)) : move f bs x = copy u x := by
    funext j; cases j with
    | inl i => rfl
    | inr i => simp [move,bs,controls,copy,Scatter.copyWord,f]
  have scatter (φ : Ket (A ⊕ B)) :
      sweep (Scatter.layer (some ∘ u)).gates φ =
        sweep (had bs.reverse) (fun y => signs f bs y * sweep (had bs) φ y) := by
    funext x
    rw [Scatter.layer_act,conjugate f bs (Finset.nodup_toList _) φ,eq]
    rfl
  have rev (φ : Ket (A ⊕ B)) : sweep (had bs) (sweep (had bs.reverse) φ) = φ := by
    simpa only [List.reverse_reverse] using had_cancel bs.reverse φ
  rw [scatter]
  change sweep (had bs) (sweep (had bs.reverse) _) = _
  rw [rev,rev]

/-- A controlled sign for each supplied port, without the copy and erase layers. -/
noncomputable def ports (u : B → A) : Program (A ⊕ B) :=
  let bs := controls (B := B)
  let nd := Finset.nodup_toList (Finset.univ : Finset B)
  [boundary bs.reverse (List.nodup_reverse.mpr nd), Scatter.layer (some ∘ u), boundary bs nd]

theorem ports_action (u : B → A) (ψ : Ket (A ⊕ B)) (x : Bits (A ⊕ B)) :
    run (ports u) ψ x = (∏ j, Slots.phase (x (.inr j) && x (.inl (u j)))) * ψ x := by
  change sweep (had controls) (sweep (Scatter.layer (some ∘ u)).gates
    (sweep (had (controls (B := B)).reverse) ψ)) x = _
  rw [kick]
  simp [signs,sign,controls]

theorem ports_depth (u : B → A) : depth (ports u) = 3 := rfl

theorem exact_action (u v : B → A) (ψ : Ket A) :
    run (compile u v) (cleanInput ψ) = cleanInput (fun x => phase u v x * ψ x) := by
  change sweep (Scatter.layer (some ∘ v)).gates
    (sweep (had controls) (sweep (Scatter.layer (some ∘ u)).gates
      (sweep (had (controls (B := B)).reverse) (sweep (Scatter.layer (some ∘ v)).gates (cleanInput ψ))))) = _
  rw [kick]
  funext x
  simp only [Scatter.layer_act,Scatter.copy_twice]
  by_cases hz : ∀ j : B, x (.inr j) = false
  · simp [cleanInput,hz,signs,sign,phase,controls,Scatter.copyWord,Function.comp_def]
  · simp [cleanInput,hz]

theorem resources (u v : B → A) :
    Clean (compile u v) (fun ψ x => phase u v x * ψ x) ∧ depth (compile u v) = 5 ∧
      Fintype.card (A ⊕ B) = Fintype.card A + Fintype.card B :=
  ⟨⟨1,norm_one,fun ψ => by rw [one_smul,exact_action]⟩,rfl,Fintype.card_sum⟩

end DepthReduction.Circuit.GraphPhase

module

public import DepthReduction.SeedResourceCoefficients
public import DepthReduction.ExtractionClifford
public import DepthReduction.Reversible

/-! # Native output Clifford for the spatial seed

The last live register is exchanged with the original data wires.
Hadamards read the final Fourier targets and their X and Z bits control
the physical Paulis in the output-sign convention of the seed theorem.
-/

@[expose] public section
namespace DepthReduction.Seed.Native.Spatial
open Circuit

private def readLive : Stage n → Option (Fin n)
  | .inl (.inr q) | .inr (.inl (q,.inr (.inr _))) => some q
  | _ => none

private theorem live_injective (l : Circuit.Layer (Fin n)) : Function.Injective (live l) := by
  have read (q) : readLive (live l q) = some q := by unfold live; split <;> rfl
  intro a b h; exact Option.some.inj ((read a).symm.trans ((congrArg readLive h).trans (read b)))

def finalPorts (p : Program (Fin n)) (j : Fin p.length) : Pair n ↪ Physical n p.length where
  toFun := Sum.elim Sum.inl fun q => .inr (.inl (j,live (p.get j) q))
  inj' := by
    rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · cases h
    · cases h
    · exact congrArg Sum.inr ((live_injective _) (congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj h))))

noncomputable def bringBack (p : Program (Fin n)) : Program (Physical n p.length) :=
  if h : p.length = 0 then []
  else placed (finalPorts p ⟨p.length-1,by omega⟩) Reversible.swapRegisters

theorem bringBack_depth (p : Program (Fin n)) : depth (bringBack p) ≤ 3 := by
  unfold bringBack; split
  · exact Nat.zero_le _
  · rw [placed_depth]; rfl

/-- Restricted to the used pair of registers the exchange is exactly a
native SWAP; every unused physical coordinate stays in its basis state. -/
theorem bringBack_basis (p : Program (Fin n)) (hp : p.length ≠ 0) (x : Physical n p.length → Bool) :
    let e := finalPorts p ⟨p.length-1,by omega⟩
    run (bringBack p) (NativeBank.basis x) =
      relabel (complete e) (tensor
        (fun y => NativeBank.basis (x ∘ e) (Reversible.swapWord y))
        (NativeBank.basis fun b : Outside e => x b.val)) := by
  classical
  simp only [bringBack,dite_eq_right hp,placed_basis,funext (Reversible.swap_action _)]

def outputPort (D : ℕ) (a : Coord n) : Fresh n D := .inr (coordinate a)

def correctionAxes (D : ℕ) (ax : Axis) : List (ExtractionClifford.Axis (Fin n) (Fresh n D)) :=
  (List.finRange n).map fun q => ⟨q,outputPort D (q,ax),ax == .X⟩

def corrections (n D : ℕ) : Program (Physical n D) :=
  ExtractionClifford.interactions (correctionAxes D .X ++ correctionAxes D .Z)

private theorem applyXs (D : ℕ) (qs : List (Fin n)) (nd : qs.Nodup) (r : Fresh n D → Bool) (ψ : Ket (Fin n)) :
    ExtractionClifford.word (qs.map (fun q => ⟨q,outputPort D (q,.X),true⟩)) r ψ =
      fun y => ψ (fun i => if i ∈ qs then xor (y i) (r (outputPort D (i,.X))) else y i) := by
  induction qs generalizing ψ with
  | nil => simp [ExtractionClifford.word]
  | cons q qs ih =>
    change ExtractionClifford.word _ r ((ExtractionClifford.Axis.mk q (outputPort D (q,.X)) true).action r ψ) = _
    rw [ih nd.of_cons]
    funext y; apply congrArg ψ; funext i
    by_cases h : i = q
    · subst i; simp [ExtractionClifford.shifted,(List.nodup_cons.mp nd).1]
    · simp [ExtractionClifford.shifted,h]

private theorem applyZs (D : ℕ) (qs : List (Fin n)) (r : Fresh n D → Bool) (ψ : Ket (Fin n)) :
    ExtractionClifford.word (qs.map (fun q => ⟨q,outputPort D (q,.Z),false⟩)) r ψ = fun y =>
      (qs.map fun q => Slots.phase (r (outputPort D (q,.Z)) && y q)).prod * ψ y := by
  induction qs generalizing ψ with
  | nil => simp [ExtractionClifford.word]
  | cons q qs ih =>
    change ExtractionClifford.word _ r ((ExtractionClifford.Axis.mk q (outputPort D (q,.Z)) false).action r ψ) = _
    rw [ih]
    funext y
    simp [ExtractionClifford.Axis.action,Bool.and_comm,mul_left_comm,mul_assoc]

theorem corrections_exact (n D : ℕ) (r : Fresh n D → Bool) (φ : Ket (Physical n D)) :
    ExtractionClifford.slice (run (corrections n D) φ) r =
      pauliAct (r ∘ outputPort D) (ExtractionClifford.slice φ r) := by
  rw [corrections,ExtractionClifford.forward,ExtractionClifford.word_append]
  change ExtractionClifford.word ((List.finRange n).map (fun q => ⟨q,outputPort D (q,.Z),false⟩)) _ _ = _
  rw [applyZs]
  change (fun y => _ * ExtractionClifford.word ((List.finRange n).map
    (fun q => ⟨q,outputPort D (q,.X),true⟩)) _ _ y) = _
  rw [applyXs _ _ (List.nodup_finRange n)]
  funext y; simp [pauliAct,signWeight,← List.ofFn_eq_map,List.prod_ofFn,Function.comp_def]; exact Or.inl rfl

def outputTargets (n D : ℕ) : Pair n ↪ Physical n D := Function.Embedding.inr.trans Function.Embedding.inr

noncomputable def exitProgram (p : Program (Fin n)) : Program (Physical n p.length) :=
  placed (outputTargets n p.length) (plus n) ++ bringBack p ++ corrections n p.length

private theorem placed_clifford {A B : Type} [DecidableEq A] [DecidableEq B] (e : A ↪ B) (p : Program A)
    (h : Paper.Composition.CliffordProgram p) : Paper.Composition.CliffordProgram (placed e p) :=
  h.pad.rename _

private theorem outputH_clifford (n : ℕ) : Paper.Composition.CliffordProgram (plus n) := by
  intro l hl g hg
  obtain rfl : l = parallelLayer (allH n) (allH n) := List.mem_singleton.mp hl
  rcases List.mem_append.mp hg with h|h
  all_goals
    obtain ⟨g,hsrc,rfl⟩ := List.mem_map.mp h
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hsrc
    rfl

private theorem swap_clifford (n : ℕ) : Paper.Composition.CliffordProgram (Reversible.swapRegisters (A := Fin n)) := by
  let l := Scatter.layer (some : Fin n → Option (Fin n))
  have front : Paper.Composition.CliffordProgram [l] := by
    intro a ha g hg; obtain rfl := List.mem_singleton.mp ha
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hg; rfl
  exact (front.append (front.rename (Equiv.sumComm _ _).toEmbedding)).append front

theorem exit_clifford (p : Program (Fin n)) : Paper.Composition.CliffordProgram (exitProgram p) := by
  apply Paper.Composition.CliffordProgram.append
  · apply Paper.Composition.CliffordProgram.append (placed_clifford _ _ (outputH_clifford _))
    unfold bringBack; split
    · simp [Paper.Composition.CliffordProgram]
    · apply placed_clifford _ _ (swap_clifford _)
  · intro l hl g hg
    have h := ExtractionClifford.clifford _ l hl g hg
    cases g <;> first | rfl | exact (h _ rfl).elim

end DepthReduction.Seed.Native.Spatial

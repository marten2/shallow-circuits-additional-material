module

public import DepthReduction.Efficient.TerminalTurn
public import DepthReduction.SpreadTeleport
public import DepthReduction.PaperCompiled

/-! # Pauli transport to the final sign bank of a folded physical pass -/

@[expose] public section

namespace DepthReduction.Efficient.Turn

open Circuit Seed Seed.Native

variable {W : Type*} [DecidableEq W]

private theorem reversed_clifford {l : Layer W} (h : GeneralClifford.IsClifford [l]) :
    GeneralClifford.IsClifford [Inverse.reversed l] := by
  intro k hk g hg i
  obtain rfl : k = Inverse.reversed l := List.mem_singleton.mp hk
  exact h l (by simp) g (List.mem_reverse.mp hg) i

private theorem correction_clifford (l : Layer W) (b : Bool) (g : Gate W)
    (hg : g ∈ (Inverse.correctionLayer l b).gates) (i : W) : g ≠ .T i := by
  change g ∈ l.gates.filterMap _ at hg
  obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp hg
  cases k <;> cases b <;> simp [Inverse.corrector] at hk
  all_goals rw [← hk]; intro bad; cases bad

theorem inverse_clifford (p : Program W) (h : GeneralClifford.IsClifford p) :
    GeneralClifford.IsClifford (Inverse.program p) := by
  induction p with
  | nil => simp [Inverse.program, GeneralClifford.IsClifford]
  | cons l p ih =>
    intro k hk g hg i
    change k ∈ Inverse.program p ++ Inverse.layer l at hk
    rcases List.mem_append.mp hk with hp | hs
    · exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) k hp g hg i
    · simp only [Inverse.layer, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact correction_clifford _ _ _ hg i
      · exact correction_clifford _ _ _ hg i
      · exact correction_clifford _ _ _ hg i
      · exact reversed_clifford (fun q hq => h q (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hq))))
          _ (by simp) g hg i

private theorem reverse_hadamards (st : TerminalChain.Step W) (h : st.HadamardOnly) (ψ : Ket W) :
    Circuit.run [Inverse.reversed st.boundary] (Circuit.run [st.boundary] ψ) = ψ := by
  have empty (b : Bool) : (Inverse.correctionLayer (Inverse.reversed st.boundary) b).gates = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro g hg
    obtain ⟨w, rfl⟩ := h g (List.mem_reverse.mp hg)
    rfl
  simpa only [Inverse.layer, run_cons, run_nil, empty, sweep_nil] using
    Inverse.cancel_layer st.boundary ψ

variable [Fintype W]

/-- A named Pauli and its exact global phase. The phase may stay outside the
physical Clifford compiler. -/
structure SignedPauli (W : Type*) [Fintype W] where
  bits : PauliBits (Fintype.card W)
  scalar : ℂ
  unit : ‖scalar‖ = 1

namespace SignedPauli

noncomputable def mask (p : SignedPauli W) (w : W) : Bool :=
  p.bits (Fintype.equivFin W w, .X)

noncomputable def weight (p : SignedPauli W) (x : W → Bool) : ℂ :=
  p.scalar * signWeight p.bits (x ∘ (Fintype.equivFin W).symm)

noncomputable def numbered (p : SignedPauli W) : Program (Fin (Fintype.card W)) :=
  NativePauli.program (fun i => p.bits (i, .X)) (fun i => p.bits (i, .Z))

noncomputable def program (p : SignedPauli W) : Program W :=
  p.numbered.map (Layer.rename (Fintype.equivFin W).symm.toEmbedding)

theorem program_depth (p : SignedPauli W) : depth p.program = 6 := by
  simp only [program, depth, List.length_map]
  rfl

omit [DecidableEq W] in
private theorem numbered_clifford (p : SignedPauli W) : GeneralClifford.IsClifford p.numbered := by
  have gateSafe (k : NativePauli.Kind) (a : Fin (Fintype.card W) → Bool)
      (g : Gate (Fin (Fintype.card W))) (h : g ∈ (NativePauli.gates k a).gates) (i : Fin (Fintype.card W)) :
      g ≠ .T i := by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp h
    cases k <;> intro bad <;> cases bad
  intro l hl g hg i
  simp only [numbered, NativePauli.program, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> exact gateSafe _ _ g hg i

theorem program_clifford (p : SignedPauli W) : GeneralClifford.IsClifford p.program := by
  intro l hl g hg i bad
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
  cases k <;> simp [Gate.rename] at bad
  exact p.numbered_clifford _ hq _ hk _ rfl

theorem program_action (p : SignedPauli W) (ψ : Ket W) :
    p.scalar • Circuit.run p.program ψ = Turn.pauli p.mask p.weight ψ := by
  let e := Fintype.equivFin W
  have ren : relabel e.symm (relabel e ψ) = ψ := by
    funext x
    apply congrArg ψ
    funext w
    simp [Function.comp_def]
  conv_lhs => arg 2; arg 2; rw [← ren]
  rw [program, rename_run, numbered, NativePauli.exact_action]
  funext x
  change p.scalar * (signWeight p.bits (x ∘ e.symm) * ψ (shiftedBits p.bits (x ∘ e.symm) ∘ e)) =
    p.weight x * ψ (fun i => xor (x i) (p.mask i))
  have bits : shiftedBits p.bits (x ∘ e.symm) ∘ e = fun i => xor (x i) (p.mask i) := by
    funext i; simp [shiftedBits, mask, Function.comp_def, e]
  rw [bits, ← mul_assoc]
  rfl

end SignedPauli

/-- Transport an arbitrary parallel X mask backwards through a named Clifford
exterior and retain the exact scalar and diagonal Pauli signs. -/
theorem conjugate_x (forward backward : Program W) (cl : GeneralClifford.IsClifford backward)
    (cancel : ∀ φ, Circuit.run backward (Circuit.run forward φ) = φ) (xMask : W → Bool) :
    ∃ p : SignedPauli W, ∀ ψ,
      Circuit.run backward (pauli xMask (fun _ => 1) (Circuit.run forward ψ)) = pauli p.mask p.weight ψ := by
  let e := Fintype.equivFin W
  let f : PauliBits (Fintype.card W) := fun i => if i.2 = .X then xMask (e.symm i.1) else false
  have input (φ : Ket W) : relabel e (pauli xMask (fun _ => 1) φ) = pauliAct f (relabel e φ) := by
    funext y
    have signs : signWeight f y = 1 := by simp [signWeight, f, Slots.phase]
    simp only [relabel, pauli, pauliAct, signs, one_mul]
    apply congrArg φ
    funext i
    simp [shiftedBits, f]
  obtain ⟨z, unit, action⟩ := Spread.transport (GeneralClifford.numbered backward)
    (GeneralClifford.numbered_clifford cl) f
  let g := rowBits (Spread.transfers (GeneralClifford.numbered backward)) f
  refine ⟨⟨g, z, unit⟩, fun ψ => ?_⟩
  have named (φ : Ket W) : Circuit.run (GeneralClifford.numbered backward) (relabel e φ) =
      relabel e (Circuit.run backward φ) := rename_run ..
  have same := action (relabel e (Circuit.run forward ψ))
  rw [← input, named, named, cancel] at same
  funext x
  have atWord := congrFun same (x ∘ e.symm)
  change Circuit.run backward (pauli xMask (fun _ => 1) (Circuit.run forward ψ))
      ((x ∘ e.symm) ∘ e) =
    z * (signWeight g (x ∘ e.symm) * ψ (shiftedBits g (x ∘ e.symm) ∘ e)) at atWord
  have word : (x ∘ e.symm) ∘ e = x := by funext i; simp [Function.comp_def]
  have bits : shiftedBits g (x ∘ e.symm) ∘ e = fun i => xor (x i) (g (e i, .X)) := by
    funext i; simp [shiftedBits, Function.comp_def]
  rw [word, bits, ← mul_assoc] at atWord
  exact atWord

/-- The exact middle action after removing a physical pass's Clifford suffix. -/
noncomputable def throughSuffix (after : Program W) (xMask : W → Bool) (φ : Ket W) : Ket W :=
  Circuit.run (Inverse.program after) (pauli xMask (fun _ => 1) (Circuit.run after φ))

/-- The pass suffix and the last outgoing Hadamards transport the flag X
mask to a Pauli before the final sign bank. -/
theorem last_turn_clifford (ss : List (TerminalChain.Step W)) (after : Program W)
    (hc : GeneralClifford.IsClifford after) (hh : ∀ st ∈ ss, st.HadamardOnly) (xMask : W → Bool) :
    ∃ p : SignedPauli W,
      LastTurn (throughSuffix after xMask) (pauli p.mask p.weight) ss := by
  induction ss with
  | nil =>
    exact conjugate_x after (Inverse.program after) (inverse_clifford after hc)
      (Inverse.cancel after) xMask
  | cons st ss ih =>
    cases ss with
    | nil =>
      have had := hh st (by simp)
      have hbound : GeneralClifford.IsClifford [st.boundary] := by
        intro l hl g hg i
        obtain rfl : l = st.boundary := List.mem_singleton.mp hl
        obtain ⟨w, rfl⟩ := had g hg
        intro bad
        cases bad
      let rev := Inverse.program after ++ [Inverse.reversed st.boundary]
      have inverse : GeneralClifford.IsClifford rev := by
        intro l hl
        rcases List.mem_append.mp hl with h | h
        · exact inverse_clifford after hc l h
        · exact reversed_clifford hbound l h
      have cancel (φ : Ket W) : Circuit.run rev (Circuit.run ([st.boundary] ++ after) φ) = φ := by
        dsimp only [rev]
        rw [run_append, run_append, Inverse.cancel, reverse_hadamards st had]
      obtain ⟨p, exactAction⟩ := conjugate_x ([st.boundary] ++ after) rev inverse cancel xMask
      refine ⟨p, fun ψ => ?_⟩
      simpa only [rev, run_append, throughSuffix] using exactAction ψ
    | cons next ss =>
      exact ih (fun t ht => hh t (List.mem_cons_of_mem _ ht))

end DepthReduction.Efficient.Turn

module

public import DepthReduction.RoundComposition
public import DepthReduction.ExtractionClifford
public import DepthReduction.ExtractionContraction
public import DepthReduction.LinearAction
public import DepthReduction.Manuscript.MergeCore

/-! # The pass layer: emitters, gadgets and branch identities

The round layer of the manuscript (arXiv v1,
`lem:pass-compose`, `thm:hd-compression`)

A pass of `lem:pass-compose` replaces the chain `V = H_{Y_m} D_m ⋯ H_{Y_1} D_1`
of a `RoundState` by a new chain `𝓑_new` on the old register together with a
fresh register `R`, and realizes
`C_out 𝓑_new C_in P |ψ⟩|0⟩_R = (V|ψ⟩)_{Y → W_out} ⊗ |η⟩_{W_aux}`
with `|η⟩` independent of `|ψ⟩` (`lem:pass-compose`(d)).

* **Emitters** (`Emitter`). An emitter fixes the next chain `next c` and its
  fresh register `Fresh c`, and places every active wire of the next chain
  either on an old active wire or on a fresh wire (`place`). Every other old
  or fresh wire becomes a spectator of the next round (`Emitter.Spect`).
  `Emitter.layout` only names the next round's register (next-chain wires
  plus `Spect`) onto `old ⊕ R`; it is not the relabeling `Y → W_out` of
  `lem:pass-compose`. `Paper.Composition.Pass.correct` relabels both sides by
  the same layout, so `V|ψ⟩` comes out on the same old wire names it went in
  on, and the paper's relabeling `Y → W_out` is the physical SWAP inside
  `Gadget.pre`. This is `RoundComposition.RoundState.advance` with
  the old emitter `Paper.step` replaced by an arbitrary one.
* **Physical passes** (`Emitter.Physical`, `Emitter.Physical.pass`): the
  one-pass identity on the named register, turned into a
  `Paper.Composition.Pass` by transport along the layout. Copied from
  `RoundComposition` (`Physical`, `Physical.pass`), with the same proofs.
* **Iteration** (`buildWith`): `RoundComposition.RoundState.build` with the
  per-round passes given directly (the passes of `thm:hd-compression` compose
  on disjoint fresh registers, `lem:pass-compose`, last paragraph).
* **Gadgets and branches** (`Gadget`, `Gadget.Branches`, `Gadget.physical`).
  A gadget lists the preparation `P`, the input Clifford `C_in`, the first
  part of the output Clifford `C_out` (retiring/spectator Hadamards and the
  output relabeling SWAP) and the linear controlled-Pauli frame corrections
  of `C_out`, as `ExtractionClifford` axes (`lem:pass-compose`(c)). The
  branch condition `Gadget.Branches` is the transcript form of
  `lem:pass-compose`(d): for every fixed transcript `r` of the fresh register,
  the measured state is the ordered frame word read off `r`, applied to
  `c_r · V|x⟩` with `c_r` independent of the old basis input `x`.
  `slices_to_tensor` (the frame-erasure half of `FiniteExit.correct_slices`)
  and linearity then give the physical pass (`Gadget.physical`, a copy of
  `PhysicalPairing.physicalOfBranches`).

Only the Clifford-ness of the exterior programs of `lem:pass-compose`(c) is
certified (`CliffordProgram`, i.e. no `T` gate); their constant depth is not
tracked here. In particular `ExtractionClifford.interactions axes.reverse` is
a serial program (one layer per gate of every axis), so its depth grows with
the number of axes.

Conventions: programs are lists of layers run head first; `run (p ++ q) =
run q ∘ run p`. The input Clifford `C_in` is `Gadget.enter`, and the output
Clifford `C_out` is `Gadget.pre ++ interactions axes.reverse`.
-/

@[expose] public section

namespace DepthReduction.Manuscript

open Bank Circuit TerminalChain Paper.Composition

noncomputable section

/-! ## Emitters -/

/-- An emitter: the next chain, its fresh register, and where each of the
next chain's active wires sits (on an old active wire or on a fresh wire). -/
structure Emitter where
  next : ActiveChain → ActiveChain
  Fresh : ActiveChain → Type
  finFresh : ∀ c, Fintype (Fresh c)
  decFresh : ∀ c, DecidableEq (Fresh c)
  place : ∀ c, (next c).Register ↪ c.Register ⊕ Fresh c

attribute [instance] Emitter.finFresh Emitter.decFresh

namespace Emitter
variable (E : Emitter)

/-- The fresh register `R` of one pass. -/
abbrev fresh (s : RoundState) : Register := ⟨E.Fresh s.chain, inferInstance, inferInstance⟩

/-- The placement of the next chain's active wires on the named register
`old ⊕ R`. -/
def placeOver (s : RoundState) : (E.next s.chain).Register ↪ (s.old.sum (E.fresh s)).Wire where
  toFun w := match E.place s.chain w with
    | .inl a => .inl (.inl a)
    | .inr f => .inr f
  inj' := by
    intro a b h
    apply (E.place s.chain).injective
    rcases ha : E.place s.chain a with x | x <;> rcases hb : E.place s.chain b with y | y <;>
      simp_all

/-- The wires of `old ⊕ R` that carry no active wire of the next chain: the
spectators of the next round (`W_aux` together with idle spectators). -/
abbrev Spect (s : RoundState) := {w : (s.old.sum (E.fresh s)).Wire // w ∉ Set.range (E.placeOver s)}

instance (s : RoundState) : Fintype (E.Spect s) := by classical infer_instance

/-- The round state after the pass. -/
def advance (s : RoundState) : RoundState :=
  ⟨E.next s.chain, ⟨E.Spect s, inferInstance, Classical.decEq _⟩⟩

/-- The deterministic relabeling of the next round's register onto the named
register `old ⊕ R`. -/
def layout (s : RoundState) : (E.advance s).old.Wire ≃ (s.old.sum (E.fresh s)).Wire := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective _ (E.placeOver s).injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range (E.placeOver s)))

/-- The next chain's steps, placed on the named register `old ⊕ R`. -/
def namedSteps (s : RoundState) : List (Step (s.old.sum (E.fresh s)).Wire) :=
  (E.advance s).steps.map (renameStep (E.layout s))

/-- The one-pass identity on the named register (`lem:pass-compose`):
`C_out 𝓑_new C_in (|ψ⟩ ⊗ P|0⟩) = V|ψ⟩ ⊗ |η⟩`. A copy of
`RoundState.Physical` with `E.fresh` and `E.namedSteps`. -/
structure Physical (s : RoundState) where
  prepare : Program (E.fresh s).Wire
  enter : Program (s.old.sum (E.fresh s)).Wire
  leave : Program (s.old.sum (E.fresh s)).Wire
  records : Ket (E.fresh s).Wire
  contract : ∀ ψ, run leave (execute (E.namedSteps s) (run enter
    (tensor ψ (run prepare (NativeBank.basis fun _ => false))))) =
    tensor (execute s.steps ψ) records
  enterClifford : CliffordProgram enter
  leaveClifford : CliffordProgram leave
  unprepare : Program (E.fresh s).Wire := Inverse.program prepare
  returns : run unprepare (run prepare (NativeBank.basis fun _ => false)) =
    NativeBank.basis fun _ => false := by exact Inverse.cancel _ _

private theorem unlabel {I J : Type} (e : I ≃ J) (ψ : Ket I) : relabel e.symm (relabel e ψ) = ψ := by
  funext y; apply congrArg ψ; funext i; simp [Function.comp_def]

/-- The physical identity transported to the next round's names
(`RoundState.Physical.transported`). -/
theorem Physical.transported {s : RoundState} (r : E.Physical s) (ψ : Ket s.old.Wire) :
    run (r.leave.map (Layer.rename (E.layout s).symm.toEmbedding)) (execute (E.advance s).steps
      (run (r.enter.map (Layer.rename (E.layout s).symm.toEmbedding))
        (relabel (E.layout s).symm (tensor ψ (run r.prepare (NativeBank.basis fun _ => false)))))) =
      relabel (E.layout s).symm (tensor (execute s.steps ψ) r.records) := by
  rw [rename_run]
  have eq (φ) : execute (E.advance s).steps (relabel (E.layout s).symm φ) =
      relabel (E.layout s).symm (execute (E.namedSteps s) φ) := by
    have h := rename_execute (E.layout s) (E.advance s).steps (relabel (E.layout s).symm φ)
    have cancel : relabel (E.layout s) (relabel (E.layout s).symm φ) = φ := unlabel (E.layout s).symm φ
    rw [cancel] at h
    rw [namedSteps, h, unlabel]
  rw [eq, rename_run, r.contract]

/-- One pass of `lem:pass-compose` as a `Paper.Composition.Pass`. -/
def Physical.pass {s : RoundState} (r : E.Physical s) :
    Paper.Composition.Pass s.model (E.advance s).model where
  resource := E.fresh s
  layout := (E.layout s).symm
  prep := r.prepare
  before := r.enter.map (Layer.rename (E.layout s).symm.toEmbedding)
  after := r.leave.map (Layer.rename (E.layout s).symm.toEmbedding)
  transcript := r.records
  correct := r.transported E
  unprep := r.unprepare
  restores := r.returns

/-- The exterior programs of a physical pass are Clifford
(`lem:pass-compose`(c)). Only Clifford-ness (no `T` gate) is proved here,
not the constant depth claimed in `lem:pass-compose`(c). -/
theorem Physical.pass_cliffords {s : RoundState} (r : E.Physical s) : (r.pass E).cliffords :=
  ⟨r.enterClifford.rename _, r.leaveClifford.rename _⟩

@[simp] theorem Physical.pass_prep {s : RoundState} (r : E.Physical s) :
    (r.pass E).prep = r.prepare := rfl

@[simp] theorem Physical.pass_unprep {s : RoundState} (r : E.Physical s) :
    (r.pass E).unprep = r.unprepare := rfl

@[simp] theorem Physical.pass_resource {s : RoundState} (r : E.Physical s) :
    (r.pass E).resource = E.fresh s := rfl

end Emitter

/-! ## Iterating passes -/

/-- `RoundState.build` with the per-round passes given directly: passes on
disjoint fresh registers compose, all preparations keep the same depth cap,
and the resource count is exact (`lem:pass-compose`, last paragraph;
`thm:hd-compression`). -/
theorem buildWith {x : Active} (st : ℕ → RoundState) (seed : Chain x (st 0).model)
    (hs : seed.cliffords) (P U : ℕ) (hP : seed.prepDepths.foldr max 0 ≤ P)
    (hU : seed.unprepDepths.foldr max 0 ≤ U) (n : ℕ)
    (round : ∀ i : Fin n, Paper.Composition.Pass (st i).model (st (i+1)).model)
    (cl : ∀ i, (round i).cliffords)
    (bounded : ∀ i, depth (round i).prep ≤ P) (undone : ∀ i, depth (round i).unprep ≤ U) :
    ∃ chain : Chain x (st n).model, chain.cliffords ∧ chain.prepDepths.foldr max 0 ≤ P ∧
      chain.unprepDepths.foldr max 0 ≤ U ∧
      chain.resourceWidths.sum = seed.resourceWidths.sum +
        ∑ i : Fin n, Fintype.card (round i).resource.Wire := by
  induction n with
  | zero => exact ⟨seed, hs, hP, hU, by simp⟩
  | succ n ih =>
    obtain ⟨prev, hc, hd, hu, hw⟩ := ih (fun i => round i.castSucc) (fun i => cl i.castSucc)
      (fun i => bounded i.castSucc) (fun i => undone i.castSucc)
    refine ⟨prev.snoc (round (Fin.last n)), ⟨hc, cl _⟩, ?_, ?_, ?_⟩
    · exact max_le (bounded (Fin.last n)) hd
    · exact max_le (undone (Fin.last n)) hu
    · change Fintype.card (round (Fin.last n)).resource.Wire + prev.resourceWidths.sum = _
      rw [hw, Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Fin.val_castSucc]
      omega

/-! ## Frame erasure: from branches to a tensor product -/

/-- If every transcript slice of `φ` is the ordered frame word read off `r`
applied to `amp r • target`, then the reversed controlled-Pauli corrections
erase all frames and leave `target ⊗ amp` (the frame-erasure half of
`FiniteExit.correct_slices`, for an arbitrary target). -/
theorem slices_to_tensor {A R : Type} [DecidableEq A] [DecidableEq R] [Fintype R]
    (axes : List (ExtractionClifford.Axis A R)) (φ : Ket (A ⊕ R)) (target : Ket A) (amp : Ket R)
    (branches : ∀ r, ExtractionClifford.slice φ r = ExtractionClifford.word axes r (amp r • target)) :
    run (ExtractionClifford.interactions axes.reverse) φ = tensor target amp := by
  have branch (r : R → Bool) :
      ExtractionClifford.slice (run (ExtractionClifford.interactions axes.reverse) φ) r =
        amp r • target :=
    ExtractionClifford.restore axes φ (fun r => amp r • target) branches r
  funext z
  have h := congrFun (branch (z ∘ Sum.inr)) (z ∘ Sum.inl)
  have eq : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by funext i; cases i <;> rfl
  simpa only [ExtractionClifford.slice, eq, Pi.smul_apply, smul_eq_mul, tensor,
    mul_comm (amp _)] using h

/-! ## Gadgets -/

/-- The circuit data of one pass (`lem:pass-compose`(a),(c)): the preparation
`P` on the fresh register, the input Clifford `C_in`, and the output Clifford
`C_out = pre ++ interactions axes.reverse`, whose first part `pre` holds the
retiring/spectator Hadamards and the output relabeling SWAP, and whose second
part holds the linear controlled-Pauli frame corrections, one `Axis` per frame
bit. The undo program of the preparation defaults to the inverse program. -/
structure Gadget (E : Emitter) (s : RoundState) where
  prepare : Program (E.fresh s).Wire
  enter : Program (s.old.sum (E.fresh s)).Wire
  pre : Program (s.old.sum (E.fresh s)).Wire
  axes : List (ExtractionClifford.Axis s.old.Wire (E.fresh s).Wire)
  enterClifford : CliffordProgram enter
  preClifford : CliffordProgram pre
  unprepare : Program (E.fresh s).Wire := Inverse.program prepare
  returns : run unprepare (run prepare (NativeBank.basis fun _ => false)) =
    NativeBank.basis fun _ => false := by exact Inverse.cancel _ _

namespace Gadget
variable {E : Emitter} {s : RoundState}

/-- The state before the frame corrections, on an old basis input `|x⟩`:
`pre 𝓑_new C_in (|x⟩ ⊗ P|0⟩)`. -/
def measured (g : Gadget E s) (x : s.old.Wire → Bool) : Ket (s.old.sum (E.fresh s)).Wire :=
  run g.pre (execute (E.namedSteps s) (run g.enter
    (tensor (NativeBank.basis x) (run g.prepare (NativeBank.basis fun _ => false)))))

/-- The branch identity of `lem:pass-compose`(d) on basis inputs: for every
transcript `r` of the fresh register there is a coefficient `c_r`, independent
of the old basis input `x`, such that the `r`-slice of the measured state is
the ordered frame word read off `r` applied to `c_r · V|x⟩`. (A copy of
`RoundState.BasisBranches`, target `execute s.steps`.) -/
def Branches (g : Gadget E s) : Prop :=
  ∀ r : (E.fresh s).Wire → Bool, ∃ c : ℂ, ∀ x,
    ExtractionClifford.slice (g.measured x) r =
      ExtractionClifford.word g.axes r (c • execute s.steps (NativeBank.basis x))

/-- The output Clifford `C_out`. Its frame-correction part
`interactions axes.reverse` is serial (one layer per gate of every axis), so
its depth grows with the number of axes; constant depth is not tracked. -/
def leave (g : Gadget E s) : Program (s.old.sum (E.fresh s)).Wire :=
  g.pre ++ ExtractionClifford.interactions g.axes.reverse

/-- `C_out` is Clifford (`lem:pass-compose`(c)): only the absence of `T`
gates is certified, not constant depth. -/
theorem leave_clifford (g : Gadget E s) : CliffordProgram g.leave := by
  have H : GeneralClifford.IsClifford (ExtractionClifford.interactions g.axes.reverse) :=
    ExtractionClifford.clifford _
  refine g.preClifford.append ?_
  intro l hl gt hg
  cases gt with
  | T i => exact False.elim (H l hl (.T i) hg i rfl)
  | _ => rfl

/-- On every old basis input the gadget implements `V|x⟩ ⊗ |η⟩` with the
transcript state `η r = c_r`. -/
theorem leave_basis (g : Gadget E s) (h : g.Branches) (x : s.old.Wire → Bool) :
    run g.leave (execute (E.namedSteps s) (run g.enter
      (tensor (NativeBank.basis x) (run g.prepare (NativeBank.basis fun _ => false))))) =
      tensor (execute s.steps (NativeBank.basis x)) (fun r => (h r).choose) := by
  rw [leave, run_append]
  exact slices_to_tensor g.axes (g.measured x) _ _ (fun r => (h r).choose_spec x)

/-- The physical pass of a gadget with the branch identity: linearity extends
the basis identity `leave_basis` to every input (a copy of
`PhysicalPairing.physicalOfBranches`). -/
def physical (g : Gadget E s) (h : g.Branches) : E.Physical s where
  prepare := g.prepare
  enter := g.enter
  leave := g.leave
  records := fun r => (h r).choose
  enterClifford := g.enterClifford
  leaveClifford := g.leave_clifford
  unprepare := g.unprepare
  returns := g.returns
  contract := by
    classical
    let η : Ket (E.fresh s).Wire := fun r => (h r).choose
    let init := run g.prepare (NativeBank.basis fun _ => false)
    let L := (linearRun g.leave).comp ((executeLinear (E.namedSteps s)).comp
      ((linearRun g.enter).comp (ExtractionClifford.tensorLinear (A := s.old.Wire) init)))
    let R := (ExtractionClifford.tensorLinear (A := s.old.Wire) η).comp (executeLinear s.steps)
    have left (ψ : Ket s.old.Wire) : L ψ =
        run g.leave (execute (E.namedSteps s) (run g.enter (tensor ψ init))) := by
      simp only [L, LinearMap.comp_apply, linearRun_apply, executeLinear_apply]; rfl
    have right (ψ : Ket s.old.Wire) : R ψ = tensor (execute s.steps ψ) η := by
      simp only [R, LinearMap.comp_apply, executeLinear_apply]; rfl
    have col (x : s.old.Wire → Bool) : L (NativeBank.basis x) = R (NativeBank.basis x) := by
      rw [left, right]
      exact g.leave_basis h x
    intro ψ
    rw [← left, ← right]
    have span : ψ = ∑ x, ψ x • NativeBank.basis x := by
      funext v; simp [Finset.sum_apply, NativeBank.basis, mul_ite]
    rw [span, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro x _; rw [map_smul, map_smul, col]

@[simp] theorem physical_prepare (g : Gadget E s) (h : g.Branches) :
    (g.physical h).prepare = g.prepare := rfl

@[simp] theorem physical_unprepare (g : Gadget E s) (h : g.Branches) :
    (g.physical h).unprepare = g.unprepare := rfl

@[simp] theorem physical_enter (g : Gadget E s) (h : g.Branches) :
    (g.physical h).enter = g.enter := rfl

@[simp] theorem physical_leave (g : Gadget E s) (h : g.Branches) :
    (g.physical h).leave = g.leave := rfl

/-- The pass of a gadget with the branch identity (`lem:pass-compose`). -/
def pass (g : Gadget E s) (h : g.Branches) :
    Paper.Composition.Pass s.model (E.advance s).model :=
  (g.physical h).pass E

theorem pass_cliffords (g : Gadget E s) (h : g.Branches) : (g.pass h).cliffords :=
  Emitter.Physical.pass_cliffords E (g.physical h)

@[simp] theorem pass_prep (g : Gadget E s) (h : g.Branches) : (g.pass h).prep = g.prepare := rfl

@[simp] theorem pass_unprep (g : Gadget E s) (h : g.Branches) : (g.pass h).unprep = g.unprepare := rfl

@[simp] theorem pass_resource (g : Gadget E s) (h : g.Branches) :
    (g.pass h).resource = E.fresh s := rfl

end Gadget

end

end DepthReduction.Manuscript

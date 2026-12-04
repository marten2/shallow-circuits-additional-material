module

public import DepthReduction.Manuscript.MergePassAux1

/-! # The stage invariant of the merge pass (`lem:pass-compose`(d))

Helper for `Manuscript.MergePass` (arXiv v1, counting.tex,
`lem:general-merge`, `lem:count`, `lem:pass-compose`
2–4). The stage order is `Manuscript.MergePassAux1`.

**The invariant** (`Inv s J Φ`, amplitude form as in `Manuscript.Relay`).
After the stages `0, …, J-1`, the amplitude of the state at a full word
`z` of the named register `Wl = (old ⊕ spectators) ⊕ R` factors as

`Φ x z = γ(z) · pend_J(z) · (P_J(z) · Λ_J x)(z ∘ live_J)`

where
* `Λ_J x = H_{Y_{2J}} D_{2J} ⋯ H_{Y_1} D_1 |x⟩` is the first `2J` steps of
  the old chain on the basis input `x` (`logicalAt`);
* `live_J a` (`live`) is the position of the old wire `a` after stage `J-1`:
  the output work wire `W^{(K)}(a)` of the last pair `K < J` holding `a`, the
  original wire if there is none (spectators stay in place);
* `P_J(z)` (`frameAt`) is the Pauli frame on the live wires: on a wire of
  pair `K < J` the outgoing frame `P_out(σ_K, τ_K)` of `lem:general-merge`
  read off the transcript `τ_K` of pair `K` (`recView`) and `σ_K` of pair
  `K-1` (`prevRec`), with `X` and `Z` exchanged on `Y_2` wires by the
  hand-off `H_{Y_{2K+2}}`; on a two-sided wire entering pair `J` this is the
  incoming frame `P_in(σ_J)` of pair `J`;
* `pend_J(z)` (`pend`) is the amplitude of the untouched resources: the
  prepared states `P_res|0⟩` of the pairs `K ≥ J` with their copy encoders
  `E_p` (`pairAmp`: the head of a copied wire carries the parity of all its
  copies, with the encoder's factor `(√2)^{-#copies}`), `|+⟩` on the pending
  terminal targets, and the clean scratch;
* `γ(z)` reads only the transcript wires of the pairs `< J`
  (`Processed J`: the record wires `Rec` at their positions, the copies, and
  the terminal targets written so far), and vanishes unless the copies agree
  with their heads, the label targets hold `α_0 ⊕ a_in` and the terminal
  targets hold the retired frame components (`Supp`).

**Steps** (in `Manuscript.MergePassAuxInit` and `Manuscript.MergePassAux3`):
`init_inv` (the input `|x⟩ ⊗ P|0⟩`), `inv_step` (one stage: the copy collapse
`E_p` + `H_read` (`Kernels.encode_branch`), the terminal targets
(`Kernels.label_write`), `PairData.general_merge` for pair `J` transported to
the named register, and the hand-off `H_{Y_{2J+2}}`
(`Frame.boundary_frame`)), `inv_upTo` (induction), and `final_branches` (the
final block, the output swaps, and the frame read as the ordered word of the
axes `mergeAxes`, `word_frame`).
-/

@[expose] public section

namespace DepthReduction.Manuscript.Merge

open Circuit Bank Pair PairData TerminalChain Paper.Composition

noncomputable section

/-! ## Positions and views -/

section Views

variable {c : ActiveChain} {V : Type} [Fintype V] [DecidableEq V]

/-- The position of a wire of pair `J`: its head, or `dataPos` for a measured
input. -/
def pairPosP (J : Fin (nPairs c)) (w : PairWire (pairData c J)) : Pos c := symHead (pairPos c J w)

/-- The position of a wire of pair `J` on the named register. -/
def pw (J : Fin (nPairs c)) (w : PairWire (pairData c J)) : Wl c V := wl (pairPosP J w)

/-- The head of a fresh wire of a pair on the named register. -/
def headW (w : PairRes c) : Wl c V := .inr (.inl w)

/-- A copy on the named register. -/
def copyW (u : Copy c) : Wl c V := .inr (.inr (.inl u))

/-- A terminal target on the named register. -/
def retW (x : RetT c) : Wl c V := .inr (.inr (.inr (.inl x)))

/-- A scratch wire on the named register. -/
def scrW (q : PassScratch c) : Wl c V := .inr (.inr (.inr (.inr q)))

/-- The transcript `τ_J` of pair `J`: its record wires read at their
positions. -/
def recView (J : Fin (nPairs c)) (z : Wl c V → Bool) : (pairData c J).Rec → Bool :=
  fun v => z (pw J v.1)

/-- The transcript `σ_J` of the preceding pair, as seen by pair `J` (work
wires read as `0`; no polynomial of pair `J` reads them). -/
def prevRec : (J : ℕ) → J < nPairs c → (Wl c V → Bool) → (pairData c J).Prev → Bool
  | 0, _, _ => fun e => Empty.elim e
  | J + 1, hJ, z => (pairData c J).recEval (recView ⟨J, by omega⟩ z)

variable (V) in
/-- **The live positions** after stage `J - 1`: the output work wire of the
last pair `K < J` holding `a`, the original wire if there is none. -/
def live : ℕ → c.Register ⊕ V → Wl c V
  | 0, a => .inl a
  | J + 1, .inl a => if h : J < nPairs c ∧ inPair c J a.1 = true then
      headW ⟨⟨J, h.1⟩, ⟨PairWire.work (P := pairData c J) ⟨a, h.2⟩, rfl⟩⟩
    else live J (.inl a)
  | J + 1, .inr v => live J (.inr v)

/-- The transcript wires produced by stage `J`: the record wires of pair `J`
at their positions, the copies of its wires, and the terminal targets of
pair `J - 1`. -/
def NewProc (J : Fin (nPairs c)) (w : Wl c V) : Prop :=
  (∃ v : (pairData c J).Rec, w = pw J v.1) ∨ (∃ u : Copy c, u.1.1 = J ∧ w = copyW u) ∨
    (∃ x : RetT c, x.1.1 + 1 = J.1 ∧ w = retW x)

/-- **The transcript wires** after stage `J - 1`. -/
def Processed : ℕ → Wl c V → Prop
  | 0, _ => False
  | J + 1, w => Processed J w ∨ ∃ h : J < nPairs c, NewProc ⟨J, h⟩ w

/-! ### Frames -/

/-- The `X` exponent of the frame left by pair `J` on its wire `a` after the
hand-off `H_{Y_{2J+2}}` (`X`/`Z` exchanged on `Y_2`). -/
def pairFrameX (J : Fin (nPairs c)) (z : Wl c V → Bool) (a : ActiveY c J) : Bool :=
  if ySide c J a = .y2 then (pairData c J).frameOutZ (prevRec J J.2 z) (recView J z) a
  else (pairData c J).frameOutX (prevRec J J.2 z) (recView J z) a

/-- The `Z` exponent of the frame left by pair `J` on its wire `a`. -/
def pairFrameZ (J : Fin (nPairs c)) (z : Wl c V → Bool) (a : ActiveY c J) : Bool :=
  if ySide c J a = .y2 then (pairData c J).frameOutX (prevRec J J.2 z) (recView J z) a
  else (pairData c J).frameOutZ (prevRec J J.2 z) (recView J z) a

variable (V) in
/-- **The frame on the live wires** after stage `J - 1`. -/
def frameAt : ℕ → (Wl c V → Bool) → Frame (c.Register ⊕ V)
  | 0, _ => Frame.zero
  | J + 1, z =>
    ⟨fun a => match a with
      | .inl a => if h : J < nPairs c ∧ inPair c J a.1 = true then pairFrameX ⟨J, h.1⟩ z ⟨a, h.2⟩
          else (frameAt J z).x (.inl a)
      | .inr _ => false,
     fun a => match a with
      | .inl a => if h : J < nPairs c ∧ inPair c J a.1 = true then pairFrameZ ⟨J, h.1⟩ z ⟨a, h.2⟩
          else (frameAt J z).z (.inl a)
      | .inr _ => false⟩

/-! ### Pending resources -/

/-- The prepared state of pair `K` with its copy encoders: the head of every
fresh wire carries the parity of all its copies (`copyWires`), and every
copy contributes a factor `1/√2` (`E_p = H^{⊗p} R_p H` on `|y⟩|0⟩^{p-1}` is
`2^{-(p-1)/2} [parity = y]`). -/
def pairAmp (K : Fin (nPairs c)) (z : Wl c V → Bool) : ℂ :=
  Slots.scale ^ (∑ w : (pairData c K).Res, nCopies c ⟨K, w⟩) *
    (pairData c K).prepared fun w =>
      Junction.parity ((copyWires (c := c) ⟨K, w⟩).map fun p => z (wl p))

/-- **The pending resources** before stage `J`: the encoded preparations of
the pairs `K ≥ J`, `|+⟩` on the terminal targets not yet written
(`t^{ret}_K` for `K + 1 ≥ J`), and the clean scratch. -/
def pend (J : ℕ) (z : Wl c V → Bool) : ℂ :=
  (∏ K : Fin (nPairs c), if J ≤ K.1 then pairAmp K z else 1) *
    (∏ x : RetT c, if J ≤ x.1.1 + 1 then Slots.scale else 1) *
    (if ∀ q : PassScratch c, z (scrW q) = false then 1 else 0)

/-! ### Support of the coefficient -/

/-- The copies of the wires of pair `K` agree with their heads
(`Kernels.encode_agree`). -/
def CopiesOK (K : ℕ) (z : Wl c V → Bool) : Prop :=
  ∀ u : Copy c, u.1.1.1 = K → z (copyW u) = z (headW u.1)

/-- The label targets of pair `K` hold `α_0 ⊕ a_in(σ_K)`
(`PairData.general_merge_lab`). -/
def LabOK (K : Fin (nPairs c)) (z : Wl c V → Bool) : Prop :=
  ∀ (a : ActiveY c K) (ha : ySide c K a = .y0),
    z (pw K (.lab ⟨a, ha⟩)) = xor (z (pw K (.port a))) (eval ((pairData c K).aIn a) (prevRec K K.2 z))

/-- The terminal targets of pair `K` hold the retired frame components
(`Kernels.label_write`). -/
def RetOK (K : Fin (nPairs c)) (z : Wl c V → Bool) : Prop :=
  ∀ x, z (retW ⟨K, x⟩) = eval (retFramePoly K x) ((pairData c K).recEval (recView K z))

/-- **The support conditions** after stage `J - 1`. -/
def Supp : ℕ → (Wl c V → Bool) → Prop
  | 0, _ => True
  | J + 1, z => Supp J z ∧ ∀ h : J < nPairs c, CopiesOK J z ∧ LabOK ⟨J, h⟩ z ∧
      ∀ hJ : 0 < J, RetOK ⟨J - 1, by omega⟩ z

end Views

/-! ## The invariant -/

section Invariant

variable (s : RoundState)

/-- The first `2J` steps of the old chain on a basis input: `Λ_J x`. -/
def logicalAt (J : ℕ) (x : s.old.Wire → Bool) : Ket s.old.Wire :=
  execute (s.steps.take (2 * J)) (NativeBank.basis x)

/-- The data of the stage invariant before stage `J`. -/
structure InvData (J : ℕ)
    (Φ : (s.old.Wire → Bool) → Ket (Wl s.chain s.spectators.Wire)) where
  γ : (Wl s.chain s.spectators.Wire → Bool) → ℂ
  reads : ∀ z z', (∀ w, Processed J w → z w = z' w) → γ z = γ z'
  supp : ∀ z, γ z ≠ 0 → Supp J z
  amp : ∀ x z, Φ x z = γ z * pend J z *
    (frameAt s.spectators.Wire J z).act (logicalAt s J x)
      (fun a => z (live s.spectators.Wire J a))

/-- **The stage invariant** before stage `J`. -/
def Inv (J : ℕ) (Φ : (s.old.Wire → Bool) → Ket (Wl s.chain s.spectators.Wire)) : Prop :=
  Nonempty (InvData s J Φ)

end Invariant

end

end DepthReduction.Manuscript.Merge

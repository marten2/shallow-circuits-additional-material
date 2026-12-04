module

public import DepthReduction.Manuscript.GeneralMerge
public import DepthReduction.Manuscript.MergeChain
public import DepthReduction.Manuscript.Round
public import DepthReduction.CircuitInverse

/-! # The circuit data of the merge pass (`lem:pass-compose`(a), (c))

Helper for `Manuscript.MergePass` (arXiv v1, counting.tex,
`lem:pass-compose`): the
emitter `mergeEmitter`, the preparation `P` (`prepProgram`), the input
Clifford `C_in` (`enterProg`), the first part of the output Clifford `C_out`
(`preProg`), the frame axes (`mergeAxes`) and the gadget `mergeGadget`. The
construction and its conventions are documented in the module docstring of
`Manuscript.MergePass`; the proofs about the gadget are in
`Manuscript.MergePassAuxR` (what the merged blocks read),
`Manuscript.MergePassAux1` (stage order), `Manuscript.MergePassAux2` (stage
invariant), `Manuscript.MergePassAuxInit` (initialization),
`Manuscript.MergePassAuxF` (final block, output swaps, frame axes),
`Manuscript.MergePassAuxS`, `…AuxT`, `…AuxU`, `…AuxV` (one stage:
copy collapse, `lem:general-merge` on the named register, hand-off),
`Manuscript.MergePassAux3` (stage induction) and `Manuscript.MergePass`.
-/
@[expose] public section

namespace DepthReduction.Manuscript.Merge

open Circuit Bank Pair PairData TerminalChain Paper.Composition

noncomputable section

/-! ## The emitter -/

/-- **The emitter of the merge pass**: next chain `mergeChain`, fresh register
`Res`, and the new chain's register wires placed by their names in
`c.Register ⊕ Res c`. -/
def mergeEmitter : Emitter where
  next := mergeChain
  Fresh := Res
  finFresh c := finRes c
  decFresh c := decRes c
  place _ := ⟨fun w => w.1, Subtype.val_injective⟩

@[simp] theorem mergeEmitter_next (c : ActiveChain) : mergeEmitter.next c = mergeChain c := rfl

@[simp] theorem mergeEmitter_advance_chain (s : RoundState) :
    (mergeEmitter.advance s).chain = mergeChain s.chain := rfl

/-! ## Clifford programs -/

section Clifford

variable {W : Type} [DecidableEq W]

theorem clifford_boundary [Fintype W] (cut : W → Bool) : CliffordProgram [boundary cut] := by
  intro l hl g hg
  rw [List.mem_singleton] at hl
  subst hl
  simp only [boundary, List.mem_map] at hg
  obtain ⟨w, _, rfl⟩ := hg
  rfl

theorem clifford_flatMap {ι : Type*} (l : List ι) (f : ι → Program W)
    (h : ∀ i ∈ l, CliffordProgram (f i)) : CliffordProgram (l.flatMap f) := by
  intro m hm
  obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp hm
  exact h i hi m hm

theorem clifford_bellMeasure (u v : W) (h : u ≠ v) :
    CliffordProgram (Teleport.bellMeasure u v h) := by
  intro l hl g hg
  simp only [Teleport.bellMeasure, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> simp only [List.mem_singleton] at hg <;> subst hg <;> rfl

/-- The swap of two wires as three CNOTs. -/
def swapProg (u v : W) (h : u ≠ v) : Program W :=
  serial [.cnot u v h, .cnot v u h.symm, .cnot u v h]

theorem clifford_swapProg (u v : W) (h : u ≠ v) : CliffordProgram (swapProg u v h) := by
  intro l hl g hg
  simp only [swapProg, serial, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hl
  rcases hl with rfl | rfl | rfl <;> simp only [List.mem_singleton] at hg <;> subst hg <;> rfl

end Clifford

/-! ## Positions on the named register -/

section Positions

variable {c : ActiveChain} {V : Type}

/-- The named register `old ⊕ R` of a pass on `c` with spectators `V`. -/
abbrev Wl (c : ActiveChain) (V : Type) := (c.Register ⊕ V) ⊕ Res c

/-- A position of the merged chain on the named register. -/
def wl : Pos c → Wl c V
  | .inl a => .inl (.inl a)
  | .inr r => .inr r

theorem wl_injective : Function.Injective (wl (c := c) (V := V)) := by
  rintro (a | a) (b | b) h <;> simp_all [wl]

/-- The wire named by a symbolic name (`Sym.all` and `Sym.recv` by their
head and copy). -/
def symHead : Sym c → Pos c
  | .old a => .inl a
  | .wire w => headPos w
  | .all w => headPos w
  | .recv w d => copyPos w d
  | .ret x => retPos x

/-- The position measured by the Bell measurement of the wire `a` of pair `J`
(four-case rule): the original wire, or pair `J-1`'s output `W_2^{(J-1)}(a)`
on a two-sided wire. -/
def dataPos (J : Fin (nPairs c)) (a : ActiveY c J) : Pos c := symHead (dataPosN c J J.2 a)

/-- The Bell port `B_{side a}` of the wire `a` of pair `J`. -/
def portPos (J : Fin (nPairs c)) (a : ActiveY c J) : Pos c :=
  headPos ⟨J, ⟨PairWire.port (P := pairData c J) a, rfl⟩⟩

theorem dataPos_ne_portPos (J : Fin (nPairs c)) (a : ActiveY c J) : dataPos J a ≠ portPos J a := by
  obtain ⟨j, hj⟩ := J
  cases j with
  | zero => simp [dataPos, dataPosN, symHead, portPos, headPos]
  | succ j =>
    show symHead (dataPosN c (j + 1) hj a) ≠ _
    simp only [dataPosN]
    split_ifs with ht
    · intro h
      simp only [symHead, portPos, headPos, Sum.inr.injEq, Sum.inl.injEq] at h
      have := congrArg (fun w : PairRes c => w.1.1) h
      simp at this
    · simp [symHead, portPos, headPos]

end Positions

/-! ## The preparation `P` -/

section Prep

variable (c : ActiveChain)

instance pairPWireDec (J : ℕ) : DecidableEq (pairData c J).PWire := PairData.pWireDec (pairData c J)

/-- The placement of the wires of pair `J`'s preparation (its fresh wires and
private scratch) in the fresh register of the pass. -/
def pairPlaceFun : (Σ J : Fin (nPairs c), (pairData c J).PWire) → Res c
  | ⟨J, .inl r⟩ => .inl ⟨J, r⟩
  | ⟨J, .inr x⟩ => .inr (.inr (.inr ⟨J, x⟩))

theorem pairPlaceFun_injective : Function.Injective (pairPlaceFun c) := by
  rintro ⟨J, r | x⟩ ⟨J', r' | x'⟩ h <;> simp only [pairPlaceFun, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq, Sigma.mk.inj_iff] at h
  · obtain ⟨rfl, h⟩ := h; cases h; rfl
  · obtain ⟨rfl, h⟩ := h; cases h; rfl

/-- The placement of the pair preparations. -/
def pairPlace : (Σ J : Fin (nPairs c), (pairData c J).PWire) ↪ Res c :=
  ⟨pairPlaceFun c, pairPlaceFun_injective c⟩

/-- **The pair preparations** `P_res^{(J)}` of all pairs, in parallel on
disjoint parts of `R` (`lem:pass-compose`, "preparations on disjoint parts
of `R`"). -/
def pairsProg : Program (Res c) :=
  FamilyPreparation.program (fun J : Fin (nPairs c) => (pairData c J).PWire) (pairPlace c)
    (List.finRange (nPairs c)) (List.nodup_finRange _) fun J => (pairData c J).prepProg

/-- The number of copies of a record wire besides itself. -/
abbrev nCopies (w : PairRes c) : ℕ := (receivers c w).length - 1

/-- The record wires with at least one copy (they get an encoder). -/
abbrev Copied := {w : PairRes c // 0 < nCopies c w}

variable {c}

/-- The slot of a wire of the encoder register `NativeSlots.Wire k`: `none`
for the live wire, `some i` for the `i`-th added copy. -/
def slotIdx : (k : ℕ) → NativeSlots.Wire k → Option (Fin k)
  | 0, _ => none
  | k + 1, .inl _ => some (Fin.last k)
  | k + 1, .inr v => (slotIdx k v).map Fin.castSucc

theorem slotIdx_injective : ∀ k, Function.Injective (slotIdx k)
  | 0, a, b, _ => rfl
  | k + 1, .inl (), .inl (), _ => rfl
  | k + 1, .inl (), .inr v, h => by
    simp only [slotIdx] at h
    cases hv : slotIdx k v with
    | none => rw [hv] at h; simp at h
    | some i =>
      rw [hv] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact absurd (congrArg Fin.val h) (by simp; omega)
  | k + 1, .inr v, .inl (), h => by
    simp only [slotIdx] at h
    cases hv : slotIdx k v with
    | none => rw [hv] at h; simp at h
    | some i =>
      rw [hv] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact absurd (congrArg Fin.val h) (by simp; omega)
  | k + 1, .inr v, .inr v', h => by
    simp only [slotIdx] at h
    have := Option.map_injective (Fin.castSucc_injective k) h
    rw [slotIdx_injective k this]

/-- The fresh wire carrying slot `v` of the encoder of `w`: the head for the
live wire, copy `i` for slot `i`. -/
def slotRes (w : PairRes c) (v : NativeSlots.Wire (nCopies c w)) : Res c :=
  match slotIdx _ v with
  | none => .inl w
  | some i => .inr (.inl ⟨w, i⟩)

variable (c)

/-- The placement of all encoders. -/
def encPlaceFun : (Σ w : Copied c, NativeSlots.Wire (nCopies c w.1)) → Res c :=
  fun z => slotRes z.1.1 z.2

theorem encPlaceFun_injective : Function.Injective (encPlaceFun c) := by
  rintro ⟨⟨w, hw⟩, v⟩ ⟨⟨w', hw'⟩, v'⟩ h
  simp only [encPlaceFun, slotRes] at h
  cases hv : slotIdx _ v with
  | none =>
    cases hv' : slotIdx _ v' with
    | none =>
      rw [hv, hv'] at h
      simp only [Sum.inl.injEq] at h
      subst h
      rw [← hv'] at hv
      rw [slotIdx_injective _ hv]
    | some i => rw [hv, hv'] at h; simp at h
  | some i =>
    cases hv' : slotIdx _ v' with
    | none => rw [hv, hv'] at h; simp at h
    | some i' =>
      rw [hv, hv'] at h
      simp only [Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.inj_iff] at h
      obtain ⟨rfl, h⟩ := h
      cases h
      rw [← hv'] at hv
      rw [slotIdx_injective _ hv]

/-- The placement of the encoders. -/
def encPlace : (Σ w : Copied c, NativeSlots.Wire (nCopies c w.1)) ↪ Res c :=
  ⟨encPlaceFun c, encPlaceFun_injective c⟩

/-- **The copy encoders** `E_p = H^{⊗p} R_p H` (`lem:count`, invariant (a)) on
every record wire with copies and its copies, in parallel (depth `3`). -/
def encProg : Program (Res c) :=
  FamilyPreparation.program (fun w : Copied c => NativeSlots.Wire (nCopies c w.1)) (encPlace c)
    (Finset.univ : Finset (Copied c)).toList (Finset.nodup_toList _)
    fun w => NativeSlots.encode (nCopies c w.1)

/-- The terminal targets `t^{ret}` (prepared in `|+⟩`). -/
def isRetRes : Res c → Bool
  | .inr (.inr (.inl _)) => true
  | _ => false

/-- `H` on every terminal target. -/
def retLayer : Layer (Res c) := boundary (isRetRes c)

/-- **The preparation `P`** of the pass (`lem:pass-compose`(a)): the pair
preparations, the copy encoders, and `|+⟩` on the terminal targets. -/
def prepProgram : Program (Res c) := pairsProg c ++ encProg c ++ [retLayer c]

end Prep

/-! ## The input Clifford `C_in` -/

section Enter

variable (c : ActiveChain) (V : Type) [Fintype V] [DecidableEq V]

/-- The routing Hadamards of `C_in` (four-case rule (1), (3)). -/
def cInLayer : Layer (Wl c V) := boundary fun p => match p with
  | .inl (.inl a) => cInHadamard c (.inl a)
  | .inl (.inr _) => false
  | .inr r => cInHadamard c (.inr r)

/-- The Bell measurements `𝓑` of pair `J`. -/
def bellPair (J : Fin (nPairs c)) : Program (Wl c V) :=
  (Finset.univ : Finset (ActiveY c J)).toList.flatMap fun a =>
    Teleport.bellMeasure (wl (dataPos J a)) (wl (portPos J a)) (wl_injective.ne (dataPos_ne_portPos J a))

/-- The Bell measurements of all pairs, pair by pair. -/
def bellAll : Program (Wl c V) := (List.finRange (nPairs c)).flatMap (bellPair c V)

/-- **`C_in`** (`lem:pass-compose`(c)): the routing Hadamards, then the Bell
connections `𝓑` of all pairs. -/
def enterProg : Program (Wl c V) := [cInLayer c V] ++ bellAll c V

theorem enterProg_clifford : CliffordProgram (enterProg c V) :=
  (clifford_boundary _).append (clifford_flatMap _ _ fun _ _ =>
    clifford_flatMap _ _ fun _ _ => clifford_bellMeasure _ _ _)

end Enter

/-! ## The output Clifford `C_out` -/

section Leave

variable (c : ActiveChain)

/-- The fresh wires that are cut in the merged chain (`H_read`): pair wires in
`H_read` (`readSet`), all copies, all terminal targets. -/
def isCutRes : Res c → Bool
  | .inl w => w.2.1.readSet
  | .inr (.inl _) => true
  | .inr (.inr (.inl _)) => true
  | .inr (.inr (.inr _)) => false

/-- The fresh wires receiving a Hadamard in `C_out`: cut wires read by no
merged bank (their `H_read` is not part of `ActiveChain.steps`), and the
retiring `W_2` outputs. -/
def outHadamard (r : Res c) : Bool :=
  (isCutRes c r && !(@decide ((Sum.inr r : (mergeChain c).Name) ∈ (mergeChain c).wires)
    (@Finset.decidableMem _ (mergeChain c).eqName _ _))) ||
    retiringW2 c (.inr r)

/-- The output owner: pair `J` produces the output of `a` if `a` is one of
its `Y_0` or `Y_1` wires, or a retiring `Y_2` wire (not read by bank `2J+2`). -/
def outAt (J : Fin (nPairs c)) (a : c.Register) : Option (ActiveY c J) :=
  if h : inPair c J a.1 = true then
    if ySide c J ⟨a, h⟩ = .y2 ∧ uses c (2 * J.1 + 2) a.1 = true then none else some ⟨a, h⟩
  else none

/-- The pair and pair wire producing the output of an old register wire. -/
def outOwner (a : c.Register) : Option (Σ J : Fin (nPairs c), ActiveY c J) :=
  (List.finRange (nPairs c)).findSome? fun J => (outAt c J a).map fun y => ⟨J, y⟩

/-- **The output wire `W_out(a)`** of an old register wire (`W_0`,
`W_1^{post}`, or the retiring `W_2`). -/
def outRes (a : c.Register) : Option (Res c) :=
  (outOwner c a).map fun x => .inl ⟨x.1, ⟨PairWire.work (P := pairData c x.1) x.2, rfl⟩⟩

variable (V : Type) [Fintype V] [DecidableEq V]

/-- The Hadamards of `C_out`. -/
def outLayer : Layer (Wl c V) := boundary fun p => match p with
  | .inr r => outHadamard c r
  | _ => false

/-- **The output relabeling `Y → W_out`** as physical swaps of every old
register wire with its output work wire. -/
def outSwaps : Program (Wl c V) :=
  (Finset.univ : Finset c.Register).toList.flatMap fun a =>
    (outRes c a).elim [] fun r => swapProg (.inl (.inl a)) (.inr r) (by simp)

/-- **The first part of `C_out`**: the Hadamards, then the swaps. -/
def preProg : Program (Wl c V) := [outLayer c V] ++ outSwaps c V

theorem preProg_clifford : CliffordProgram (preProg c V) := by
  refine (clifford_boundary _).append (clifford_flatMap _ _ fun a _ => ?_)
  cases outRes c a with
  | none => intro l hl; simp at hl
  | some r => exact clifford_swapProg _ _ _

/-! ### Frame axes -/

variable {c}

/-- The position holding the raw Bell bit `β` of the wire `a` of pair `J`
after the output swaps: `W_2^{(J-1)}(a)` on a two-sided wire, else the output
work wire `W_out(a)` (where the swap moved the original wire). -/
def betaRes (J : Fin (nPairs c)) (a : ActiveY c J) : Res c :=
  match dataPosN c J J.2 a with
  | .wire w => .inl w
  | _ => .inl ⟨J, ⟨PairWire.work (P := pairData c J) a, rfl⟩⟩

/-- A head wire of pair `J`. -/
def headRes (J : Fin (nPairs c)) (w : PairWire (pairData c J)) (h : w.isData = false) : Res c :=
  .inl ⟨J, ⟨w, h⟩⟩

/-- A terminal target. -/
def retRes (J : Fin (nPairs c)) (r : Ret) (a : ActiveY c J) (h : retActive c J r a = true) :
    Res c :=
  .inr (.inr (.inl ⟨J, ⟨(r, a), h⟩⟩))

/-- The `Z` axes from `c_in = α_2^{(J-1)}` on a two-sided `Y_0` wire. -/
def cInPorts : (J : ℕ) → J < nPairs c → ActiveY c J → List (Res c)
  | 0, _, _ => []
  | J + 1, hJ, a =>
    if h : isTwoSided c (J + 1) a.1.1 = true then
      [.inl ⟨⟨J, by omega⟩, ⟨PairWire.port (P := pairData c J) (prevY a h), rfl⟩⟩]
    else []

/-- **The frame axes of the output of `a`**, produced by the wire `y` of pair
`J` (table in the module docstring; `X` axes are `x = true`). -/
def axesOf (a : c.Register) (J : Fin (nPairs c)) (y : ActiveY c J) :
    List (ExtractionClifford.Axis (c.Register ⊕ V) (Res c)) :=
  let X : Res c → ExtractionClifford.Axis (c.Register ⊕ V) (Res c) := fun r => ⟨.inl a, r, true⟩
  let Z : Res c → ExtractionClifford.Axis (c.Register ⊕ V) (Res c) := fun r => ⟨.inl a, r, false⟩
  match hs : ySide c J y with
  | .y0 =>
    [X (headRes J (.lab ⟨y, hs⟩) rfl)] ++
      (betaRes J y :: cInPorts J J.2 y ++
        [retRes J .w0Z y (by simp [retActive, hs])]).map Z
  | .y1 =>
    [betaRes J y, headRes J (.pre ⟨y, hs⟩) rfl, retRes J .w1X y (by simp [retActive, hs])].map X ++
      [headRes J (.port y) rfl, retRes J .w1Z y (by simp [retActive, hs])].map Z
  | .y2 =>
    (betaRes J y :: (if h : retActive c J .w2X y = true then [retRes J .w2X y h] else [])).map X ++
      [Z (headRes J (.port y) rfl)]

variable (c)

/-- **The frame axes of `C_out`**: the axes of every old register wire with
an output. -/
def mergeAxes : List (ExtractionClifford.Axis (c.Register ⊕ V) (Res c)) :=
  (Finset.univ : Finset c.Register).toList.flatMap fun a =>
    (outOwner c a).elim [] fun x => axesOf V a x.1 x.2

end Leave

/-! ## The gadget and the pass -/

section Pass

variable (s : RoundState)

/-- **The circuit data of the merge pass** (`lem:pass-compose`(a), (c)). -/
def mergeGadget : Gadget mergeEmitter s where
  prepare := prepProgram s.chain
  enter := enterProg s.chain s.spectators.Wire
  pre := preProg s.chain s.spectators.Wire
  axes := mergeAxes s.chain s.spectators.Wire
  enterClifford := enterProg_clifford _ _
  preClifford := preProg_clifford _ _

end Pass

end

end DepthReduction.Manuscript.Merge

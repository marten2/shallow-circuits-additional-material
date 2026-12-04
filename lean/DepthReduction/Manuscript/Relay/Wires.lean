module

public import DepthReduction.Manuscript.Relay.Chain
public import DepthReduction.Manuscript.TGadget
public import DepthReduction.SpreadSource
public import DepthReduction.LinearWriteFast

/-! # Wires of the relayed seed pass (`lem:relayed`)

The physical registers of the circuit
`C_out H_{Y_m} D_m ⋯ H_{Y_1} D_1 C_in |ψ⟩|0⟩ = U|ψ⟩ ⊗ |η⟩` of `lem:relayed`
(`construction.tex`, `sec:compose`, `sec:relay`). Stages are 0-based: stage `j` is the paper's
`(C_{j+1}, T_{j+1})`, and stage `d` is the trailing Clifford `C_{d+1}` with the
write-only block.

**Registers.**
* the chain register `Y_ro ∪ Y_1 ∪ ⋯ ∪ Y_{d+1}` (`relayChain`), named
  explicitly by `ChainWire` (`chainEquiv`): native shifts `s_{j+1,i}`
  (`source j i`), label targets `t_{j+1,i}` (`write j i`), and the gadget
  vertices of columns `0–3` of every `T` site (`vertex g c rail`);
* `Aux`, everything outside the chain:
  - for every stage `j`, the `2n`-qubit Choi state of `C_{j+1}`
    (`choiIn j q`, `choiOut j q`, `Seed.Native.Register N = Fin N ⊕ Fin N`)
    with the clean work wires of its preparation
    (`Seed.Native.Spread.ChoiWork`, `Spread.prepare`, ≤ 72 layers);
  - for every `T` site `g` the input half `tIn g` of its `T`-Choi state (the
    output half is the gadget vertex `A₀`), and the column-`4` vertices
    `A₄, B₄` (`col4 g rail`): the live output and the leftover dummy
    (`lem:relayed`(d): "outside the chain registers");
  - the clean ports of the native shift parities
    (`LinearWriteFast.Ports`, `rem:fanout-parity`).

**Bell connections.** Stage `j` Bell-measures (CNOT then `H`, `sec:plan`)
the live wire `entry j q` with `choiIn j q` (for `j = 0` the live wire is the
data qubit `q`; for `j > 0` it is `A₄` of site `(j-1, q)` if `q` was rotated
in stage `j-1`, else `choiOut (j-1) q`), and, for every rotated `q`,
`choiOut j q` with `tIn (j, q)`. The records of stage `j` are `StageBit S j`:
`(q, X)` is the parity bit on the second wire, `(q, Z)` the `X`-basis bit on
the first. The native shift is `s_{j+1} = M_{j+1} b^{conn}_j + b^{T}_j`
(`stageRows`), so that `v_{j+1} = s_{j+1} + M_{j+1} f_j`.

**Layout.** `resource = chain register ⊕ Aux`, `spectators = Fin N ⊕ Aux`,
and the pass acts on `G = chain register ⊕ (Fin N ⊕ Aux)`, the wires of
`activeOf (relayChain S) (spectators S)`. Programs are written on the explicit
names `Site S = ChainWire S ⊕ Aux S` (resource) and
`Glob S = ChainWire S ⊕ (Fin N ⊕ Aux S)` (all wires) and transported by
`siteEquiv`, `globEquiv`.
-/

@[expose] public section

noncomputable section

namespace DepthReduction.Manuscript.Relay

open Circuit Bank

variable {N : ℕ} (S : Source N)

/-! ## Rotations by stage index -/

/-- The rotation of qubit `q` in stage `j` (`identity` for `j ≥ d`). -/
def rot (j : ℕ) (q : Fin N) : Seed.Rotation :=
  match S.stages[j]? with
  | some st => st.rot q
  | none => .identity

theorem rot_fin (j : Fin S.tDepth) (q : Fin N) : rot S j q = (S.stage j).rot q := by
  unfold rot
  rw [List.getElem?_eq_getElem j.isLt]
  rfl

theorem lt_of_rot {j : ℕ} {q : Fin N} (h : rot S j q ≠ .identity) : j < S.tDepth := by
  by_contra hj
  apply h
  unfold rot
  rw [List.getElem?_eq_none (show S.stages.length ≤ j by unfold Source.tDepth at hj; omega)]

theorem rot_last (q : Fin N) : rot S S.tDepth q = .identity := by
  by_contra h
  exact lt_irrefl _ (lt_of_rot S h)

/-- The qubits rotated in stage `j` (`τ_{j+1}` of them). -/
abbrev Rot (j : ℕ) := {q : Fin N // rot S j q ≠ .identity}

/-- The `T` site of a rotated qubit of stage `j`. -/
def site {j : ℕ} (q : Rot S j) : S.TSite :=
  ⟨⟨j, lt_of_rot S q.2⟩, q.1, by rw [← rot_fin]; exact q.2⟩

/-- The rotated qubit of a `T` site. -/
def siteRot (g : S.TSite) : Rot S g.1.val := ⟨g.2.1, by rw [rot_fin]; exact g.2.2⟩

/-- The rotation (`T` or `T†`) of a `T` site. -/
def siteRotation (g : S.TSite) : Seed.Rotation := (S.stage g.1).rot g.2.1

@[simp] theorem site_fst {j : ℕ} (q : Rot S j) : (site S q).1.val = j := rfl

@[simp] theorem site_snd {j : ℕ} (q : Rot S j) : (site S q).2.1 = q.1 := rfl

theorem site_injective {j : ℕ} : Function.Injective (site S (j := j)) := by
  intro a b h
  have := congrArg (fun g : S.TSite => g.2.1) h
  exact Subtype.ext this

theorem site_siteRot (g : S.TSite) : site S (siteRot S g) = g := rfl

/-! ## Native shift rows -/

/-- The Bell records of stage `j`: `.inl (q, ax)` is the connection into
`choiIn j q` (`X`: parity bit on `choiIn j q`, `Z`: `X`-basis bit on the live
wire), `.inr (q, ax)` the `T`-teleport of a rotated qubit (`X`: parity bit on
`tIn`, `Z`: `X`-basis bit on `choiOut j q`). -/
abbrev StageBit (j : ℕ) := Seed.Coord N ⊕ (Rot S j × Seed.Axis)

/-- Row `i` of the native shift `s_{j+1} = M_{j+1} b^{conn}_j + b^T_j`: the
connection bits in row `i` of the frame map of `C_{j+1}`
(`Spread.transfers`, `def:spread`), plus the `T`-teleport bit of `i` if its
qubit is rotated. -/
noncomputable def stageRows (j : Fin (S.tDepth + 1)) (i : Seed.Coord N) : List (StageBit S j) :=
  (Seed.Native.Spread.transfers (S.cliff j) i).map Sum.inl ++
    (if h : rot S j i.1 ≠ .identity then [.inr (⟨i.1, h⟩, i.2)] else [])

/-! ## Registers -/

/-- The Choi register of stage `j`: both halves of the Choi state of
`C_{j+1}` and the clean work wires of its preparation. -/
abbrev ChoiReg (j : Fin (S.tDepth + 1)) :=
  Seed.Native.Register N ⊕ Seed.Native.Spread.ChoiWork (S.cliff j) (S.cliff_ok j)

/-- The clean ports of the native shift parities of stage `j`. -/
abbrev RowPorts (j : Fin (S.tDepth + 1)) := LinearWriteFast.Ports (stageRows S j)

/-- All wires outside the chain register: Choi registers, `T`-Choi inputs,
column-`4` vertices, parity ports. -/
abbrev Aux :=
  (Σ j : Fin (S.tDepth + 1), ChoiReg S j) ⊕ S.TSite ⊕ (S.TSite × Bool) ⊕
    (Σ j : Fin (S.tDepth + 1), RowPorts S j)

/-! Instances (the default `synthInstance.maxSize` is too small for these sums). -/

set_option synthInstance.maxSize 1024 in
instance instDecEqChainWire : DecidableEq (ChainWire S) := inferInstance

set_option synthInstance.maxSize 1024 in
instance instDecEqAux : DecidableEq (Aux S) := inferInstance

set_option synthInstance.maxSize 1024 in
noncomputable instance instFintypeChainWire : Fintype (ChainWire S) := inferInstance

set_option synthInstance.maxSize 1024 in
noncomputable instance instFintypeAux : Fintype (Aux S) := inferInstance

/-- The fresh register of the pass: the chain register and `Aux`. -/
noncomputable def resource : Paper.Composition.Register :=
  ⟨(Paper.Composition.terminalRegister (relayChain S)).Wire ⊕ Aux S, inferInstance, inferInstance⟩

/-- The spectators retained next to the chain: the data wires (which end in
`U|ψ⟩`) and `Aux`. -/
noncomputable def spectators : Paper.Composition.Register :=
  ⟨Fin N ⊕ Aux S, inferInstance, inferInstance⟩

/-- The wires of `activeOf (relayChain S) (spectators S)`. -/
abbrev G := ((Paper.Composition.terminalRegister (relayChain S)).sum (spectators S)).Wire

/-- The layout of the pass: data and resource side by side. -/
def layout : Fin N ⊕ (resource S).Wire ≃ G S :=
  (Equiv.sumAssoc _ _ _).symm.trans
    (((Equiv.sumComm _ _).sumCongr (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _))

/-- Explicit names of the resource wires. -/
abbrev Site := ChainWire S ⊕ Aux S

/-- Explicit names of all wires. -/
abbrev Glob := ChainWire S ⊕ (Fin N ⊕ Aux S)

instance : DecidableEq (Site S) := inferInstance
instance : DecidableEq (Glob S) := inferInstance
noncomputable instance : Fintype (Site S) := inferInstance
noncomputable instance : Fintype (Glob S) := inferInstance

noncomputable def siteEquiv : Site S ≃ (resource S).Wire :=
  (chainEquiv S).sumCongr (Equiv.refl _)

noncomputable def globEquiv : Glob S ≃ G S :=
  (chainEquiv S).sumCongr (Equiv.refl _)

/-- Data and resource names side by side. -/
def dataSite : Fin N ⊕ Site S ≃ Glob S :=
  (Equiv.sumAssoc _ _ _).symm.trans
    (((Equiv.sumComm _ _).sumCongr (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _))

theorem layout_dataSite :
    (layout S) ∘ Sum.map id (siteEquiv S) = (globEquiv S) ∘ (dataSite S) := by
  funext x
  rcases x with q | c | a <;> rfl

/-- The resource names inside all names. -/
def siteToGlob : Site S ↪ Glob S where
  toFun := Sum.elim Sum.inl (fun a => .inr (.inr a))
  inj' := by
    rintro (a | a) (b | b) h <;> simp_all

/-! ## Named wires -/

section Names

/-- `s_{j+1,i}`. -/
def sSource (j : Fin (S.tDepth + 1)) (i : Seed.Coord N) : Site S := .inl (.inl (j, i))
/-- `t_{j+1,i}`. -/
def sWrite (j : Fin (S.tDepth + 1)) (i : Seed.Coord N) : Site S := .inl (.inr (.inl (j, i)))
/-- Gadget vertex of column `c < 4` and rail `r` (`false = A`) of site `g`. -/
def sVertex (g : S.TSite) (c : Fin 4) (r : Bool) : Site S := .inl (.inr (.inr (g, c, r)))
/-- A wire of the Choi register of stage `j`. -/
def sChoi (j : Fin (S.tDepth + 1)) (w : ChoiReg S j) : Site S := .inr (.inl ⟨j, w⟩)
/-- The input half of the Choi state of `C_{j+1}` (Bell-measured). -/
def sChoiIn (j : Fin (S.tDepth + 1)) (q : Fin N) : Site S := sChoi S j (.inl (.inl q))
/-- The output half of the Choi state of `C_{j+1}`. -/
def sChoiOut (j : Fin (S.tDepth + 1)) (q : Fin N) : Site S := sChoi S j (.inl (.inr q))
/-- The input half of the `T`-Choi state of site `g`. -/
def sTIn (g : S.TSite) : Site S := .inr (.inr (.inl g))
/-- Column `4` of site `g`: `A₄` (live output) for `false`, `B₄` (dummy) for `true`. -/
def sCol4 (g : S.TSite) (r : Bool) : Site S := .inr (.inr (.inr (.inl (g, r))))
/-- A parity port of stage `j`. -/
def sPort (j : Fin (S.tDepth + 1)) (e : RowPorts S j) : Site S := .inr (.inr (.inr (.inr ⟨j, e⟩)))

/-- The data wire `q` (input `ψ`, output `U ψ`). -/
def gData (q : Fin N) : Glob S := .inr (.inl q)

abbrev gSource (j : Fin (S.tDepth + 1)) (i : Seed.Coord N) : Glob S := siteToGlob S (sSource S j i)
abbrev gWrite (j : Fin (S.tDepth + 1)) (i : Seed.Coord N) : Glob S := siteToGlob S (sWrite S j i)
abbrev gVertex (g : S.TSite) (c : Fin 4) (r : Bool) : Glob S := siteToGlob S (sVertex S g c r)
abbrev gChoi (j : Fin (S.tDepth + 1)) (w : ChoiReg S j) : Glob S := siteToGlob S (sChoi S j w)
abbrev gChoiIn (j : Fin (S.tDepth + 1)) (q : Fin N) : Glob S := siteToGlob S (sChoiIn S j q)
abbrev gChoiOut (j : Fin (S.tDepth + 1)) (q : Fin N) : Glob S := siteToGlob S (sChoiOut S j q)
abbrev gTIn (g : S.TSite) : Glob S := siteToGlob S (sTIn S g)
abbrev gCol4 (g : S.TSite) (r : Bool) : Glob S := siteToGlob S (sCol4 S g r)
abbrev gPort (j : Fin (S.tDepth + 1)) (e : RowPorts S j) : Glob S := siteToGlob S (sPort S j e)

/-- The live wire of qubit `q` entering stage `j`: the data wire for `j = 0`;
for `j > 0`, `A₄` of site `(j-1, q)` if `q` is rotated in stage `j-1`, else
`choiOut (j-1) q`. -/
def entry (j : Fin (S.tDepth + 1)) (q : Fin N) : Glob S :=
  if h0 : j.val = 0 then gData S q
  else if hr : rot S (j.val - 1) q ≠ .identity then gCol4 S (site S ⟨q, hr⟩) false
  else gChoiOut S ⟨j.val - 1, by omega⟩ q

theorem entry_zero (q : Fin N) : entry S 0 q = gData S q := by simp [entry]

end Names

/-! ## The gadget vertices -/

/-- Rail `A ↦ false`, `B ↦ true`. -/
def railBit : RailSwap.Rail → Bool
  | .A => false
  | .B => true

theorem railBit_injective : Function.Injective railBit := by
  rintro (_ | _) (_ | _) h <;> first | rfl | exact absurd h (by decide)

/-- The five-column gadget of site `g` (`sec:hdh`): columns `0–3` are chain
vertices (`A₀` is the output half of the `T`-Choi state, `B₀` the dummy
`|0⟩`), column `4` is `col4`. -/
def sV (g : S.TSite) : Fin 5 × RailSwap.Rail ↪ Site S where
  toFun p := if h : p.1.val < 4 then sVertex S g ⟨p.1.val, h⟩ (railBit p.2) else sCol4 S g (railBit p.2)
  inj' := by
    rintro ⟨k, J⟩ ⟨k', J'⟩ h
    simp only at h
    split_ifs at h with h1 h2 h2
    · simp only [sVertex, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, true_and] at h
      obtain ⟨hk, hJ⟩ := h
      exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val hk)) (railBit_injective hJ)
    · simp [sVertex, sCol4] at h
    · simp [sVertex, sCol4] at h
    · simp only [sCol4, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and] at h
      have := k.isLt; have := k'.isLt
      have hk : k = k' := Fin.ext (by omega)
      rw [hk, railBit_injective h]

/-- The gadget vertices on all names. -/
def vG (g : S.TSite) : Fin 5 × RailSwap.Rail ↪ Glob S := (sV S g).trans (siteToGlob S)

/-- The wires of the `T`-Choi state and gadget of site `g`: `none` is `tIn g`. -/
def sGadget (g : S.TSite) : Option (Fin 5 × RailSwap.Rail) ↪ Site S where
  toFun := fun o => match o with
    | none => sTIn S g
    | some p => sV S g p
  inj' := by
    rintro (_ | p) (_ | p') h
    · rfl
    · simp only [sV, Function.Embedding.coeFn_mk] at h
      split_ifs at h <;> simp [sTIn, sVertex, sCol4] at h
    · simp only [sV, Function.Embedding.coeFn_mk] at h
      split_ifs at h <;> simp [sTIn, sVertex, sCol4] at h
    · exact congrArg some ((sV S g).injective h)

end DepthReduction.Manuscript.Relay

end

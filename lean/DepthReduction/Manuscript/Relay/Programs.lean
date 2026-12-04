module

public import DepthReduction.Manuscript.Relay.Gadget
public import DepthReduction.Manuscript.Teleport

/-! # The exterior programs of the relayed seed pass (`lem:relayed` (f), (g))

The native circuits around the chain `H_{Y_m} D_m ⋯ H_{Y_1} D_1` of
`lem:relayed` (`construction.tex`, `sec:compose`, `sec:relay`). All are written on the explicit names
(`Site S` for the resource, `Glob S` for all wires) and transported to the
pass registers.

**`C_in` = `prep` then `before`.** The paper's `C_in` combines the parallel gate
teleportation `V_tel`, the native shift parities and the fixed gadget
preparations. `Pass.prep` may only act on the fresh resource, so `C_in` is
split:
* `prep` (fresh wires only, one parallel family, depth `≤ 72`):
  - the Choi state of every `C_{j+1}` (`Spread.prepare`, clean,
    `GeneralClifford.depthBound = 72` layers);
  - for every `T` site the `T`-Choi state on `(tIn, A₀)` (`H`, `CNOT`, `T`,
    and `S³` for `T† = T^7`), followed by the record-independent part of the
    gadget: `H` on columns `1–4`, `S†` (resp. `S`) on `B₂`, and the straight
    edges `(-1)^{Q₀}` as `CZ` gates (`gadgetPrep`; `B₀` stays `|0⟩`);
  - `H` on every label target `t_{j,i}` (`|+⟩`, `sec:relay`).
  Native shift wires and parity ports stay `|0⟩`.
* `before` (depth `2 + 5 = 7`, Clifford): all Bell connections at once
  (`Teleport.bellMeasure`: CNOT then `H`; column `4` carries only fixed edges,
  so the connections out of `A₄` "can also be made at the start",
  `sec:compose`), then all native shift parities
  `s_{j+1} = M_{j+1} b^{conn}_j + b^T_j` with constant-depth fanout
  (`LinearWriteFast.compileRows`, `rem:fanout-parity`).

**`C_out` = `after`** (depth `3 + 1 + 3 = 7`, Clifford): on every qubit, `CZ`
from `t_{d+1,(q,Z)}` and `CNOT` from `t_{d+1,(q,X)}` onto the output half of
the last Choi state (removing the final frame `v_{d+1}`), then a `SWAP` of
that wire with the data wire `q` (the relabeling `(·)_{Y → W_out}` that
`lem:pass-compose` allows).

**Results.** `prep_depth`, `before_depth`, `after_depth`, `before_clifford`,
`after_clifford` (`lem:relayed`(g)), and `width` (`lem:relayed`(f)):
`|resource| ≤ (d+1)(344 n² + 2nℓ + 160 n)`.

The per-stage pieces `bellStage j`, `rowsStage j` (`beforeStage j`) are the
members of the `before` families; `Relay/Stage.lean` runs them stage by stage.
-/

@[expose] public section

noncomputable section

namespace DepthReduction.Manuscript.Relay

open Circuit Bank
open DepthReduction.Manuscript.RailSwap DepthReduction.Manuscript.TGadget

/-! ## The gadget preparation -/

section GadgetPrep

/-- The wires of one `T` site: `none` is `tIn`, `some (k, J)` the gadget vertex. -/
abbrev GW := Option (Fin 5 × Rail)

/-- The gadget vertices inside `GW`. -/
def gv : Fin 5 × Rail ↪ GW := ⟨some, Option.some_injective _⟩

/-- The `T`-Choi state `(I ⊗ σ)|Φ⁺⟩` on `(tIn, A₀)`: `H`, `CNOT`, `T`, and
`S³` after it for `T† = T^7`. -/
def tChoiProg (σ : Seed.Rotation) : Program GW :=
  serial [Gate.H none, Gate.cnot none (some (0, .A)) (by simp), Gate.T (some (0, .A))] ++
    (if σ = .invT then sDagger (some (0, .A)) else [])

/-- The straight-rail phase `(-1)^{Q₀}`: one `CZ` per straight edge
`(A_k, A_{k+1})`, `(B_k, B_{k+1})`, `k = 0..3`. -/
def q0Prog : Program GW :=
  (List.finRange 4).flatMap fun k => [Rail.A, Rail.B].flatMap fun J =>
    czLayers (some (k.castSucc, J)) (some (k.succ, J)) (by
      intro h
      have := congrArg (fun p : Fin 5 × Rail => p.1.val) (Option.some.inj h)
      simp at this)

/-- The record-independent part of the `T` site: the `T`-Choi state, then
`H_{cols 1–4}`, `S^∓` on `B₂` and `(-1)^{Q₀}` (`sec:compose`, "fold them into
the initial preparation"). -/
def gadgetPrep (σ : Seed.Rotation) : Program GW :=
  tChoiProg σ ++ hLayer (colWires gv [1, 2, 3, 4]) ++ b2Prog σ (some (2, .B)) ++ q0Prog

theorem gadgetPrep_depth (σ : Seed.Rotation) : depth (gadgetPrep σ) ≤ 32 := by
  have hq : depth q0Prog = 24 := by
    simp [q0Prog, depth, List.length_flatMap]
    rfl
  cases σ <;> simp [gadgetPrep, tChoiProg, b2Prog, depth, serial, sDagger, hLayer] at hq ⊢ <;> omega

end GadgetPrep

/-! ## Clifford programs -/

section CliffordHelpers

theorem tWire_rename {A B : Type} [DecidableEq A] [DecidableEq B] (e : A ↪ B) {g : Gate A}
    (h : FlagEncoding.tWire g = none) : FlagEncoding.tWire (g.rename e) = none := by
  cases g <;> simp_all [FlagEncoding.tWire, Gate.rename]

theorem clifford_parallel {A B : Type} [DecidableEq A] [DecidableEq B] {p : Program A}
    {q : Program B} (hp : Paper.Composition.CliffordProgram p) (hq : Paper.Composition.CliffordProgram q) :
    Paper.Composition.CliffordProgram (parallel p q) := by
  have layer : ∀ (l : Layer A) (m : Layer B), (∀ g ∈ l.gates, FlagEncoding.tWire g = none) →
      (∀ g ∈ m.gates, FlagEncoding.tWire g = none) →
      ∀ g ∈ (parallelLayer l m).gates, FlagEncoding.tWire g = none := by
    intro l m hl hm g hg
    simp only [parallelLayer, Layer.rename, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
    · exact tWire_rename _ (hl g hg)
    · exact tWire_rename _ (hm g hg)
  have hidle : ∀ {C : Type} [DecidableEq C], ∀ g ∈ (idle : Layer C).gates, FlagEncoding.tWire g = none := by
    intro C _ g hg; simp [idle] at hg
  induction p generalizing q with
  | nil =>
    intro l hl
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
    exact layer _ _ hidle (hq m hm)
  | cons l ps ih =>
    cases q with
    | nil =>
      intro l' hl'
      rcases List.mem_cons.mp hl' with rfl | hl'
      · exact layer _ _ (hp l (by simp)) hidle
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl'
        exact layer _ _ (hp m (by simp [hm])) hidle
    | cons m qs =>
      intro l' hl'
      rcases List.mem_cons.mp hl' with rfl | hl'
      · exact layer _ _ (hp l (by simp)) (hq m (by simp))
      · exact ih (fun l h => hp l (by simp [h])) (fun l h => hq l (by simp [h])) l' hl'

theorem clifford_family {I : Type} (Wf : I → Type) [∀ i, DecidableEq (Wf i)] {B : Type}
    [DecidableEq B] (place : ((i : I) × Wf i) ↪ B) (is : List I) (nd : is.Nodup)
    (p : (i : I) → Program (Wf i)) (h : ∀ i, Paper.Composition.CliffordProgram (p i)) :
    Paper.Composition.CliffordProgram (FamilyPreparation.program Wf place is nd p) := by
  have hr : ∀ js : List I, Paper.Composition.CliffordProgram (FamilyPreparation.runTogether Wf p js) := by
    intro js
    induction js with
    | nil => intro l hl; simp [FamilyPreparation.runTogether] at hl
    | cons i js ih => exact clifford_parallel (h i) ih
  unfold FamilyPreparation.program
  exact Paper.Composition.CliffordProgram.rename (clifford_parallel (hr is) (fun l hl => by simp at hl)) _

theorem clifford_placed {A B : Type} [DecidableEq A] [DecidableEq B] (e : A ↪ B) {p : Program A}
    (h : Paper.Composition.CliffordProgram p) : Paper.Composition.CliffordProgram (Seed.Native.Spatial.placed e p) := by
  unfold Seed.Native.Spatial.placed
  exact Paper.Composition.CliffordProgram.rename (clifford_parallel h (fun l hl => by simp at hl)) _

theorem clifford_reflection {A : Type} [DecidableEq A] {p : Program A} (h : Pairing.PreparationUndo.reflectionProgram p) :
    Paper.Composition.CliffordProgram p := by
  intro l hl g hg
  have := h l hl g hg
  cases g <;> simp_all [FlagEncoding.tWire, Pairing.PreparationUndo.Reflection]

end CliffordHelpers

variable {N : ℕ} (S : Source N)

/-! ## `prep` -/

section Prep

/-- The members of the preparation family: Choi states, `T` sites, label targets. -/
abbrev PrepJob := Fin (S.tDepth + 1) ⊕ S.TSite ⊕ (Fin (S.tDepth + 1) × Seed.Coord N)

/-- The wires of a preparation member. -/
def PrepW : PrepJob S → Type
  | .inl j => ChoiReg S j
  | .inr (.inl _) => GW
  | .inr (.inr _) => Unit

instance instDecEqPrepW : ∀ i, DecidableEq (PrepW S i)
  | .inl j => inferInstanceAs (DecidableEq (ChoiReg S j))
  | .inr (.inl _) => inferInstanceAs (DecidableEq GW)
  | .inr (.inr _) => inferInstanceAs (DecidableEq Unit)

/-- The member programs. -/
def prepMember : (i : PrepJob S) → Program (PrepW S i)
  | .inl j => Seed.Native.Spread.prepare (S.cliff j) (S.cliff_ok j)
  | .inr (.inl g) => gadgetPrep (siteRotation S g)
  | .inr (.inr _) => [⟨[Gate.H ()], by simp⟩]

/-- Placement of the members on the resource names. -/
def prepPlaceFun : (Σ i : PrepJob S, PrepW S i) → Site S
  | ⟨.inl j, w⟩ => sChoi S j w
  | ⟨.inr (.inl g), w⟩ => sGadget S g w
  | ⟨.inr (.inr (j, i)), _⟩ => sWrite S j i

theorem sGadget_site {g g' : S.TSite} {w w' : Option (Fin 5 × Rail)}
    (h : sGadget S g w = sGadget S g' w') : g = g' := by
  rcases w with _ | ⟨k, J⟩ <;> rcases w' with _ | ⟨k', J'⟩ <;>
    simp only [sGadget, sV, sTIn, sVertex, sCol4, Function.Embedding.coeFn_mk] at h <;>
    (try split_ifs at h) <;> simp_all

theorem prepPlaceFun_injective : Function.Injective (prepPlaceFun S) := by
  rintro ⟨j | g | ⟨j, i⟩, w⟩ ⟨j' | g' | ⟨j', i'⟩, w'⟩ h
  · simp only [prepPlaceFun, sChoi, Sum.inr.injEq, Sum.inl.injEq] at h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp h
    cases eq_of_heq h; rfl
  · change Option (Fin 5 × Rail) at w'
    rcases w' with _ | ⟨k, J⟩ <;> simp only [prepPlaceFun, sGadget, sV, sChoi, sTIn, sVertex, sCol4] at h
    · simp at h
    · simp at h; split_ifs at h <;> simp at h
  · simp [prepPlaceFun, sChoi, sWrite] at h
  · change Option (Fin 5 × Rail) at w
    rcases w with _ | ⟨k, J⟩ <;> simp only [prepPlaceFun, sGadget, sV, sChoi, sTIn, sVertex, sCol4] at h
    · simp at h
    · simp at h; split_ifs at h <;> simp at h
  · change Option (Fin 5 × Rail) at w w'
    have h' : sGadget S g w = sGadget S g' w' := h
    obtain rfl := sGadget_site S h'
    obtain rfl := (sGadget S g).injective h'
    rfl
  · change Option (Fin 5 × Rail) at w
    rcases w with _ | ⟨k, J⟩ <;> simp only [prepPlaceFun, sGadget, sV, sWrite, sTIn, sVertex, sCol4] at h
    · simp at h
    · simp at h; split_ifs at h <;> simp at h
  · simp [prepPlaceFun, sChoi, sWrite] at h
  · change Option (Fin 5 × Rail) at w'
    rcases w' with _ | ⟨k, J⟩ <;> simp only [prepPlaceFun, sGadget, sV, sWrite, sTIn, sVertex, sCol4] at h
    · simp at h
    · simp at h; split_ifs at h <;> simp at h
  · simp only [prepPlaceFun, sWrite, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl

def prepPlace : (Σ i : PrepJob S, PrepW S i) ↪ Site S :=
  ⟨prepPlaceFun S, prepPlaceFun_injective S⟩

/-- `prep` on the resource names. -/
def prepSite : Program (Site S) :=
  FamilyPreparation.program (PrepW S) (prepPlace S) Finset.univ.toList (Finset.nodup_toList _)
    (prepMember S)

/-- The preparation of the pass (`C_in` restricted to the fresh wires). -/
def prep : Program (resource S).Wire := (prepSite S).map (Layer.rename (siteEquiv S).toEmbedding)

/-- The depth bound of `prep`: that of the Clifford Choi preparations. -/
def prepBound : ℕ := GeneralClifford.depthBound

theorem prepBound_eq : prepBound = 72 := rfl

theorem prepMember_depth (i : PrepJob S) : depth (prepMember S i) ≤ prepBound := by
  rcases i with j | g | ⟨j, i⟩
  · exact (Seed.Native.Spread.preparation_cost (S.cliff j) (S.cliff_ok j)).1
  · exact (gadgetPrep_depth _).trans (by rw [prepBound_eq]; omega)
  · simp [prepMember, depth, prepBound_eq]

/-- `lem:relayed`(g): `C_in`'s preparation has constant depth (`≤ 72`). -/
theorem prep_depth : depth (prep S) ≤ prepBound := by
  unfold prep
  rw [show depth ((prepSite S).map (Layer.rename (siteEquiv S).toEmbedding)) =
    depth (prepSite S) from List.length_map ..]
  exact FamilyPreparation.program_depth _ _ _ _ _ _ fun i _ => prepMember_depth S i

end Prep

/-! ## `before`: Bell connections and native shift parities -/

section Before

/-- The Bell connections of stage `j`: `.inl q` connects `entry j q` with
`choiIn j q`; `.inr q` (rotated) connects `choiOut j q` with `tIn (j, q)`. -/
abbrev BellPair (j : Fin (S.tDepth + 1)) := Fin N ⊕ Rot S j

abbrev BellJob := Σ j : Fin (S.tDepth + 1), BellPair S j

/-- The record of side `b` of a Bell connection: `false` the first wire
(`X`-basis bit, a `Z` frame bit), `true` the second (parity, an `X` frame bit). -/
def pairBit {j : Fin (S.tDepth + 1)} : BellPair S j → Bool → StageBit S j
  | .inl q, b => .inl (q, if b then .X else .Z)
  | .inr q, b => .inr (q, if b then .X else .Z)

/-- The wire holding a Bell record of stage `j`. -/
def bitWire (j : Fin (S.tDepth + 1)) : StageBit S j → Glob S
  | .inl (q, .X) => gChoiIn S j q
  | .inl (q, .Z) => entry S j q
  | .inr (q, .X) => gTIn S (site S q)
  | .inr (q, .Z) => gChoiOut S j q.1

theorem bitWire_injective :
    Function.Injective (fun b : (Σ j : Fin (S.tDepth + 1), StageBit S j) => bitWire S b.1 b.2) := by
  rintro ⟨j, ⟨q, _ | _⟩ | ⟨q, _ | _⟩⟩ ⟨j', ⟨q', _ | _⟩ | ⟨q', _ | _⟩⟩ h <;>
    simp only [bitWire, entry, gChoiIn, gChoiOut, gTIn, gCol4, gData, sChoiIn, sChoiOut, sChoi,
      sTIn, sCol4, siteToGlob, Function.Embedding.coeFn_mk, Sum.elim_inr] at h <;>
    (try split_ifs at h) <;> (try split_ifs at h) <;>
    simp only [reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.inj_iff] at h
  · obtain ⟨rfl, h⟩ := h; simp at h; subst h; rfl
  · obtain ⟨rfl, h⟩ := h; simp at h
  · obtain ⟨rfl, h⟩ := h; simp at h
  · obtain ⟨rfl, h⟩ := h; simp at h
  · rename_i h1 h2; subst h; obtain rfl : j = j' := Fin.ext (by omega); rfl
  · rename_i h1 h2 h3 h4
    have e := congrArg (fun p => p.1.1.val) h
    simp only [site_fst] at e
    obtain rfl : j = j' := Fin.ext (by omega)
    have e2 := congrArg (fun p => p.1.2.1) h
    simp only [site_snd] at e2
    subst e2; rfl
  · obtain ⟨h1, h2⟩ := h
    have e := congrArg Fin.val h1
    simp only at e
    rename_i a1 a2 a3 a4
    obtain rfl : j = j' := Fin.ext (by omega)
    simp at h2; subst h2; rfl
  · rename_i a1 a2
    obtain ⟨rfl, h⟩ := h
    simp at h
    exact absurd (h ▸ q'.2) a2
  · have e := congrArg (fun g => g.1.val) h
    simp only [site_fst] at e
    obtain rfl : j = j' := Fin.ext e
    obtain rfl := site_injective S h
    rfl
  · obtain ⟨rfl, h⟩ := h; simp at h
  · rename_i a1 a2
    obtain ⟨rfl, h⟩ := h
    simp at h
    exact absurd (h ▸ q.2) a2
  · obtain ⟨rfl, h⟩ := h; simp at h; obtain rfl := Subtype.ext h; rfl

/-- All Bell record wires are distinct. -/
def bitPlace : (Σ j : Fin (S.tDepth + 1), StageBit S j) ↪ Glob S :=
  ⟨fun b => bitWire S b.1 b.2, bitWire_injective S⟩

theorem bitWire_ne_source (j : Fin (S.tDepth + 1)) (b : StageBit S j) (k : Fin (S.tDepth + 1))
    (i : Seed.Coord N) : bitWire S j b ≠ gSource S k i := by
  rcases b with ⟨q, _ | _⟩ | ⟨q, _ | _⟩ <;>
    simp only [bitWire, entry, gChoiIn, gChoiOut, gTIn, gCol4, gData, gSource, sSource, sChoiIn,
      sChoiOut, sChoi, sTIn, sCol4, siteToGlob, Function.Embedding.coeFn_mk, Sum.elim_inr,
      Sum.elim_inl] <;> (try split_ifs) <;> simp

theorem bitWire_ne_port (j : Fin (S.tDepth + 1)) (b : StageBit S j) (k : Fin (S.tDepth + 1))
    (e : RowPorts S k) : bitWire S j b ≠ gPort S k e := by
  rcases b with ⟨q, _ | _⟩ | ⟨q, _ | _⟩ <;>
    simp only [bitWire, entry, gChoiIn, gChoiOut, gTIn, gCol4, gData, gPort, sPort, sChoiIn,
      sChoiOut, sChoi, sTIn, sCol4, siteToGlob, Function.Embedding.coeFn_mk, Sum.elim_inr] <;>
    (try split_ifs) <;> simp

theorem pairBit_injective {j : Fin (S.tDepth + 1)} :
    Function.Injective (fun pb : BellPair S j × Bool => pairBit S pb.1 pb.2) := by
  rintro ⟨q | q, b⟩ ⟨q' | q', b'⟩ h <;> cases b <;> cases b' <;> simp_all [pairBit]

/-- Placement of the Bell connections. -/
def bellPlace : (Σ _ : BellJob S, Bool) ↪ Glob S :=
  ⟨fun p => bitPlace S ⟨p.1.1, pairBit S p.1.2 p.2⟩, by
    rintro ⟨⟨j, p⟩, b⟩ ⟨⟨j', p'⟩, b'⟩ h
    have h' := (bitPlace S).injective h
    simp only [Sigma.mk.injEq] at h'
    obtain ⟨rfl, h''⟩ := h'
    have := pairBit_injective S (j := j) (a₁ := (p, b)) (a₂ := (p', b')) (eq_of_heq h'')
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rfl⟩

/-- The coherent Bell measurement on two wires (CNOT `false → true`, `H` on `false`). -/
def bellProg : Program Bool := Teleport.bellMeasure false true (by decide)

/-- All Bell connections of all stages, in parallel (depth `2`). -/
def bellAll : Program (Glob S) :=
  FamilyPreparation.program (fun _ : BellJob S => Bool) (bellPlace S) Finset.univ.toList
    (Finset.nodup_toList _) (fun _ => bellProg)

/-- The Bell connections of stage `j`. -/
def bellStage (j : Fin (S.tDepth + 1)) : Program (Glob S) :=
  FamilyPreparation.program (fun _ : BellPair S j => Bool)
    ⟨fun p => bitPlace S ⟨j, pairBit S p.1 p.2⟩, by
      rintro ⟨p, b⟩ ⟨p', b'⟩ h
      have h' := (bitPlace S).injective h
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h'
      have := pairBit_injective S (j := j) (a₁ := (p, b)) (a₂ := (p', b')) h'
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      rfl⟩
    Finset.univ.toList (Finset.nodup_toList _) (fun _ => bellProg)

/-- The wires of the parity program of stage `j`: its Bell records, the
native shift wires `s_{j+1}` and its ports. -/
abbrev RowsW (j : Fin (S.tDepth + 1)) := (StageBit S j ⊕ Seed.Coord N) ⊕ RowPorts S j

def rowsPlaceFun : (Σ j, RowsW S j) → Glob S
  | ⟨j, .inl (.inl b)⟩ => bitPlace S ⟨j, b⟩
  | ⟨j, .inl (.inr i)⟩ => gSource S j i
  | ⟨j, .inr e⟩ => gPort S j e

theorem rowsPlaceFun_injective : Function.Injective (rowsPlaceFun S) := by
  rintro ⟨j, (b | i) | e⟩ ⟨j', (b' | i') | e'⟩ h <;> simp only [rowsPlaceFun] at h
  · have := (bitPlace S).injective h
    simp only [Sigma.mk.inj_iff] at this
    obtain ⟨rfl, h⟩ := this
    cases eq_of_heq h; rfl
  · exact absurd h (bitWire_ne_source S _ _ _ _)
  · exact absurd h (bitWire_ne_port S _ _ _ _)
  · exact absurd h.symm (bitWire_ne_source S _ _ _ _)
  · simp [gSource, sSource, siteToGlob] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  · simp [gSource, sSource, gPort, sPort, siteToGlob] at h
  · exact absurd h.symm (bitWire_ne_port S _ _ _ _)
  · simp [gSource, sSource, gPort, sPort, siteToGlob] at h
  · simp [gPort, sPort, siteToGlob] at h
    obtain ⟨rfl, h⟩ := h
    cases eq_of_heq h; rfl

def rowsPlace : (Σ j, RowsW S j) ↪ Glob S := ⟨rowsPlaceFun S, rowsPlaceFun_injective S⟩

/-- The native shift parities of all stages, in parallel (depth `5`). -/
def rowsAll : Program (Glob S) :=
  FamilyPreparation.program (RowsW S) (rowsPlace S) Finset.univ.toList (Finset.nodup_toList _)
    (fun j => LinearWriteFast.compileRows (stageRows S j))

/-- The native shift parities of stage `j`. -/
def rowsStage (j : Fin (S.tDepth + 1)) : Program (Glob S) :=
  Seed.Native.Spatial.placed (member (RowsW S) (rowsPlace S) j)
    (LinearWriteFast.compileRows (stageRows S j))

/-- Stage `j` of `before`. -/
def beforeStage (j : Fin (S.tDepth + 1)) : Program (Glob S) := bellStage S j ++ rowsStage S j

/-- `before` on all names. -/
def beforeGlob : Program (Glob S) := bellAll S ++ rowsAll S

/-- The Clifford exterior before the chain. -/
def before : Program (G S) := (beforeGlob S).map (Layer.rename (globEquiv S).toEmbedding)

end Before

/-! ## `after`: `C_out` and the output relabeling -/

section After

/-- `C_out` on one qubit, on the wires `0 = t_{d+1,(q,Z)}`, `1 = t_{d+1,(q,X)}`,
`2 = choiOut d q`, `3 = data q`: `CZ(0,2)`, `CNOT(1 → 2)`, then `SWAP(2,3)`. -/
def afterMember : Program (Fin 4) :=
  czLayers 0 2 (by decide) ++
    serial [Gate.cnot 1 2 (by decide), Gate.cnot 2 3 (by decide), Gate.cnot 3 2 (by decide),
      Gate.cnot 2 3 (by decide)]

def afterPlaceFun : (Σ _ : Fin N, Fin 4) → Glob S := fun p =>
  ![gWrite S (Fin.last _) (p.1, .Z), gWrite S (Fin.last _) (p.1, .X), gChoiOut S (Fin.last _) p.1,
    gData S p.1] p.2

theorem afterPlaceFun_injective : Function.Injective (afterPlaceFun S) := by
  rintro ⟨q, k⟩ ⟨q', k'⟩ h
  fin_cases k <;> fin_cases k' <;>
    simp [afterPlaceFun, gWrite, sWrite, gChoiOut, sChoiOut, sChoi, gData, siteToGlob] at h ⊢ <;>
    exact h

def afterPlace : (Σ _ : Fin N, Fin 4) ↪ Glob S := ⟨afterPlaceFun S, afterPlaceFun_injective S⟩

/-- `after` on all names. -/
def afterGlob : Program (Glob S) :=
  FamilyPreparation.program (fun _ : Fin N => Fin 4) (afterPlace S) Finset.univ.toList
    (Finset.nodup_toList _) (fun _ => afterMember)

/-- The Clifford exterior after the chain (`C_out` and the output relabeling). -/
def after : Program (G S) := (afterGlob S).map (Layer.rename (globEquiv S).toEmbedding)

end After

/-! ## Depth, Clifford and width bounds -/

section Bounds

theorem depth_rename {A B : Type} [DecidableEq A] [DecidableEq B] (e : A ↪ B) (p : Program A) :
    depth (p.map (Layer.rename e)) = depth p := List.length_map ..

/-- `lem:relayed`(g): the Bell connections and native shift parities have
depth `≤ 7`. -/
theorem before_depth : depth (before S) ≤ 7 := by
  rw [before, depth_rename, beforeGlob, show ∀ p q : Program (Glob S), depth (p ++ q) =
    depth p + depth q from fun p q => List.length_append ..]
  have h1 : depth (bellAll S) ≤ 2 :=
    FamilyPreparation.program_depth _ _ _ _ _ _ fun _ _ => le_of_eq rfl
  have h2 : depth (rowsAll S) ≤ 5 :=
    FamilyPreparation.program_depth _ _ _ _ _ _ fun _ _ =>
      le_of_eq (LinearWriteFast.rows_depth _)
  omega

/-- `lem:relayed`(g): `C_out` (with the output swap) has depth `≤ 7`. -/
theorem after_depth : depth (after S) ≤ 7 := by
  rw [after, depth_rename]
  exact FamilyPreparation.program_depth _ _ _ _ _ _ fun _ _ => le_of_eq rfl

/-- `before` contains no `T` gate. -/
theorem before_clifford : Paper.Composition.CliffordProgram (before S) := by
  apply Paper.Composition.CliffordProgram.rename
  apply Paper.Composition.CliffordProgram.append
  · apply clifford_family
    intro i l hl g hg
    simp [bellProg, Teleport.bellMeasure] at hl
    rcases hl with rfl | rfl <;> simp at hg <;> subst hg <;> rfl
  · apply clifford_family
    intro j
    exact clifford_reflection (LinearWriteFast.compile_reflection _ _)

/-- `after` contains no `T` gate. -/
theorem after_clifford : Paper.Composition.CliffordProgram (after S) := by
  apply Paper.Composition.CliffordProgram.rename
  apply clifford_family
  intro i l hl g hg
  simp [afterMember, czLayers, serial] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hg <;> subst hg <;> rfl

/-- The number of parity ports of stage `j` is the number of incidences of the
row lists. -/
theorem card_rowPorts (j : Fin (S.tDepth + 1)) :
    Fintype.card (RowPorts S j) = ∑ i, (stageRows S j i).length := by
  simp [RowPorts, LinearWriteFast.Ports, Fintype.card_sigma]

theorem cliff_sparse (ℓ : ℕ) (h : S.Sparse ℓ) (j : Fin (S.tDepth + 1)) :
    Seed.Native.Spread.Sparse (S.cliff j) ℓ := by
  unfold Source.cliff
  split
  · exact h.1 _ (List.getElem_mem _)
  · exact h.2

theorem card_TSite_le : Fintype.card S.TSite ≤ N * S.tDepth := by
  rw [Fintype.card_sigma]
  calc ∑ j : Fin S.tDepth, Fintype.card {q : Fin N // (S.stage j).rot q ≠ .identity}
      ≤ ∑ _j : Fin S.tDepth, N := Finset.sum_le_sum fun j _ => by
        simp
    _ = N * S.tDepth := by simp [mul_comm]

theorem card_rowPorts_le (ℓ : ℕ) (h : S.Sparse ℓ) (j : Fin (S.tDepth + 1)) :
    Fintype.card (RowPorts S j) ≤ 2 * N * ℓ + 2 * N := by
  rw [card_rowPorts]
  have hc : Fintype.card (Seed.Coord N) = 2 * N := by
    simp [Seed.Coord, Fintype.card_prod, show Fintype.card Seed.Axis = 2 from rfl, mul_comm]
  calc ∑ i, (stageRows S j i).length ≤ ∑ _i : Seed.Coord N, (ℓ + 1) := Finset.sum_le_sum fun i _ => by
        simp only [stageRows, List.length_append, List.length_map]
        have h1 : (Seed.Native.Spread.transfers (S.cliff j) i).length ≤ ℓ := by
          simpa [Seed.Native.Spread.transfers] using (cliff_sparse S ℓ h j).1 i
        have h2 : (if h : rot S j i.1 ≠ .identity then [(Sum.inr (⟨i.1, h⟩, i.2) : StageBit S j)] else []).length ≤ 1 := by
          split <;> simp
        omega
    _ = 2 * N * ℓ + 2 * N := by simp [hc]; ring

theorem card_choiReg_le (j : Fin (S.tDepth + 1)) :
    Fintype.card (ChoiReg S j) ≤ 138 * N + 344 * N ^ 2 := by
  have := (Seed.Native.Spread.preparation_cost (S.cliff j) (S.cliff_ok j)).2
  have e : 69 * (2 * N) + 86 * (2 * N) ^ 2 = 138 * N + 344 * N ^ 2 := by ring
  exact this.trans_eq e

/-- `lem:relayed`(f): the fresh register has width
`≤ (d+1)(344 n² + 2nℓ + 160 n) = O(n²(d+1))` (Choi states `69·2n + 86·(2n)²`
per stage, the chain register `8τ + 4n(d+1)`, `T`-Choi inputs and column `4`
`3τ`, parity ports `≤ 2nℓ` per stage plus `τ`). -/
theorem width (ℓ : ℕ) (h : S.Sparse ℓ) :
    Fintype.card (resource S).Wire ≤ (S.tDepth + 1) * (344 * N ^ 2 + 2 * N * ℓ + 160 * N) := by
  change Fintype.card ((relayChain S).Register ⊕ ((Σ j : Fin (S.tDepth + 1), ChoiReg S j) ⊕ S.TSite ⊕
    (S.TSite × Bool) ⊕ (Σ j : Fin (S.tDepth + 1), RowPorts S j))) ≤ _
  rw [Fintype.card_sum, Fintype.card_sum, relayed_card]
  have h1 : Fintype.card (Σ j : Fin (S.tDepth + 1), ChoiReg S j) ≤
      (S.tDepth + 1) * (138 * N + 344 * N ^ 2) := by
    rw [Fintype.card_sigma]
    calc _ ≤ ∑ _j : Fin (S.tDepth + 1), (138 * N + 344 * N ^ 2) :=
          Finset.sum_le_sum fun j _ => card_choiReg_le S j
      _ = _ := by simp
  have h2 : Fintype.card (S.TSite ⊕ (S.TSite × Bool) ⊕ (Σ j : Fin (S.tDepth + 1), RowPorts S j)) ≤
      3 * Fintype.card S.TSite + (S.tDepth + 1) * (2 * N * ℓ + 2 * N) := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
    have : Fintype.card (Σ j : Fin (S.tDepth + 1), RowPorts S j) ≤
        (S.tDepth + 1) * (2 * N * ℓ + 2 * N) := by
      rw [Fintype.card_sigma]
      calc _ ≤ ∑ _j : Fin (S.tDepth + 1), (2 * N * ℓ + 2 * N) :=
            Finset.sum_le_sum fun j _ => card_rowPorts_le S ℓ h j
        _ = _ := by simp
    omega
  have h3 := card_TSite_le S
  have h4 : N * S.tDepth ≤ N * (S.tDepth + 1) := Nat.mul_le_mul_left _ (by omega)
  generalize Fintype.card (Σ j : Fin (S.tDepth + 1), ChoiReg S j) = a at h1 ⊢
  generalize Fintype.card (S.TSite ⊕ (S.TSite × Bool) ⊕ (Σ j : Fin (S.tDepth + 1), RowPorts S j)) = b at h2 ⊢
  nlinarith

end Bounds

end DepthReduction.Manuscript.Relay

end

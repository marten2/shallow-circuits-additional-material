module

public import DepthReduction.Manuscript.Relay.StageStepAux2

/-! # The gadget preparations of one stage, moved into the chain step

For a stage `j < d` of the relayed seed pass (`lem:relayed`,
`construction.tex`, `sec:compose`, `sec:relay`)): the record-independent part of
every gadget of the stage (`H_{cols 1–4}`, `S^∓_{B₂}`, `(-1)^{Q₀}`, prepared
in `prep` after the `T`-Choi state, "fold them into the initial preparation",
`sec:compose`) is moved back next to the rest of the gadget:

* `heads_lift`: the prepared resource of the stage's `T` sites is `headOp`
  applied to the bare `T`-Choi states;
* `headOp_comm`: `headOp` commutes with the Bell connections and native shift
  parities of the stage (disjoint wires);
* `vertex wires`: facts that the gadget vertices of stage `j` are not Bell
  record wires, native shift wires, ports, or wires of the label polynomials.
-/

@[expose] public section

noncomputable section

namespace DepthReduction.Manuscript.Relay

open Circuit Bank
open DepthReduction.Manuscript.RailSwap DepthReduction.Manuscript.TGadget

set_option linter.unusedSectionVars false

variable {N : ℕ} (S : Source N)

/-! ## The wires of a site -/

/-- The wires of the `T`-Choi state and gadget of site `g`, on all names. -/
def eG (g : S.TSite) : GW ↪ Glob S := (sGadget S g).trans (siteToGlob S)

theorem vG_eG (g : S.TSite) (p : Fin 5 × Rail) : vG S g p = eG S g (gv p) := rfl

theorem eG_none (g : S.TSite) : eG S g none = gTIn S g := rfl

theorem colWires_vG (g : S.TSite) (ks : List (Fin 5)) :
    colWires (vG S g) ks = (colWires gv ks).map (eG S g) := by
  simp [colWires, List.map_flatMap, vG_eG]

theorem eG_disj {g g' : S.TSite} (h : g ≠ g') (a b : GW) : eG S g a ≠ eG S g' b := by
  intro e
  have e' : sGadget S g a = sGadget S g' b := (siteToGlob S).injective e
  exact h (sGadget_site S e')

theorem vG_cases (g : S.TSite) (p : Fin 5 × Rail) :
    (∃ c r, vG S g p = gVertex S g c r) ∨ ∃ r, vG S g p = gCol4 S g r := by
  obtain ⟨k, J⟩ := p
  by_cases hk : k.val < 4
  · left
    refine ⟨⟨k.val, hk⟩, railBit J, ?_⟩
    simp [vG, sV, hk]
  · right
    refine ⟨railBit J, ?_⟩
    simp [vG, sV, hk]

/-! ## The heads -/

/-- The record-independent head of the gadget of site `g` on all names:
`H_{cols 1–4}`, then `S^∓_{B₂}`, then `(-1)^{Q₀}`. -/
def headOp (g : S.TSite) (Ψ : Ket (Glob S)) : Ket (Glob S) :=
  NativeBank.action (q0 (vG S g)) (run (b2Prog (siteRotation S g) (vG S g (2, .B)))
    (run (hLayer (colWires (vG S g) [1, 2, 3, 4])) Ψ))

theorem gadgetRot_eq (g : S.TSite) (f : Poly (Glob S)) (Ψ : Ket (Glob S)) :
    gadgetRot (siteRotation S g) (vG S g) f Ψ =
      run (hLayer (colWires (vG S g) [0, 1, 2, 3]))
        (NativeBank.action (mul f (gsw (vG S g))) (headOp S g Ψ)) := rfl

/-- The rest of `gadgetPrep` after the `T`-Choi state. -/
def restProg (σ : Seed.Rotation) : Program GW :=
  hLayer (colWires gv [1, 2, 3, 4]) ++ b2Prog σ (some (2, .B)) ++ q0Prog

theorem gadgetPrep_eq (σ : Seed.Rotation) : gadgetPrep σ = tChoiProg σ ++ restProg σ := by
  simp [gadgetPrep, restProg, List.append_assoc]

theorem phase_eval_append {α : Type*} (p q : Poly α) (x : α → Bool) :
    Slots.phase (eval (p ++ q) x) = Slots.phase (eval p x) * Slots.phase (eval q x) := by
  rw [eval_add, phase_xor]

theorem run_q0Prog (ψ : Ket GW) : run q0Prog ψ = NativeBank.action (q0 gv) ψ := by
  funext x
  simp only [q0Prog, List.finRange, List.ofFn, Fin.foldr, Fin.foldr.loop, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  simp only [run_append, czLayers_act]
  simp only [NativeBank.action, q0, straight, phase_eval_append]
  simp only [eval, List.foldr_cons, List.foldr_nil, List.all_cons, List.all_nil, Bool.and_true,
    Bool.xor_false]
  simp only [gv, Function.Embedding.coeFn_mk, Fin.castSucc_mk, Fin.succ_mk, Fin.reduceFinMk,
    phase_xor]
  have c0 : Fin.castSucc (0 : Fin 4) = (0 : Fin 5) := rfl
  have c1 : Fin.castSucc (1 : Fin 4) = (1 : Fin 5) := rfl
  have c2 : Fin.castSucc (2 : Fin 4) = (2 : Fin 5) := rfl
  have c3 : Fin.castSucc (3 : Fin 4) = (3 : Fin 5) := rfl
  have s0 : Fin.succ (0 : Fin 4) = (1 : Fin 5) := rfl
  have s1 : Fin.succ (1 : Fin 4) = (2 : Fin 5) := rfl
  have s2 : Fin.succ (2 : Fin 4) = (3 : Fin 5) := rfl
  have s3 : Fin.succ (3 : Fin 4) = (4 : Fin 5) := rfl
  simp only [c0, c1, c2, c3, s0, s1, s2, s3]
  ring

theorem b2Prog_rename {A B : Type} [DecidableEq A] [DecidableEq B] (e : A ↪ B)
    (σ : Seed.Rotation) (w : A) :
    b2Prog σ (e w) = (b2Prog σ w).map (Layer.rename e) := by
  unfold b2Prog sDagger serial
  split <;> rfl

theorem colWires14_nodup : (colWires gv [1, 2, 3, 4]).Nodup := by decide

theorem headOp_lift (g : S.TSite) (R : (Glob S → Bool) → ℂ) (hR : Off (eG S g) R) (F : Ket GW) :
    headOp S g (fun x => R x * F (x ∘ eG S g)) =
      fun x => R x * run (restProg (siteRotation S g)) F (x ∘ eG S g) := by
  unfold headOp restProg
  rw [colWires_vG, hLayer_lift _ _ colWires14_nodup R hR, vG_eG, b2Prog_rename,
    rename_lift _ _ R hR, action_lift (eG S g) (q0 gv) (q0 (vG S g)) (fun x => rfl) R]
  funext x
  simp only [run_append, run_q0Prog]
  rfl

/-- The sites of stage `j`, in a fixed order. -/
def sitesL (j : ℕ) : List (Rot S j) := (Finset.univ : Finset (Rot S j)).toList

theorem sitesL_nodup (j : ℕ) : (sitesL S j).Nodup := Finset.nodup_toList _

theorem mem_sitesL {j : ℕ} (r : Rot S j) : r ∈ sitesL S j := by simp [sitesL]

/-- P3 (c): the prepared resource of the `T` sites of stage `j` is the
gadget heads applied to the bare `T`-Choi states. -/
theorem heads_lift (j : ℕ) (R : (Glob S → Bool) → ℂ) (hR : ∀ r : Rot S j, Off (eG S (site S r)) R) :
    (sitesL S j).foldl (fun Ψ r => headOp S (site S r) Ψ)
      (fun x => R x * ∏ r : Rot S j, run (tChoiProg (siteRotation S (site S r)))
        (NativeBank.basis fun _ => false) (x ∘ eG S (site S r))) =
    fun x => R x * ∏ r : Rot S j, run (gadgetPrep (siteRotation S (site S r)))
        (NativeBank.basis fun _ => false) (x ∘ eG S (site S r)) := by
  classical
  have h := fold_lift (fun r : Rot S j => eG S (site S r))
    (fun r F => run (restProg (siteRotation S (site S r))) F) (fun r Ψ => headOp S (site S r) Ψ)
    (fun r R F hR => headOp_lift S (site S r) R hR F) Finset.univ
    (fun i _ k _ hik a b => eG_disj S (fun e => hik (site_injective S e)) a b)
    (sitesL S j) (sitesL_nodup S j) (fun _ _ => Finset.mem_univ _) R (fun r _ => hR r)
    (fun r => run (tChoiProg (siteRotation S (site S r))) (NativeBank.basis fun _ => false))
  rw [h]
  funext x
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  simp only [mem_sitesL, ite_true, gadgetPrep_eq, run_append]

/-! ## The heads commute with the Bell connections and native shifts -/

theorem mem_q0 {W : Type} {v : Fin 5 × Rail ↪ W} {t : List W} (ht : t ∈ q0 v) {w : W}
    (hw : w ∈ t) : ∃ i, v i = w := by
  revert t w
  simp [q0, straight]

theorem headOp_comm (g : S.TSite) (P : Program (Glob S)) (hP : ∀ p, ¬ Touches P (vG S g p))
    (Ψ : Ket (Glob S)) : headOp S g (run P Ψ) = run P (headOp S g Ψ) := by
  unfold headOp
  rw [run_comm (hLayer _) P, run_comm (b2Prog _ _) P, action_run_comm]
  · intro t ht w hw
    obtain ⟨i, rfl⟩ := mem_q0 ht hw
    exact hP i
  · intro w h1
    rw [touches_b2 _ _ h1]; exact hP _
  · intro w h1
    obtain ⟨i, rfl⟩ := mem_colWires (touches_hLayer _ h1)
    exact hP i

theorem action_action_comm {W : Type} (p q : Poly W) (Ψ : Ket W) :
    NativeBank.action p (NativeBank.action q Ψ) = NativeBank.action q (NativeBank.action p Ψ) := by
  funext x; simp only [NativeBank.action]; ring

theorem headOp_action_comm (g : S.TSite) (p : Poly (Glob S))
    (hp : ∀ t ∈ p, ∀ w ∈ t, ∀ i, vG S g i ≠ w) (Ψ : Ket (Glob S)) :
    headOp S g (NativeBank.action p Ψ) = NativeBank.action p (headOp S g Ψ) := by
  unfold headOp
  rw [← action_run_comm p (hLayer _), ← action_run_comm p (b2Prog _ _), action_action_comm]
  · intro t ht w hw h1
    exact hp t ht w hw _ (touches_b2 _ _ h1).symm
  · intro t ht w hw h1
    obtain ⟨i, hi⟩ := mem_colWires (touches_hLayer _ h1)
    exact hp t ht w hw i hi

theorem vG_ne_source (g : S.TSite) (p : Fin 5 × Rail) (k : Fin (S.tDepth + 1)) (i : Seed.Coord N) :
    vG S g p ≠ gSource S k i := by
  rcases vG_cases S g p with ⟨c, r, h⟩ | ⟨r, h⟩ <;> rw [h] <;>
    simp [gVertex, sVertex, gCol4, sCol4, gSource, sSource, siteToGlob]

theorem vG_ne_port (g : S.TSite) (p : Fin 5 × Rail) (k : Fin (S.tDepth + 1)) (e : RowPorts S k) :
    vG S g p ≠ gPort S k e := by
  rcases vG_cases S g p with ⟨c, r, h⟩ | ⟨r, h⟩ <;> rw [h] <;>
    simp [gVertex, sVertex, gCol4, sCol4, gPort, sPort, siteToGlob]

theorem vG_ne_write (g : S.TSite) (p : Fin 5 × Rail) (k : Fin (S.tDepth + 1)) (i : Seed.Coord N) :
    vG S g p ≠ gWrite S k i := by
  rcases vG_cases S g p with ⟨c, r, h⟩ | ⟨r, h⟩ <;> rw [h] <;>
    simp [gVertex, sVertex, gCol4, sCol4, gWrite, sWrite, siteToGlob]

theorem vG_ne_entry (j : Fin (S.tDepth + 1)) (g : S.TSite) (hg : g.1.val = j.val)
    (p : Fin 5 × Rail) (q : Fin N) : vG S g p ≠ entry S j q := by
  rcases vG_cases S g p with ⟨c, r, h⟩ | ⟨r, h⟩ <;> rw [h] <;> unfold entry <;> split_ifs with h0 h1
  all_goals simp [gVertex, sVertex, gCol4, sCol4, gData, gChoiOut, sChoiOut, sChoi, siteToGlob]
  intro e
  exfalso
  have := congrArg (fun g : S.TSite => g.1.val) e
  simp only [site_fst] at this
  omega

theorem vG_ne_bitWire (j : Fin (S.tDepth + 1)) (g : S.TSite) (hg : g.1.val = j.val)
    (b : StageBit S j) (p : Fin 5 × Rail) : vG S g p ≠ bitWire S j b := by
  rcases b with ⟨q, _ | _⟩ | ⟨q, _ | _⟩
  · rcases vG_cases S g p with ⟨c, r, h⟩ | ⟨r, h⟩ <;> rw [h] <;>
      simp [bitWire, gVertex, sVertex, gCol4, sCol4, gChoiIn, sChoiIn, sChoi, siteToGlob]
  · exact vG_ne_entry S j g hg p q
  · rcases vG_cases S g p with ⟨c, r, h⟩ | ⟨r, h⟩ <;> rw [h] <;>
      simp [bitWire, gVertex, sVertex, gCol4, sCol4, gTIn, sTIn, siteToGlob]
  · rcases vG_cases S g p with ⟨c, r, h⟩ | ⟨r, h⟩ <;> rw [h] <;>
      simp [bitWire, gVertex, sVertex, gCol4, sCol4, gChoiOut, sChoiOut, sChoi, siteToGlob]

theorem not_touches_bell (j : Fin (S.tDepth + 1)) (g : S.TSite) (hg : g.1.val = j.val)
    (p : Fin 5 × Rail) : ¬ Touches (bellStage S j) (vG S g p) := by
  intro h
  rw [bellStage_eq] at h
  obtain ⟨i, _, b, hb⟩ := touches_family _ _ _ _ _ h
  exact vG_ne_bitWire S j g hg (pairBit S i b) p hb.symm

theorem not_touches_rows (j : Fin (S.tDepth + 1)) (g : S.TSite) (hg : g.1.val = j.val)
    (p : Fin 5 × Rail) : ¬ Touches (rowsStage S j) (vG S g p) := by
  intro h
  obtain ⟨x, hx⟩ := touches_placed _ _ h
  change rowsPlaceFun S ⟨j, x⟩ = vG S g p at hx
  rcases x with (b | i) | e
  · exact vG_ne_bitWire S j g hg b p hx.symm
  · exact vG_ne_source S g p j i hx.symm
  · exact vG_ne_port S g p j e hx.symm

/-- P3 (c): the heads of the gadgets of stage `j` commute with the Bell
connections and native shift parities of the stage. -/
theorem heads_before (j : Fin (S.tDepth + 1)) (Ψ : Ket (Glob S)) :
    run (rowsStage S j) (run (bellStage S j)
      ((sitesL S j).foldl (fun Ψ r => headOp S (site S r) Ψ) Ψ)) =
    (sitesL S j).foldl (fun Ψ r => headOp S (site S r) Ψ) (run (rowsStage S j) (run (bellStage S j) Ψ)) := by
  rw [← foldl_comm_past (fun Ψ => run (bellStage S j) Ψ) (fun r Ψ => headOp S (site S r) Ψ) _
      (fun r _ y => (headOp_comm S _ _ (not_touches_bell S j _ (site_fst S r)) y).symm),
    ← foldl_comm_past (fun Ψ => run (rowsStage S j) Ψ) (fun r Ψ => headOp S (site S r) Ψ) _
      (fun r _ y => (headOp_comm S _ _ (not_touches_rows S j _ (site_fst S r)) y).symm)]

end DepthReduction.Manuscript.Relay

end

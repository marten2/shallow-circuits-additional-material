module

public import DepthReduction.Manuscript.Relay.StageStepAux4

/-! # The pending resources of one stage

For a stage `j < d` of the relayed seed pass (`lem:relayed`,
`construction.tex`, `sec:compose`, `sec:relay`): the pending amplitude `pendingAmp j`
of `Relay/Stage.lean` splits into the resources of stage `j` (the Choi state
of `C_{j+1}`, the prepared `T` sites, the `|+⟩` label targets, the clean
native shift wires and ports) and those of the later stages
(`pendingAmp_split`); and the prepared `T` sites are the gadget heads applied
to the bare `T`-Choi states (`inv_heads`).
-/

@[expose] public section

noncomputable section

namespace DepthReduction.Manuscript.Relay

open Circuit Bank
open DepthReduction.Manuscript.RailSwap DepthReduction.Manuscript.TGadget

set_option linter.unusedSectionVars false

variable {N : ℕ} (S : Source N)

/-! ## Stages of wires -/

theorem stageOf_eG (g : S.TSite) (w : GW) : stageOf S (eG S g w) = some g.1.val := by
  rcases w with _ | ⟨k, J⟩
  · rfl
  · simp only [eG, Function.Embedding.trans_apply, sGadget, Function.Embedding.coeFn_mk, sV]
    split_ifs <;> rfl

theorem stageOf_vG (g : S.TSite) (p : Fin 5 × Rail) : stageOf S (vG S g p) = some g.1.val :=
  stageOf_eG S g (gv p)

theorem stageOf_gChoi (k : Fin (S.tDepth + 1)) (w : ChoiReg S k) :
    stageOf S (gChoi S k w) = some k.val := rfl

theorem stageOf_gSource (k : Fin (S.tDepth + 1)) (i : Seed.Coord N) :
    stageOf S (gSource S k i) = some k.val := rfl

theorem stageOf_gPort (k : Fin (S.tDepth + 1)) (e : RowPorts S k) :
    stageOf S (gPort S k e) = some k.val := rfl

theorem stageOf_gWrite (k : Fin (S.tDepth + 1)) (i : Seed.Coord N) :
    stageOf S (gWrite S k i) = some k.val := rfl

theorem stageOf_entry (j : Fin (S.tDepth + 1)) (q : Fin N) :
    stageOf S (entry S j q) = none ∨ stageOf S (entry S j q) = some (j.val - 1) ∧ j.val ≠ 0 := by
  unfold entry
  split_ifs with h0 h1
  · left; rfl
  · right; exact ⟨rfl, h0⟩
  · right; exact ⟨rfl, h0⟩

theorem not_pending_entry (j : Fin (S.tDepth + 1)) (q : Fin N) : ¬ Pending S j (entry S j q) := by
  rintro ⟨k, hk, hjk⟩
  rcases stageOf_entry S j q with h | ⟨h, h0⟩ <;> rw [h] at hk
  · cases hk
  · cases hk; omega

theorem pending_eG {j : ℕ} {g : S.TSite} (hg : j ≤ g.1.val) (w : GW) : Pending S j (eG S g w) :=
  ⟨g.1.val, stageOf_eG S g w, hg⟩

theorem not_processed_of_stage {j : Fin (S.tDepth + 1)} {w : Glob S} {k : ℕ}
    (h : stageOf S w = some k) (hk : j.val ≤ k) : ¬ Processed S j w :=
  fun hw => hw.1 ⟨k, h, hk⟩

/-! ## The pending amplitude reads only pending wires -/

open Classical in
theorem pendingAmp_congr (k : Fin (S.tDepth + 1)) {x x' : Glob S → Bool}
    (h : ∀ w, Pending S k w → x w = x' w) : pendingAmp S k x = pendingAmp S k x' := by
  have h1 : (∏ k' : Fin (S.tDepth + 1), if k ≤ k' then
      run (Seed.Native.Spread.prepare (S.cliff k') (S.cliff_ok k')) (NativeBank.basis fun _ => false)
        (fun w => x (gChoi S k' w)) else 1) =
      ∏ k' : Fin (S.tDepth + 1), if k ≤ k' then
      run (Seed.Native.Spread.prepare (S.cliff k') (S.cliff_ok k')) (NativeBank.basis fun _ => false)
        (fun w => x' (gChoi S k' w)) else 1 := by
    refine Finset.prod_congr rfl fun k' _ => ?_
    split_ifs with hk
    · congr 1; funext w; exact h _ ⟨k'.val, stageOf_gChoi S k' w, hk⟩
    · rfl
  have h2 : (∏ g : S.TSite, if k.val ≤ g.1.val then
      run (gadgetPrep (siteRotation S g)) (NativeBank.basis fun _ => false)
        (fun w => x (siteToGlob S (sGadget S g w))) else 1) =
      ∏ g : S.TSite, if k.val ≤ g.1.val then
      run (gadgetPrep (siteRotation S g)) (NativeBank.basis fun _ => false)
        (fun w => x' (siteToGlob S (sGadget S g w))) else 1 := by
    refine Finset.prod_congr rfl fun g _ => ?_
    split_ifs with hk
    · congr 1; funext w; exact h _ (pending_eG S hk w)
    · rfl
  have h3 : (∀ k' : Fin (S.tDepth + 1), k ≤ k' →
      (∀ i, x (gSource S k' i) = false) ∧ ∀ e, x (gPort S k' e) = false) ↔
      (∀ k' : Fin (S.tDepth + 1), k ≤ k' →
      (∀ i, x' (gSource S k' i) = false) ∧ ∀ e, x' (gPort S k' e) = false) := by
    refine forall_congr' fun k' => imp_congr_right fun hk => ?_
    refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun e => ?_)
    · rw [h _ ⟨k'.val, stageOf_gSource S k' i, hk⟩]
    · rw [h _ ⟨k'.val, stageOf_gPort S k' e, hk⟩]
  unfold pendingAmp
  rw [h1, h2, if_congr h3 rfl rfl]

/-! ## Splitting off stage `j` -/

/-- The next stage `j + 1`. -/
def nxt (j : Fin (S.tDepth + 1)) (hj : j.val < S.tDepth) : Fin (S.tDepth + 1) := ⟨j.val + 1, by omega⟩

theorem prod_ge_split {d : ℕ} (j k : Fin (d + 1)) (hk : k.val = j.val + 1) (F : Fin (d + 1) → ℂ) :
    (∏ i : Fin (d + 1), if j ≤ i then F i else 1) =
      F j * ∏ i : Fin (d + 1), if k ≤ i then F i else 1 := by
  have e : ∀ i : Fin (d + 1), (if j ≤ i then F i else 1) =
      (if i = j then F i else 1) * (if k ≤ i then F i else 1) := by
    intro i
    by_cases h1 : i = j
    · subst h1
      have : ¬ k ≤ i := by rw [Fin.le_def]; omega
      simp [this]
    · have : (j ≤ i ↔ k ≤ i) := by
        rw [Fin.le_def, Fin.le_def]
        have : i.val ≠ j.val := fun e => h1 (Fin.ext e)
        omega
      simp only [h1, ite_false, one_mul, this]
  rw [Finset.prod_congr rfl fun i _ => e i, Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp

theorem prod_site_split (j : ℕ) (G : S.TSite → ℂ) :
    (∏ g : S.TSite, if j ≤ g.1.val then G g else 1) =
      (∏ r : Rot S j, G (site S r)) * ∏ g : S.TSite, if j + 1 ≤ g.1.val then G g else 1 := by
  classical
  have e : ∀ g : S.TSite, (if j ≤ g.1.val then G g else 1) =
      (if g.1.val = j then G g else 1) * (if j + 1 ≤ g.1.val then G g else 1) := by
    intro g
    by_cases h1 : g.1.val = j
    · simp [h1]
    · have : (j ≤ g.1.val ↔ j + 1 ≤ g.1.val) := by omega
      simp only [h1, ite_false, one_mul, this]
  rw [Finset.prod_congr rfl fun g _ => e g, Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_filter]
  refine Finset.prod_bij (fun g hg => (⟨g.2.1, ?_⟩ : Rot S j)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · have hg' := (Finset.mem_filter.mp hg).2
    subst hg'
    rw [rot_fin]; exact g.2.2
  · intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have h1 : a.2.1 = b.2.1 := congrArg Subtype.val hab
    obtain ⟨⟨ka, hka⟩, qa, hqa⟩ := a
    obtain ⟨⟨kb, hkb⟩, qb, hqb⟩ := b
    simp only at ha' hb' h1
    subst ha' hb' h1
    rfl
  · intro r _
    exact ⟨site S r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, site_fst S r⟩, rfl⟩
  · intro g hg
    have hg' := (Finset.mem_filter.mp hg).2
    obtain ⟨⟨k, hk⟩, q, hq⟩ := g
    simp only at hg'
    subst hg'
    rfl

open Classical in
/-- `pendingAmp j` = the resources of stage `j` × `pendingAmp (j + 1)`. -/
theorem pendingAmp_split (j : Fin (S.tDepth + 1)) (hj : j.val < S.tDepth) (x : Glob S → Bool) :
    pendingAmp S j x =
      run (Seed.Native.Spread.prepare (S.cliff j) (S.cliff_ok j)) (NativeBank.basis fun _ => false)
          (fun w => x (gChoi S j w)) *
        (∏ r : Rot S j, run (gadgetPrep (siteRotation S (site S r)))
          (NativeBank.basis fun _ => false) (x ∘ eG S (site S r))) *
        (∏ _i : Seed.Coord N, Slots.scale) *
        (if (∀ i, x (gSource S j i) = false) ∧ ∀ e, x (gPort S j e) = false then 1 else 0) *
        pendingAmp S (nxt S j hj) x := by
  unfold pendingAmp
  rw [prod_ge_split j (nxt S j hj) rfl, prod_site_split S j.val]
  have hsc : ∀ (k : Fin (S.tDepth + 1)) (j' : Fin (S.tDepth + 1)),
      (∏ _i : Seed.Coord N, if j' ≤ k then Slots.scale else 1) =
        if j' ≤ k then ∏ _i : Seed.Coord N, Slots.scale else 1 := by
    intro k j'; split_ifs <;> simp
  simp only [hsc]
  rw [prod_ge_split j (nxt S j hj) rfl (fun _ => ∏ _i : Seed.Coord N, Slots.scale)]
  have hind : ((∀ k : Fin (S.tDepth + 1), j ≤ k →
      (∀ i, x (gSource S k i) = false) ∧ ∀ e, x (gPort S k e) = false) ↔
      ((∀ i, x (gSource S j i) = false) ∧ ∀ e, x (gPort S j e) = false) ∧
        ∀ k : Fin (S.tDepth + 1), nxt S j hj ≤ k →
          (∀ i, x (gSource S k i) = false) ∧ ∀ e, x (gPort S k e) = false) := by
    constructor
    · intro h
      refine ⟨h j le_rfl, fun k hk => h k ?_⟩
      rw [Fin.le_def] at hk ⊢; simp only [nxt] at hk; omega
    · rintro ⟨h1, h2⟩ k hk
      by_cases e : k = j
      · subst e; exact h1
      · apply h2
        rw [Fin.le_def] at hk ⊢
        have : k.val ≠ j.val := fun h => e (Fin.ext h)
        simp only [nxt]; omega
  rw [show (if (∀ k : Fin (S.tDepth + 1), j ≤ k →
      (∀ i, x (gSource S k i) = false) ∧ ∀ e, x (gPort S k e) = false) then (1 : ℂ) else 0) =
      (if (∀ i, x (gSource S j i) = false) ∧ ∀ e, x (gPort S j e) = false then 1 else 0) *
        (if ∀ k : Fin (S.tDepth + 1), nxt S j hj ≤ k →
          (∀ i, x (gSource S k i) = false) ∧ ∀ e, x (gPort S k e) = false then 1 else 0) by
    rw [if_congr hind rfl rfl]
    split_ifs <;> simp_all]
  simp only [nxt, show ∀ g, (fun w => x (siteToGlob S (sGadget S g w))) = x ∘ eG S g from
    fun g => rfl]
  ring

/-! ## The state before stage `j` with the gadget heads removed -/

theorem eG_ne_gChoi (g : S.TSite) (a : GW) (k : Fin (S.tDepth + 1)) (w : ChoiReg S k) :
    eG S g a ≠ gChoi S k w := by
  rcases a with _ | p
  · simp [eG, sGadget, sTIn, gChoi, sChoi, siteToGlob]
  · change vG S g p ≠ _
    rcases vG_cases S g p with ⟨c, r, h⟩ | ⟨r, h⟩ <;> rw [h] <;>
      simp [gVertex, sVertex, gCol4, sCol4, gChoi, sChoi, siteToGlob]

theorem eG_ne_gSource (g : S.TSite) (a : GW) (k : Fin (S.tDepth + 1)) (i : Seed.Coord N) :
    eG S g a ≠ gSource S k i := by
  rcases a with _ | p
  · simp [eG, sGadget, sTIn, gSource, sSource, siteToGlob]
  · exact vG_ne_source S g p k i

theorem eG_ne_gPort (g : S.TSite) (a : GW) (k : Fin (S.tDepth + 1)) (e : RowPorts S k) :
    eG S g a ≠ gPort S k e := by
  rcases a with _ | p
  · simp [eG, sGadget, sTIn, gPort, sPort, siteToGlob]
  · exact vG_ne_port S g p k e

theorem eG_ne_gWrite (g : S.TSite) (a : GW) (k : Fin (S.tDepth + 1)) (i : Seed.Coord N) :
    eG S g a ≠ gWrite S k i := by
  rcases a with _ | p
  · simp [eG, sGadget, sTIn, gWrite, sWrite, siteToGlob]
  · exact vG_ne_write S g p k i

open Classical in
/-- Everything in the state before stage `j` except the prepared `T` sites of
stage `j`. -/
def Rst (j : Fin (S.tDepth + 1)) (hj : j.val < S.tDepth) (γ : (Glob S → Bool) → ℂ)
    (ρ : Ket (Fin N)) (x : Glob S → Bool) : ℂ :=
  γ x * run (Seed.Native.Spread.prepare (S.cliff j) (S.cliff_ok j)) (NativeBank.basis fun _ => false)
      (fun w => x (gChoi S j w)) *
    (∏ _i : Seed.Coord N, Slots.scale) *
    (if (∀ i, x (gSource S j i) = false) ∧ ∀ e, x (gPort S j e) = false then 1 else 0) *
    pendingAmp S (nxt S j hj) x *
    Seed.pauliAct (frameAt S j x) ρ (fun q => x (entry S j q))

/-- The state before stage `j` with the gadget heads of the stage removed:
bare `T`-Choi states on `(tIn, A₀)`, the other gadget vertices clean. -/
def phi0 (j : Fin (S.tDepth + 1)) (hj : j.val < S.tDepth) (γ : (Glob S → Bool) → ℂ)
    (ρ : Ket (Fin N)) (x : Glob S → Bool) : ℂ :=
  Rst S j hj γ ρ x * ∏ r : Rot S j, run (tChoiProg (siteRotation S (site S r)))
    (NativeBank.basis fun _ => false) (x ∘ eG S (site S r))

theorem Rst_off (j : Fin (S.tDepth + 1)) (hj : j.val < S.tDepth) {γ : (Glob S → Bool) → ℂ}
    (hγ : ∀ x x', (∀ w, Processed S j w → x w = x' w) → γ x = γ x') (ρ : Ket (Fin N))
    (r : Rot S j) : Off (eG S (site S r)) (Rst S j hj γ ρ) := by
  classical
  intro x x' h
  have hst : ∀ w, w ∈ Set.range (eG S (site S r)) → stageOf S w = some j.val := by
    rintro w ⟨a, rfl⟩; rw [stageOf_eG]; rfl
  have hP : ∀ w, Processed S j w → x w = x' w := fun w hw => h w fun hr =>
    not_processed_of_stage S (hst w hr) le_rfl hw
  have hC : (fun w => x (gChoi S j w)) = fun w => x' (gChoi S j w) := funext fun w =>
    h _ (by rintro ⟨a, ha⟩; exact eG_ne_gChoi S _ a j w ha)
  have hs : ∀ i, x (gSource S j i) = x' (gSource S j i) := fun i =>
    h _ (by rintro ⟨a, ha⟩; exact eG_ne_gSource S _ a j i ha)
  have hp : ∀ e, x (gPort S j e) = x' (gPort S j e) := fun e =>
    h _ (by rintro ⟨a, ha⟩; exact eG_ne_gPort S _ a j e ha)
  have hn : pendingAmp S (nxt S j hj) x = pendingAmp S (nxt S j hj) x' :=
    pendingAmp_congr S _ fun w ⟨k, hk, hle⟩ => h w fun hr => by
      rw [hst w hr] at hk; cases hk; simp [nxt] at hle
  have he : (fun q => x (entry S j q)) = fun q => x' (entry S j q) := funext fun q =>
    h _ fun hr => not_pending_entry S j q ⟨j.val, hst _ hr, le_rfl⟩
  unfold Rst
  rw [hγ x x' hP, hC, frameAt_congr S j x x' hP, hn, he]
  simp only [hs, hp]

/-- The state before stage `j` is the gadget heads applied to `phi0`. -/
theorem inv_heads (j : Fin (S.tDepth + 1)) (hj : j.val < S.tDepth) {γ : (Glob S → Bool) → ℂ}
    (hγ : ∀ x x', (∀ w, Processed S j w → x w = x' w) → γ x = γ x') (ρ : Ket (Fin N))
    (Φ : Ket (Glob S))
    (hΦ : ∀ x, Φ x = γ x * pendingAmp S j x * Seed.pauliAct (frameAt S j x) ρ (fun q => x (entry S j q))) :
    Φ = (sitesL S j).foldl (fun Ψ r => headOp S (site S r) Ψ) (phi0 S j hj γ ρ) := by
  unfold phi0
  rw [heads_lift S j (Rst S j hj γ ρ) (Rst_off S j hj hγ ρ)]
  funext x
  rw [hΦ, pendingAmp_split S j hj]
  unfold Rst
  ring

end DepthReduction.Manuscript.Relay

end

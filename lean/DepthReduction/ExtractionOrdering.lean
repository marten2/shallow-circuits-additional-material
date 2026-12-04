module

public import DepthReduction.ExtractionClifford

/-! # Moving all ordered data interactions into the initial Clifford

Disjoint native gates commute on any joint state, including on entangled
probe banks. Move the private operations of each site past every subsequent
interaction without changing the relative order of overlapping data gates.
-/

@[expose] public section

namespace DepthReduction.Circuit.ExtractionOrdering
open CoherentWrite

variable {W : Type*} [DecidableEq W]

private def setBits (g : Gate W) (b : Bool) (y : Bits W) : Bits W := match g with
  | .H q => Function.update y q b
  | .S _ | .T _ => y
  | .cnot c q _ => flipTargets c {q} y
  | .fanout c qs _ => flipTargets c qs y

private noncomputable def factor (g : Gate W) (b : Bool) (y : Bits W) : ℂ := match g with
  | .H q => Slots.scale * Slots.phase (y q && b)
  | .S q => if b then 0 else if y q then Complex.I else 1
  | .T q => if b then 0 else if y q then eighthRoot else 1
  | .cnot .. | .fanout .. => if b then 0 else 1

private theorem expand (g : Gate W) (φ : Ket W) (y : Bits W) :
    g.act φ y = ∑ b : Bool, factor g b y * φ (setBits g b y) := by
  cases g with
  | H q => cases e : y q <;> simp [Gate.act,Slots.H,factor,setBits,Slots.phase,e] <;> ring
  | S q | T q | cnot _ _ _ | fanout _ _ _ => simp [Gate.act,factor,setBits]

private theorem outside (g : Gate W) (b : Bool) (y : Bits W) (i : W) (hi : i ∉ g.support) :
    setBits g b y i = y i := by
  cases g <;> simp_all [setBits,Gate.support,Function.update_of_ne,flipTargets]

private theorem factor_local (g : Gate W) (b : Bool) (v w : Bits W)
    (agree : ∀ i ∈ g.support, v i = w i) : factor g b v = factor g b w := by
  cases g <;> simp_all [factor,Gate.support]

private theorem inside (g : Gate W) (b : Bool) (v w : Bits W)
    (agree : ∀ i ∈ g.support, v i = w i) (i : W) (hi : i ∈ g.support) :
    setBits g b v i = setBits g b w i := by
  cases g with
  | H q =>
    obtain rfl : i=q := by simpa [Gate.support] using hi
    simp [setBits]
  | S q | T q => exact agree i hi
  | cnot c q ne | fanout c q ne =>
    simp only [setBits,flipTargets]
    split <;> simp [agree i hi,agree c (by simp [Gate.support])]

/-- Clock disjointness justifies swapping two native gates on arbitrary
amplitudes. Both orders preserve the same path coefficients and outputs. -/
theorem gate_commute (g h : Gate W) (hd : Disjoint g.support h.support) (ψ : Ket W) :
    g.act (h.act ψ) = h.act (g.act ψ) := by
  have untouched (b : Bool) (y : Bits W) (i : W) (hi : i ∈ g.support) :
      setBits h b y i = y i := outside _ _ _ _ (Finset.disjoint_left.mp hd hi)
  have other (b : Bool) (y : Bits W) (i : W) (hi : i ∈ h.support) :
      setBits g b y i = y i := outside _ _ _ _ (Finset.disjoint_left.mp hd.symm hi)
  have same (a b : Bool) (y : Bits W) :
      setBits h b (setBits g a y) = setBits g a (setBits h b y) := by
    funext i
    by_cases hi : i ∈ g.support
    · rw [untouched _ _ i hi,inside g a _ _ (untouched b y) i hi]
    · rw [outside g a _ i hi]
      by_cases hj : i ∈ h.support
      · exact inside h b _ _ (other a y) i hj
      · rw [outside h b _ i hj,outside h b _ i hj,outside g a _ i hi]
  funext y
  rw [expand g,expand h]
  simp_rw [expand g,expand h,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  rw [same,factor_local h b _ _ (other a y),factor_local g a _ _ (untouched b y)]
  ring

private theorem pass_one (g : Gate W) (hs : List (Gate W)) (dis : ∀ h ∈ hs, Disjoint g.support h.support)
    (ψ : Ket W) : sweep hs (g.act ψ) = g.act (sweep hs ψ) := by
  induction hs generalizing ψ with
  | nil => rfl
  | cons h hs ih =>
    rw [sweep_cons,sweep_cons,(gate_commute g h (dis h (by simp)) ψ).symm,ih (fun k hk => dis k (by simp [hk]))]

theorem sweep_commute (gs hs : List (Gate W)) (dis : ∀ g ∈ gs, ∀ h ∈ hs, Disjoint g.support h.support)
    (ψ : Ket W) : sweep gs (sweep hs ψ) = sweep hs (sweep gs ψ) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    rw [sweep_cons,sweep_cons,←pass_one g hs (dis g (by simp)),ih (fun k hk => dis k (by simp [hk]))]

/-- The first list interacts with old data. The second operates on probes. -/
structure Stage (W : Type*) [DecidableEq W] where
  interact : List (Gate W)
  privateOps : List (Gate W)

def Independent (s t : Stage W) := ∀ g ∈ s.privateOps, ∀ h ∈ t.interact, Disjoint g.support h.support

/-- Only the earlier private gates must be disjoint from a later data
interaction. Private gates and data interactions retain their own order. -/
theorem gather (ss : List (Stage W)) (dis : ss.Pairwise Independent) (ψ : Ket W) :
    sweep (ss.flatMap (fun s => s.interact ++ s.privateOps)) ψ =
      sweep ((ss.flatMap Stage.interact) ++ (ss.flatMap Stage.privateOps)) ψ := by
  induction ss generalizing ψ with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.flatMap_cons,sweep_append]
    rw [ih dis.of_cons,sweep_append]
    congr 1
    apply sweep_commute
    intro h hh g hg
    obtain ⟨t,ht,hh⟩ := List.mem_flatMap.mp hh
    exact ((List.pairwise_cons.mp dis).1 t ht g hg h hh).symm

end DepthReduction.Circuit.ExtractionOrdering

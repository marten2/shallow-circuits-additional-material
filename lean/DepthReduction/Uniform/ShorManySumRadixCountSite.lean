module

public import DepthReduction.Uniform.ShorManySumRadixPrepare
public import DepthReduction.Exact.Threshold

/-! # Exact phase-one existence of a clean native radix count site -/

@[expose] public section

namespace DepthReduction.Uniform.ShorManySumRadixPrepare

open Circuit NativeBank ShorManySumRadixScatter
open Exact.WeightFlagBank (Tests oracle oracle_from_zero)
open Exact.PlacedReversibleRows (clean_basis zeroExtend)
open Exact.VasconcelosWideCircuit (relabel_basis)
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

private def table (r : ℕ) {u : ℕ} (a : Tests u) (j : LocalOutput r) : Bool :=
  (if j.1 then a.val/2^digitBits r else a.val%2^digitBits r).testBit j.2.val

private theorem weight_chart {r u : ℕ} (e : LocalInput r ≃ Fin u) (x : LocalInput r → Bool) :
    Exact.WeightProbe.weight (x ∘ e.symm) =
      ∑ row : Fin r, ∑ bit : Fin (digitBits r), ∑ q : Fin (2^digitBits r), (x (row,bit,q)).toNat := by
  simp only [Exact.WeightProbe.weight, Function.comp_apply]
  rw [e.symm.sum_comp (fun i => (x i).toNat)]
  simp only [Fintype.sum_prod_type]

private theorem table_chart {r u : ℕ} (e : LocalInput r ≃ Fin u) (x : LocalInput r → Bool)
    (j : LocalOutput r) :
    table r ⟨Exact.WeightProbe.weight (x ∘ e.symm), Nat.lt_succ_of_le (Exact.WeightProbe.weight_le _)⟩ j =
      digitCountBit r x j := by
  simp only [table,digitCountBit,weight_chart e x]

private theorem oracle_basis {u : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (f : Tests u → B → Bool) (x : Fin u → Bool) (y : B → Bool) :
    oracle f (basis (Sum.elim x y)) = basis (Sum.elim x (fun j =>
      xor (y j) (f ⟨Exact.WeightProbe.weight x, Nat.lt_succ_of_le (Exact.WeightProbe.weight_le _)⟩ j))) := by
  classical
  let move (v : Fin u ⊕ B → Bool) : Fin u ⊕ B → Bool :=
    Sum.elim (v ∘ Sum.inl) (fun j => xor (v (.inr j))
      (f ⟨Exact.WeightProbe.weight (v ∘ Sum.inl), Nat.lt_succ_of_le (Exact.WeightProbe.weight_le _)⟩ j))
  have inv : Function.Involutive move := by
    intro v
    funext j
    cases j with
    | inl j => rfl
    | inr j =>
      have same : move v ∘ Sum.inl = v ∘ Sum.inl := rfl
      change xor (xor (v (.inr j)) _)
        (f ⟨Exact.WeightProbe.weight (move v ∘ Sum.inl), Nat.lt_succ_of_le (Exact.WeightProbe.weight_le _)⟩ j) = _
      rw [same]
      simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have mk : move (Sum.elim x y) = Sum.elim x (fun j =>
      xor (y j) (f ⟨Exact.WeightProbe.weight x, Nat.lt_succ_of_le (Exact.WeightProbe.weight_le _)⟩ j)) := by
    funext j
    cases j <;> rfl
  funext v
  have p : move v = Sum.elim x y ↔ v = move (Sum.elim x y) := by
    constructor
    · intro h
      simpa only [inv v] using congrArg move h
    · intro h
      simpa only [inv (Sum.elim x y)] using congrArg move h
  have action : oracle f (basis (Sum.elim x y)) v = basis (Sum.elim x y) (move v) := rfl
  rw [action,← mk]
  simp only [basis]
  by_cases same : v = move (Sum.elim x y)
  · rw [ite_eq_left (p.mpr same),ite_eq_left same]
  · rw [ite_eq_right (fun h => same (p.mp h)),ite_eq_right same]

private theorem radix_bound (r : ℕ) : 2^digitBits r ≤ 2*(r+1) := by
  cases r with
  | zero => decide
  | succ r =>
    have pos := Nat.clog_pos (by decide : 1 < (2 : ℕ)) (show 1 < r+1+1 by omega)
    have below := Nat.pow_pred_clog_lt_self 2 (show 1 < r+1+1 by omega)
    change 2^(Nat.clog 2 (r+1+1)-1) < r+1+1 at below
    change 2^Nat.clog 2 (r+1+1) ≤ _
    rw [show Nat.clog 2 (r+1+1) = Nat.clog 2 (r+1+1)-1+1 by omega,pow_succ]
    omega

private theorem site_size (r : ℕ) :
    Fintype.card (LocalInput r) + Fintype.card (LocalOutput r) + 4 ≤ (r+4)^5 := by
  let L := r+4
  have le : 2 ≤ L := by dsimp [L]; omega
  have b : digitBits r ≤ r+1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have bL : digitBits r ≤ L := by dsimp [L]; omega
  have rL : r ≤ L := by dsimp [L]; omega
  have a : 2^digitBits r ≤ L*L := (radix_bound r).trans
    (Nat.mul_le_mul le (by dsimp [L]; omega))
  have mul := Nat.mul_le_mul rL (Nat.mul_le_mul bL a)
  have o := Nat.mul_le_mul le bL
  have quad : 4 ≤ L*L := Nat.mul_le_mul le le
  simp only [LocalInput,LocalOutput,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  calc
    _ ≤ L*(L*(L*L))+L*L+L*L := Nat.add_le_add (Nat.add_le_add mul o) quad
    _ = L^4+2*(L*L) := by ring
    _ ≤ L^4+L^4 := by
      apply Nat.add_le_add_left
      exact (Nat.mul_le_mul_right (L*L) (by omega : 2 ≤ L*L)).trans_eq (by ring)
    _ = 2*L^4 := by ring
    _ ≤ L*L^4 := Nat.mul_le_mul_right _ le
    _ = L^5 := by ring

/-- The nonuniform zero-ancilla counting theorem gives one absolute-depth
radix count site per row count. The table keeps exactly the requested low
and high bits, even when arbitrary occurrence bits give a larger count. -/
theorem countSite_exists : ∃ C E D : ℕ, ∀ r,
    ∃ w, Nonempty (CountSite r w D) ∧ w ≤ C*(r+4)^E := by
  obtain ⟨C,E,H⟩ := oracle_from_zero
  refine ⟨C,5*E,35*Manuscript.depthBound+117,fun r => ?_⟩
  let u := Fintype.card (LocalInput r)
  let e : LocalInput r ≃ Fin u := Fintype.equivFin _
  obtain ⟨A,p,depth_p,wide,exact_p⟩ := H (u := u) (table r)
  let w := Fintype.card A.Wire
  let chart : ((Fin u ⊕ LocalOutput r) ⊕ A.Wire) ≃ Local r w :=
    Equiv.sumCongr (Equiv.sumCongr e.symm (Equiv.refl _)) (Fintype.equivFin A.Wire)
  refine ⟨w,⟨⟨p.map (Layer.rename chart.toEmbedding),by simpa only [depth,List.length_map] using depth_p,?_⟩⟩,?_⟩
  · intro x y
    have rel (z : LocalOutput r → Bool) :
        relabel chart (cleanInput (A := A.Wire) (basis (Sum.elim (x ∘ e.symm) z))) =
          basis (Sum.elim (Sum.elim x z) (fun _ => false)) := by
      rw [clean_basis,relabel_basis]
      congr 1
      funext j
      rcases j with (i|i)|i
      · exact congrArg x (e.symm_apply_apply i)
      · rfl
      · rfl
    rw [← rel y,rename_run,exact_p,oracle_basis,rel]
    congr 2
    funext j
    rcases j with i|i
    · rfl
    · simp only [Sum.elim_inr,table_chart e x]
  · have card_le : w ≤ Fintype.card ((Fin u ⊕ LocalOutput r) ⊕ A.Wire) := by
      rw [Fintype.card_sum]
      omega
    calc
      w ≤ C*(u+Fintype.card (LocalOutput r)+4)^E := card_le.trans wide
      _ ≤ C*((r+4)^5)^E := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (site_size r) _)
      _ = C*(r+4)^(5*E) := by rw [pow_mul]

end DepthReduction.Uniform.ShorManySumRadixPrepare

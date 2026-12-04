module

public import DepthReduction.Efficient.TerminalFactoryClocks

/-! # Width of the placed terminal catalysts and live parity writer -/

@[expose] public section

namespace DepthReduction.Efficient.TerminalBellBank

open Circuit FamilyPreparation SiteCompiler

noncomputable section

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

variable {A : Type}

private theorem bundle_card_bound {I : Type} (W : I → Type) [∀ i, Fintype (W i)]
    (f : (ts : List I) → Fintype (Bundle W ts)) (ts : List I) (c : ℕ)
    (h : ∀ i ∈ ts, Fintype.card (W i) ≤ c) :
    @Fintype.card _ (f ts) ≤ c * ts.length := by
  induction ts with
  | nil =>
    have zero := @Fintype.card_congr (Bundle W []) Empty (f []) inferInstance (Equiv.refl Empty)
    simpa using zero.le
  | cons t ts ih =>
    let : Fintype (Bundle W ts) := f ts
    have sum := @Fintype.card_congr (Bundle W (t::ts)) (W t ⊕ Bundle W ts) (f (t::ts))
      (inferInstanceAs (Fintype (W t ⊕ Bundle W ts))) (Equiv.refl _)
    rw [sum, Fintype.card_sum, List.length_cons, Nat.mul_succ]
    exact Nat.add_le_add (h t (by simp)) (ih (fun i hi => h i (by simp [hi]))) |>.trans_eq (Nat.add_comm ..)

private theorem split_lengths (p : Bank.Poly A) :
    (splitTerms p).1.length + (splitTerms p).2.length = p.length := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c,rest⟩⟩⟩ <;> simp [splitTerms] <;> omega

private theorem input_rows_length (p : Bank.Poly A) (arity : Bank.degreeLE p 10) (w : PolynomialWire p) :
    (inputRows p w).length ≤ 10 := by
  rcases w with w|w
  · change ((lowOrigin (splitTerms p).1 w).toList).length ≤ _
    cases lowOrigin (splitTerms p).1 w <;> simp
  · let ts := (splitTerms p).2
    rcases h : index MonomialWire ts w with ⟨t,port⟩
    have mem : t ∈ ts := by simpa only [h] using index_mem MonomialWire ts w
    have hi := split_high_degree p arity t mem
    change (monomialRows (index MonomialWire ts w).1 (index MonomialWire ts w).2).length ≤ _
    rw [h]
    rcases port with (m|h)|s
    · change ((maskPositions (t.2.length+1) m.val).map (literals t).get).length ≤ _
      simp only [literals,List.length_map]
      exact ((mask_sublist _ m.val).length_le.trans_eq List.length_finRange).trans hi
    · exact Nat.zero_le _
    · exact Nat.zero_le _

/-- All local widths depend only on arity. A sum makes one explicit
constant cover every allowed arity and all three kinds of low terms. -/
def factoryWidthUnit : ℕ :=
  2 + Finset.univ.sum (fun k : Fin 10 => Fintype.card (Physical k.val) + Fintype.card (CatalystExtra k.val))

private theorem local_width (k : ℕ) (hi : k < 10) :
    Fintype.card (Physical k) + Fintype.card (CatalystExtra k) ≤ factoryWidthUnit := by
  let j : Fin 10 := ⟨k,hi⟩
  let rating := fun i : Fin 10 => Fintype.card (Physical i.val) + Fintype.card (CatalystExtra i.val)
  let bound := Finset.univ.sum rating
  change _ ≤ 2 + bound
  have h : rating j ≤ bound :=
    Finset.single_le_sum (f := rating) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact Nat.le_trans h (Nat.le_add_left bound 2)

private theorem low_width_unit : 2 ≤ factoryWidthUnit := by
  unfold factoryWidthUnit
  exact Nat.le_add_right 2 _

def stageWidthFactor : ℕ := 22 * factoryWidthUnit

theorem stage_work_width (p : Bank.Poly A) (arity : Bank.degreeLE p 10) :
    Fintype.card (StageWork p) ≤ stageWidthFactor*p.length := by
  let ls := (splitTerms p).1
  let ts := (splitTerms p).2
  let cap := factoryWidthUnit
  have low : Fintype.card (LowWire ls) ≤ cap*ls.length :=
    bundle_card_bound LowTerm.Wires lowFinite ls cap (fun t _ =>
      (LowTerm.wires_le t).trans low_width_unit)
  have high (t : Monomial A) (ht : t ∈ ts) :
      Fintype.card (MonomialWire t) + Fintype.card (HighExtra t) ≤ cap :=
    local_width t.2.length (by have hi := split_high_degree p arity t ht; omega)
  have mon : Fintype.card (Bundle MonomialWire ts) ≤ cap*ts.length :=
    bundle_card_bound MonomialWire bankFinite ts cap (fun t ht =>
      (Nat.le_add_right _ _).trans (high t ht))
  have aux : Fintype.card (Bundle HighExtra ts) ≤ cap*ts.length :=
    bundle_card_bound HighExtra factoryExtraFinite ts cap (fun t ht =>
      (Nat.le_add_left _ _).trans (high t ht))
  have pol : Fintype.card (PolynomialWire p) ≤ cap*p.length := by
    change Fintype.card (LowWire ls ⊕ Bundle MonomialWire ts) ≤ _
    rw [Fintype.card_sum, ← split_lengths p, Nat.mul_add]
    exact Nat.add_le_add low mon
  have extra : Fintype.card (FactoryExtra p) ≤ cap*p.length := by
    apply aux.trans
    apply Nat.mul_le_mul_left
    rw [← split_lengths p]
    exact Nat.le_add_left _ _
  have ports : Fintype.card (LinearWriteFast.Ports (inputRows p)) ≤ 10 * Fintype.card (PolynomialWire p) := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : PolynomialWire p, 10 := by
        apply Finset.sum_le_sum
        intro w _
        simpa using input_rows_length p arity w
      _ = _ := by simp [Nat.mul_comm]
  change Fintype.card ((PolynomialWire p ⊕ FactoryExtra p) ⊕ LinearWriteFast.Ports (inputRows p)) ≤ _
  rw [Fintype.card_sum, Fintype.card_sum]
  have portCap := ports.trans (Nat.mul_le_mul_left 10 pol)
  unfold stageWidthFactor
  rw [Nat.mul_assoc]
  change _ ≤ 22 * (cap*p.length)
  omega

end
end DepthReduction.Efficient.TerminalBellBank

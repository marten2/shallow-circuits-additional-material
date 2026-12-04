module

public import DepthReduction.Exact.CatalyticQFTCRTBank
public import DepthReduction.Exact.CatalyticQFTMaskMultiply

@[expose] public section

namespace DepthReduction.Exact.CatalyticQFT

open Circuit ThresholdLayer DyadicCatalysis SubtractionPreparation

noncomputable section

def maskCRTWeight {s : ℕ} (q : Fin s → ℕ) (i : Fin s) : ℕ :=
  ∏ j ∈ Finset.univ.erase i, q j

theorem maskCRTWeight_coprime {s : ℕ} (q : Fin s → ℕ)
    (pair : Pairwise fun i j => (q i).Coprime (q j)) (i : Fin s) :
    (maskCRTWeight q i).Coprime (q i) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro j hj
  exact pair (Finset.mem_erase.mp hj).1

def maskCRTArmValue (n : ℕ) {s : ℕ} (q : Fin s → ℕ)
    (pair : Pairwise fun i j => (q i).Coprime (q j))
    (i : Fin s) (a c : ℕ) : ℕ :=
  maskCRTTable (q i) (maskCRTWeight q i) (c*(∑ j ∈ Finset.range n, a^j))
    (maskCRTWeight_coprime q pair i)

theorem maskCRTArmValue_bounds (n : ℕ) {s : ℕ} (q : Fin s → ℕ)
    (pair : Pairwise fun i j => (q i).Coprime (q j)) (pos : ∀ i, 0 < q i)
    (i : Fin s) (a c : ℕ) :
    maskCRTArmValue n q pair i (a%q i) (c%q i) < q i ∧
      maskCRTArmValue n q pair i (a%q i) (c%q i)*maskCRTWeight q i ≡
        c*(∑ j ∈ Finset.range n, a^j) [MOD q i] := by
  obtain ⟨h,eq⟩ := maskCRTTable_modEq (q i) (maskCRTWeight q i)
    ((c%q i)*(∑ j ∈ Finset.range n, (a%q i)^j))
    (maskCRTWeight_coprime q pair i) (pos i)
  exact ⟨h,eq.trans (mask_geometric_modEq n (q i) a c)⟩

abbrev CRTResidues (s b : ℕ) := Fin s × Fin b
abbrev CRTArmWords (s h n : ℕ) := ManyWords s h ⊕ ManyWords s n

def maskCRTArmTable (n s h D : ℕ) (q : Fin s → ℕ)
    (pair : Pairwise fun i j => (q i).Coprime (q j)) :
    CRTArmWords s h n → ℕ → ℕ → Bool
  | .inl (i,j), a,c => (⌈(D : ℝ)*(maskCRTArmValue n q pair i a c : ℝ)/(q i : ℝ)⌉₊).testBit j.val
  | .inr (i,j), a,c => (maskCRTArmValue n q pair i a c*maskCRTWeight q i).testBit j.val

def maskCRTArmPorts {s h n b : ℕ} (o : CRTArmWords s h n) (i : Bool × Fin b) :
    CRTResidues s b ⊕ CRTResidues s b :=
  let r := Sum.elim Prod.fst Prod.fst o
  if i.1 then .inr (r,i.2) else .inl (r,i.2)

/-- Both CRT summand banks are produced from the same paired residue
table. The left bank supplies ceilings and the right bank low words. -/
theorem maskCRTArms_clean :
    ∃ C E, ∀ n s h D b (q : Fin s → ℕ) (pair : Pairwise fun i j => (q i).Coprime (q j)),
      let O := CRTArmWords s h n
      let u := 2*b*2^(2*b)
      DecoderOracle (fun (x : CRTResidues s b ⊕ CRTResidues s b → Bool) (o : O) =>
        let r := Sum.elim Prod.fst Prod.fst o
        maskCRTArmTable n s h D q pair o
          (wordValue (fun i => x (.inl (r,i)))).toNat
          (wordValue (fun i => x (.inr (r,i)))).toNat)
        (6*manySumDepth)
        ((3*Fintype.card O*(u+1)+Fintype.card O)*(1+C*(u+7)^E)) := by
  obtain ⟨C,E,H⟩ := maskResiduePairTable_clean
  refine ⟨C,E,fun n s h D b q pair => ?_⟩
  have act := H b (maskCRTArmPorts (s := s) (h := h) (n := n) (b := b))
    (maskCRTArmTable n s h D q pair)
  exact act

/-- Run the checked many-word adder on both reconstructed banks. -/
theorem maskCRTArmSums_clean :
    ∃ C E A B P, ∀ s h n,
      DecoderOracle (fun (x : CRTArmWords s h n → Bool) =>
        Sum.elim (manySumFunction s h (x ∘ Sum.inl)) (manySumFunction s n (x ∘ Sum.inr)))
        (manySumNativeDepth+manySumNativeDepth)
        (manySumWork C E A B P s h+manySumWork C E A B P s n) := by
  obtain ⟨C,E,A,B,P,H⟩ := mask_manySum_clean
  exact ⟨C,E,A,B,P,fun s h n => (H s h).disjointPair (H s n)⟩

end

end DepthReduction.Exact.CatalyticQFT

module

public import DepthReduction.Uniform.ShorCountFixedWidth
public import DepthReduction.Uniform.ShorCountSites

/-! # Fixed blocks for the recursive count bank

A parent owns one copy of the child bank at each internal sum-tree
node. Number the subtrees in child order and put the parent last,
matching the recursive sum-tree preparation. -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountBankLayout

open Exact ShorCountScale ShorCountSites ShorCountFixedWidth

def Node (B : ℕ) : ℕ → Type
  | 0 => Empty
  | h+1 => (Fin B × Node B h) ⊕ Unit

private def unitSlot : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

@[no_expose] def nodeChart (B : ℕ) : (h : ℕ) → Node B h ≃ Fin (SumTree.nodes B h)
  | 0 => (Equiv.equivOfIsEmpty Empty (Fin 0))
  | h+1 =>
    let kids := (Equiv.prodCongr (Equiv.refl _) (nodeChart B h)).trans finProdFinEquiv
    (Equiv.sumCongr kids unitSlot).trans finSumFinEquiv

theorem nodeChart_child (B h : ℕ) (child : Fin B) (i : Node B h) :
    (nodeChart B (h+1) (.inl (child,i))).val =
      SumTree.nodes B h * child.val + (nodeChart B h i).val := by
  change (nodeChart B h i).val + SumTree.nodes B h * child.val = _
  rw [Nat.add_comm]

theorem nodeChart_root (B h : ℕ) :
    (nodeChart B (h+1) (.inr ())).val = B * SumTree.nodes B h := by
  rfl

def bankWidth (b h W : ℕ) : ℕ := SumTree.nodes (2^b) h * (childSites b * W)

def bankChart (b h W : ℕ) :
    Node (2^b) h × (RadixColumn.Site b × Fin W) ≃ Fin (bankWidth b h W) :=
  (Equiv.prodCongr (nodeChart (2^b) h) (blockChart b W)).trans finProdFinEquiv

theorem bankChart_val (b h W : ℕ) (node : Node (2^b) h) (site : RadixColumn.Site b) (j : Fin W) :
    (bankChart b h W (node,site,j)).val =
      (childSites b * W)*(nodeChart (2^b) h node).val +
        (W*((2*b)*site.1.val+site.2.val)+j.val) := by
  change (blockChart b W (site,j)).val + (childSites b*W)*(nodeChart (2^b) h node).val = _
  rw [blockChart_val,Nat.add_comm]

def nodeCountQuery (F : ℕ) : ℕ → Query
  | 0 => ShorProductCandidateTape.smallConstant 0
  | h+1 => .arithAt .add (.arithAt .mul (radixQuery F) (nodeCountQuery F h))
      (ShorProductCandidateTape.smallConstant 1)

theorem nodeCountQuery_eval (F h : ℕ) (positive : 0 < F) (t : Input)
    (large : 2 ≤ t.length) (i : ℕ) (fit : i ≤ t.length.log2) :
    (nodeCountQuery F h).eval t i = SumTree.nodes (2^(radixDigits F t.length i)) h := by
  induction h with
  | zero => exact ShorProductCandidateTape.smallConstant_eval _ _ _ (by decide)
  | succ h ih =>
    change (radixQuery F).eval t i*(nodeCountQuery F h).eval t i+
      (ShorProductCandidateTape.smallConstant 1).eval t i = _
    rw [radixQuery_eval F positive t large i fit,ih,
      ShorProductCandidateTape.smallConstant_eval _ _ _ (by decide)]
    rfl

def bankWidthQuery (F A E h : ℕ) : Query :=
  .arithAt .mul (nodeCountQuery F h) (.arithAt .mul (siteCountQuery F) (childWorkspaceQuery F A E))

theorem bankWidthQuery_eval (F A E h : ℕ) (positive : 0 < F) (t : Input)
    (large : 2 ≤ t.length) (i : ℕ) (fit : i ≤ t.length.log2) :
    let W := (levelScale F t.length (i+1))^(widthExponent F A E)
    (bankWidthQuery F A E h).eval t i = bankWidth (radixDigits F t.length i) h W := by
  change (nodeCountQuery F h).eval t i*
    ((siteCountQuery F).eval t i*(childWorkspaceQuery F A E).eval t i) = _
  rw [nodeCountQuery_eval F h positive t large i fit,siteCountQuery_eval F positive t large i fit,
    childWorkspaceQuery_eval F A E positive t large i fit]
  rfl

theorem bankWidthQuery_workspace (F A E h : ℕ) :
    ∃ C, ∀ n, (bankWidthQuery F A E h).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(bankWidthQuery F A E h).workspaceBits_le⟩

theorem bankWidth_poly (F A E N i h : ℕ) (positive : 0 < F)
    (active : cutoffExponent F ≤ levelExponent F N i) (N2 : 2 ≤ N) :
    let W := (levelScale F N (i+1))^(widthExponent F A E)
    bankWidth (radixDigits F N i) h W ≤ N^(h+4+widthExponent F A E) := by
  let b := radixDigits F N i
  let B := 2^b
  let child := levelScale F N (i+1)
  have ⟨radixTwo,childEq,_,_,_⟩ := levelScale_step positive active
  have childLe : child ≤ N := by
    change 2^(2*b) ≤ N
    have e := levelExponent_le F N (i+1) positive
    rw [levelExponent,Function.iterate_succ_apply'] at e
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) e).trans (Nat.log2_self_le (by omega))
  have Bfit : B ≤ N := by
    apply LE.le.trans _ childLe
    change B ≤ levelScale F N (i+1)
    rw [childEq]
    simpa only [pow_one] using Nat.pow_le_pow_right (by positivity : 0 < B) (show 1 ≤ 2 by decide)
  have bfit : b ≤ N := (Nat.lt_two_pow_self (n := b)).le.trans Bfit
  have nodes : SumTree.nodes B h ≤ N^h :=
    (Nat.le_succ _).trans ((Exact.SumCosetPrep.node_count_le B h radixTwo).trans (Nat.pow_le_pow_left Bfit _))
  have sites : childSites b ≤ N^4 := by
    rw [childSites,show N^4 = N^2*N^2 by ring]
    have hb : 2*b ≤ N^2 := by rw [pow_two]; exact Nat.mul_le_mul N2 bfit
    exact Nat.mul_le_mul (Nat.pow_le_pow_left Bfit _) hb
  unfold bankWidth
  rw [pow_add,pow_add, Nat.mul_assoc]
  exact Nat.mul_le_mul nodes (Nat.mul_le_mul sites (Nat.pow_le_pow_left childLe _))

end DepthReduction.Uniform.ShorCountBankLayout

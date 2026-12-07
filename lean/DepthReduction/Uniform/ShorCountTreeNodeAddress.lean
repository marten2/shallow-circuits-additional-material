module

public import DepthReduction.Uniform.ShorCountTreeLevel
public import DepthReduction.Uniform.ShorWideCorrectionTape

/-! # Source-derived physical ports of the balanced count node -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountTree

open Circuit ShorCountCombine ShorWideCorrectionTape TerminalSeedSerialize TerminalOrigins
open ShorIntervalTreeClock
open Manuscript.Pair (map_rename_rename parallel_nil_eq)

set_option backward.isDefEq.respectTransparency false

noncomputable def nodeOffset (d q : ℕ) : ℕ :=
  let n := size d
  let root := size (d+1)+1
  if q < n+1 then root+q
  else if q < (n+1)+(n+1) then root+physicalWidth d+(q-(n+1))
  else if q < width n n then q-((n+1)+(n+1))
  else root+2*physicalWidth d+(q-width n n)

noncomputable def emittedNodePort (d : ℕ) :
    Fin (phaseWidth (size d) (size d)) ↪ Wires (d+1) :=
  (emittedNodeChart (size d) (size d)).symm.toEmbedding.trans
    (Function.Embedding.inl.trans (nodeChart d).toEmbedding)

theorem emittedNodeStage_placed (d : ℕ) : emittedNodeStage d =
    (numberedNode (size d) (size d)).map (Layer.rename (emittedNodePort d)) := by
  rw [emittedNodeStage,parallel_nil_eq,emittedNodeProgram,map_rename_rename,map_rename_rename]
  rfl

theorem nodePort_number (d : ℕ) (u : Fin (phaseWidth (size d) (size d))) :
    (numbering (d+1) (emittedNodePort d u)).val = nodeOffset d u.val := by
  let e := emittedNodeChart (size d) (size d)
  obtain ⟨q,rfl⟩ := e.surjective u
  change (numbering (d+1) (nodeChart d (.inl (e.symm (e q))))).val = _
  rw [Equiv.symm_apply_apply]
  have ord := emittedNodeChart_number (size d) (size d) q
  change (e q).val = _ at ord
  rw [ord]
  rcases q with ((l|r)|t)|work
  · have a : (number (size d) (size d) (.inl (.inl l))).val = l.val := rfl
    simp only [Sum.elim_inl,a,nodeOffset,ite_eq_left l.isLt]
    change (numbering (d+1) (.inr (.inl (.inl (.inl l))))).val = _
    rw [numbering_left,numbering_root]
  · have a : (number (size d) (size d) (.inl (.inr r))).val = (size d)+1+r.val := rfl
    have right : ¬(size d)+1+r.val < (size d)+1 := by omega
    have port : (size d)+1+r.val < ((size d)+1)+((size d)+1) := by have bound := r.isLt; omega
    simp only [Sum.elim_inl,a,nodeOffset,ite_eq_right right,ite_eq_left port,Nat.add_sub_cancel_left]
    change (numbering (d+1) (.inr (.inl (.inr (.inl r))))).val = _
    rw [numbering_right,numbering_root]
    omega
  · have a : (number (size d) (size d) (.inr t)).val = ((size d)+1)+((size d)+1)+t.val := rfl
    have left : ¬((size d)+1)+((size d)+1)+t.val < (size d)+1 := by omega
    have right : ¬((size d)+1)+((size d)+1)+t.val < ((size d)+1)+((size d)+1) := by omega
    have port : ((size d)+1)+((size d)+1)+t.val < width (size d) (size d) := by
      have bound := t.isLt
      unfold width
      omega
    simp only [Sum.elim_inl,a,nodeOffset,ite_eq_right left,ite_eq_right right,ite_eq_left port,Nat.add_sub_cancel_left]
    change (numbering (d+1) (.inl t)).val = _
    rw [numbering_root]
  · have left : ¬width (size d) (size d)+(bankNumbering (bank (size d) (size d)) work).val < (size d)+1 := by unfold width; omega
    have right : ¬width (size d) (size d)+(bankNumbering (bank (size d) (size d)) work).val < ((size d)+1)+((size d)+1) := by unfold width; omega
    have scratch : ¬width (size d) (size d)+(bankNumbering (bank (size d) (size d)) work).val < width (size d) (size d) := by omega
    simp only [Sum.elim_inr,nodeOffset,ite_eq_right left,ite_eq_right right,ite_eq_right scratch,
      Nat.add_sub_cancel_left]
    change (numbering (d+1) (.inr (.inr work))).val = _
    rw [numbering_nodeWork]
    omega

private def add := Query.arithAt .add
private def sub := Query.arithAt .sub
private def mul := Query.arithAt .mul
private def k := smallQuery

/-- Subtree placement from the addresses of two leftmost leaves. Both
virtual tapes use lengths computed from levels, never a gate-list tape. -/
@[no_expose] def subtreeBaseAt (d p j : Query) : Query :=
  let width := .reindex ShorCountPrepRadix.twoPowAt d
  let total := .reindex ShorCountPrepRadix.twoPowAt (add d p)
  let first := .reindex (.pullback leafAddressAt total (blankLength total).bitQuery)
    (add (mul (add total (k 2)) (add d p)) (mul j width))
  let own := .reindex (.pullback leafAddressAt width (blankLength width).bitQuery)
    (mul (add width (k 2)) d)
  sub first own

theorem subtreeBaseAt_eval (d p j : Query) (t : Input) (i : ℕ)
    (room : 2^(d.eval t 0+p.eval t 0) ≤ t.length+2)
    (sameD : d.eval t i = d.eval t 0) (sameP : p.eval t i = p.eval t 0)
    (rank : j.eval t i < 2^p.eval t 0) :
    (subtreeBaseAt d p j).eval t i = subtreeBase (d.eval t 0) (p.eval t 0) (j.eval t i) := by
  let a := d.eval t 0
  let b := p.eval t 0
  let j' := j.eval t i
  have fit : 2^a ≤ t.length+2 := (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_right _ _)).trans room
  let w := Query.reindex ShorCountPrepRadix.twoPowAt d
  let n := Query.reindex ShorCountPrepRadix.twoPowAt (add d p)
  let tW := (blankLength w).output t
  let tN := (blankLength n).output t
  have w0 : w.eval t 0 = 2^a := ShorCountPrepRadix.twoPowAt_eval _ _ fit
  have wi : w.eval t i = 2^a := by
    change ShorCountPrepRadix.twoPowAt.eval t (d.eval t i) = _
    rw [sameD]
    exact w0
  have n0 : n.eval t 0 = 2^(a+b) := ShorCountPrepRadix.twoPowAt_eval _ _ room
  have ni : n.eval t i = 2^(a+b) := by
    change ShorCountPrepRadix.twoPowAt.eval t (d.eval t i+p.eval t i) = _
    rw [sameD,sameP]
    exact n0
  change leafAddressAt.eval tN ((n.eval t i+(k 2).eval t i)*(d.eval t i+p.eval t i)+j'*w.eval t i) -
    leafAddressAt.eval tW ((w.eval t i+(k 2).eval t i)*d.eval t i) = _
  rw [ni,wi,sameD,sameP,show (k 2).eval t i = 2 from smallQuery_eval _ _ _]
  have jfit : j'*2^a < 2^(a+b) := by
    rw [pow_add,Nat.mul_comm (2^a)]
    exact Nat.mul_lt_mul_of_pos_right rank (Nat.two_pow_pos _)
  have f := leafAddressAt_eval tN (a+b) (j'*2^a) n0 jfit
  have l := leafAddressAt_eval tW a 0 w0 (Nat.two_pow_pos _)
  change leafAddressAt.eval tN ((n.eval t 0 + 2)*(a+b)+j'*2^a) =
    inputIndex (a+b) (j'*2^a) at f
  change leafAddressAt.eval tW ((w.eval t 0 + 2)*a+0) = inputIndex a 0 at l
  rw [n0] at f
  rw [w0,Nat.add_zero] at l
  rw [f,l,← subtreeBase_from_leaf _ _ _ rank,Nat.add_sub_cancel]

/-- An arithmetic evaluator of any local count-node wire. -/
@[no_expose] def nodeOffsetAt (d q : Query) : Query :=
  let n := .reindex ShorCountPrepRadix.twoPowAt d
  let child := add n (k 1)
  let children := add child child
  let root := add (mul (k 2) n) (k 1)
  let logical := add children root
  let work := physicalWidthQuery d
  chooseQuery (lessQuery q child) (add root q)
    (chooseQuery (lessQuery q children) (add (add root work) (sub q child))
      (chooseQuery (lessQuery q logical) (sub q children)
        (add (add root (mul (k 2) work)) (sub q logical))))

theorem nodeOffsetAt_eval (d q : Query) (t : Input) (i : ℕ)
    (room : 2^d.eval t i ≤ t.length+2) :
    (nodeOffsetAt d q).eval t i = nodeOffset (d.eval t i) (q.eval t i) := by
  have choose (a b yes no : Query) :
      (chooseQuery (lessQuery a b) yes no).eval t i =
        if a.eval t i < b.eval t i then yes.eval t i else no.eval t i := by
    have bit : (lessQuery a b).eval t i ≤ 1 := by rw [lessQuery_eval]; exact Bool.toNat_le _
    rw [chooseQuery_eval _ _ _ _ _ bit,lessQuery_eval]
    split <;> simp_all
  simp only [nodeOffsetAt,nodeOffset,choose,add,sub,mul,Query.eval,Arith.eval,k,
    smallQuery_eval,ShorCountPrepRadix.twoPowAt_eval _ _ room,physicalWidthQuery_eval _ _ _ room,size_pow,pow_succ,
    width,Nat.mul_comm 2,Nat.mul_two]

theorem subtreeBaseAt_workspace (d p j : Query) :
    ∃ C, ∀ n, (subtreeBaseAt d p j).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(subtreeBaseAt d p j).workspaceBits_le⟩

theorem nodeOffsetAt_workspace (d q : Query) :
    ∃ C, ∀ n, (nodeOffsetAt d q).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(nodeOffsetAt d q).workspaceBits_le⟩

end DepthReduction.Uniform.ShorCountTree

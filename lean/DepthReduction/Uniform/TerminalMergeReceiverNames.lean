module

public import DepthReduction.Manuscript.MergeChain
public import DepthReduction.Uniform.TerminalSeedSerializeTerm
public import Mathlib.Combinatorics.Colex
public import Mathlib.Data.Nat.Pairing

/-! # Arithmetic names for the merge pass

Constructor tags distinguish the disjoint registers. The coordinates of
each name are the old wire name, monomial address, finite subset mask or
catalyst coordinate already used by the merge construction. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Manuscript Manuscript.Merge Manuscript.Pair Manuscript.Pair.PairData
open TerminalSeedSerialize

@[no_expose] def pairQuery (a b : Query) : Query :=
  chooseQuery (lessQuery a b)
    (.arithAt .add (.arithAt .mul b b) a)
    (.arithAt .add (.arithAt .add (.arithAt .mul a a) a) b)

theorem pairQuery_eval (a b : Query) (t : Input) (pos : ℕ) :
    (pairQuery a b).eval t pos = Nat.pair (a.eval t pos) (b.eval t pos) := by
  rw [pairQuery, chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _)]
  by_cases h : a.eval t pos < b.eval t pos <;> simp [lessQuery_eval, h, Nat.pair, Query.eval, Arith.eval]

def retTag : Merge.Ret → ℕ
  | .w0Z => 0
  | .w1X => 1
  | .w1Z => 2
  | .w2X => 3

theorem retTag_injective : Function.Injective retTag := by
  intro a b h
  cases a <;> cases b <;> simp [retTag] at h ⊢

def monoName (m : Mono) : ℕ := Nat.pair m.1 m.2

theorem monoName_injective : Function.Injective monoName := by
  exact Nat.pairEquiv.injective

def receiverName {c : ActiveChain} (old : c.Register → ℕ) : Merge.Receiver c → ℕ
  | .edge left right => Nat.pair 0 (Nat.pair (monoName left) (monoName right))
  | .host m => Nat.pair 1 (monoName m)
  | .label j a => Nat.pair 2 (Nat.pair j (old a))
  | .ret r j a => Nat.pair 3 (Nat.pair (retTag r) (Nat.pair j (old a)))
  | .retM r j a m => Nat.pair 4 (Nat.pair (retTag r) (Nat.pair j (Nat.pair (old a) (monoName m))))

theorem receiverName_injective {c : ActiveChain} (old : c.Register → ℕ)
    (inj : Function.Injective old) : Function.Injective (receiverName old) := by
  intro a b h
  cases a <;> cases b <;>
    simp [receiverName, monoName_injective.eq_iff, retTag_injective.eq_iff, inj.eq_iff] at h ⊢ <;> exact h

def subsetName {n : ℕ} (s : CatalystSplitting.Subsets n) : ℕ :=
  ∑ i ∈ s.val, 2 ^ i.val

theorem subsetName_injective {n : ℕ} : Function.Injective (subsetName (n := n)) := by
  intro a b h
  let e : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  change (∑ i ∈ a.val, 2^e i) = (∑ i ∈ b.val, 2^e i) at h
  have eq : (∑ i ∈ a.val.map e, 2^i) = ∑ i ∈ b.val.map e, 2^i := by
    simpa only [Finset.sum_map] using h
  have same := Finset.geomSum_injective (n := 2) le_rfl eq
  exact Subtype.ext (Finset.map_injective e same)

def catalystName {k : ℕ} (r : CatalystSplitting.Reg k) : ℕ :=
  Nat.pair (subsetName r.1) r.2.val

theorem catalystName_injective {k : ℕ} : Function.Injective (catalystName (k := k)) := by
  intro a b h
  rw [catalystName, catalystName, Nat.pair_eq_pair] at h
  exact Prod.ext (subsetName_injective h.1) (ZMod.val_injective _ h.2)

noncomputable def pairWireName {P : PairData} (wire : P.Y → ℕ) : PairWire P → ℕ
  | .data a => Nat.pair 0 (wire a)
  | .port a => Nat.pair 1 (wire a)
  | .work a => Nat.pair 2 (wire a)
  | .pre a => Nat.pair 3 (wire a.val)
  | .lab a => Nat.pair 4 (wire a.val)
  | .outer1 i r => Nat.pair 5 (Nat.pair i.1.val (catalystName r))
  | .outer2 i r => Nat.pair 6 (Nat.pair i.1.val (catalystName r))
  | .inner i S τ r w => Nat.pair 7 (Nat.pair i.1.val (Nat.pair (subsetName S)
      (Nat.pair τ.1.val (Nat.pair r.val (catalystName w)))))

theorem pairWireName_injective {P : PairData} (wire : P.Y → ℕ)
    (inj : Function.Injective wire) : Function.Injective (pairWireName wire) := by
  intro a b h
  cases a <;> cases b <;>
    simp [pairWireName] at h
  case data.data => exact congrArg PairWire.data (inj h)
  case port.port => exact congrArg PairWire.port (inj h)
  case work.work => exact congrArg PairWire.work (inj h)
  case pre.pre => exact congrArg PairWire.pre (Subtype.ext (inj h))
  case lab.lab => exact congrArg PairWire.lab (Subtype.ext (inj h))
  case outer1.outer1 i r i' r' =>
    have same : i = i' := Subtype.ext (Fin.ext h.1)
    subst i'
    rw [catalystName_injective h.2]
  case outer2.outer2 i r i' r' =>
    have same : i = i' := Subtype.ext (Fin.ext h.1)
    subst i'
    rw [catalystName_injective h.2]
  case inner.inner i s t r w i' s' t' r' w' =>
    have same : i = i' := Subtype.ext (Fin.ext h.1)
    subst i'
    have subset : s = s' := subsetName_injective h.2.1
    subst s'
    have tau : t = t' := Subtype.ext (ZMod.val_injective _ h.2.2.1)
    subst t'
    have factor : r = r' := Fin.ext h.2.2.2.1
    subst r'
    rw [catalystName_injective h.2.2.2.2]

noncomputable def pairName {c : ActiveChain} (old : c.Register → ℕ) (w : Merge.PairRes c) : ℕ :=
  Nat.pair w.1.val (pairWireName (P := pairData c w.1) (fun a => old (show ActiveY c w.1 from a).val) w.2.val)

theorem pairName_injective {c : ActiveChain} (old : c.Register → ℕ)
    (inj : Function.Injective old) : Function.Injective (pairName old) := by
  rintro ⟨j,w⟩ ⟨j',w'⟩ h
  rw [pairName, pairName, Nat.pair_eq_pair] at h
  have same : j = j' := Fin.ext h.1
  subst j'
  have eq : w = w' := Subtype.ext ((pairWireName_injective _
    (fun _ _ h => Subtype.ext (inj h))) h.2)
  rw [eq]

def retName {c : ActiveChain} (old : c.Register → ℕ) (x : Merge.RetT c) : ℕ :=
  Nat.pair x.1.val (Nat.pair (retTag x.2.val.1) (old x.2.val.2.val))

theorem retName_injective {c : ActiveChain} (old : c.Register → ℕ)
    (inj : Function.Injective old) : Function.Injective (retName old) := by
  rintro ⟨j,x⟩ ⟨j',x'⟩ h
  rw [retName, retName, Nat.pair_eq_pair, Nat.pair_eq_pair] at h
  have same : j = j' := Fin.ext h.1
  subst j'
  have eq : x = x' := Subtype.ext (Prod.ext (retTag_injective h.2.1) (Subtype.ext (inj h.2.2)))
  rw [eq]

noncomputable def symbolicName {c : ActiveChain} (old : c.Register → ℕ) : Merge.Sym c → ℕ
  | .old a => Nat.pair 0 (old a)
  | .wire w => Nat.pair 1 (pairName old w)
  | .all w => Nat.pair 2 (pairName old w)
  | .recv w r => Nat.pair 3 (Nat.pair (pairName old w) (receiverName old r))
  | .ret x => Nat.pair 4 (retName old x)

theorem symbolicName_injective {c : ActiveChain} (old : c.Register → ℕ)
    (inj : Function.Injective old) : Function.Injective (symbolicName old) := by
  intro a b h
  cases a <;> cases b <;>
    simp [symbolicName, (pairName_injective old inj).eq_iff, (retName_injective old inj).eq_iff,
      (receiverName_injective old inj).eq_iff, inj.eq_iff] at h ⊢ <;> exact h

/-- Positions mentioned by the merged polynomial have arithmetic names.
Preparation scratch is outside this output and has no name here. -/
noncomputable def positionName {c : ActiveChain} (old : c.Register → ℕ) : Merge.Pos c → Option ℕ
  | .inl a => some (Nat.pair 0 (old a))
  | .inr (.inl w) => some (Nat.pair 1 (pairName old w))
  | .inr (.inr (.inl ⟨w,k⟩)) => some (Nat.pair 2 (Nat.pair (pairName old w) k.val))
  | .inr (.inr (.inr (.inl x))) => some (Nat.pair 3 (retName old x))
  | .inr (.inr (.inr (.inr _))) => none

end DepthReduction.Uniform.TerminalMergeReceiver

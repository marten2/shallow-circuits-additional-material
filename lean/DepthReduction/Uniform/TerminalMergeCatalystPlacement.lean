module

public import DepthReduction.Uniform.TerminalMergeCatalystData

/-! # The common placement of canonical catalyst templates -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  CatalystSplitting

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

abbrev CanonicalSiteWires {c : ActiveChain} (a : CatalystSite c) :=
  Reg (catalystSiteArity a-1+1) ⊕ CanonicalKappaAnc (catalystSiteArity a-1)

def canonicalSiteReg {c : ActiveChain} (a : CatalystSite c) :
    Reg (catalystSiteArity a-1+1) ≃ Reg (catalystSiteArity a) :=
  Equiv.cast (congrArg Reg (Nat.sub_add_cancel (catalystSiteArity_pos a)))

/-- The canonical family needs its own seed and work, in addition to
all of the original physical resources. -/
abbrev CanonicalMergeWidth (s : RoundState) :=
  (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain) +
    (catalystTotalWidth s.chain canonicalSeedWidth + catalystTotalWidth s.chain canonicalWorkWidth)

abbrev CanonicalMergeOldWidth (s : RoundState) :=
  (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)

def canonicalSiteTail (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) :
    (Σ a : CatalystSite s.chain, CanonicalSiteWires a) →
      Fin (CanonicalMergeOldWidth s) ⊕ CanonicalSeedSlots s.chain ⊕ CanonicalWorkSlots s.chain
  | ⟨a,.inl q⟩ => .inl (alignedPrepAmbient s h rows order old inj
      (.inr (.inl ⟨a.1,(pairData s.chain a.1).catRes a.2 (canonicalSiteReg a q)⟩)))
  | ⟨a,.inr (.inl q)⟩ => .inr (.inl ⟨a,q⟩)
  | ⟨a,.inr (.inr q)⟩ => .inr (.inr ⟨a,q⟩)

private theorem canonicalDataFamily_injective (c : ActiveChain) :
    Function.Injective (fun x : Σ a : CatalystSite c, Reg (catalystSiteArity a-1+1) =>
      (⟨x.1.1,(pairData c x.1.1).catRes x.1.2 (canonicalSiteReg x.1 x.2)⟩ : PairRes c)) := by
  rintro ⟨⟨J,ρ⟩,q⟩ ⟨⟨K,σ⟩,r⟩ eq
  have pairs := congrArg Sigma.fst eq
  change J = K at pairs
  subst K
  let P := pairData c J
  have ctl : P.catRes ρ (canonicalSiteReg ⟨J,ρ⟩ q) = P.catRes σ (canonicalSiteReg ⟨J,σ⟩ r) :=
    eq_of_heq (Sigma.mk.inj_iff.mp eq).2
  have wires : (⟨ρ,canonicalSiteReg ⟨J,ρ⟩ q⟩ : Σ p : P.CatIdx, Reg (P.catArity p)) =
      ⟨σ,canonicalSiteReg ⟨J,σ⟩ r⟩ := P.catWire_injective (congrArg Subtype.val ctl)
  obtain ⟨rfl,same⟩ := Sigma.mk.inj_iff.mp wires
  obtain rfl := (canonicalSiteReg ⟨J,ρ⟩).injective (eq_of_heq same)
  rfl

theorem canonicalSiteTail_injective (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) :
    Function.Injective (canonicalSiteTail s h rows order old inj) := by
  rintro ⟨a,q | q | q⟩ ⟨b,r | r | r⟩ eq <;>
    simp only [canonicalSiteTail,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at eq
  · have eq := (alignedPrepAmbient s h rows order old inj).injective eq
    have heads := Sum.inl.inj (Sum.inr.inj eq)
    have complete := canonicalDataFamily_injective s.chain (a₁ := ⟨a,q⟩) (a₂ := ⟨b,r⟩) heads
    exact congrArg (fun x : Σ a : CatalystSite s.chain, Reg (catalystSiteArity a-1+1) =>
      (⟨x.1,.inl x.2⟩ : Σ a : CatalystSite s.chain, CanonicalSiteWires a)) complete
  · exact congrArg (fun x : CanonicalSeedSlots s.chain => (⟨x.1,.inr (.inl x.2)⟩ : Σ a : CatalystSite s.chain, CanonicalSiteWires a))
      eq
  · exact congrArg (fun x : CanonicalWorkSlots s.chain => (⟨x.1,.inr (.inr x.2)⟩ : Σ a : CatalystSite s.chain, CanonicalSiteWires a))
      eq

/-- Every template wire has a unique address, jointly across sites.
The original graph/control addresses are retained on the data branch. -/
def canonicalSiteFamilyPlace (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) :
    (Σ a : CatalystSite s.chain, CanonicalSiteWires a) ↪ Fin (CanonicalMergeWidth s) :=
  (Function.Embedding.mk (canonicalSiteTail s h rows order old inj) (canonicalSiteTail_injective s h rows order old inj)).trans
    (canonicalCatalystAllocation old inj (CanonicalMergeOldWidth s))

def canonicalSitePlace (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (a : CatalystSite s.chain) :
    CanonicalSiteWires a ↪ Fin (CanonicalMergeWidth s) :=
  (Function.Embedding.sigmaMk a).trans (canonicalSiteFamilyPlace s h rows order old inj)

theorem canonicalSitePlace_data (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (a : CatalystSite s.chain)
    (q : Reg (catalystSiteArity a-1+1)) :
    (canonicalSitePlace s h rows order old inj a (.inl q)).val =
      (alignedPrepAmbient s h rows order old inj
        (.inr (.inl ⟨a.1,(pairData s.chain a.1).catRes a.2 (canonicalSiteReg a q)⟩))).val :=
  canonicalCatalystAllocation_old old inj _ _

theorem canonicalSitePlace_seed (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (a : CatalystSite s.chain)
    (q : PrepInput (catalystSiteArity a-1)) :
    canonicalSitePlace s h rows order old inj a (.inr (.inl q)) =
      canonicalCatalystAllocation old inj (CanonicalMergeOldWidth s) (.inr (.inl ⟨a,q⟩)) := rfl

theorem canonicalSitePlace_work (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (a : CatalystSite s.chain)
    (q : PrepWork (catalystSiteArity a-1)) :
    canonicalSitePlace s h rows order old inj a (.inr (.inr q)) =
      canonicalCatalystAllocation old inj (CanonicalMergeOldWidth s) (.inr (.inr ⟨a,q⟩)) := rfl

end

end DepthReduction.Uniform.TerminalMergeReceiver

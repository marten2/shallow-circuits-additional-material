module

public import DepthReduction.Uniform.TerminalMergeCatalystWeights
public import DepthReduction.Uniform.TerminalMergePrepSwapOuterTwoLinks

/-! # The common source rectangle for all catalyst swaps -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit Manuscript Merge Manuscript.Pair PairData TerminalMergeRecords TerminalMergeSchedule

noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev CatalystSwapSite (c : ActiveChain) :=
  Σ a : CatalystSite c, Σ S : CatalystSplitting.Subsets (catalystSiteArity a),
    SwapPairs (Popout.catReg (catalystSiteArity_pos a) S)

def catalystSwapInner {c : ActiveChain} (a : CatalystSite c) : Bool :=
  match a.2 with
  | .inl _ | .inr (.inl _) => false
  | .inr (.inr _) => true

/-- Select the lower endpoint of a genuine A transposition. All empty-mask,
out-of-register, and fixed-point positions return none. -/
def catalystSwapAt {c : ActiveChain} (a : CatalystSite c) (mask lower : ℕ) :
    Option (CatalystSwapSite c) :=
  if pos : 0 < mask then
    if maskFit : mask < 2^catalystSiteArity a then
      if lower < 2^catalystSiteArity a then
        let S := subsetFromName (catalystSiteArity a) mask pos maskFit
        let u : ZMod (2^catalystSiteArity a) := lower
        if sw : u.val < ((Popout.catReg (catalystSiteArity_pos a) S).A u).val then
          some ⟨a,S,⟨u,sw⟩⟩
        else none
      else none
    else none
  else none

theorem catalystSwapAt_decode {c : ActiveChain} (a : CatalystSite c) (mask lower : ℕ)
    (p : CatalystSwapSite c) (hit : catalystSwapAt a mask lower = some p) :
    p.1 = a ∧ subsetName p.2.1 = mask ∧ p.2.2.val.val = lower := by
  unfold catalystSwapAt at hit
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  dsimp only at hit
  split at hit <;> try contradiction
  rename_i pos maskFit wireFit key
  obtain rfl := Option.some.inj hit
  exact ⟨rfl,subsetFromName_spec _ _ pos maskFit,by rw [ZMod.val_natCast,Nat.mod_eq_of_lt wireFit]⟩

theorem catalystSwapAt_encode {c : ActiveChain} (p : CatalystSwapSite c) :
    catalystSwapAt p.1 (subsetName p.2.1) p.2.2.val.val = some p := by
  rcases p with ⟨a,S,u⟩
  have pos := subsetName_positive S
  have maskFit := subsetName_lt S
  have wireFit := u.val.val_lt
  have mask : subsetFromName (catalystSiteArity a) (subsetName S) pos maskFit = S :=
    subsetName_injective (subsetFromName_spec ..)
  have wire : ((u.val.val : ℕ) : ZMod (2^catalystSiteArity a)) = u.val := ZMod.natCast_zmod_val _
  unfold catalystSwapAt
  rw [dite_eq_left pos,dite_eq_left maskFit]
  let recovered := subsetFromName (catalystSiteArity a) (subsetName S) pos maskFit
  let e := u.val.val
  change (if e < 2^catalystSiteArity a then
      if h : (e : ZMod (2^catalystSiteArity a)).val <
          ((Popout.catReg (catalystSiteArity_pos a) recovered).A (e : ZMod (2^catalystSiteArity a))).val then
        some (⟨a,recovered,⟨(e : ZMod (2^catalystSiteArity a)),h⟩⟩ : CatalystSwapSite c)
      else none else none) = some ⟨a,S,u⟩
  rw [ite_eq_left wireFit,show recovered = S from mask,show (e : ZMod (2^catalystSiteArity a)) = u.val from wire,
    dite_eq_left u.property]

def catalystSwapRes {c : ActiveChain} (p : CatalystSwapSite c) (high : Bool) : Res c :=
  let u := p.2.2.val
  let K := Popout.catReg (catalystSiteArity_pos p.1) p.2.1
  .inl ⟨p.1.1,(pairData c p.1.1).catRes p.1.2 (p.2.1,if high then K.A u else u)⟩

theorem catalystSwapRes_injective (c : ActiveChain) :
    Function.Injective (fun p : CatalystSwapSite c × Bool => catalystSwapRes p.1 p.2) := by
  rintro ⟨⟨⟨J,ρ⟩,S,u⟩,b⟩ ⟨⟨⟨J',ρ'⟩,T,v⟩,d⟩ h
  let P := pairData c J.val
  let Q := pairData c J'.val
  let x := if b then (Popout.catReg (catalystSiteArity_pos ⟨J,ρ⟩) S).A u.val else u.val
  let y := if d then (Popout.catReg (catalystSiteArity_pos ⟨J',ρ'⟩) T).A v.val else v.val
  have families : (⟨J,P.catRes ρ (S,x)⟩ : PairRes c) = ⟨J',Q.catRes ρ' (T,y)⟩ := Sum.inl.inj h
  obtain ⟨same,hit⟩ := Sigma.mk.inj_iff.mp families
  subst J'
  have wires : P.catWire ρ (S,x) = P.catWire ρ' (T,y) := congrArg Subtype.val (eq_of_heq hit)
  have coords : (⟨ρ,(S,x)⟩ : Σ ρ : P.CatIdx, CatalystSplitting.Reg (P.catArity ρ)) = ⟨ρ',(T,y)⟩ :=
    P.catWire_injective (a₁ := ⟨ρ,(S,x)⟩) (a₂ := ⟨ρ',(T,y)⟩) wires
  obtain ⟨same,matchPair⟩ := Sigma.mk.inj_iff.mp coords
  subst ρ'
  obtain ⟨same,matchCoord⟩ := Prod.mk.inj (eq_of_heq matchPair)
  subst T
  let K := Popout.catReg (P.catArity_pos ρ) S
  cases b <;> cases d
  · have eq : u.val = v.val := matchCoord
    cases Subtype.ext eq
    rfl
  · exact (swapPairs_lo_ne_hi K u v matchCoord).elim
  · exact (swapPairs_lo_ne_hi K v u matchCoord.symm).elim
  · have eq : u.val = v.val := K.A.injective matchCoord
    cases Subtype.ext eq
    rfl

def catalystSwapLink {c : ActiveChain} {N : ℕ} (place : Res c ↪ Fin N)
    (p : CatalystSwapSite c) : Gate (Fin N) :=
  .cnot (place (catalystSwapRes p true)) (place (catalystSwapRes p false)) (by
    intro h
    have same := (catalystSwapRes_injective c) (a₁ := (p,true)) (a₂ := (p,false)) (place.injective h)
    exact Bool.false_ne_true (congrArg Prod.snd same.symm))

theorem catalystSwapLink_disjoint {c : ActiveChain} {N : ℕ} (place : Res c ↪ Fin N)
    {p q : CatalystSwapSite c} (different : p ≠ q) :
    Disjoint (catalystSwapLink place p).support (catalystSwapLink place q).support := by
  have unequal (b b' : Bool) : place (catalystSwapRes p b) ≠ place (catalystSwapRes q b') := fun h =>
    different (congrArg Prod.fst ((catalystSwapRes_injective c) (a₁ := (p,b)) (a₂ := (q,b')) (place.injective h)))
  simp only [catalystSwapLink,Gate.support,Finset.disjoint_left,Finset.mem_insert,Finset.mem_singleton]
  intro k pk qk
  rcases pk with rfl | rfl <;> rcases qk with eq | eq <;> exact unequal _ _ eq

end

end DepthReduction.Uniform.TerminalMergeReceiver

module

public import DepthReduction.Uniform.TerminalMergeCandidateScheduleCoverage
public import DepthReduction.Uniform.TerminalOrdinaryRetirementBanks

/-! # Multiplicity of first-stage base terms

Check a bijection of source occurrences before mapping them to
possibly equal symbolic monomials. This distinguishes a permutation
of the emitted polynomial from mere membership coverage.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeReceiver TerminalMergeBanks

noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] PairData.k1

abbrev BaseDescriptor (P : PairData) :=
  Σ m : P.T1, CatalystSplitting.Subsets (P.k1 m) × Fin (P.k1 m) × ZMod (2^(P.k1 m))

def baseDescriptorIndex {P : PairData} (bound : ℕ) (x : BaseDescriptor P) : ℕ :=
  slotIndex bound x.1.val.val (subsetName x.2.1) x.2.2.1.val (x.2.2.2.val/2)

def baseDescriptorDigits (P : PairData) (bound mono subset literal even : ℕ) :
    Option (BaseDescriptor P) :=
  if h : mono < P.D1.length then
    let d := (P.D1.get ⟨mono,h⟩).length
    if guard : inRectangle bound d subset literal even then
      let m : P.T1 := ⟨⟨mono,h⟩,List.ne_nil_of_length_pos (by have := guard.2.1; omega)⟩
      some ⟨m,subsetFromName d subset guard.2.2.1 guard.2.2.2.1,⟨literal,guard.2.1⟩,
        (2*even : ℕ)⟩
    else none
  else none

def decodeBaseDescriptor (P : PairData) (bound slot : ℕ) : Option (BaseDescriptor P) :=
  let x := slot / 2^bound
  let y := x / (bound+1)
  baseDescriptorDigits P bound (y/2^bound) (y%2^bound) (x%(bound+1)) (slot%2^bound)

def baseDescriptorAdmitted {P : PairData} (bound : ℕ) (x : BaseDescriptor P) : Prop :=
  P.k1 x.1 ≤ bound ∧ Popout.oddBit (P.k1_pos x.1) x.2.2.2 = false

theorem decodeBaseDescriptor_recovers (P : PairData) (bound slot : ℕ) (a : BaseDescriptor P)
    (h : decodeBaseDescriptor P bound slot = some a) :
    baseDescriptorIndex bound a = slot ∧ baseDescriptorAdmitted bound a := by
  unfold decodeBaseDescriptor baseDescriptorDigits at h
  dsimp only at h
  split at h
  · rename_i hm
    split at h
    · rename_i guard
      cases h
      have coordBound := guard.2.2.2.2
      simp only [baseDescriptorIndex,baseDescriptorAdmitted,ZMod.val_natCast,Nat.mod_eq_of_lt coordBound,
        subsetFromName_spec,oddBit_eq]
      refine ⟨?_,guard.1,?_⟩
      · have addr := slotIndex_decode bound slot
        dsimp only at addr
        rwa [show 2*(slot%2^bound)/2 = slot%2^bound by omega]
      · simp
    · cases h
  · cases h

theorem decodeBaseDescriptor_index (P : PairData) (bound : ℕ) (a : BaseDescriptor P)
    (valid : baseDescriptorAdmitted bound a) :
    decodeBaseDescriptor P bound (baseDescriptorIndex bound a) = some a := by
  rcases a with ⟨m,S,p,u⟩
  obtain ⟨deg,even⟩ := valid
  change P.k1 m ≤ bound at deg
  change Popout.oddBit (P.k1_pos m) u = false at even
  have cap : 2^(P.k1 m) ≤ 2^bound := Nat.pow_le_pow_right (by decide) deg
  have pm := p.isLt
  have um := u.val_lt
  have sm := subsetName_lt S
  have modEven : u.val % 2 ≠ 1 := by rwa [oddBit_eq,decide_eq_false_iff_not] at even
  have uEven : 2*(u.val/2) = u.val := by omega
  obtain ⟨mEq,sEq,pEq,uEq⟩ := digitRoundtrip bound m.val.val (subsetName S) p.val (u.val/2)
    (sm.trans_le cap) (by omega) (by omega)
  unfold baseDescriptorIndex decodeBaseDescriptor
  dsimp only at mEq sEq pEq uEq ⊢
  rw [mEq,sEq,pEq,uEq]
  unfold baseDescriptorDigits
  rw [dite_eq_left m.val.isLt]
  have good : inRectangle bound (P.k1 m) (subsetName S) p.val (u.val/2) :=
    ⟨deg,pm,subsetName_positive S,sm,by omega⟩
  rw [dite_eq_left good]
  have ss : subsetFromName (P.k1 m) (subsetName S) good.2.2.1 good.2.2.2.1 = S :=
    subsetName_injective (subsetFromName_spec _ _ _ _)
  change some (⟨m,_,p,((2*(u.val/2):ℕ) : ZMod (2^(P.k1 m)))⟩ : BaseDescriptor P) = some ⟨m,S,p,u⟩
  rw [ss,uEven,ZMod.natCast_zmod_val]

def baseDescriptorChart (P : PairData) (bound : ℕ) : List (BaseDescriptor P) := by
  classical
  exact (Finset.univ.filter (baseDescriptorAdmitted (P := P) bound)).toList

theorem baseDescriptors_perm (c : ActiveChain) (J : Fin (nPairs c)) (bound : ℕ) :
    let P := pairData c J
    ((List.range (P.D1.length*2^bound*(bound+1)*2^bound)).filterMap
      (decodeBaseDescriptor P bound)).Perm (baseDescriptorChart P bound) := by
  classical
  let P := pairData c J
  let width := P.D1.length*2^bound*(bound+1)*2^bound
  let decode := decodeBaseDescriptor P bound
  have distinct : ((List.range width).filterMap decode).Nodup := by
    apply List.Nodup.filterMap _ List.nodup_range
    intro x y a hx hy
    change decode x = some a at hx
    change decode y = some a at hy
    exact (decodeBaseDescriptor_recovers P bound x a hx).1.symm.trans
      (decodeBaseDescriptor_recovers P bound y a hy).1
  change ((List.range width).filterMap decode).Perm (baseDescriptorChart P bound)
  apply (List.perm_ext_iff_of_nodup distinct (Finset.nodup_toList _)).2
  intro a
  simp only [List.mem_filterMap,List.mem_range,Finset.mem_toList,Finset.mem_filter,
    Finset.mem_univ,true_and]
  constructor
  · rintro ⟨slot,_,h⟩
    exact (decodeBaseDescriptor_recovers P bound slot a h).2
  · intro h
    exact ⟨baseDescriptorIndex bound a,encodedSlot_inBank c J bound a.1 a.2.1 a.2.2.1 a.2.2.2 h.1,
      decodeBaseDescriptor_index P bound a h⟩

def emitBaseDescriptor (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret)
    (a : BaseDescriptor (pairData c J)) : Option (List (Sym c)) :=
  firstBaseTerm c J r ((pairData c J).wire1 a.1 a.2.2.1) a.1 a.2.1 a.2.2.1 a.2.2.2

theorem slotSpec_descriptor (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) (bound slot : ℕ) :
    slotSpec c J r bound slot =
      (decodeBaseDescriptor (pairData c J) bound slot).bind (emitBaseDescriptor c J r) := by
  unfold slotSpec baseSlotSpec decodeBaseDescriptor baseDescriptorDigits
  dsimp only
  split
  · split <;> rfl
  · rfl

theorem baseBankSpec_perm_chart (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) (bound : ℕ) :
    (baseBankSpec c J r bound).Perm
      ((baseDescriptorChart (pairData c J) bound).filterMap (emitBaseDescriptor c J r)) := by
  have p := (baseDescriptors_perm c J bound).filterMap (emitBaseDescriptor c J r)
  simpa only [baseBankSpec,List.filterMap_filterMap,← slotSpec_descriptor] using p

end

end DepthReduction.Uniform.TerminalMergeSchedule

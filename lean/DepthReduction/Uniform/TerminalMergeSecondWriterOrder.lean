module

public import DepthReduction.Uniform.TerminalMergeSecondWriterBank
public import DepthReduction.Uniform.TerminalMergeCandidateScheduleCoverage

/-! # The rectangle enumerates typed second-stage occurrences -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeReceiver TerminalMergeBanks

noncomputable section

open scoped Classical

set_option allowUnsafeReducibility true in
attribute [local reducible] PairData.k2

abbrev SecondDescriptor (P : PairData) :=
  Σ m : P.T2, CatalystSplitting.Subsets (P.k2 m) × Fin (P.k2 m) × ZMod (2^(P.k2 m))

def secondDescriptorIndex {P : PairData} (bound : ℕ) (x : SecondDescriptor P) : ℕ :=
  slotIndex bound x.1.val.val (subsetName x.2.1) x.2.2.1.val (x.2.2.2.val/2)

def secondDescriptorDigits (P : PairData) (bound mono subset literal even : ℕ) :
    Option (SecondDescriptor P) :=
  if h : mono < P.D2.length then
    let d := (P.D2.get ⟨mono,h⟩).length
    if guard : inRectangle bound d subset literal even then
      let m : P.T2 := ⟨⟨mono,h⟩,List.ne_nil_of_length_pos (by have := guard.2.1; omega)⟩
      some ⟨m,subsetFromName d subset guard.2.2.1 guard.2.2.2.1,⟨literal,guard.2.1⟩,
        (2*even : ℕ)⟩
    else none
  else none

def decodeSecondDescriptor (P : PairData) (bound slot : ℕ) : Option (SecondDescriptor P) :=
  let x := slot / 2^bound
  let y := x / (bound+1)
  secondDescriptorDigits P bound (y/2^bound) (y%2^bound) (x%(bound+1)) (slot%2^bound)

def secondDescriptorAdmitted {P : PairData} (bound : ℕ) (x : SecondDescriptor P) : Prop :=
  P.k2 x.1 ≤ bound ∧ Popout.oddBit (P.k2_pos x.1) x.2.2.2 = false

theorem decodeSecondDescriptor_recovers (P : PairData) (bound slot : ℕ) (a : SecondDescriptor P)
    (h : decodeSecondDescriptor P bound slot = some a) :
    secondDescriptorIndex bound a = slot ∧ secondDescriptorAdmitted bound a := by
  unfold decodeSecondDescriptor secondDescriptorDigits at h
  dsimp only at h
  split at h
  · rename_i hm
    split at h
    · rename_i guard
      cases h
      have coordBound := guard.2.2.2.2
      simp only [secondDescriptorIndex,secondDescriptorAdmitted,ZMod.val_natCast,Nat.mod_eq_of_lt coordBound,
        subsetFromName_spec,oddBit_eq]
      refine ⟨?_,guard.1,?_⟩
      · have addr := slotIndex_decode bound slot
        dsimp only at addr
        rwa [show 2*(slot%2^bound)/2 = slot%2^bound by omega]
      · simp
    · cases h
  · cases h

theorem decodeSecondDescriptor_index (P : PairData) (bound : ℕ) (a : SecondDescriptor P)
    (valid : secondDescriptorAdmitted bound a) :
    decodeSecondDescriptor P bound (secondDescriptorIndex bound a) = some a := by
  rcases a with ⟨m,S,p,u⟩
  obtain ⟨deg,even⟩ := valid
  change P.k2 m ≤ bound at deg
  change Popout.oddBit (P.k2_pos m) u = false at even
  have cap : 2^(P.k2 m) ≤ 2^bound := Nat.pow_le_pow_right (by decide) deg
  have pm := p.isLt
  have um := u.val_lt
  have sm := subsetName_lt S
  have modEven : u.val % 2 ≠ 1 := by rwa [oddBit_eq,decide_eq_false_iff_not] at even
  have uEven : 2*(u.val/2) = u.val := by omega
  obtain ⟨mEq,sEq,pEq,uEq⟩ := digitRoundtrip bound m.val.val (subsetName S) p.val (u.val/2)
    (sm.trans_le cap) (by omega) (by omega)
  unfold secondDescriptorIndex decodeSecondDescriptor
  dsimp only at mEq sEq pEq uEq ⊢
  rw [mEq,sEq,pEq,uEq]
  unfold secondDescriptorDigits
  rw [dite_eq_left m.val.isLt]
  have good : inRectangle bound (P.k2 m) (subsetName S) p.val (u.val/2) :=
    ⟨deg,pm,subsetName_positive S,sm,by omega⟩
  rw [dite_eq_left good]
  have ss : subsetFromName (P.k2 m) (subsetName S) good.2.2.1 good.2.2.2.1 = S :=
    subsetName_injective (subsetFromName_spec _ _ _ _)
  change some (⟨m,_,p,((2*(u.val/2):ℕ) : ZMod (2^(P.k2 m)))⟩ : SecondDescriptor P) = some ⟨m,S,p,u⟩
  rw [ss,uEven,ZMod.natCast_zmod_val]

def secondDescriptorChart (P : PairData) (bound : ℕ) : List (SecondDescriptor P) := by
  classical
  exact (Finset.univ.filter (secondDescriptorAdmitted (P := P) bound)).toList

theorem secondEncodedSlot_inBank (c : ActiveChain) (J : Fin (nPairs c)) (bound : ℕ)
    (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (p : Fin ((pairData c J).k2 m)) (u : ZMod (2^((pairData c J).k2 m)))
    (degreeFit : (pairData c J).k2 m ≤ bound) :
    slotIndex bound m.val.val (subsetName S) p.val (u.val/2) <
      (pairData c J).D2.length*2^bound*(bound+1)*2^bound := by
  have strictly (x y k r : ℕ) (xy : x < y) (rk : r < k) : x*k+r < y*k := by
    calc
      x*k+r < x*k+k := Nat.add_lt_add_left rk _
      _ = (x+1)*k := by rw [Nat.add_mul,Nat.one_mul]
      _ ≤ y*k := Nat.mul_le_mul_right _ xy
  have powLe := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) degreeFit
  have sFit := (subsetName_lt S).trans_le powLe
  have pFit := p.isLt
  have uFit := u.val_lt.trans_le powLe
  exact strictly _ _ _ _ (strictly _ _ _ _ (strictly _ _ _ _ m.val.isLt sFit) (by omega)) (by omega)

theorem secondDescriptors_perm (c : ActiveChain) (J : Fin (nPairs c)) (bound : ℕ) :
    let P := pairData c J
    ((List.range (P.D2.length*2^bound*(bound+1)*2^bound)).filterMap
      (decodeSecondDescriptor P bound)).Perm (secondDescriptorChart P bound) := by
  classical
  let P := pairData c J
  let width := P.D2.length*2^bound*(bound+1)*2^bound
  let decode := decodeSecondDescriptor P bound
  have distinct : ((List.range width).filterMap decode).Nodup := by
    apply List.Nodup.filterMap _ List.nodup_range
    intro x y a hx hy
    change decode x = some a at hx
    change decode y = some a at hy
    exact (decodeSecondDescriptor_recovers P bound x a hx).1.symm.trans
      (decodeSecondDescriptor_recovers P bound y a hy).1
  change ((List.range width).filterMap decode).Perm (secondDescriptorChart P bound)
  apply (List.perm_ext_iff_of_nodup distinct (Finset.nodup_toList _)).2
  intro a
  simp only [List.mem_filterMap,List.mem_range,Finset.mem_toList,Finset.mem_filter,
    Finset.mem_univ,true_and]
  constructor
  · rintro ⟨slot,_,h⟩
    exact (decodeSecondDescriptor_recovers P bound slot a h).2
  · intro h
    exact ⟨secondDescriptorIndex bound a,secondEncodedSlot_inBank c J bound a.1 a.2.1 a.2.2.1 a.2.2.2 h.1,
      decodeSecondDescriptor_index P bound a h⟩

/-- The receiving target is computed from the selected occurrence.
Two occurrences that write the same monomial still have separate keys. -/
def emitSecondDescriptor (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret)
    (a : SecondDescriptor (pairData c J)) : Poly (Sym c) :=
  let b := (pairData c J).wire2 a.1 a.2.2.1
  if active : retActive c J r b = true then
    if a.2.2.1 ∈ a.2.1.val then
      let target : Sym c := .ret ⟨J,⟨(r,b),active⟩⟩
      (secondPieceAt c J (.ret r J b.val) a.1 a.2.1 a.2.2.2).map (· ++ [target])
    else []
  else []

theorem secondAtSlot_descriptor (c : ActiveChain) (J : Fin (nPairs c))
    (r : Ret) (bound slot : ℕ) :
    secondAtSlot c J r bound slot =
      ((decodeSecondDescriptor (pairData c J) bound slot).map (emitSecondDescriptor c J r)).getD [] := by
  unfold secondAtSlot secondSlotReference decodeSecondDescriptor secondDescriptorDigits
  dsimp only
  split
  · split <;> rfl
  · rfl

theorem secondRawRetirement_perm_chart (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) (bound : ℕ) :
    (secondRawRetirement c J r bound).Perm
      ((secondDescriptorChart (pairData c J) bound).flatMap (emitSecondDescriptor c J r)) := by
  have p := (secondDescriptors_perm c J bound).flatMap
    (f := emitSecondDescriptor c J r) (g := emitSecondDescriptor c J r) (fun _ _ => .refl _)
  apply (List.Perm.of_eq ?_).trans p
  unfold secondRawRetirement
  rw [List.filterMap_eq_flatMap_toList,List.flatMap_assoc]
  apply List.flatMap_congr
  intro s _
  rw [secondAtSlot_descriptor]
  cases decodeSecondDescriptor (pairData c J) bound s <;> simp

end

end DepthReduction.Uniform.TerminalMergeSchedule

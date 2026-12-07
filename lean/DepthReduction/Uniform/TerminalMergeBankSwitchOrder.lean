module

public import DepthReduction.Uniform.TerminalOrdinaryRetirementOrder

/-! # Multiplicity of the first-stage label-switch terms

The two extra digits in a switch slot select a label occurrence and
one of the two competing edge endpoints. Both remain part of the
descriptor until all slot multiplicities have been checked.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeReceiver TerminalMergeBanks

noncomputable section

open scoped Classical

set_option allowUnsafeReducibility true in
attribute [local reducible] PairData.k1

abbrev SwitchDescriptor (P : PairData) :=
  Σ a : BaseDescriptor P, Fin (P.k1 a.1) × Bool

def switchDescriptorIndex {P : PairData} (bound : ℕ) (a : SwitchDescriptor P) : ℕ :=
  (baseDescriptorIndex bound a.1*(bound+1) + a.2.1.val)*2 + a.2.2.toNat

def extendSwitchDescriptor {P : PairData} (label : ℕ) (aba : Bool) (a : BaseDescriptor P) :
    Option (SwitchDescriptor P) :=
  if valid : label < P.k1 a.1 then some ⟨a,⟨label,valid⟩,aba⟩ else none

def decodeSwitchDescriptor (P : PairData) (bound slot : ℕ) : Option (SwitchDescriptor P) :=
  (decodeBaseDescriptor P bound ((slot/2)/(bound+1))).bind
    (extendSwitchDescriptor ((slot/2)%(bound+1)) (decide (slot%2 = 1)))

def switchDescriptorAdmitted {P : PairData} (bound : ℕ) (a : SwitchDescriptor P) : Prop :=
  baseDescriptorAdmitted bound a.1

theorem decodeSwitchDescriptor_recovers (P : PairData) (bound slot : ℕ) (a : SwitchDescriptor P)
    (h : decodeSwitchDescriptor P bound slot = some a) :
    switchDescriptorIndex bound a = slot ∧ switchDescriptorAdmitted bound a := by
  unfold decodeSwitchDescriptor at h
  cases e : decodeBaseDescriptor P bound ((slot/2)/(bound+1)) with
  | none => simp [e] at h
  | some base =>
    rw [e,Option.bind_some] at h
    unfold extendSwitchDescriptor at h
    split at h
    · cases h
      obtain ⟨baseEq,admitted⟩ :=
        decodeBaseDescriptor_recovers P bound ((slot/2)/(bound+1)) base e
      refine ⟨?_,admitted⟩
      have bit : (decide (slot%2=1)).toNat = slot%2 := by
        have less := Nat.mod_lt slot (by decide : 0 < 2)
        by_cases one : slot%2=1
        · simp [one]
        · simp [show slot%2=0 by omega]
      unfold switchDescriptorIndex
      dsimp only
      rw [baseEq,bit]
      have rejoin (n d : ℕ) : n/d*d+n%d = n := by
        simpa [Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div n d
      rw [rejoin,rejoin]
    · cases h

theorem decodeSwitchDescriptor_index (P : PairData) (bound : ℕ) (a : SwitchDescriptor P)
    (h : switchDescriptorAdmitted bound a) :
    decodeSwitchDescriptor P bound (switchDescriptorIndex bound a) = some a := by
  rcases a with ⟨base,label,aba⟩
  have admitted : baseDescriptorAdmitted bound base := h
  have fit : label.val < bound+1 := label.isLt.trans (Nat.lt_succ_of_le admitted.1)
  let tag := baseDescriptorIndex bound base
  let mid := tag*(bound+1)+label.val
  let slot := mid*2+aba.toNat
  have fit2 : aba.toNat < 2 := (Bool.toNat_le _).trans_lt (by decide)
  have outer : slot/2 = mid := by
    dsimp only [slot]
    rw [Nat.mul_comm mid 2,Nat.add_comm,Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt fit2,Nat.zero_add]
  have digit : slot%2 = aba.toNat := by
    dsimp only [slot]
    rw [Nat.mul_comm mid 2,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt fit2]
  have inner : mid/(bound+1) = tag := by
    dsimp only [mid]
    rw [Nat.mul_comm tag (bound+1),Nat.add_comm,Nat.add_mul_div_left _ _ (Nat.succ_pos _),
      Nat.div_eq_of_lt fit,Nat.zero_add]
  have labelVal : mid%(bound+1) = label.val := by
    dsimp only [mid]
    rw [Nat.mul_comm tag (bound+1),Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt fit]
  have flag : decide (aba.toNat=1) = aba := by cases aba <;> rfl
  change decodeSwitchDescriptor P bound slot = _
  rw [decodeSwitchDescriptor,outer,inner,labelVal,digit,flag,decodeBaseDescriptor_index P bound base admitted]
  simp only [Option.bind_some,extendSwitchDescriptor,dite_eq_left label.isLt,Fin.eta]

theorem switchDescriptors_perm (c : ActiveChain) (J : Fin (nPairs c)) (bound : ℕ) :
    let P := pairData c J
    let width := P.D1.length*2^bound*(bound+1)*2^bound*(bound+1)*2
    let chart := (Finset.univ.filter (switchDescriptorAdmitted (P := P) bound)).toList
    ((List.range width).filterMap (decodeSwitchDescriptor P bound)).Perm chart := by
  classical
  let P := pairData c J
  let base := P.D1.length*2^bound*(bound+1)*2^bound
  let width := base*(bound+1)*2
  let decode := decodeSwitchDescriptor P bound
  let chart := (Finset.univ.filter (switchDescriptorAdmitted (P := P) bound)).toList
  have distinct : ((List.range width).filterMap decode).Nodup := by
    apply List.Nodup.filterMap _ List.nodup_range
    intro x y a hx hy
    change decode x = some a at hx
    change decode y = some a at hy
    exact (decodeSwitchDescriptor_recovers P bound x a hx).1.symm.trans
      (decodeSwitchDescriptor_recovers P bound y a hy).1
  change ((List.range width).filterMap decode).Perm chart
  apply (List.perm_ext_iff_of_nodup distinct (Finset.nodup_toList _)).2
  intro a
  simp only [List.mem_filterMap,List.mem_range,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨slot,_,h⟩
    exact (decodeSwitchDescriptor_recovers P bound slot a h).2
  · intro h
    have admissible : baseDescriptorAdmitted bound a.1 := h
    have start : baseDescriptorIndex bound a.1 < base :=
      encodedSlot_inBank c J bound a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 admissible.1
    have strict (n N k x : ℕ) (hn : n < N) (hx : x < k) : n*k+x < N*k := by
      calc
        n*k+x < n*k+k := Nat.add_lt_add_left hx _
        _ = (n+1)*k := by rw [Nat.add_mul,Nat.one_mul]
        _ ≤ N*k := Nat.mul_le_mul_right _ hn
    have label : a.2.1.val < bound+1 := a.2.1.isLt.trans (Nat.lt_succ_of_le admissible.1)
    have modFit : switchDescriptorIndex bound a < width :=
      strict _ _ _ _ (strict _ _ _ _ start label) ((Bool.toNat_le _).trans_lt (by decide))
    exact ⟨_,modFit,decodeSwitchDescriptor_index P bound a h⟩

def emitSwitchDescriptor (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret)
    (a : SwitchDescriptor (pairData c J)) : Option (List (Sym c)) :=
  firstSwitchTerm c J r ((pairData c J).wire1 a.1.1 a.1.2.2.1)
    a.1.1 a.1.2.1 a.1.2.2.1 a.2.1 a.1.2.2.2 a.2.2

theorem indexedSwitchSpec_descriptor (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret)
    (bound slot : ℕ) :
    indexedSwitchSpec c J r bound slot =
      (decodeSwitchDescriptor (pairData c J) bound slot).bind (emitSwitchDescriptor c J r) := by
  unfold indexedSwitchSpec decodeSwitchDescriptor decodeBaseDescriptor baseDescriptorDigits switchSlotSpec
  dsimp only
  split
  · rename_i monoFit
    split
    · rename_i yes
      rw [dite_eq_left yes.1]
      simp only [Option.bind_some,extendSwitchDescriptor,dite_eq_left yes.2,emitSwitchDescriptor]
    · rename_i no
      split
      · rename_i rectangle
        have invalid : ¬ (slot/2)%(bound+1) <
            ((pairData c J).D1.get ⟨((slot/2)/(bound+1)/2^bound/(bound+1))/2^bound,monoFit⟩).length :=
          fun valid => no ⟨rectangle,valid⟩
        simp only [Option.bind_some,extendSwitchDescriptor,dite_eq_right invalid,Option.bind_none]
      · rfl
  · rename_i no
    simp only [Option.bind_none]

theorem switchBankSpec_perm_chart (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) (bound : ℕ) :
    (switchBankSpec c J r bound).Perm
      ((Finset.univ.filter (switchDescriptorAdmitted (P := pairData c J) bound)).toList.filterMap
        (emitSwitchDescriptor c J r)) := by
  have p := (switchDescriptors_perm c J bound).filterMap (emitSwitchDescriptor c J r)
  simpa only [switchBankSpec,List.filterMap_filterMap,← indexedSwitchSpec_descriptor] using p

def switchReference (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) : Poly (Sym c) :=
  ((Finset.univ : Finset (SwitchDescriptor (pairData c J))).filter
    (fun x => Popout.oddBit ((pairData c J).k1_pos x.1.1) x.1.2.2.2 = false)).toList.filterMap
    (emitSwitchDescriptor c J r)

theorem switchBankSpec_perm_reference (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) (bound : ℕ)
    (arity : ∀ m : (pairData c J).T1, (pairData c J).k1 m ≤ bound) :
    (switchBankSpec c J r bound).Perm (switchReference c J r) := by
  have same : (Finset.univ.filter (switchDescriptorAdmitted (P := pairData c J) bound)) =
      (Finset.univ.filter (fun x : SwitchDescriptor (pairData c J) =>
        Popout.oddBit ((pairData c J).k1_pos x.1.1) x.1.2.2.2 = false)) := by
    ext x
    simp [switchDescriptorAdmitted,baseDescriptorAdmitted,arity]
  have chart := switchBankSpec_perm_chart c J r bound
  rw [same] at chart
  exact chart

def firstRetirementReference (c : ActiveChain) (J : Fin (nPairs c)) : Poly (Sym c) :=
  (baseReference c J .w0Z ++ switchReference c J .w0Z) ++
    (baseReference c J .w1X ++ switchReference c J .w1X)

theorem firstRetirementSpec_perm_reference (c : ActiveChain) (J : Fin (nPairs c)) (bound : ℕ)
    (arity : ∀ m : (pairData c J).T1, (pairData c J).k1 m ≤ bound) :
    (firstRetirementSpec c J bound).Perm (firstRetirementReference c J) := by
  have arm (r : Ret) :
      (indexedFirstSpec c J r bound false ++ indexedFirstSpec c J r bound true).Perm
        (baseReference c J r ++ switchReference c J r) :=
    (baseBankSpec_perm_reference c J r bound arity).append
      (switchBankSpec_perm_reference c J r bound arity)
  exact (arm .w0Z).append (arm .w1X)

theorem ordinaryFirstRetirementBanks_order {n : ℕ} (p : Circuit.Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let c := Elim.elimChain (TerminalOrdinaryElimination.orderedRelayChain p)
    let name : Sym c → ℕ := symbolicName (fun a =>
      TerminalOrdinaryElimination.eliminatedName SerializedSeedNames.wireName a.val)
    ∃ banks : List (Poly (Sym c)),
      List.Forall₂ List.Perm banks ((List.finRange (nPairs c)).map (firstRetirementReference c)) ∧
      (ordinaryFirstRetirementBanks 12).output (Input.ofList (CircuitCode.encode p).bits) =
        TerminalNameFlatten.nestedNameTape (banks.map (List.map (List.map name))) := by
  dsimp only
  let c := Elim.elimChain (TerminalOrdinaryElimination.orderedRelayChain p)
  refine ⟨(List.finRange (nPairs c)).map (fun J => firstRetirementSpec c J 12),?_,?_⟩
  · rw [List.forall₂_iff_get]
    refine ⟨by simp [c],?_⟩
    intro i left right
    simp only [List.get_eq_getElem,List.getElem_map,List.getElem_finRange]
    exact firstRetirementSpec_perm_reference c _ 12 (ordinaryFirstArityBound p ordinary _)
  · simpa only [List.map_map,Function.comp_def] using ordinaryFirstRetirementBanks_output p ordinary 12

end

end DepthReduction.Uniform.TerminalMergeSchedule

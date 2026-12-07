module

public import DepthReduction.Uniform.TerminalMergeSecondShiftCover

/-! # Typed occurrence keys for the packed κ₂ scan -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeBanks TerminalMergeReceiver

noncomputable section

/-- Literal position and choice of switch partner are part of the key.
Consequently, a shared output wire cannot identify two occurrences. -/
abbrev InnerShiftKey (P : PairData) (x : P.InnerIdx) :=
  CatalystSplitting.Subsets (P.tOf x+2) × ZMod (2^(P.tOf x+2)) × Option (Fin (P.tOf x) × Bool)

def shiftKeyLive (z : Bool) {P : PairData} {x : P.InnerIdx} (key : InnerShiftKey P x) : Prop :=
  (if z then 1 else 0) ∈ key.1.val ∧ Popout.oddBit (Kernels.inner_hk _) key.2.1 = false ∧
    match key.2.2 with
    | none => True
    | some (p, _) => p.succ.succ ∈ key.1.val ∧ (P.catIn x key.1).B key.2.1 ≠
      ((P.catIn x key.1).A * (P.catIn x key.1).B * (P.catIn x key.1).A) key.2.1

def shiftKeyWrite (c : ActiveChain) (J : Fin (nPairs c))
    (x : (pairData c J).InnerIdx) (key : InnerShiftKey (pairData c J) x) : List (Sym c) :=
  match key.2.2 with
  | none => innerBaseReadTerm c J x key.1 key.2.1
  | some (p, conjugated) => innerSwitchReadTerm conjugated c J x key.1 p key.2.1

def shiftKeyRead (z : Bool) (P : PairData) (x : P.InnerIdx) (s half arm : ℕ) :
    Option (InnerShiftKey P x) :=
  if lo : 0 < s then
    if hi : s < 2^(P.tOf x+2) then
      if 2*half < 2^(P.tOf x+2) then
        let T := subsetFromName (P.tOf x+2) s lo hi
        let u : ZMod (2^(P.tOf x+2)) := (2*half : ℕ)
        if (if z then 1 else 0) ∈ T.val then
          if arm = 0 then some (T,u,none)
          else if pos : (arm-1)%3 < P.tOf x then
            let p : Fin (P.tOf x) := ⟨(arm-1)%3,pos⟩
            if p.succ.succ ∈ T.val ∧ (P.catIn x T).B u ≠
              ((P.catIn x T).A * (P.catIn x T).B * (P.catIn x T).A) u then
              some (T,u,some (p,decide (4 ≤ arm)))
            else none
          else none
        else none
      else none
    else none
  else none

theorem shiftKeyRead_write (z : Bool) (c : ActiveChain) (J : Fin (nPairs c))
    (x : (pairData c J).InnerIdx) (s half arm : ℕ) :
    (shiftKeyRead z (pairData c J) x s half arm).map (shiftKeyWrite c J x) =
      innerRecordOption z c J x s half arm := by
  let P := pairData c J
  let k := P.tOf x+2
  by_cases lo : 0 < s
  · by_cases hi : s < 2^k
    · by_cases ev : 2*half < 2^k
      · let T := subsetFromName k s lo hi
        let u : ZMod (2^k) := (2*half : ℕ)
        simp only [shiftKeyRead,innerRecordOption,P,k,dite_eq_left lo,dite_eq_left hi,ite_eq_left ev]
        by_cases ready : (if z then 1 else 0) ∈ T.val
        · rw [ite_eq_left ready,ite_eq_left ready]
          by_cases base : arm = 0
          · simp only [ite_eq_left base]
            rfl
          · simp only [ite_eq_right base,innerSwitchOption]
            by_cases pFit : (arm-1)%3 < (pairData c J).tOf x
            · simp only [dite_eq_left pFit]
              let p : Fin (P.tOf x) := ⟨(arm-1)%3,pFit⟩
              by_cases active : p.succ.succ ∈ T.val ∧ (P.catIn x T).B u ≠
                  ((P.catIn x T).A*(P.catIn x T).B*(P.catIn x T).A) u
              · rw [ite_eq_left active,ite_eq_left active]
                rfl
              · rw [ite_eq_right active,ite_eq_right active]
                rfl
            · simp only [dite_eq_right pFit]
              rfl
        · rw [ite_eq_right ready,ite_eq_right ready]
          rfl
      · simp [shiftKeyRead,innerRecordOption,lo,hi,ev,k,P]
    · simp [shiftKeyRead,innerRecordOption,lo,hi,k,P]
  · simp [shiftKeyRead,innerRecordOption,lo]

def shiftKeyArm {P : PairData} {x : P.InnerIdx} (key : InnerShiftKey P x) : ℕ :=
  match key.2.2 with
  | none => 0
  | some (p, conjugated) => switchArm conjugated p.val

def shiftKeyAddress {P : PairData} {x : P.InnerIdx} (key : InnerShiftKey P x) : ℕ :=
  packedInnerRecord 0 (subsetName key.1) (key.2.1.val/2) (shiftKeyArm key)

def shiftRectangleKey (z : Bool) (P : PairData) (x : P.InnerIdx) (slot : ℕ) :
    Option (InnerShiftKey P x) :=
  shiftKeyRead z P x (slot/(16*7)) (slot/7%16) (slot%7)

private theorem innerArm_decode (a : ℕ) (nz : a ≠ 0) (fit : a < 7) :
    switchArm (decide (4 ≤ a)) ((a-1)%3) = a := by
  by_cases big : 4 ≤ a <;> simp [switchArm,big] <;> omega

private theorem innerArm_fields (b : Bool) (p : ℕ) (fit : p < 3) :
    switchArm b p < 7 ∧ switchArm b p ≠ 0 ∧
      (switchArm b p-1)%3 = p ∧ decide (4 ≤ switchArm b p) = b := by
  cases b <;> simp only [switchArm, Bool.false_eq_true, ite_false, ite_true]
  · have h : ¬ 4 ≤ 1 + p := by omega
    refine ⟨by omega,by omega,by omega,decide_eq_false h⟩
  · have h : 4 ≤ 4 + p := by omega
    refine ⟨by omega,by omega,by omega,decide_eq_true h⟩

/-- The scan's decoded coordinate recovers its actual address. -/
theorem shiftKeyRead_fields (z : Bool) (P : PairData) (x : P.InnerIdx)
    (s half arm : ℕ) (armFit : arm < 7) (a : InnerShiftKey P x)
    (read : shiftKeyRead z P x s half arm = some a) :
    shiftKeyLive z a ∧ subsetName a.1 = s ∧ a.2.1.val/2 = half ∧ shiftKeyArm a = arm := by
  let k := P.tOf x+2
  by_cases lo : 0 < s
  · by_cases hi : s < 2^k
    · by_cases ev : 2*half < 2^k
      · let T := subsetFromName k s lo hi
        let u : ZMod (2^k) := (2*half : ℕ)
        have uVal : u.val = 2*half := (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt ev)
        have even : Popout.oddBit (Kernels.inner_hk _) u = false := by
          rw [oddBit_eq,uVal]
          simp
        rw [shiftKeyRead,dite_eq_left lo,dite_eq_left hi,ite_eq_left ev] at read
        change (if (if z then 1 else 0) ∈ T.val then
          if arm = 0 then some (T,u,none)
          else if pos : (arm-1)%3 < P.tOf x then
            let p : Fin (P.tOf x) := ⟨(arm-1)%3,pos⟩
            if p.succ.succ ∈ T.val ∧ (P.catIn x T).B u ≠
              ((P.catIn x T).A*(P.catIn x T).B*(P.catIn x T).A) u then
              some (T,u,some (p,decide (4 ≤ arm)))
            else none
          else none
          else none) = some a at read
        by_cases selected : (if z then 1 else 0) ∈ T.val
        · rw [ite_eq_left selected] at read
          by_cases base : arm = 0
          · rw [ite_eq_left base] at read
            have := Option.some.inj read
            subst a
            exact ⟨⟨selected,even,trivial⟩,subsetFromName_spec _ _ lo hi,by simp [uVal],base.symm⟩
          · rw [ite_eq_right base] at read
            by_cases pFit : (arm-1)%3 < P.tOf x
            · rw [dite_eq_left pFit] at read
              let p : Fin (P.tOf x) := ⟨(arm-1)%3,pFit⟩
              by_cases active : p.succ.succ ∈ T.val ∧ (P.catIn x T).B u ≠
                  ((P.catIn x T).A*(P.catIn x T).B*(P.catIn x T).A) u
              · rw [ite_eq_left active] at read
                have := Option.some.inj read
                subst a
                exact ⟨⟨selected,even,active⟩,subsetFromName_spec _ _ lo hi,by simp [uVal],
                  innerArm_decode arm base armFit⟩
              · rw [ite_eq_right active] at read
                contradiction
            · rw [dite_eq_right pFit] at read
              contradiction
        · rw [ite_eq_right selected] at read
          contradiction
      · simp [shiftKeyRead,lo,hi,ev,k] at read
    · simp [shiftKeyRead,lo,hi,k] at read
  · simp [shiftKeyRead,lo] at read

theorem shiftKeyRead_at (z : Bool) (P : PairData) (x : P.InnerIdx)
    (a : InnerShiftKey P x) (live : shiftKeyLive z a) :
    shiftKeyRead z P x (subsetName a.1) (a.2.1.val/2) (shiftKeyArm a) = some a := by
  rcases a with ⟨T,u,w⟩
  have nameLo := subsetName_positive T
  have nameHi := subsetName_lt T
  have even := live.2.1
  change Popout.oddBit (Kernels.inner_hk _) u = false at even
  rw [oddBit_eq,decide_eq_false_iff_not] at even
  have valEq : 2*(u.val/2) = u.val := by omega
  have valLt : 2*(u.val/2) < 2^(P.tOf x+2) := by rw [valEq]; exact u.val_lt
  have recoverT : subsetFromName (P.tOf x+2) (subsetName T) nameLo nameHi = T :=
    subsetName_injective (subsetFromName_spec _ _ _ _)
  have recoverU : (((2*(u.val/2)) : ℕ) : ZMod (2^(P.tOf x+2))) = u := by
    rw [valEq,ZMod.natCast_zmod_val]
  have selected := live.1
  change (if z then 1 else 0) ∈ T.val at selected
  rw [shiftKeyRead,dite_eq_left nameLo,dite_eq_left nameHi,ite_eq_left valLt]
  dsimp only
  rw [recoverT,recoverU,ite_eq_left selected]
  rcases w with _ | ⟨p,b⟩
  · rfl
  · have arity := innerArity_le_five x
    have ⟨_,ne,j,choice⟩ := innerArm_fields b p.val (by have := p.isLt; omega)
    have active := live.2.2
    change p.succ.succ ∈ T.val ∧ (P.catIn x T).B u ≠
      ((P.catIn x T).A*(P.catIn x T).B*(P.catIn x T).A) u at active
    change (if switchArm b p.val = 0 then some (T,u,none)
      else if fit : (switchArm b p.val-1)%3 < P.tOf x then
        let q : Fin (P.tOf x) := ⟨(switchArm b p.val-1)%3,fit⟩
        if q.succ.succ ∈ T.val ∧ (P.catIn x T).B u ≠
          ((P.catIn x T).A*(P.catIn x T).B*(P.catIn x T).A) u then
          some (T,u,some (q,decide (4 ≤ switchArm b p.val)))
        else none
      else none) = some (T,u,some (p,b))
    have hp : (switchArm b p.val-1)%3 < P.tOf x := by rw [j]; exact p.isLt
    have eq : (⟨(switchArm b p.val-1)%3,hp⟩ : Fin (P.tOf x)) = p := Fin.ext j
    rw [ite_eq_right ne,dite_eq_left hp,eq,choice,ite_eq_left active]

theorem shiftRectangleKey_left (z : Bool) (P : PairData) (x : P.InnerIdx)
    (a : InnerShiftKey P x) (live : shiftKeyLive z a) :
    shiftKeyAddress a < innerRecordRadix ∧ shiftRectangleKey z P x (shiftKeyAddress a) = some a := by
  have arity := innerArity_le_five x
  have cap := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) arity
  have sFit : subsetName a.1 < 32 := (subsetName_lt a.1).trans_le cap
  have uFit : a.2.1.val/2 < 16 := by have := a.2.1.val_lt.trans_le cap; omega
  have armFit : shiftKeyArm a < 7 := by
    rcases a with ⟨_,_,_|⟨p,b⟩⟩
    · change 0 < 7
      decide
    · exact (innerArm_fields b p.val (by have := p.isLt; omega)).1
  have fit : shiftKeyAddress a < innerRecordRadix := by
    unfold shiftKeyAddress packedInnerRecord innerRecordRadix
    omega
  refine ⟨fit,?_⟩
  obtain ⟨_,s,h,b⟩ := packedInnerRecord_decode 0 (subsetName a.1) (a.2.1.val/2) (shiftKeyArm a)
    sFit uFit armFit
  change (packedInnerRecord 0 (subsetName a.1) (a.2.1.val/2) (shiftKeyArm a)) < innerRecordRadix at fit
  rw [Nat.mod_eq_of_lt fit] at s h b
  rw [shiftRectangleKey,shiftKeyAddress,s,h,b]
  exact shiftKeyRead_at z P x a live

theorem shiftRectangleKey_right (z : Bool) (P : PairData) (x : P.InnerIdx)
    (i : ℕ) (a : InnerShiftKey P x)
    (read : shiftRectangleKey z P x i = some a) :
    shiftKeyLive z a ∧ shiftKeyAddress a = i := by
  have armFit : i%7 < 7 := Nat.mod_lt _ (by decide)
  obtain ⟨live,s,h,b⟩ := shiftKeyRead_fields z P x _ _ _ armFit a read
  refine ⟨live,?_⟩
  rw [shiftKeyAddress,packedInnerRecord,s,h,b]
  unfold innerRecordRadix at *
  omega

end

end DepthReduction.Uniform.TerminalMergeSchedule

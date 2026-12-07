module

public import DepthReduction.Uniform.ShorResidueSite

/-! # Parallel phase-one selected-residue bank from the supplied-square source -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open Circuit NativeBank ShorUniform Exact ShorCountTree
open Manuscript.Pair (placeProg placeProg_depth)
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

abbrev SiteIndex (src : Source) := Fin (Exact.ShorModExp.oddBankSize src.crtBound)
abbrev ResidueOutput (src : Source) := SiteIndex src × Fin (lookupColumns src)
abbrev BankLogical (src : Source) := Fin src.exponentWidth ⊕ ResidueOutput src
abbrev BankCopy (src : Source) := SiteIndex src × Fin src.exponentWidth
abbrev BankPrivate (src : Source) := BankCopy src ⊕ (SiteIndex src × SitePrivate src)
abbrev BankFrame (src : Source) := BankLogical src ⊕ BankPrivate src

def bankCopyPorts (src : Source) : (Fin src.exponentWidth ⊕ BankCopy src) ↪ BankFrame src where
  toFun := Sum.elim (fun j => .inl (.inl j)) (fun j => .inr (.inl j))
  inj' := by
    intro a b eq
    rcases a with a|a <;> rcases b with b|b
    · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj eq))
    · cases eq
    · cases eq
    · exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj eq))

def bankPlace (src : Source) : (Σ _ : SiteIndex src, SiteFrame src) ↪ BankFrame src where
  toFun := fun ⟨i,w⟩ =>
    match w with
    | .inl (.inl j) => .inr (.inl (i,j))
    | .inl (.inr j) => .inl (.inr (i,j))
    | .inr j => .inr (.inr (i,j))
  inj' := by
    rintro ⟨a,(i|i)|i⟩ ⟨b,(j|j)|j⟩ eq
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj eq))
      rfl
    · cases eq
    · cases Sum.inr.inj eq
    · cases eq
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inl.inj eq))
      rfl
    · cases eq
    · cases Sum.inr.inj eq
    · cases eq
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj eq))
      rfl

noncomputable def bankBroadcast (src : Source) : Program (BankFrame src) :=
  placeProg (bankCopyPorts src) [Scatter.layer (fun a : BankCopy src => some a.2)]

noncomputable def bankParallel (src : Source) : Program (BankFrame src) :=
  FamilyPreparation.program (fun _ => SiteFrame src) (bankPlace src) (List.finRange _)
    (List.nodup_finRange _) (residueSite src)

@[no_expose] noncomputable def residueBank (src : Source) : Program (BankFrame src) :=
  bankBroadcast src ++ bankParallel src ++ bankBroadcast src

noncomputable def residueBankBit (src : Source) (x : Fin src.exponentWidth → Bool) (j : ResidueOutput src) : Bool :=
  residueBit src j.1 x j.2

def bankWord (src : Source) (x : Fin src.exponentWidth → Bool)
    (y : ResidueOutput src → Bool) (copies : BankCopy src → Bool) : BankFrame src → Bool :=
  Sum.elim (Sum.elim x y) (Sum.elim copies (fun _ => false))

theorem bankBroadcast_basis (src : Source) (x : Fin src.exponentWidth → Bool) (y : ResidueOutput src → Bool)
    (copies : BankCopy src → Bool) :
    run (bankBroadcast src) (basis (bankWord src x y copies)) =
      basis (bankWord src x y (fun j => xor (copies j) (x j.2))) := by
  unfold bankBroadcast
  apply residuePlaced_basis
  · rw [residueScatter_basis]
    congr 1
    funext j
    rcases j with j|j <;> rfl
  · intro j out
    rcases j with (j|j)|(j|j)
    · exact False.elim (out ⟨.inl j,rfl⟩)
    · rfl
    · exact False.elim (out ⟨.inr j,rfl⟩)
    · rfl

theorem bankParallel_basis (src : Source) (x : Fin src.exponentWidth → Bool) (y : ResidueOutput src → Bool) :
    run (bankParallel src) (basis (bankWord src x y (fun j => x j.2))) =
      basis (bankWord src x (fun j => xor (y j) (residueBankBit src x j)) (fun j => x j.2)) := by
  unfold bankParallel
  apply Exact.PlacedReversibleRows.run_basis
  · intro i
    have act := residueSite_basis src i x (fun t => y (i,t))
    have same (u : ResidueOutput src → Bool) :
        (fun w => bankWord src x u (fun j => x j.2) (bankPlace src ⟨i,w⟩)) =
          siteWord x (fun j => u (i,j)) (fun _ => false) (fun _ => false) := by
      funext w
      rcases w with (j|j)|(j|(j|j)) <;> rfl
    rw [same,same]
    exact act
  · intro b
    have find (a : (Σ _ : SiteIndex src, SiteFrame src)) (is : List (SiteIndex src))
        (mem : a.1 ∈ is) :
        ∃ q : FamilyPreparation.Bundle (fun _ : SiteIndex src => SiteFrame src) is,
          FamilyPreparation.index (fun _ => SiteFrame src) is q = a := by
      induction is with
      | nil => simp at mem
      | cons i is ih =>
        rcases List.mem_cons.mp mem with h|h
        · rcases a with ⟨a,w⟩
          cases h
          exact ⟨.inl w,rfl⟩
        · obtain ⟨q,hq⟩ := ih h
          exact ⟨.inr q,hq⟩
    have covered (x : (Σ _ : SiteIndex src, SiteFrame src)) :
        bankPlace src x ∈ Set.range (FamilyPreparation.embedding (fun _ => SiteFrame src)
          (bankPlace src) (List.finRange _) (List.nodup_finRange _)) := by
      obtain ⟨q,hq⟩ := find x _ (List.mem_finRange x.1)
      exact ⟨q,congrArg (bankPlace src) hq⟩
    rcases h : b.val with (j|j)|(j|j)
    · rfl
    · exact False.elim (b.property (h.symm ▸ covered ⟨j.1,.inl (.inr j.2)⟩))
    · rfl
    · rfl

theorem residueBank_basis (src : Source) (x : Fin src.exponentWidth → Bool) (y : ResidueOutput src → Bool) :
    run (residueBank src) (basis (bankWord src x y (fun _ => false))) =
      basis (bankWord src x (fun j => xor (y j) (residueBankBit src x j)) (fun _ => false)) := by
  rw [residueBank,run_append,run_append,bankBroadcast_basis]
  have first : (fun j : BankCopy src => xor false (x j.2)) = fun j => x j.2 := by funext j; simp
  rw [first,bankParallel_basis,bankBroadcast_basis]
  have last : (fun j : BankCopy src => xor (x j.2) (x j.2)) = fun _ => false := by funext j; simp
  rw [last]

/-- Every CRT row is read in its serialized sorted rank. The exponent,
dirty residue targets and private workspace have exact joint action. -/
theorem residueBank_clean (src : Source) (ψ : Ket (BankLogical src)) :
    run (residueBank src) (cleanInput ψ) =
      cleanInput (ψ ∘ ThresholdLayer.writeMove (residueBankBit src)) := by
  let f := ThresholdLayer.writeMove (residueBankBit src)
  have inv : Function.Involutive f := by
    intro z
    funext j
    rcases j with j|j
    · rfl
    · change xor (xor (z (.inr j)) (residueBankBit src (z ∘ Sum.inl) j))
        (residueBankBit src (z ∘ Sum.inl) j) = _
      cases z (.inr j) <;> cases residueBankBit src (z ∘ Sum.inl) j <;> rfl
  let e : Equiv.Perm (BankLogical src → Bool) := ⟨f,f,inv,inv⟩
  change run (residueBank src) (cleanInput ψ) = cleanInput (ψ ∘ e.symm)
  apply Exact.PlacedReversibleRows.of_basis
  intro z
  rw [Exact.PlacedReversibleRows.clean_basis,Exact.PlacedReversibleRows.clean_basis]
  have sum : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by funext j; cases j <;> rfl
  have clear : (Sum.elim (fun _ : BankCopy src => false)
      (fun _ : SiteIndex src × SitePrivate src => false)) = fun _ => false := by
    funext j
    cases j <;> rfl
  change _ = basis (Sum.elim (f z) (fun _ => false))
  simpa only [f,ThresholdLayer.writeMove,bankWord,sum,clear,Exact.PlacedReversibleRows.zeroExtend,Function.comp_apply]
    using residueBank_basis src (z ∘ Sum.inl) (z ∘ Sum.inr)

theorem residueBank_depth (src : Source) : depth (residueBank src) ≤ 52+65*siteHeight src := by
  have b : depth (bankBroadcast src) = 1 := by rw [bankBroadcast,placeProg_depth]; rfl
  have p : depth (bankParallel src) ≤ 50+65*siteHeight src := by
    unfold bankParallel
    exact FamilyPreparation.program_depth _ _ _ _ _ _ (fun j _ => residueSite_depth src j)
  have len : depth (residueBank src) = depth (bankBroadcast src)+depth (bankParallel src)+depth (bankBroadcast src) := by
    simp [residueBank,depth,Nat.add_assoc]
  rw [len,b]
  omega

theorem residueBank_depth_log (src : Source) :
    depth (residueBank src) ≤ 52+325*Nat.clog 2 (src.tape.length+2) := by
  let B := src.tape.length+2
  have occ : siteOccurrences src ≤ B^5 := (Nat.le_add_left _ _).trans (copyWidth_le src)
  have fit : B^5 ≤ 2^(5*Nat.clog 2 B) := by
    rw [Nat.mul_comm 5,pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) B) 5
  have depthFit : siteHeight src ≤ 5*Nat.clog 2 B :=
    Nat.clog_le_of_le_pow (occ.trans fit)
  have d := residueBank_depth src
  change depth (residueBank src) ≤ 52+325*Nat.clog 2 B
  omega

theorem residueBank_width (src : Source) :
    Fintype.card (BankPrivate src) ≤ 1602*(src.tape.length+2)^21 := by
  let B := src.tape.length+2
  have e : src.exponentWidth ≤ B := by dsimp only [B]; rw [src.tape_length]; omega
  have r : Exact.ShorModExp.oddBankSize src.crtBound ≤ B := by
    refine (Exact.ShorModExp.oddBankSize_bound _).trans ?_
    dsimp only [B]
    rw [Source.crtBound,src.tape_length]
    omega
  have w := residueSite_width src
  have card : Fintype.card (BankPrivate src) =
      Exact.ShorModExp.oddBankSize src.crtBound*src.exponentWidth +
      Exact.ShorModExp.oddBankSize src.crtBound * Fintype.card (SitePrivate src) := by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod]
    simp only [Fintype.card_fin]
  rw [card]
  calc
    _ ≤ B*B+B*(1601*B^20) := Nat.add_le_add (Nat.mul_le_mul r e) (Nat.mul_le_mul r w)
    _ = B^2+1601*B^21 := by ring
    _ ≤ B^21+1601*B^21 :=
      Nat.add_le_add_right (Nat.pow_le_pow_right (by dsimp [B]; omega) (by decide)) _
    _ = _ := by ring

end DepthReduction.Uniform.ShorResidueSource

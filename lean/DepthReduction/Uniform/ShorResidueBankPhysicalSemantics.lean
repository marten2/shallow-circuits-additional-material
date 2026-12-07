module

public import DepthReduction.Uniform.ShorResidueBankAssemblyDecode
public import DepthReduction.Uniform.ShorResidueTreeFamily
public import DepthReduction.Uniform.ShorResidueSitePhysical
public import DepthReduction.Uniform.ShorResidueFamilySchedule

/-! # Exact phase-one action of the source-emitted residue bank -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open Circuit NativeBank ShorUniform ShorCountTree Exact ShorModExp
open Manuscript.Pair (placeProg placeProg_depth)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

noncomputable section

private theorem residueFamily_append (src : Source)
    (p q : SiteIndex src → Program (SiteFrame src)) (d : ℕ) (fits : ∀ i, depth (p i) = d) :
    residueSiteFamily src (fun i => p i++q i) =
      residueSiteFamily src p ++ residueSiteFamily src q :=
  synchronizedFamily_append _ _ _ p q d (fun i _ => fits i)

private theorem residueFamily_join (src : Source)
    (a b c d e f g : SiteIndex src → Program (SiteFrame src))
    (da db dc dd de df : ℕ)
    (ha : ∀ i, depth (a i) = da) (hb : ∀ i, depth (b i) = db)
    (hc : ∀ i, depth (c i) = dc) (hd : ∀ i, depth (d i) = dd)
    (he : ∀ i, depth (e i) = de) (hf : ∀ i, depth (f i) = df) :
    residueSiteFamily src (fun i => a i ++ b i ++ c i ++ d i ++ e i ++ f i ++ g i) =
      residueSiteFamily src a ++ residueSiteFamily src b ++ residueSiteFamily src c ++
        residueSiteFamily src d ++ residueSiteFamily src e ++ residueSiteFamily src f ++ residueSiteFamily src g := by
  simp only [List.append_assoc]
  rw [residueFamily_append src a (fun i => b i ++ (c i ++ (d i ++ (e i ++ (f i ++ g i))))) da ha]
  rw [residueFamily_append src b (fun i => c i ++ (d i ++ (e i ++ (f i ++ g i)))) db hb]
  rw [residueFamily_append src c (fun i => d i ++ (e i ++ (f i ++ g i))) dc hc]
  rw [residueFamily_append src d (fun i => e i ++ (f i ++ g i)) dd hd]
  rw [residueFamily_append src e (fun i => f i ++ g i) de he]
  rw [residueFamily_append src f g df hf]

theorem physicalResidueBankProgram_family (src : Source) :
    physicalResidueBankProgram src =
      [bankCopyLayer src] ++ residueSiteFamily src (physicalResidueSite src) ++ [bankCopyLayer src] := by
  let sc := siteScatter src
  let asc := fun (_ : SiteIndex src) => placeProg (siteTreePorts src) (emittedCountUp (siteHeight src))
  let fl := fun (_ : SiteIndex src) => [orderedSiteFlagLayer src]
  let lo := siteLookup src
  let desc := fun (_ : SiteIndex src) => placeProg (siteTreePorts src) (emittedCountDown (siteHeight src))
  have joined := residueFamily_join src sc asc fl lo fl desc sc 1
    (depth (placeProg (siteTreePorts src) (emittedCountUp (siteHeight src)))) 1 5 1
    (depth (placeProg (siteTreePorts src) (emittedCountDown (siteHeight src))))
    (siteScatter_depth src) (fun _ => rfl) (fun _ => rfl) (siteLookup_depth src) (fun _ => rfl) (fun _ => rfl)
  have joined' : residueSiteFamily src (physicalResidueSite src) =
      residueSiteFamily src sc ++ residueSiteFamily src asc ++ residueSiteFamily src fl ++
      residueSiteFamily src lo ++ residueSiteFamily src fl ++ residueSiteFamily src desc ++ residueSiteFamily src sc :=
    joined
  have act := congrArg (fun q => [bankCopyLayer src] ++ q ++ [bankCopyLayer src]) joined'.symm
  have forward : bankTreePass src true = residueSiteFamily src asc := bankTreePass_family src true
  have reverse : bankTreePass src false = residueSiteFamily src desc := bankTreePass_family src false
  simp only [physicalResidueBankProgram, bankScatterLayer_family src, forward, bankFlagBroadcastLayer_family src,
    bankLookupProgram_family src, reverse]
  simpa only [List.append_assoc] using act

theorem physicalResidueBankParallel_basis (src : Source) (x : Fin src.exponentWidth → Bool) (y : ResidueOutput src → Bool) :
    run (residueSiteFamily src (physicalResidueSite src))
        (basis (numberedBankWord src x y (fun j => x j.2))) =
      basis (numberedBankWord src x (fun j => xor (y j) (residueBankBit src x j)) (fun j => x j.2)) := by
  unfold residueSiteFamily
  apply Exact.PlacedReversibleRows.run_basis
  · intro i
    have same (u : ResidueOutput src → Bool) :
        (fun w => numberedBankWord src x u (fun j => x j.2)
          (((bankPlace src).trans (residueBankNumbering src).toEmbedding) ⟨i,w⟩)) =
            siteWord x (fun j => u (i,j)) (fun _ => false) (fun _ => false) := by
      funext w
      change bankWord src x u (fun j => x j.2)
        ((residueBankNumbering src).symm (residueBankNumbering src (bankPlace src ⟨i,w⟩))) = _
      rw [Equiv.symm_apply_apply]
      rcases w with (j|j)|(j|(j|j)) <;> rfl
    rw [same,same]
    exact physicalResidueSite_basis src i x (fun t => y (i,t))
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
    have covered (v : (Σ _ : SiteIndex src, SiteFrame src)) :
        residueBankNumbering src (bankPlace src v) ∈ Set.range (FamilyPreparation.embedding (fun _ => SiteFrame src)
          ((bankPlace src).trans (residueBankNumbering src).toEmbedding)
          (List.finRange _) (List.nodup_finRange _)) := by
      obtain ⟨q,hq⟩ := find v _ (List.mem_finRange v.1)
      exact ⟨q,congrArg (fun w => residueBankNumbering src (bankPlace src w)) hq⟩
    change bankWord src x _ _ ((residueBankNumbering src).symm b.val) =
      bankWord src x _ _ ((residueBankNumbering src).symm b.val)
    rcases h : (residueBankNumbering src).symm b.val with (j|⟨i,j⟩)|(j|j)
    · rfl
    · apply False.elim
      apply b.property
      rw [← (residueBankNumbering src).apply_symm_apply b.val,h]
      exact covered ⟨i,.inl (.inr j)⟩
    · rfl
    · rfl

theorem physicalResidueBankProgram_basis (src : Source) (x : Fin src.exponentWidth → Bool)
    (y : ResidueOutput src → Bool) :
    run (physicalResidueBankProgram src) (basis (numberedBankWord src x y (fun _ => false))) =
      basis (numberedBankWord src x (fun j => xor (y j) (residueBankBit src x j)) (fun _ => false)) := by
  rw [physicalResidueBankProgram_family,run_append,run_append,bankCopyLayer_basis]
  have first : (fun j : BankCopy src => xor false (x j.2)) = fun j => x j.2 := by funext j; simp
  rw [first,physicalResidueBankParallel_basis,bankCopyLayer_basis]
  have last : (fun j : BankCopy src => xor (x j.2) (x j.2)) = fun _ => false := by funext j; simp
  rw [last]

/-- The emitted circuit acts on every input ket, writes each sorted
residue by XOR, and returns all of its private wires to zero exactly. -/
theorem physicalResidueBankProgram_clean (src : Source) (ψ : Ket (BankLogical src)) :
    run (physicalResidueBankProgram src) (relabel (residueBankNumbering src) (cleanInput ψ)) =
      relabel (residueBankNumbering src) (cleanInput (ψ ∘ ThresholdLayer.writeMove (residueBankBit src))) := by
  classical
  let e := residueBankNumbering src
  let p := (physicalResidueBankProgram src).map (Layer.rename e.symm.toEmbedding)
  let f := ThresholdLayer.writeMove (residueBankBit src)
  have inv : Function.Involutive f := by
    intro z
    funext j
    rcases j with j|j
    · rfl
    · change xor (xor (z (.inr j)) (residueBankBit src (z ∘ Sum.inl) j))
        (residueBankBit src (z ∘ Sum.inl) j) = _
      cases z (.inr j) <;> cases residueBankBit src (z ∘ Sum.inl) j <;> rfl
  let fPerm : Equiv.Perm (BankLogical src → Bool) := ⟨f,f,inv,inv⟩
  have move (v : Ket (BankFrame src)) :
      run p v = relabel e.symm (run (physicalResidueBankProgram src) (relabel e v)) := by
    have e' : relabel e.symm (relabel e v) = v := by
      funext y
      simp [relabel,Function.comp_def]
    conv_lhs => rw [← e']
    exact rename_run e.symm _ _
  have act : run p (cleanInput ψ) = cleanInput (ψ ∘ fPerm.symm) := by
    apply Exact.PlacedReversibleRows.of_basis
    intro z
    rw [Exact.PlacedReversibleRows.clean_basis,Exact.PlacedReversibleRows.clean_basis,move]
    have left :
        relabel e (basis (Sum.elim z (fun _ => false))) =
          basis (numberedBankWord src (z ∘ Sum.inl) (z ∘ Sum.inr) (fun _ => false)) := by
      rw [Exact.VasconcelosWideCircuit.relabel_basis]
      congr 1
      funext q
      obtain ⟨w,rfl⟩ := e.surjective q
      change Sum.elim z (fun _ => false) (e.symm (e w)) =
        bankWord src (z ∘ Sum.inl) (z ∘ Sum.inr) (fun _ => false) (e.symm (e w))
      rw [Equiv.symm_apply_apply]
      rcases w with (j|j)|(j|j) <;> rfl
    have right : (numberedBankWord src (z ∘ Sum.inl)
        (fun j => xor ((z ∘ Sum.inr) j) (residueBankBit src (z ∘ Sum.inl) j)) (fun _ => false)) ∘ e =
          Sum.elim (fPerm z) (fun _ => false) := by
      funext w
      change bankWord src (z ∘ Sum.inl) (fun j => xor ((z ∘ Sum.inr) j) (residueBankBit src (z ∘ Sum.inl) j))
        (fun _ => false) (e.symm (e w)) = _
      rw [Equiv.symm_apply_apply]
      rcases w with (j|j)|(j|j) <;> rfl
    change relabel e.symm (run (physicalResidueBankProgram src) (relabel e (basis (Sum.elim z (fun _ => false))))) = _
    rw [left,physicalResidueBankProgram_basis,Exact.VasconcelosWideCircuit.relabel_basis]
    exact congrArg basis right
  rw [move] at act
  change run (physicalResidueBankProgram src) (relabel e (cleanInput ψ)) =
    relabel e (cleanInput (ψ ∘ fPerm.symm))
  have restore (v : Ket (Fin (residueNumberedWidth src))) : relabel e (relabel e.symm v) = v := by
    funext y
    simp [relabel,Function.comp_def]
  exact ((restore _).symm).trans (congrArg (relabel e) act)

/-- Clean-input simulation of the original residue bank on the same
physical data-and-work numbering. -/
theorem physicalResidueBankProgram_simulates (src : Source) (ψ : Ket (BankLogical src)) :
    run (physicalResidueBankProgram src) (relabel (residueBankNumbering src) (cleanInput ψ)) =
      relabel (residueBankNumbering src) (run (residueBank src) (cleanInput ψ)) := by
  rw [physicalResidueBankProgram_clean,residueBank_clean]

/-- The identical emitted schedule can erase the residue bank on its
clean-work slice. No separately generated inverse is needed there. -/
theorem physicalResidueBankProgram_replay (src : Source) (ψ : Ket (BankLogical src)) :
    run (physicalResidueBankProgram src)
      (run (physicalResidueBankProgram src) (relabel (residueBankNumbering src) (cleanInput ψ))) =
        relabel (residueBankNumbering src) (cleanInput ψ) := by
  rw [physicalResidueBankProgram_clean,physicalResidueBankProgram_clean]
  congr 2
  funext z
  change ψ (ThresholdLayer.writeMove (residueBankBit src)
    (ThresholdLayer.writeMove (residueBankBit src) z)) = ψ z
  congr 1
  funext j
  rcases j with j|j
  · rfl
  · change xor (xor (z (.inr j)) (residueBankBit src (z ∘ Sum.inl) j))
      (residueBankBit src (z ∘ Sum.inl) j) = _
    cases z (.inr j) <;> cases residueBankBit src (z ∘ Sum.inl) j <;> rfl

end
end DepthReduction.Uniform.ShorResidueSource

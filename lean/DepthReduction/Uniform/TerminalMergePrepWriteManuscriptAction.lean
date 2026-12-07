module

public import DepthReduction.Uniform.TerminalMergePrepWritePairMove
public import DepthReduction.Uniform.TerminalMergePrepWriteLocalAction

/-! # The common-layout action of parallel manuscript writers -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData

noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev PairWriteWires (c : ActiveChain) := Σ J : Fin (nPairs c), (pairData c J).PWire

/-- Read the resource coordinate of a pair on its placed physical register. -/
def pairWriteResourcesPlace {W : Type} (c : ActiveChain) (place : PairWriteWires c ↪ W) :
    PairWriteResources c ↪ W :=
  ⟨fun z => place ⟨z.1,.inl z.2⟩,by
    rintro ⟨J,a⟩ ⟨K,b⟩ h
    have eq := place.injective h
    obtain ⟨rfl,same⟩ := Sigma.mk.inj_iff.mp eq
    exact congrArg (Sigma.mk J) (Sum.inl.inj (eq_of_heq same))⟩

@[simp] theorem pairWriteResourcesPlace_apply {W : Type} (c : ActiveChain)
    (place : PairWriteWires c ↪ W) (J : Fin (nPairs c)) (r : (pairData c J).Res) :
    pairWriteResourcesPlace c place ⟨J,r⟩ = place ⟨J,.inl r⟩ := rfl

/-- The placed manuscript writer presents every pair in the common register. -/
def manuscriptFamilyUF {W : Type} [DecidableEq W] (c : ActiveChain) (place : PairWriteWires c ↪ W) :
    Program W :=
  FamilyPreparation.program (fun J : Fin (nPairs c) => (pairData c J).PWire) place
    (List.finRange (nPairs c)) (List.nodup_finRange _) (fun J => (pairData c J).uFProg)

set_option maxHeartbeats 650000 in
/-- On each clean basis word, parallel pair writes implement the single global move. -/
theorem manuscriptFamilyUF_basis {W : Type} [DecidableEq W] (c : ActiveChain) (place : PairWriteWires c ↪ W)
    (x : W → Bool) (clean : ∀ J w, x (place ⟨J,.inr w⟩) = false) :
    run (manuscriptFamilyUF c place) (NativeBank.basis x) =
      NativeBank.basis (pairUFMove c (pairWriteResourcesPlace c place) x) := by
  classical
  let pw := fun J : Fin (nPairs c) => (pairData c J).PWire
  let roster := List.finRange (nPairs c)
  let nd := List.nodup_finRange (nPairs c)
  let ep := pairWriteResourcesPlace c place
  let y := pairUFMove c ep x
  have outsideScratch (J : Fin (nPairs c)) (w : (pairData c J).Scratch) : place ⟨J,.inr w⟩ ∉ Set.range ep := by
    rintro ⟨⟨K,r⟩,matchWire⟩
    have eq := place.injective matchWire
    obtain ⟨rfl,same⟩ := Sigma.mk.inj_iff.mp eq
    have equal : (Sum.inl r : (pairData c K).PWire) = Sum.inr w := eq_of_heq same
    nomatch equal
  have rows (J : Fin (nPairs c)) :
      run (pairData c J).uFProg (NativeBank.basis (fun w : pw J => x (place ⟨J,w⟩))) =
        NativeBank.basis (fun w : pw J => y (place ⟨J,w⟩)) := by
    let P := pairData c J
    let xJ : P.Res → Bool := fun r => x (place ⟨J,.inl r⟩)
    have input : (fun w : pw J => x (place ⟨J,w⟩)) = Sum.elim xJ (fun _ : P.Scratch => false) := by
      funext w
      cases w with
      | inl r => rfl
      | inr w => exact clean J w
    rw [input,pairUFLocal_basis]
    congr 1
    funext w
    cases w with
    | inl r => exact (pairUFMove_on_pair c ep x J r).symm
    | inr w =>
      change false = pairUFMove c ep x (place ⟨J,.inr w⟩)
      rw [pairUFMove_off_pairs c ep x _ (outsideScratch J w),clean J w]
  have atIndex : ∀ (is : List (Fin (nPairs c))) (J : Fin (nPairs c)) (w : pw J), J ∈ is →
      ∃ i : FamilyPreparation.Bundle pw is, FamilyPreparation.index pw is i = ⟨J,w⟩ := by
    intro is
    induction is with
    | nil => simp
    | cons j js ih =>
      intro J w mem
      rcases List.mem_cons.mp mem with rfl | live
      · exact ⟨.inl w,rfl⟩
      · obtain ⟨i,hi⟩ := ih J w live
        exact ⟨.inr i,hi⟩
  have unused (q : FamilyPreparation.Unused pw place roster nd) : x q.val = y q.val := by
    symm
    apply pairUFMove_off_pairs c ep x
    rintro ⟨⟨J,r⟩,eq⟩
    obtain ⟨i,hi⟩ := atIndex roster J (.inl r) (List.mem_finRange J)
    apply q.property
    exact ⟨i,by change place (FamilyPreparation.index pw roster i) = _; rw [hi]; exact eq⟩
  change run (FamilyPreparation.program pw place roster nd _) (NativeBank.basis x) = NativeBank.basis y
  rw [FamilyPreparation.program_basis,funext rows,funext unused,
    FamilyPreparation.product_basis pw (fun z => y (place z)),← NativeBank.tensor_basis]
  let lay := FamilyPreparation.layout pw place roster nd
  have fullWord : Sum.elim ((fun z => y (place z)) ∘ FamilyPreparation.index pw roster)
      (fun q : FamilyPreparation.Unused pw place roster nd => y q.val) = y ∘ lay := by
    funext q; cases q <;> rfl
  rw [fullWord]
  funext v
  have eq : v ∘ lay = y ∘ lay ↔ v = y := ⟨fun h => funext fun a => by
    simpa using congrFun h (lay.symm a),fun h => h ▸ rfl⟩
  change (if v ∘ lay = y ∘ lay then (1 : ℂ) else 0) = if v = y then 1 else 0
  by_cases h : v = y <;> simp only [eq,h,ite_true,ite_false]

set_option maxHeartbeats 650000 in
/-- The placed manuscript family acts by the global move on every joint ket
supported on zero work. Data and retained resources can be entangled. -/
theorem manuscriptFamilyUF_action {W : Type} [DecidableEq W] [Fintype W]
    (c : ActiveChain) (place : PairWriteWires c ↪ W) (ψ : Ket W)
    (clean : ∀ (x : W → Bool) J w, x (place ⟨J,.inr w⟩) = true → ψ x = 0) :
    run (manuscriptFamilyUF c place) ψ = fun x => ψ (pairUFMove c (pairWriteResourcesPlace c place) x) := by
  classical
  let ep := pairWriteResourcesPlace c place
  have moveInv : Function.Involutive (pairUFMove c ep) := by
    intro x
    funext q
    by_cases inside : q ∈ Set.range ep
    · obtain ⟨⟨J,r⟩,rfl⟩ := inside
      let P := pairData c J
      let xJ : P.Res → Bool := fun a => x (ep ⟨J,a⟩)
      have row : (fun a : P.Res => pairUFMove c ep x (ep ⟨J,a⟩)) = pairUFLocalMove P xJ :=
        funext fun a => pairUFMove_on_pair c ep x J a
      rw [pairUFMove_on_pair c ep (pairUFMove c ep x) J r,row]
      exact congrFun (pairUFLocalMove_involutive P xJ) r
    · rw [pairUFMove_off_pairs c ep _ q inside,pairUFMove_off_pairs c ep _ q inside]
  have sum : ψ = ∑ x, ψ x • NativeBank.basis x := by
    funext y
    simp [NativeBank.basis,Finset.sum_apply,mul_ite]
  funext y
  change run (manuscriptFamilyUF c place) ψ y = ψ (pairUFMove c ep y)
  rw [← linearRun_apply]
  conv_lhs => rw [sum,map_sum]
  conv_rhs => rw [sum]
  simp only [Finset.sum_apply,map_smul,linearRun_apply,Pi.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases cleanX : ∀ J w, x (place ⟨J,.inr w⟩) = false
  · rw [manuscriptFamilyUF_basis c place x cleanX]
    have commute : y = pairUFMove c ep x ↔ pairUFMove c ep y = x := moveInv.eq_iff.symm
    change ψ x * NativeBank.basis (pairUFMove c ep x) y = ψ x * NativeBank.basis x (pairUFMove c ep y)
    by_cases h : y = pairUFMove c ep x
    · rw [NativeBank.basis,NativeBank.basis,ite_eq_left h,ite_eq_left (commute.mp h)]
    · rw [NativeBank.basis,NativeBank.basis,ite_eq_right h,ite_eq_right (mt commute.mpr h)]
  · push Not at cleanX
    obtain ⟨J,w,dirty⟩ := cleanX
    simp [clean x J w (Bool.eq_true_of_not_eq_false dirty)]

end

end DepthReduction.Uniform.TerminalMergeReceiver

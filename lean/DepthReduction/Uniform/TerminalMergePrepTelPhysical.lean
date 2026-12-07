module

public import DepthReduction.Uniform.TerminalMergePrepTelAction
public import DepthReduction.Efficient.RelayRailDelay

/-! # Exact coefficients of independent preparations on the canonical merge chart -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  CatalystSplitting TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks TerminalOrdinaryElimination SerializedScan

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
namespace TelFamily

variable {I B : Type} (W : I → Type) (place : ((i : I) × W i) ↪ B) (is : List I)
variable [DecidableEq I] [∀ i, DecidableEq (W i)] (nd : is.Nodup) [DecidableEq B]

variable {J : Type} (V : J → Type) [DecidableEq J] [∀ j, DecidableEq (V j)]
    (second : ((j : J) × V j) ↪ B) (js : List J) (jsnd : js.Nodup)

/-- Independent preparations substitute in succession on the same chart. -/
theorem two_program_amps (p : (i : I) → Program (W i)) (q : (j : J) → Program (V j))
    (φ : (i : I) → Ket (W i)) (η : (j : J) → Ket (V j)) (rest : Ket B)
    (disjoint : ∀ b, uses W place is b → ¬ uses V second js b)
    (independent : ∀ x y, (∀ b, ¬ (uses W place is b ∨ uses V second js b) → x b = y b) → rest x = rest y) :
    run (FamilyPreparation.program W place is nd p ++ FamilyPreparation.program V second js jsnd q)
      (fun x => amps W place is φ x * amps V second js η x * rest x) =
        fun x => amps W place is (fun i => run (p i) (φ i)) x *
          amps V second js (fun j => run (q j) (η j)) x * rest x := by
  have rest₁ : ∀ x y, (∀ b, ¬ uses W place is b → x b = y b) →
      amps V second js η x * rest x = amps V second js η y * rest y := by
    intro x y same
    rw [amps_congr V second js η x y (fun b hb => same b (fun h => disjoint b h hb)),
      independent x y (fun b hb => same b (fun h => hb (Or.inl h)))]
  let out := fun i => run (p i) (φ i)
  have rest₂ : ∀ x y, (∀ b, ¬ uses V second js b → x b = y b) →
      amps W place is out x * rest x = amps W place is out y * rest y := by
    intro x y same
    rw [amps_congr W place is out x y (fun b hb => same b (disjoint b hb)),
      independent x y (fun b hb => same b (fun h => hb (Or.inr h)))]
  rw [run_append]
  simp only [mul_assoc]
  rw [program_amps W place is nd p φ (fun x => amps V second js η x * rest x) rest₁]
  change run (FamilyPreparation.program V second js jsnd q)
    (fun x => amps W place is out x * (amps V second js η x * rest x)) = _
  simp only [mul_left_comm (amps W place is out _)]
  rw [program_amps V second js jsnd q η (fun x => amps W place is out x * rest x) rest₂]
  simp only [mul_left_comm (amps V second js _ _) (amps W place is out _)]
  rfl

end TelFamily

/-- Precisely the port and label tags occur in the canonical five-clock roster. -/
theorem portLabelIndices_mem_iff {c : ActiveChain} (u : PortLabelIndex c) :
    u ∈ portLabelIndices c ↔ (∃ J a, u = ⟨J,.inl a⟩) ∨ ∃ J a, u = ⟨J,.inr (.inl a)⟩ := by
  constructor
  · intro hu
    rw [portLabelIndices,List.mem_append] at hu
    rcases hu with hp | hl
    · obtain ⟨v,hv,port⟩ := List.mem_filterMap.mp hp
      unfold portKey at port
      dsimp only at port
      split at port
      · cases port
        exact Or.inl ⟨_,_,rfl⟩
      · contradiction
    · obtain ⟨v,hv,label⟩ := List.mem_filterMap.mp hl
      unfold labelKey at label
      dsimp only at label
      split at label
      · split at label
        · cases label
          exact Or.inr ⟨_,_,rfl⟩
        · contradiction
      · contradiction
  · intro hu
    rw [portLabelIndices,List.mem_append]
    rcases hu with ⟨J,a,rfl⟩ | ⟨J,a,rfl⟩
    · apply Or.inl
      let E : Fin (nPairs c) × Fin (activeNames c).length ≃ PortLabelSite c := finProdFinEquiv
      let u := E (J,activeDepthLayout c a.val)
      have back : E.symm u = (J,activeDepthLayout c a.val) := E.symm_apply_apply _
      refine List.mem_filterMap.mpr ⟨u,by simp,?_⟩
      let code (z : Fin (nPairs c) × Fin (activeNames c).length) : Option (PortLabelIndex c) :=
        let b := (activeDepthLayout c).symm z.2
        if live : inPair c z.1.val b.val = true then some ⟨z.1,.inl ⟨b,live⟩⟩ else none
      change code (E.symm u) = _
      rw [back]
      simp only [code,Equiv.symm_apply_apply,dite_eq_left a.property]
    · apply Or.inr
      let E : Fin (nPairs c) × Fin (activeNames c).length ≃ PortLabelSite c := finProdFinEquiv
      let u := E (J,activeDepthLayout c a.val.val)
      have back : E.symm u = (J,activeDepthLayout c a.val.val) := E.symm_apply_apply _
      refine List.mem_filterMap.mpr ⟨u,by simp,?_⟩
      let code (z : Fin (nPairs c) × Fin (activeNames c).length) : Option (PortLabelIndex c) :=
        let b := (activeDepthLayout c).symm z.2
        if live : inPair c z.1.val b.val = true then
          if y0 : ySide c z.1 ⟨b,live⟩ = .y0 then some ⟨z.1,.inr (.inl ⟨⟨b,live⟩,y0⟩)⟩ else none
        else none
      change code (E.symm u) = _
      rw [back]
      have side : ySide c J a.val = .y0 := a.property
      simp only [code,Equiv.symm_apply_apply,dite_eq_left a.val.property,dite_eq_left side]

variable (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)

/-- The enlarged port and label addresses retain all original coordinates. -/
def telPortPlace := (portLabelPlaced s h rows order old inj).trans (telPrefixEmbedding s)

theorem telPortPlace_eq (u : (i : PortLabelIndex s.chain) × PortLabelW i) :
    telPortPlace s h rows order old inj u = canonicalCatalystAllocation old inj (CanonicalMergeOldWidth s)
      (.inl (alignedPrepAmbient s h rows order old inj (.inr (portLabelNamedPlace s.chain u)))) :=
  telPrefixEmbedding_allocation s old inj _

/-- The enlarged port/label bank and the complete canonical catalyst bank have
no physical wire in common. This uses the manuscript placement injectivity,
including the original pre/post work distinction at shared ports. -/
theorem telBanks_disjoint (cap : ℕ) (b : Fin (CanonicalMergeWidth s))
    (hp : TelFamily.uses PortLabelW (telPortPlace s h rows order old inj) (portLabelIndices s.chain) b) :
    ¬ TelFamily.uses CanonicalSiteWires (canonicalSiteFamilyPlace s h rows order old inj)
      (catalystSiteRoster old cap) b := by
  obtain ⟨i,hi,q,rfl⟩ := hp
  rintro ⟨a,ha,w,equal⟩
  rw [telPortPlace_eq] at equal
  have e := (canonicalCatalystAllocation old inj (CanonicalMergeOldWidth s)).injective equal
  rcases w with w | w | w
  · change Sum.inl (alignedPrepAmbient s h rows order old inj
        (.inr (.inl ⟨a.1,(pairData s.chain a.1).catRes a.2 (canonicalSiteReg a w)⟩))) =
      Sum.inl (alignedPrepAmbient s h rows order old inj (.inr (portLabelNamedPlace s.chain ⟨i,q⟩))) at e
    have coords := Sum.inr.inj ((alignedPrepAmbient s h rows order old inj).injective (Sum.inl.inj e))
    have named : (pairPlace s.chain) ⟨a.1,(pairData s.chain a.1).telPlace
        ⟨.inr (.inr a.2),.inl (canonicalSiteReg a w)⟩⟩ = portLabelNamedPlace s.chain ⟨i,q⟩ := coords
    obtain ⟨J,j⟩ := i
    have ss := (pairPlace s.chain).injective named
    obtain ⟨same,hw⟩ := Sigma.mk.inj_iff.mp ss
    obtain ⟨K,b,hb⟩ | ⟨K,b,hb⟩ := (portLabelIndices_mem_iff ⟨J,j⟩).mp hi
    · have kk := (Sigma.mk.inj_iff.mp hb).1
      subst K
      have jj := eq_of_heq (Sigma.mk.inj_iff.mp hb).2
      subst j
      obtain ⟨A,rho⟩ := a
      change A = J at same
      subst A
      have bad := (pairData s.chain J).telPlace.injective (eq_of_heq hw)
      cases (Sigma.mk.inj_iff.mp bad).1
    · have kk := (Sigma.mk.inj_iff.mp hb).1
      subst K
      have jj := eq_of_heq (Sigma.mk.inj_iff.mp hb).2
      subst j
      obtain ⟨A,rho⟩ := a
      change A = J at same
      subst A
      have bad := (pairData s.chain J).telPlace.injective (eq_of_heq hw)
      cases (Sigma.mk.inj_iff.mp bad).1
  · cases e
  · cases e

/-- The canonical local templates use the same zero-state convention as the
other members of the joined preparation. -/
theorem canonicalCatalystFamilyLocal_zero {c : ActiveChain} (a : CatalystSite c) :
    run (catalystFamilyLocal a) (NativeBank.basis fun _ => false) = canonicalCatalystFamilyOutput a := by
  unfold catalystFamilyLocal canonicalCatalystFamilyOutput
  have z : (NativeBank.basis fun _ : CanonicalSiteWires a => false) =
      catalystZeroPad (NativeBank.basis fun _ => false) := by
    funext x
    rw [catalystZeroPad]
    simp only [NativeBank.basis]
    by_cases h : ∀ q, x (.inr q) = false
    · have equiv : x ∘ Sum.inl = (fun _ => false) ↔ x = (fun _ => false) := by
        constructor
        · intro e
          funext q
          cases q with
          | inl q => exact congrFun e q
          | inr q => exact h q
        · rintro rfl; rfl
      rw [ite_eq_left h,equiv]
    · have hn : x ≠ (fun _ => false) := fun e => h (fun q => congrFun e (.inr q))
      rw [ite_eq_right h,ite_eq_right hn]
  rw [z]
  have result := canonicalKappaProgram_exact (catalystSiteArity a-1)
  simpa only [cleanInput_catalystZeroPad] using result

/-- Exact action of the numbered, joined preparation, with arbitrary ket on
untouched wires and both independently prepared banks initialized to zero. -/
theorem canonicalTelPrep_amps (bound cap : ℕ) (bounded : DegreeLE s.chain bound)
    (covers : ∀ a : CatalystSite s.chain, a ∈ catalystSiteRoster old cap)
    (p : Program (Fin (CanonicalMergeOldWidth s)))
    (pact : ∀ ψ, run p ψ = run (numberedPortLabelProgram s h rows order old inj) ψ)
    (rest : Ket (Fin (CanonicalMergeWidth s)))
    (indep : ∀ x y, (∀ b, ¬ (TelFamily.uses PortLabelW (telPortPlace s h rows order old inj)
        (portLabelIndices s.chain) b ∨ TelFamily.uses CanonicalSiteWires
          (canonicalSiteFamilyPlace s h rows order old inj) (catalystSiteRoster old cap) b) → x b = y b) →
      rest x = rest y) :
    let ports := TelFamily.amps PortLabelW (telPortPlace s h rows order old inj) (portLabelIndices s.chain)
    let cats := TelFamily.amps CanonicalSiteWires (canonicalSiteFamilyPlace s h rows order old inj)
      (catalystSiteRoster old cap)
    let p' := p.map (Layer.rename (telPrefixEmbedding s))
    let q := canonicalCatalystNativeProgram bound s h rows order old inj cap
    run (p' ++ q) (fun x => ports (fun _ => NativeBank.basis fun _ => false) x *
      cats (fun _ => NativeBank.basis fun _ => false) x * rest x) =
        fun x => ports (fun i => run (portLabelMember i) (NativeBank.basis fun _ => false)) x *
          cats canonicalCatalystFamilyOutput x * rest x := by
  intro ports cats p' q
  letI : DecidableEq (PortLabelIndex s.chain) := Classical.decEq _
  letI : DecidableEq (CatalystSite s.chain) := Classical.decEq _
  have pw : ∀ x, run p' x = run (FamilyPreparation.program PortLabelW (telPortPlace s h rows order old inj)
      (portLabelIndices s.chain) (portLabelIndices_nodup s.chain) portLabelMember) x := by
    intro x
    have lifted := Efficient.Relay.RailDelay.run_renamed_eq (telPrefixEmbedding s) p
      (numberedPortLabelProgram s h rows order old inj) pact x
    exact lifted.trans (TelFamily.program_widen PortLabelW (portLabelPlaced s h rows order old inj)
      (portLabelIndices s.chain) (portLabelIndices_nodup s.chain) (telPrefixEmbedding s) portLabelMember x)
  rw [run_append,pw,canonicalCatalystNativeProgram_action s h rows order old inj bound cap bounded covers,
    ← run_append]
  have act := TelFamily.two_program_amps PortLabelW (telPortPlace s h rows order old inj)
    (portLabelIndices s.chain) (portLabelIndices_nodup s.chain) CanonicalSiteWires
    (canonicalSiteFamilyPlace s h rows order old inj) (catalystSiteRoster old cap)
    (catalystSiteRoster_nodup old inj cap) portLabelMember catalystFamilyLocal
    (fun _ => NativeBank.basis fun _ => false) (fun _ => NativeBank.basis fun _ => false) rest
    (telBanks_disjoint s h rows order old inj cap) indep
  simpa only [ports,cats,canonicalCatalystFamilyProgram,funext canonicalCatalystFamilyLocal_zero] using act


end

end DepthReduction.Uniform.TerminalMergeReceiver

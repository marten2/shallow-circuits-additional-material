module

public import DepthReduction.Uniform.TerminalMergePrepTelChart
public import DepthReduction.Manuscript.MergePassAuxInit

/-! # The joined numbered preparation makes the manuscript pair state from zero -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Slots Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  CatalystSplitting TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks TerminalOrdinaryElimination SerializedScan

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 235000

variable (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)

private theorem portLabelNamedPlace_pair (c : ActiveChain) (J : Fin (nPairs c))
    (i : (pairData c J).TelIdx) (q : (pairData c J).TelW i) :
    portLabelNamedPlace c ⟨⟨J,i⟩,q⟩ = pairPlace c ⟨J,(pairData c J).telPlace ⟨i,q⟩⟩ := rfl

/-- The two temporary native banks occupy all pair data resources and only
those resources, plus the appended seed and work. -/
theorem telBanks_cover (cap : ℕ) (covers : ∀ a : CatalystSite s.chain, a ∈ catalystSiteRoster old cap)
    (v : (s.old.sum (Merge.mergeEmitter.fresh s)).Wire ⊕ TelTail s.chain) :
    let x := canonicalTelAmbient s h rows order old inj v
    TelFamily.uses PortLabelW (telPortPlace s h rows order old inj) (portLabelIndices s.chain) x ∨
        TelFamily.uses CanonicalSiteWires (canonicalSiteFamilyPlace s h rows order old inj)
          (catalystSiteRoster old cap) x ↔
      (∃ w : PairRes s.chain, v = .inl (.inr (.inl w))) ∨ ∃ w : TelTail s.chain, v = .inr w := by
  let E := canonicalTelAmbient s h rows order old inj
  change (_ ∨ _) ↔ _
  constructor
  · rintro (⟨i,hi,q,eq⟩ | ⟨a,ha,q,eq⟩)
    · have source := E.injective ((canonicalTelAmbient_port s h rows order old inj i q).symm.trans eq)
      subst v
      obtain ⟨J,a,rfl⟩ | ⟨J,a,rfl⟩ := (portLabelIndices_mem_iff i).mp hi
      · left
        rcases q with (q | ⟨q,hq⟩)
        · cases q <;> exact ⟨_,rfl⟩
        · exact ⟨_,rfl⟩
      · exact Or.inl ⟨_,rfl⟩
    · rcases q with q | q | q
      · rw [canonicalTelAmbient_data] at eq
        exact Or.inl ⟨_,(E.injective eq).symm⟩
      · have hb : canonicalSiteFamilyPlace s h rows order old inj ⟨a,.inr (.inl q)⟩ = E (.inr (.inl ⟨a,q⟩)) := rfl
        exact Or.inr ⟨_,(E.injective (hb.symm.trans eq)).symm⟩
      · have hb : canonicalSiteFamilyPlace s h rows order old inj ⟨a,.inr (.inr q)⟩ = E (.inr (.inr ⟨a,q⟩)) := rfl
        exact Or.inr ⟨_,(E.injective (hb.symm.trans eq)).symm⟩
  · rintro (⟨⟨J,w⟩,rfl⟩ | ⟨⟨a,w⟩ | ⟨a,w⟩,rfl⟩)
    · let P := pairData s.chain J
      obtain ⟨⟨i,q⟩,hit⟩ := P.telPlace_res w
      rcases i with a | a | ρ
      · left
        refine ⟨⟨J,.inl a⟩,(portLabelIndices_mem_iff _).mpr (Or.inl ⟨_,_,rfl⟩),q,?_⟩
        rw [canonicalTelAmbient_port,portLabelNamedPlace_pair]
        change E (.inl (.inr (pairPlace s.chain ⟨J,P.telPlace _⟩))) =
          E (.inl (.inr (pairPlace s.chain ⟨J,.inl w⟩)))
        rw [hit]
      · left
        refine ⟨⟨J,.inr (.inl a)⟩,(portLabelIndices_mem_iff _).mpr (Or.inr ⟨_,_,rfl⟩),q,?_⟩
        rw [canonicalTelAmbient_port,portLabelNamedPlace_pair]
        change E (.inl (.inr (pairPlace s.chain ⟨J,P.telPlace _⟩))) =
          E (.inl (.inr (pairPlace s.chain ⟨J,.inl w⟩)))
        rw [hit]
      · rcases q with q | q
        · right
          let a : CatalystSite s.chain := ⟨J,ρ⟩
          refine ⟨a,covers a,.inl ((canonicalSiteReg a).symm q),?_⟩
          rw [canonicalTelAmbient_data,Equiv.apply_symm_apply]
          have hit' : (P.catRes ρ q) = w := Sum.inl.inj hit
          change E (.inl (.inr (.inl ⟨J,P.catRes ρ q⟩))) = E (.inl (.inr (.inl ⟨J,w⟩)))
          rw [hit']
        · cases hit
    · exact Or.inr ⟨a,covers a,.inr (.inl w),rfl⟩
    · exact Or.inr ⟨a,covers a,.inr (.inr w),rfl⟩

/-- The product of the original manuscript's independently prepared pairs. -/
def mergeTelFamily (c : ActiveChain) : Program (Res c) :=
  FamilyPreparation.program (fun J : Fin (nPairs c) => (pairData c J).PWire) (pairPlace c)
    (List.finRange (nPairs c)) (List.nodup_finRange _) (fun J => (pairData c J).uTelProg)

private theorem telMember_zero (P : PairData) :
    @run P.PWire P.pWireDec P.uTelProg (NativeBank.basis fun _ => false) = catalystZeroPad P.resState := by
  have exact' := P.uTel_exact
  simp only [cleanInput_catalystZeroPad] at exact'
  exact exact'

/-- Coefficients of the manuscript's pair preparation: only pair resources
can be nonzero. -/
theorem mergeTelFamily_zero (c : ActiveChain) (r : Res c → Bool) :
    run (mergeTelFamily c) (NativeBank.basis fun _ => false) r =
      (∏ J : Fin (nPairs c), (pairData c J).resState fun w => r (.inl ⟨J,w⟩)) *
      (if ∀ w, r (.inr w) = false then 1 else 0) := by
  let W := fun J : Fin (nPairs c) => (pairData c J).PWire
  let place := pairPlace c
  let is := List.finRange (nPairs c)
  let nd := List.nodup_finRange (nPairs c)
  let p := fun J : Fin (nPairs c) => (pairData c J).uTelProg
  have runout := congrFun (FamilyPreparation.program_basis W place is nd p (fun _ => false)) r
  change run (FamilyPreparation.program W place is nd p) (NativeBank.basis fun _ => false) r = _
  rw [runout]
  change FamilyPreparation.product W (fun i => run (p i) (NativeBank.basis fun _ => false)) is
    (r ∘ FamilyPreparation.layout W place is nd ∘ Sum.inl) *
      NativeBank.basis (fun _ : FamilyPreparation.Unused W place is nd => false)
        (r ∘ FamilyPreparation.layout W place is nd ∘ Sum.inr) = _
  have product := Pair.product_apply W (fun i => run (p i) (NativeBank.basis fun _ => false)) place r is
    (r ∘ FamilyPreparation.layout W place is nd ∘ Sum.inl) (fun q => congrArg r (Pair.layout_inl W place is nd q))
  rw [product]
  have localExact : (is.map fun J => run (p J) (NativeBank.basis fun _ => false)
        (fun w => r (place ⟨J,w⟩))) =
      (is.map fun J : Fin (nPairs c) => catalystZeroPad ((pairData c J).resState)
        (fun w => r (place ⟨J,w⟩))) := by
    apply List.map_congr_left
    intro J _
    exact congrFun (telMember_zero (pairData c J)) _
  rw [localExact]
  simp only [NativeBank.basis,funext_iff]
  change ((List.finRange (nPairs c)).map (fun J : Fin (nPairs c) => catalystZeroPad ((pairData c J).resState)
      (fun w => r (place ⟨J,w⟩)))).prod * _ = _
  rw [← Fin.prod_univ_def]
  have readUnused : ((r ∘ FamilyPreparation.layout W place is nd ∘ Sum.inr) =
      (fun _ : FamilyPreparation.Unused W place is nd => false)) ↔
      (∀ u : Copy c, r (.inr (.inl u)) = false) ∧ (∀ t : RetT c, r (.inr (.inr (.inl t))) = false) := by
    constructor
    · intro clean
      refine ⟨fun u => ?_,fun t => ?_⟩
      · let q : FamilyPreparation.Unused W place is nd := ⟨.inr (.inl u),by
          change .inr (.inl u) ∉ Set.range (FamilyPreparation.embedding _ (pairPlace c) (List.finRange _) (List.nodup_finRange _))
          rw [range_pairEmbedding]; rintro (⟨a,e⟩ | ⟨a,e⟩) <;> cases e⟩
        simpa only [Function.comp_apply,Pair.layout_inr] using congrFun clean q
      · let q : FamilyPreparation.Unused W place is nd := ⟨.inr (.inr (.inl t)),by
          change .inr (.inr (.inl t)) ∉ Set.range (FamilyPreparation.embedding _ (pairPlace c) (List.finRange _) (List.nodup_finRange _))
          rw [range_pairEmbedding]; rintro (⟨a,e⟩ | ⟨a,e⟩) <;> cases e⟩
        simpa only [Function.comp_apply,Pair.layout_inr] using congrFun clean q
    · rintro ⟨copies,retired⟩
      funext q
      obtain ⟨a,ha⟩ := q
      change a ∉ Set.range (FamilyPreparation.embedding _ (pairPlace c) (List.finRange _) (List.nodup_finRange _)) at ha
      rw [range_pairEmbedding] at ha
      simp only [Function.comp_apply,Pair.layout_inr]
      rcases a with w | u | t | t
      · exact (ha (Or.inl ⟨w,rfl⟩)).elim
      · exact copies u
      · exact retired t
      · exact (ha (Or.inr ⟨t,rfl⟩)).elim
  by_cases clean : ∀ w, r (.inr w) = false
  · have all : (∀ u : Copy c, r (.inr (.inl u)) = false) ∧ (∀ t : RetT c, r (.inr (.inr (.inl t))) = false) :=
      ⟨fun u => clean _,fun t => clean _⟩
    rw [ite_eq_left clean,ite_eq_left (readUnused.mpr all)]
    congr 1
    apply Finset.prod_congr rfl
    intro J _
    unfold catalystZeroPad
    exact ite_eq_left (fun q => clean _)
  · rw [ite_eq_right clean,mul_zero]
    by_cases idle : (∀ u : Copy c, r (.inr (.inl u)) = false) ∧ (∀ t : RetT c, r (.inr (.inr (.inl t))) = false)
    · rw [ite_eq_left (readUnused.mpr idle),mul_one]
      push Not at clean
      obtain ⟨u,hu⟩ := clean
      rcases u with u | t | ⟨J,q⟩
      · exact (hu (idle.1 u)).elim
      · exact (hu (idle.2 t)).elim
      · apply Finset.prod_eq_zero (Finset.mem_univ J)
        unfold catalystZeroPad
        exact ite_eq_right (fun k => hu (k q))
    · rw [ite_eq_right (fun unused => idle (readUnused.mp unused)),mul_zero]

abbrev TelPortId (c : ActiveChain) := Σ J : Fin (nPairs c), (pairData c J).Y
abbrev TelLabelId (c : ActiveChain) := Σ J : Fin (nPairs c), {a : (pairData c J).Y // (pairData c J).side a = .y0}

private def portOrLabel (c : ActiveChain) : TelPortId c ⊕ TelLabelId c ↪ PortLabelIndex c where
  toFun := fun
    | .inl ⟨J,a⟩ => ⟨J,.inl a⟩
    | .inr ⟨J,a⟩ => ⟨J,.inr (.inl a)⟩
  inj' := by
    rintro (⟨J,a⟩ | ⟨J,a⟩) (⟨K,b⟩ | ⟨K,b⟩) eq
    all_goals obtain ⟨rfl,same⟩ := Sigma.mk.inj_iff.mp eq
    all_goals have same := eq_of_heq same
    all_goals cases same
    all_goals rfl

private theorem portOrLabel_perm (c : ActiveChain) :
    (portLabelIndices c).Perm (((Finset.univ : Finset (TelPortId c ⊕ TelLabelId c)).toList).map (portOrLabel c)) := by
  classical
  apply (List.perm_ext_iff_of_nodup (portLabelIndices_nodup c)
    ((Finset.nodup_toList _).map (portOrLabel c).injective)).mpr
  intro i
  rw [portLabelIndices_mem_iff,List.mem_map]
  constructor
  · rintro (⟨J,a,rfl⟩ | ⟨J,a,rfl⟩)
    · exact ⟨.inl ⟨J,a⟩,by simp,rfl⟩
    · exact ⟨.inr ⟨J,a⟩,by simp,rfl⟩
  · rintro ⟨⟨J,a⟩ | ⟨J,a⟩,_,rfl⟩
    · exact Or.inl ⟨_,_,rfl⟩
    · exact Or.inr ⟨_,_,rfl⟩

private theorem kappa_index_cast (k : ℕ) (pos : 0 < k) (v : Reg k → Bool) :
    kappa (k-1+1) (v ∘ Equiv.cast (congrArg Reg (Nat.sub_add_cancel pos))) = kappa k v := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rfl

private theorem telProd_fintype_irrel {A : Type} (u v : Fintype A) (f : A → ℂ) :
    (@Finset.univ A u).prod f = (@Finset.univ A v).prod f := by
  cases Subsingleton.elim u v
  rfl

private theorem telCard_fintype_irrel {A : Type} (u v : Fintype A) :
    @Fintype.card A u = @Fintype.card A v := by
  cases Subsingleton.elim u v
  rfl

private theorem pairResource_coefficient (P : PairData) (y : P.PWire → Bool) :
    P.resState (y ∘ Sum.inl) =
      (∏ a : P.Y, P.portAmp a (P.withZeroData (y ∘ Sum.inl))) *
      scale ^ Fintype.card {a : P.Y // P.side a = .y0} *
      ∏ ρ : P.CatIdx, kappa (P.catArity ρ) (fun w => y (.inl (P.catRes ρ w))) := by
  let z := P.withZeroData (y ∘ Sum.inl)
  have catEq : (∏ ρ : P.CatIdx, kappa (P.catArity ρ) (fun w => y (.inl (P.catRes ρ w)))) =
      ∏ ρ : P.CatIdx, kappa (P.catArity ρ) (fun w => z (P.catWire ρ w)) :=
    Finset.prod_congr rfl fun ρ _ => (P.kappa_wzd y ρ).symm
  rw [catEq,Fintype.prod_sum_type,Fintype.prod_sum_type]
  change P.resAmp z = _
  rw [show P.withZeroData (y ∘ Sum.inl) = z from rfl]
  simp only [PairData.resAmp,PairData.catArity,PairData.catWire,mul_assoc]
  apply congrArg₂ (· * ·)
  · exact telProd_fintype_irrel _ _ _
  · apply congrArg₂ (· * ·)
    · exact congrArg (fun k : ℕ => scale ^ k) (telCard_fintype_irrel _ _)
    · apply congrArg₂ (· * ·)
      · exact telProd_fintype_irrel _ _ _
      · apply congrArg₂ (· * ·)
        · exact telProd_fintype_irrel _ _ _
        · exact telProd_fintype_irrel _ _ _

/-- The measured physical port, label and catalyst coefficients reproduce the
manuscript resource ket, including the zero tests on the appended ancillas. -/
theorem telBanks_prepared_coefficients (cap : ℕ) (covers : ∀ a : CatalystSite s.chain, a ∈ catalystSiteRoster old cap)
    (x : Fin (CanonicalMergeWidth s) → Bool) :
    let E := canonicalTelAmbient s h rows order old inj
    let r : Res s.chain → Bool := fun u => x (E (.inl (.inr u)))
    let port := TelFamily.amps PortLabelW (telPortPlace s h rows order old inj) (portLabelIndices s.chain)
      (fun i => run (portLabelMember i) (NativeBank.basis fun _ => false)) x
    let cat := TelFamily.amps CanonicalSiteWires (canonicalSiteFamilyPlace s h rows order old inj)
      (catalystSiteRoster old cap) canonicalCatalystFamilyOutput x
    port * cat = (∏ J : Fin (nPairs s.chain), (pairData s.chain J).resState fun w => r (.inl ⟨J,w⟩)) *
      (if ∀ u : TelTail s.chain, x (E (.inr u)) = false then 1 else 0) := by
  classical
  intro E r port cat
  let c := s.chain
  let y (J : Fin (nPairs c)) : (pairData c J).PWire → Bool := fun w => r (pairPlace c ⟨J,w⟩)
  let input (J : Fin (nPairs c)) : PairWire (pairData c J) → Bool :=
    (pairData c J).withZeroData (fun w => r (.inl ⟨J,w⟩))
  let portAmp (J : Fin (nPairs c)) := ∏ a : (pairData c J).Y, (pairData c J).portAmp a (input J)
  let labelAmp (J : Fin (nPairs c)) := scale ^ Fintype.card {a : (pairData c J).Y // (pairData c J).side a = .y0}
  let catAmp (J : Fin (nPairs c)) := ∏ ρ : (pairData c J).CatIdx,
    kappa ((pairData c J).catArity ρ) (fun w => y J (.inl ((pairData c J).catRes ρ w)))
  by_cases tail : ∀ u : TelTail c, x (E (.inr u)) = false
  · rw [ite_eq_left tail,mul_one]
    have hp : port = (∏ J, portAmp J) * (∏ J, labelAmp J) := by
      let f (i : PortLabelIndex c) := run (portLabelMember i) (NativeBank.basis fun _ => false)
        (fun q => x (telPortPlace s h rows order old inj ⟨i,q⟩))
      change ((portLabelIndices c).map f).prod = _
      rw [((portOrLabel_perm c).map f).prod_eq,List.map_map,Finset.prod_map_toList,Fintype.prod_sum_type]
      have ports (a : TelPortId c) : f (portOrLabel c (.inl a)) = (pairData c a.1).portAmp a.2 (input a.1) := by
        rcases a with ⟨J,a⟩
        simp only [f,portOrLabel,Function.Embedding.coeFn_mk,canonicalTelAmbient_port]
        exact (pairData c J).tel_port a (y J)
      have labels (a : TelLabelId c) : f (portOrLabel c (.inr a)) = scale := by
        rcases a with ⟨J,a⟩
        simp only [f,portOrLabel,Function.Embedding.coeFn_mk,canonicalTelAmbient_port]
        exact (pairData c J).tel_lab a (y J)
      simp only [Function.comp_apply,ports,labels,Fintype.prod_sigma]
      change (∏ J, portAmp J) * (∏ J : Fin (nPairs c), ∏ _ : {a : (pairData c J).Y //
        (pairData c J).side a = .y0}, scale) = _
      simp only [Finset.prod_const,Finset.card_univ,labelAmp]
    have hc : cat = ∏ J, catAmp J := by
      let f (a : CatalystSite c) := canonicalCatalystFamilyOutput a
        (fun q => x (canonicalSiteFamilyPlace s h rows order old inj ⟨a,q⟩))
      have perm : (catalystSiteRoster old cap).Perm (Finset.univ : Finset (CatalystSite c)).toList := by
        apply (List.perm_ext_iff_of_nodup (catalystSiteRoster_nodup old inj cap) (Finset.nodup_toList _)).mpr
        intro a
        simp [covers]
      change ((catalystSiteRoster old cap).map f).prod = _
      rw [(perm.map f).prod_eq,Finset.prod_map_toList,Fintype.prod_sigma]
      apply Finset.prod_congr rfl
      intro J _
      apply Finset.prod_congr rfl
      intro ρ _
      let a : CatalystSite c := ⟨J,ρ⟩
      change f a = kappa (catalystSiteArity a) (fun w => y J (.inl ((pairData c J).catRes ρ w)))
      have localZero : ∀ u : CanonicalKappaAnc (catalystSiteArity a-1),
          x (canonicalSiteFamilyPlace s h rows order old inj ⟨a,.inr u⟩) = false := by
        rintro (u | u)
        · exact tail (.inl ⟨a,u⟩)
        · exact tail (.inr ⟨a,u⟩)
      unfold f canonicalCatalystFamilyOutput catalystZeroPad
      rw [ite_eq_left localZero]
      let raw : Reg (catalystSiteArity a) → Bool := fun w => x (E (.inl (.inr (.inl
        ⟨a.1,(pairData c a.1).catRes a.2 w⟩))))
      have reads : (fun q => x (canonicalSiteFamilyPlace s h rows order old inj ⟨a,q⟩)) ∘ Sum.inl =
          raw ∘ canonicalSiteReg a := by
        funext q
        exact congrArg x (canonicalTelAmbient_data s h rows order old inj a q)
      rw [reads]
      exact kappa_index_cast _ (catalystSiteArity_pos a) raw
    rw [hp,hc,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro J _
    exact (pairResource_coefficient (pairData c J) (y J)).symm
  · rw [ite_eq_right tail,mul_zero]
    suffices cat = 0 by rw [this,mul_zero]
    push Not at tail
    obtain ⟨⟨a,u⟩ | ⟨a,u⟩,dirty⟩ := tail
    · apply List.prod_eq_zero
      apply List.mem_map.mpr
      refine ⟨a,covers a,?_⟩
      unfold canonicalCatalystFamilyOutput catalystZeroPad
      exact ite_eq_right (fun clean => dirty (clean (.inl u)))
    · apply List.prod_eq_zero
      apply List.mem_map.mpr
      refine ⟨a,covers a,?_⟩
      unfold canonicalCatalystFamilyOutput catalystZeroPad
      exact ite_eq_right (fun clean => dirty (clean (.inr u)))

/-- The actual numbered joined preparation agrees with the original
teleportation resource preparation from zero. The old ket is arbitrary and
every appended seed and work wire is returned to zero. -/
theorem canonicalTelPrep_zero_exact (bound cap : ℕ) (bounded : DegreeLE s.chain bound)
    (covers : ∀ a : CatalystSite s.chain, a ∈ catalystSiteRoster old cap)
    (p : Program (Fin (CanonicalMergeOldWidth s)))
    (pact : ∀ ψ, run p ψ = run (numberedPortLabelProgram s h rows order old inj) ψ)
    (ψ : Ket s.old.Wire) :
    let E := canonicalTelAmbient s h rows order old inj
    let init := NativeBank.basis fun _ : Res s.chain => false
    let prog := p.map (Layer.rename (telPrefixEmbedding s)) ++
      canonicalCatalystNativeProgram bound s h rows order old inj cap
    run prog (relabel E (catalystZeroPad (tensor ψ init))) =
      relabel E (catalystZeroPad (tensor ψ (@run (Res s.chain) (inferInstance : DecidableEq (Res s.chain)) (mergeTelFamily s.chain) init))) := by
  classical
  intro E init prog
  let P := TelFamily.uses PortLabelW (telPortPlace s h rows order old inj) (portLabelIndices s.chain)
  let C := TelFamily.uses CanonicalSiteWires (canonicalSiteFamilyPlace s h rows order old inj)
    (catalystSiteRoster old cap)
  let port := TelFamily.amps PortLabelW (telPortPlace s h rows order old inj) (portLabelIndices s.chain)
  let cat := TelFamily.amps CanonicalSiteWires (canonicalSiteFamilyPlace s h rows order old inj)
    (catalystSiteRoster old cap)
  let base (x : Fin (CanonicalMergeWidth s) → Bool) : ℂ := ψ (fun w => x (E (.inl (.inl w))))
  let idle (x : Fin (CanonicalMergeWidth s) → Bool) : Prop := ∀ w, x (E (.inl (.inr (.inr w)))) = false
  let rest : Ket (Fin (CanonicalMergeWidth s)) := fun x => if idle x then base x else 0
  have freeOld (w : s.old.Wire) : ¬ (P (E (.inl (.inl w))) ∨ C (E (.inl (.inl w)))) := by
    intro used
    rcases (telBanks_cover s h rows order old inj cap covers _).mp used with ⟨a,e⟩ | ⟨a,e⟩ <;> cases e
  have freeIdle (w) : ¬ (P (E (.inl (.inr (.inr w)))) ∨ C (E (.inl (.inr (.inr w))))) := by
    intro used
    rcases (telBanks_cover s h rows order old inj cap covers _).mp used with ⟨a,e⟩ | ⟨a,e⟩ <;> cases e
  have independence : ∀ x y, (∀ b, ¬ (P b ∨ C b) → x b = y b) → rest x = rest y := by
    intro x y agree
    have sameOld : base x = base y := congrArg ψ (funext fun w => agree _ (freeOld w))
    have sameIdle : idle x = idle y := by
      apply propext
      unfold idle
      simp only [agree _ (freeIdle _)]
    by_cases zero : idle x
    · have h' : idle y := sameIdle ▸ zero
      simp only [rest,ite_eq_left zero,ite_eq_left h',sameOld]
    · have h' : ¬ idle y := fun h' => zero (sameIdle.symm ▸ h')
      simp only [rest,ite_eq_right zero,ite_eq_right h']
  have exactInput : relabel E (catalystZeroPad (tensor ψ init)) =
      fun x => port (fun _ => NativeBank.basis fun _ => false) x *
        cat (fun _ => NativeBank.basis fun _ => false) x * rest x := by
    funext x
    simp only [relabel,catalystZeroPad,Function.comp_apply,tensor]
    have hp : port (fun _ => NativeBank.basis fun _ => false) x = @ite ℂ (∀ b, P b → x b = false) (Classical.propDecidable _) 1 0 :=
      TelFamily.amps_basis_zero _ _ _ _
    have hc : cat (fun _ => NativeBank.basis fun _ => false) x = @ite ℂ (∀ b, C b → x b = false) (Classical.propDecidable _) 1 0 :=
      TelFamily.amps_basis_zero _ _ _ _
    have admissible : ((∀ w : TelTail s.chain, x (E (.inr w)) = false) ∧
          (∀ w : Res s.chain, x (E (.inl (.inr w))) = false)) ↔
        (∀ b, P b → x b = false) ∧ (∀ b, C b → x b = false) ∧ idle x := by
      constructor
      · rintro ⟨tail,fresh⟩
        have hit (b) (used : P b ∨ C b) : x b = false := by
          obtain ⟨v,rfl⟩ := E.surjective b
          rcases (telBanks_cover s h rows order old inj cap covers v).mp used with ⟨w,rfl⟩ | ⟨w,rfl⟩
          · exact fresh _
          · exact tail _
        exact ⟨fun b hb => hit b (Or.inl hb),fun b hb => hit b (Or.inr hb),fun w => fresh _⟩
      · rintro ⟨ports,cats,idleZero⟩
        have hit (v) (used : (∃ w : PairRes s.chain, v = .inl (.inr (.inl w))) ∨
            (∃ w : TelTail s.chain, v = .inr w)) : x (E v) = false := by
          rcases (telBanks_cover s h rows order old inj cap covers v).mpr used with hp' | hc'
          · exact ports _ hp'
          · exact cats _ hc'
        exact ⟨fun w => hit _ (Or.inr ⟨w,rfl⟩),fun w => match w with
          | .inl w => hit _ (Or.inl ⟨w,rfl⟩)
          | .inr w => idleZero w⟩
    rw [hp,hc]
    simp only [init,basis_apply,rest,Function.comp_def]
    by_cases lhs : (∀ w : TelTail s.chain, x (E (.inr w)) = false) ∧
        (∀ w : Res s.chain, x (E (.inl (.inr w))) = false)
    · obtain ⟨ports,cats,clean⟩ := admissible.mp lhs
      simp only [ite_eq_left lhs.1,ite_eq_left lhs.2,ite_eq_left ports,ite_eq_left cats,ite_eq_left clean,
        mul_one,one_mul]
      rfl
    · have rhs := fun r => lhs (admissible.mpr r)
      have vanish : ((@ite ℂ (∀ z, P z → x z = false) (Classical.propDecidable _) 1 0) *
          (@ite ℂ (∀ z, C z → x z = false) (Classical.propDecidable _) 1 0)) *
            (if idle x then base x else 0) = 0 := by
        by_cases b : ∀ z, P z → x z = false
        · by_cases c : ∀ z, C z → x z = false
          · have ni : ¬ idle x := fun i => rhs ⟨b,c,i⟩
            simp only [ite_eq_left b,ite_eq_left c,ite_eq_right ni,mul_zero]
          · simp only [ite_eq_left b,ite_eq_right c,mul_zero,zero_mul]
        · simp only [ite_eq_right b,zero_mul]
      rw [vanish]
      by_cases a : ∀ w : TelTail s.chain, x (E (.inr w)) = false
      · have na : ¬ ∀ w : Res s.chain, x (E (.inl (.inr w))) = false := fun b => lhs ⟨a,b⟩
        simp only [ite_eq_left a,ite_eq_right na,mul_zero]
      · rw [ite_eq_right a]
  rw [exactInput,canonicalTelPrep_amps s h rows order old inj bound cap bounded covers p pact rest independence]
  funext x
  simp only [relabel,catalystZeroPad,Function.comp_apply,tensor]
  rw [telBanks_prepared_coefficients s h rows order old inj cap covers x]
  rw [show init = (NativeBank.basis fun _ : Res s.chain => false) from rfl,mergeTelFamily_zero]
  simp only [Function.comp_def,E]
  by_cases tail : ∀ w : TelTail s.chain, x (canonicalTelAmbient s h rows order old inj (.inr w)) = false
  · by_cases restZero : idle x
    · have off : ∀ w, x (canonicalTelAmbient s h rows order old inj (.inl (.inr (.inr w)))) = false := restZero
      simp only [rest,ite_eq_left restZero,ite_eq_left tail,ite_eq_left off,mul_one]
      exact mul_comm _ _
    · have off : ¬ ∀ w, x (canonicalTelAmbient s h rows order old inj (.inl (.inr (.inr w)))) = false := restZero
      simp only [rest,ite_eq_right restZero,ite_eq_left tail,ite_eq_right off,mul_zero]
  · simp only [ite_eq_right tail,mul_zero,zero_mul]

/-- The circuit emitted directly from an ordinary source realizes the original
teleportation resource ket with its old state intact and fresh workspace zero. -/
theorem ordinaryTelPrepSchedule_exact {n : ℕ} (source : Program (Fin n))
    (ordinary : ∀ l ∈ source, ∀ g ∈ l.gates, Seed.ordinary g) :
    let t := Input.ofList (encode source).bits
    let s := ordinaryBodyState source
    let old := fun a : s.chain.Register => ordinaryBodyName source a.val
    let oldInj := (ordinaryBodyName_injective source).comp Subtype.val_injective
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain))
        (prog : Program (Fin (CanonicalMergeWidth s))),
      let rows := factorExpandedBanks h
      let order := factorExpandedBanks_perm h
      let E := canonicalTelAmbient s h rows order old oldInj
      let init := NativeBank.basis fun _ : Res s.chain => false
      (rawMergedBanks 4).output (ordinaryBodyOperand.output t) =
        nestedNameTape (bs.map (List.map (List.map (factorSymbolicName old)))) ∧
      read (ordinaryTelPrepSchedule.output t).toList = some ⟨CanonicalMergeWidth s, prog⟩ ∧
      depth prog = 5 + catDepth 5 ∧
      ∀ ψ : Ket s.old.Wire,
        run prog (relabel E (catalystZeroPad (tensor ψ init))) =
          relabel E (catalystZeroPad (tensor ψ (@run (Res s.chain) (inferInstance : DecidableEq (Res s.chain)) (mergeTelFamily s.chain) init))) := by
  obtain ⟨bs,h,p,symbolic,decoded,depthEq,covers,pact⟩ := ordinaryTelPrepSchedule_read source ordinary
  let t := Input.ofList (encode source).bits
  let s := ordinaryBodyState source
  let old := fun a : s.chain.Register => ordinaryBodyName source a.val
  let oldInj : Function.Injective old := (ordinaryBodyName_injective source).comp Subtype.val_injective
  let cap := (graphKeyLimitQuery 4).eval (ordinaryBodyOperand.output t) 0
  let rows := factorExpandedBanks h
  let order := factorExpandedBanks_perm h
  let prog := p.map (Layer.rename (telPrefixEmbedding s)) ++
    canonicalCatalystNativeProgram 4 s h rows order old oldInj cap
  exact ⟨bs,h,prog,symbolic,decoded,depthEq,
    canonicalTelPrep_zero_exact s h rows order old oldInj 4 cap
      (ordinaryEliminated_degree source ordinary) covers p pact⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver

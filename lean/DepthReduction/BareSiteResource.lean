module

public import DepthReduction.ProbeSlotColumn
public import DepthReduction.ProbePlus

/-! # Site and block preparation in the bare entrance coefficient -/

@[expose] public section
namespace DepthReduction.Pairing.RoundLayout
open Bank Circuit NativeBank FamilyPreparation Preparation
noncomputable section
variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)

private theorem destination_sign (id : SiteId) : ∀ n (w : ChoiBits n), destination (choiName id n w) = none
  | 0, w => nomatch w
  | _+1, .inl (.inl _) => rfl
  | _+1, .inl (.inr _) => rfl
  | _+1, .inr (_,_) => by by_cases h : id.bank % 2 = 0 <;> simp [signName,choiName,h,destination]

private theorem slot_outside (b : PairIndex ps) (w : Extra ps cut b) :
    blockRegisters ps cut ⟨b,extra ps cut b w⟩ ∉ Set.range (siteRegisters ps cut) := by
  rintro ⟨⟨v,c|work⟩,eq⟩ <;> rcases w with p|t
  · have names : choiName (siteId ps v) _ c = portName (innerCut ps cut b) (leftSites ps b) (rightSites ps b) p :=
      congrArg Subtype.val (Sum.inl.inj eq)
    have cd := destination_sign (siteId ps v) _ c
    have dest := (port_specs (innerCut ps cut b) (leftSites ps b) (rightSites ps b)
      (paperName (innerCut ps cut b) (leftSites ps b) (rightSites ps b) p.1) p.2).2
    rw [names] at cd
    change destination (portName _ _ _ p) = some _ at dest
    rw [cd] at dest; contradiction
  all_goals cases eq

theorem sign_extra_clean (b : PairIndex ps) (w : Extra ps cut b) (x : Fresh ps cut → Bool) (nonzero : signProduct ps cut x ≠ 0) :
    x (blockRegisters ps cut ⟨b,extra ps cut b w⟩) = false := by
  rw [←sign_product,←siteStage_exact] at nonzero
  apply FamilyPreparation.clean_outside _ (siteRegisters ps cut) _ _ _ _ (slot_outside ps cut b w) _ _ x nonzero
  intro v h
  have eq : v = fun _ => false := by by_contra neq; exact h (by simp only [basis,ite_eq_right neq])
  rw [eq]

theorem blockInput_clean (b : PairIndex ps) (x : Fresh ps cut → Bool) (nonzero : signProduct ps cut x ≠ 0) :
    blockInput ps cut b x = cleanInput (cleanInput (rawState ps cut b x)) := by
  classical
  funext y
  have aux : (fun w => x (blockRegisters ps cut ⟨b,extra ps cut b w⟩)) = (fun _ => false) :=
    funext (fun w => sign_extra_clean ps cut b w x nonzero)
  have eq : y ∘ extra ps cut b = (fun _ => false) ↔
      (∀ w : Preparation.Port (innerCut ps cut b) (leftSites ps b) (rightSites ps b), y (.inl (.inr w)) = false) ∧
      (∀ w : BlockWork ps cut b, y (.inr w) = false) := by
    constructor
    · intro h; exact ⟨fun w => congrFun h (.inl w),fun w => congrFun h (.inr w)⟩
    · rintro ⟨slots,scratch⟩; funext w; cases w with
      | inl w => exact slots w
      | inr w => exact scratch w
  simp only [blockInput,aux,basis,eq,cleanInput]
  split_ifs <;> simp_all
  rfl

include cut in
theorem bothUnique (b : PairIndex ps) : ((leftSites ps b ++ rightSites ps b).map OldSite.id).Nodup := by
  obtain ⟨_,_,I⟩ := interface ps cut b
  rw [List.map_append,List.nodup_append']
  refine ⟨I.leftUnique,I.rightUnique,?_⟩
  apply List.disjoint_iff_ne.mpr
  intro u hu v hv
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hu
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
  exact I.separate s hs r hr

def probeSite (b : PairIndex ps) (x : Fresh ps cut → Bool) (i : SiteReadout.Index (leftSites ps b) (rightSites ps b)) :=
  let f := innerCut ps cut b
  let ls := leftSites ps b
  let rs := rightSites ps b
  let unique := number_unique (2*b.val+1) (bankAt ps (2*b.val+1))
  SiteReadout.probeKernel f ls rs (bothUnique ps cut b) unique i
    (fun q => x (rawBlocks ps cut ⟨b,q.val⟩))

theorem rawState_sites (b : PairIndex ps) (x : Fresh ps cut → Bool) (z : RawBlock ps cut b → Bool) :
    rawState ps cut b x z = ∏ i, probeSite ps cut b x i (fun q => z q.val) :=
  SiteReadout.probeKernel_exact _ _ _ (bothUnique ps cut b) (number_unique (2*b.val+1) (bankAt ps (2*b.val+1))) _ _

/-- The exact native state on every block is the graph/shear/slot circuit on
the product of the actual right and left probe resource fibers, with zero
initial port and temporary bits. -/
theorem slotted_sites (b : PairIndex ps) (x : Fresh ps cut → Bool) (nz : signProduct ps cut x ≠ 0) :
    slottedColumn ps cut b x =
      run (slottedPaper (innerCut ps cut b) (leftSites ps b) (rightSites ps b))
        (cleanInput (cleanInput (fun z => ∏ i, probeSite ps cut b x i (fun q => z q.val)))) := by
  rw [slottedColumn,blockInput_clean ps cut b x nz,show rawState ps cut b x = _ from funext (rawState_sites ps cut b x)]

theorem beforeWrite_sites (y : Fresh ps cut → Bool) :
    let ids := List.finRange ((ps.length+1)/2)
    beforeWrite ps cut y = ∑ x, signProduct ps cut x *
      ((ids.map (fun b => slottedColumn ps cut b x (fun w => y (blockRegisters ps cut ⟨b,w⟩)))).prod *
        idleEntry (blockFamily ps cut) (blockRegisters ps cut) ids (List.nodup_finRange _) x y) := by
  classical
  intro ids
  let p := probeStage ps cut ++ blockStage ps cut
  have span : siteState ps cut = ∑ x, signProduct ps cut x • basis x := by
    funext v; simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,basis,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_eq_single v,sign_product]
    · simp
    · intro t _ ne; simp [Ne.symm ne]
    · simp
  change run (blockStage ps cut) (run (probeStage ps cut) _) y = _
  rw [← run_append,←linearRun_apply,span,map_sum]
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,linearRun_apply,run_append,probe_slot_column]
  rfl

end
end DepthReduction.Pairing.RoundLayout

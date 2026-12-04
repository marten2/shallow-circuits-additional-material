module

public import DepthReduction.Efficient.ProbeSixComputationalColumn
public import DepthReduction.RightAllPaths

/-! # Numbered mask wires in the six-qubit pairing column -/

public section

namespace DepthReduction.Efficient.ProbeSix.Placement

open Circuit NativeBank FamilyPreparation
open Pairing RoundLayout ProbeProgram SiteCompiler

noncomputable section

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [DecidableEq A] (ps : List (Bank.Poly A)) (cut : ℕ → A → Bool)

/-- A numbered receiving subset of the current pairing pass. -/
abbrev NumberedMask := (b : PairIndex ps) × (i : Fin (rightSites ps b).length) ×
  Links.Masks ((rightSites ps b).get i)

abbrev maskSite (m : NumberedMask ps) := (rightSites ps m.1).get m.2.1
abbrev MaskData (m : NumberedMask ps) := Fin (2^(maskSite ps m).axes.length)
abbrev MaskPosition := (m : NumberedMask ps) × MaskData ps m

/-- The paper resource name of a numbered subset position. -/
@[expose] def maskName (q : MaskPosition ps) : Wire :=
  .lateBell (maskSite ps q.1).id (q.1.2.2.val.map Fin.val) q.2.val

private def maskBlock (q : MaskPosition ps) : Blocks ps cut :=
  let b := q.1.1
  let i := q.1.2.1
  let m := q.1.2.2
  let rs := rightSites ps b
  let addr := Preparation.SiteReadout.signPorts (innerCut ps cut b) (leftSites ps b) rs (.inr i)
  ⟨b, .inl (addr (.inr (Preparation.SiteReadout.Right.bitsMask rs i m,q.2))).val⟩

private theorem maskBlock_name (q : MaskPosition ps) : blockName ps cut (maskBlock ps cut q) = maskName ps q := by
  let b := q.1.1
  let i := q.1.2.1
  let m := q.1.2.2
  let rs := rightSites ps b
  let k := innerCut ps cut b
  let ls := leftSites ps b
  let p : Preparation.SiteReadout.SignPorts (maskSite ps q.1).axes.length :=
    .inr (Preparation.SiteReadout.Right.bitsMask rs i m,q.2)
  change Preparation.paperName k ls rs (Preparation.SiteReadout.signPorts k ls rs (.inr i) p).val = _
  rw [Preparation.SiteReadout.signPorts_name]
  change Wire.lateBell (maskSite ps q.1).id
    ((maskPositions _ (Preparation.SiteReadout.Right.bitsMask rs i m).val).map Fin.val) q.2.val = _
  rw [Preparation.SiteReadout.Right.bitsMask_sub]
  rfl

omit [DecidableEq A] in
private theorem maskName_injective : Function.Injective (maskName ps) := by
  rintro ⟨⟨b,i,m⟩,p⟩ ⟨⟨c,j,n⟩,q⟩ h
  have site : ((rightSites ps b).get i).id = ((rightSites ps c).get j).id := (Wire.lateBell.inj h).1
  have bank : 2*b.val+1 = 2*c.val+1 :=
    (site_bank ps (List.get_mem _ i)).symm.trans ((congrArg SiteId.bank site).trans (site_bank ps (List.get_mem _ j)))
  obtain rfl : b = c := Fin.ext (by omega)
  let ids := ((rightSites ps b).map OldSite.id)
  let left : Fin ids.length := ⟨i, by simp [ids]⟩
  let right : Fin ids.length := ⟨j, by simp [ids]⟩
  have hit : ids.get left = ids.get right := by simpa [ids, left, right] using site
  have ij : i = j := Fin.ext (congrArg (fun t : Fin ids.length => t.val)
    ((number_unique (2*b.val+1) (bankAt ps (2*b.val+1))).get_inj_iff.mp hit))
  subst j
  have mn : m = n := Subtype.ext (List.map_injective_iff.mpr Fin.val_injective (Wire.lateBell.inj h).2.1)
  subst n
  have pq : p = q := Fin.ext (Wire.lateBell.inj h).2.2
  subst q
  rfl

/-- Every mask position on its existing physical wire, including idle positions. -/
def maskPort : MaskPosition ps ↪ Physical ps cut where
  toFun q := oldWire ps cut (.inl (RoundLayout.block ps cut (maskBlock ps cut q)))
  inj' := by
    intro p q h
    have raw := (RoundLayout.block ps cut).injective (Sum.inl.inj ((oldWire ps cut).injective h))
    apply maskName_injective ps
    rw [← maskBlock_name ps cut p, ← maskBlock_name ps cut q, raw]

theorem maskPort_named (q : MaskPosition ps) :
    ∃ w : Named ps cut, maskPort ps cut q = .inl (.inl w) ∧ w.val = maskName ps q := by
  let w := RoundLayout.block ps cut (maskBlock ps cut q)
  exact ⟨⟨w.val,Finset.mem_union_left _ w.property⟩,rfl,maskBlock_name ps cut q⟩

/-- The numbered site's valuation reads its existing physical mask port. -/
theorem value_maskPort (x : Physical ps cut → Bool) (q : MaskPosition ps) :
    value ps cut x (maskName ps q) = x (maskPort ps cut q) := by
  have live : maskName ps q ∈ names ps cut := by
    rw [← maskBlock_name ps cut q]
    exact Finset.mem_union_left _ (RoundLayout.block ps cut (maskBlock ps cut q)).property
  rw [value, dite_eq_left live]
  apply congrArg x
  apply congrArg (Sum.inl ∘ Sum.inl)
  exact Subtype.ext (maskBlock_name ps cut q).symm

/-- The wire selected by a generated transposition is the corresponding
numbered mask position. -/
theorem maskPort_endpoint (m : NumberedMask ps) (e : RightReadout.Swap m.2.2.val) (side : Bool) :
    maskPort ps cut ⟨m,RightReadout.endpoint e side⟩ =
      dataPort ps cut ⟨m.1,m.2.1,m.2.2,ProbeSix.groupIndex (rightSites ps m.1) m.2.1 m.2.2 e⟩ side := by
  apply congrArg (oldWire ps cut ∘ Sum.inl ∘ RoundLayout.block ps cut)
  apply blockName_injective ps cut
  rw [maskBlock_name]
  let s := maskSite ps m
  let sw := ProbeSix.groupIndex (rightSites ps m.1) m.2.1 m.2.2 e
  change maskName ps ⟨m, RightReadout.endpoint e side⟩ =
    Preparation.paperName (innerCut ps cut m.1) (leftSites ps m.1) (rightSites ps m.1)
      (Load.placement (innerCut ps cut m.1) (leftSites ps m.1) (rightSites ps m.1)
        s m.2.2 sw ((rightSites ps m.1).get_mem m.2.1) (.inl side))
  rw [Load.placement_name]
  have number : (RightReadout.endpoint e side).val = Load.position s m.2.2 sw side := by
    cases side
    · rfl
    · exact (RightReadout.edge_spec e).2.2.1
  exact congrArg (Wire.lateBell s.id (m.2.2.val.map Fin.val)) number

theorem maskPort_outside_detector (q : MaskPosition ps) :
    maskPort ps cut q ∉ Set.range (embed ps cut) := by
  rintro ⟨⟨j,(s|p)|w⟩,h⟩
  · rw [embed_selector] at h
    cases h
  · rw [embed_port] at h
    have n := congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj h))
    change name ps cut j p = blockName ps cut (maskBlock ps cut q) at n
    rw [maskBlock_name] at n
    cases n
  · rw [embed_work] at h
    cases h

/-- Idle mask positions belong to the spectator complement of the six-qubit
loaders and detectors. -/
def idleMaskPort (m : NumberedMask ps) (p : RightReadout.Idle m.2.2.val) : BellSpectator ps cut :=
  ⟨maskPort ps cut ⟨m,p.val⟩, maskPort_outside_detector ps cut ⟨m,p.val⟩, by
    rintro ⟨⟨⟨b,i,n,sw⟩,side⟩,hit⟩
    obtain ⟨e,rfl⟩ := (Preparation.SiteReadout.Right.swapEquiv (rightSites ps b) i n).surjective sw
    have eq := (maskPort ps cut).injective
      ((maskPort_endpoint ps cut ⟨b,i,n⟩ e side).trans hit)
    obtain rfl : (⟨b,i,n⟩ : NumberedMask ps) = m := congrArg Sigma.fst eq
    exact p.property ⟨(e,side), eq_of_heq ((Sigma.mk.inj_iff.mp eq).2)⟩⟩

/-- The occupied input position of every numbered mask. -/
abbrev MaskInput := (m : NumberedMask ps) → ZMod (2^(maskSite ps m).axes.length)

/-- Spectators outside all numbered mask positions. -/
abbrev OutsideMasks := {w : BellSpectator ps cut // w.val ∉ Set.range (maskPort ps cut)}

private def hotOnGroup (q : MaskInput ps) (g : RoundGroup ps) (side : Bool) : Bool :=
  let m : NumberedMask ps := ⟨g.1,g.2.1,g.2.2.1⟩
  let sw := g.2.2.2
  RightReadout.hot (q m) ⟨Load.position (maskSite ps m) m.2.2 sw side, (Load.position_bounds ..).2 side⟩

omit [DecidableEq A] in
private theorem hot_on_endpoint (q : MaskInput ps) (m : NumberedMask ps)
    (e : RightReadout.Swap m.2.2.val) (side : Bool) :
    hotOnGroup ps q ⟨m.1,m.2.1,m.2.2,ProbeSix.groupIndex (rightSites ps m.1) m.2.1 m.2.2 e⟩ side =
      RightReadout.hot (q m) (RightReadout.endpoint e side) := by
  apply congrArg (RightReadout.hot (q m))
  apply Fin.ext
  cases side
  · rfl
  · exact (RightReadout.edge_spec e).2.2.1.symm

/-- A one-hot input word on all numbered masks, with free amplitudes on the
remaining spectator coordinates. -/
def numberedMaskInput (q : MaskInput ps) (φ : Ket (OutsideMasks ps cut)) : Ket (Unused ps cut) :=
  endpointInput ps cut (fun g => basis (hotOnGroup ps q g)) fun θ =>
    (∏ m : NumberedMask ps, ∏ p : RightReadout.Idle m.2.2.val,
      RightReadout.delta (RightReadout.hot (q m) p.val) (θ (idleMaskPort ps cut m p))) *
      φ (fun w => θ w.val)

set_option maxHeartbeats 1000000 in
/-- When the spectators are a basis word, the entire numbered input is
the corresponding basis word on the detector complement. -/
theorem numbered_mask_input_basis (q : MaskInput ps) (x : Physical ps cut → Bool)
    (hot : ∀ (m : NumberedMask ps) (j : MaskData ps m),
      x (maskPort ps cut ⟨m,j⟩) = RightReadout.hot (q m) j) :
    numberedMaskInput ps cut q (basis (fun w => x w.val.val)) =
      basis (x ∘ Subtype.val) := by
  classical
  funext y
  have dataHot (g : RoundGroup ps) (b : Bool) :
      hotOnGroup ps q g b = x (dataPort ps cut g b) := by
    obtain ⟨c,i,m,sw⟩ := g
    obtain ⟨e,rfl⟩ := (Preparation.SiteReadout.Right.swapEquiv (rightSites ps c) i m).surjective sw
    exact (hot_on_endpoint ps q ⟨c,i,m⟩ e b).trans
      ((hot ⟨c,i,m⟩ _).symm.trans (congrArg x (maskPort_endpoint ps cut ⟨c,i,m⟩ e b)))
  let dataOK := ∀ (g : RoundGroup ps) (b : Bool),
    y (dataUnused ps cut g b) = x (dataPort ps cut g b)
  let idleOK := ∀ (m : NumberedMask ps) (p : RightReadout.Idle m.2.2.val),
    y (otherDetector ps cut (idleMaskPort ps cut m p)) = x (maskPort ps cut ⟨m,p.val⟩)
  let outsideOK := ∀ w : OutsideMasks ps cut, y (otherDetector ps cut w.val) = x w.val.val
  have split : y = x ∘ Subtype.val ↔ dataOK ∧ idleOK ∧ outsideOK := by
    constructor
    · rintro rfl
      exact ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
    · rintro ⟨data,idle,outside⟩
      funext w
      by_cases onData : w.val ∈ Set.range (fun z : RoundGroup ps × Bool => dataPort ps cut z.1 z.2)
      · obtain ⟨⟨g,b⟩,hit⟩ := onData
        have eq : dataUnused ps cut g b = w := Subtype.ext hit
        exact eq ▸ data g b
      · by_cases onMask : w.val ∈ Set.range (maskPort ps cut)
        · obtain ⟨⟨m,j⟩,hit⟩ := onMask
          let p : RightReadout.Idle m.2.2.val := ⟨j,by
            rintro ⟨⟨e,b⟩,eq⟩
            refine onData ⟨(⟨m.1,m.2.1,m.2.2,ProbeSix.groupIndex (rightSites ps m.1) m.2.1 m.2.2 e⟩,b),?_⟩
            exact (maskPort_endpoint ps cut m e b).symm.trans ((congrArg (fun i =>
              (maskPort ps cut) ⟨m,i⟩) eq).trans hit)⟩
          have eq : otherDetector ps cut (idleMaskPort ps cut m p) = w := Subtype.ext hit
          exact eq ▸ idle m p
        · have dst := complete_range (Local ps cut) (embed ps cut) (jobs ps cut) (jobs_nodup ps cut)
            (fun j => Finset.mem_toList.mpr (Finset.mem_univ j))
          have free : w.val ∉ Set.range (embed ps cut) := fun on =>
            w.property (Eq.mpr (congrArg (fun S : Set (Physical ps cut) => w.val ∈ S) dst) on)
          exact outside ⟨⟨w.val,free,onData⟩,onMask⟩
  have data (g : RoundGroup ps) :
      basis (hotOnGroup ps q g) (y ∘ dataUnused ps cut g) =
        if ∀ b, y (dataUnused ps cut g b) = x (dataPort ps cut g b) then (1 : ℂ) else 0 := by
    have eq : y ∘ dataUnused ps cut g = hotOnGroup ps q g ↔
        ∀ b, y (dataUnused ps cut g b) = x (dataPort ps cut g b) := by
      simp only [funext_iff, Function.comp_apply, dataHot]
    simp only [basis,eq]
  have idle (m : NumberedMask ps) (p : RightReadout.Idle m.2.2.val) :
      RightReadout.delta (RightReadout.hot (q m) p.val) (y (otherDetector ps cut (idleMaskPort ps cut m p))) =
        if y (otherDetector ps cut (idleMaskPort ps cut m p)) = x (maskPort ps cut ⟨m,p.val⟩)
          then (1 : ℂ) else 0 := by
    simp only [RightReadout.delta, hot m p.val]
  have outside : basis (fun w : OutsideMasks ps cut => x w.val.val)
      (fun w => y (otherDetector ps cut w.val)) = if outsideOK then (1 : ℂ) else 0 := by
    have eq : (fun w : OutsideMasks ps cut => y (otherDetector ps cut w.val)) =
        (fun w : OutsideMasks ps cut => x w.val.val) ↔ outsideOK := funext_iff
    simp only [basis,eq]
  have data_product : (∏ g, basis (hotOnGroup ps q g) (y ∘ dataUnused ps cut g)) =
      if dataOK then (1 : ℂ) else 0 := by
    simp only [data,Finset.prod_ite_zero,Finset.mem_univ,true_implies,Finset.prod_const_one,dataOK]
  have idle_product : (∏ m : NumberedMask ps, ∏ p : RightReadout.Idle m.2.2.val,
      RightReadout.delta (RightReadout.hot (q m) p.val) (y (otherDetector ps cut (idleMaskPort ps cut m p)))) =
      if idleOK then (1 : ℂ) else 0 := by
    simp only [idle,Finset.prod_ite_zero,Finset.mem_univ,true_implies,Finset.prod_const_one,idleOK]
  rw [numberedMaskInput, endpoint_input_at]
  change (∏ g, basis (hotOnGroup ps q g) (y ∘ dataUnused ps cut g)) *
    ((∏ m : NumberedMask ps, ∏ p : RightReadout.Idle m.2.2.val,
      RightReadout.delta (RightReadout.hot (q m) p.val) (y (otherDetector ps cut (idleMaskPort ps cut m p)))) *
      basis (fun w : OutsideMasks ps cut => x w.val.val) (fun w => y (otherDetector ps cut w.val))) = _
  rw [data_product, idle_product, outside]
  simp only [basis,split]
  by_cases da : dataOK <;> by_cases id : idleOK <;> by_cases ou : outsideOK <;>
    simp only [da,id,ou,ite_true,ite_false, true_and, false_and, mul_zero,mul_one]

/-- The exact native column on the numbered layout is the product of the
symbolic mask matrices, including their idle-coordinate delta factors. -/
theorem coherent_loaded_native_numbered_matrix (x : Physical ps cut → Bool)
    (q : MaskInput ps) (φ : Ket (OutsideMasks ps cut))
    (sel : SelectorsAgree ps cut x) (zero : ScratchZero ps cut x) :
    run (loadedReadoutClocks ps cut).program
      (cold ps cut (fun _ => false) (fun _ => false) (fun _ => false) (numberedMaskInput ps cut q φ)) x =
    (∏ m : NumberedMask ps, ProbeSix.maskMatrix (innerCut ps cut m.1) (leftSites ps m.1)
      (rightSites ps m.1) m.2.1 m.2.2 (value ps cut x) (q m) (fun p => x (maskPort ps cut ⟨m,p⟩))) *
      φ (fun w => x w.val.val) := by
  classical
  let pair (m : NumberedMask ps) := ∏ e : RightReadout.Swap m.2.2.val,
    let g : RoundGroup ps := ⟨m.1,m.2.1,m.2.2,ProbeSix.groupIndex (rightSites ps m.1) m.2.1 m.2.2 e⟩
    ProbeSix.maskPair (innerCut ps cut m.1) (leftSites ps m.1) (rightSites ps m.1) m.2.1 m.2.2 e
      (value ps cut x) (fun a b => RightReadout.delta (hotOnGroup ps q g false) a *
        RightReadout.delta (hotOnGroup ps q g true) b) (x (dataPort ps cut g false)) (x (dataPort ps cut g true))
  let idle (m : NumberedMask ps) := ∏ p : RightReadout.Idle m.2.2.val,
    RightReadout.delta (RightReadout.hot (q m) p.val) (x (maskPort ps cut ⟨m,p.val⟩))
  have matrix (m : NumberedMask ps) : ProbeSix.maskMatrix (innerCut ps cut m.1) (leftSites ps m.1)
      (rightSites ps m.1) m.2.1 m.2.2 (value ps cut x) (q m) (fun p => x (maskPort ps cut ⟨m,p⟩)) =
      pair m * idle m := by
    unfold ProbeSix.maskMatrix
    change _ * idle m = pair m * idle m
    refine congrArg (fun z : ℂ => z * idle m) ?_
    unfold pair
    apply Finset.prod_congr rfl
    intro e _
    simp only [maskPort_endpoint ps cut m e false, maskPort_endpoint ps cut m e true,
      hot_on_endpoint ps q m e false, hot_on_endpoint ps q m e true]
  have split : (∏ m : NumberedMask ps, ProbeSix.maskMatrix (innerCut ps cut m.1) (leftSites ps m.1)
      (rightSites ps m.1) m.2.1 m.2.2 (value ps cut x) (q m) (fun p => x (maskPort ps cut ⟨m,p⟩))) =
      (∏ m, pair m) * (∏ m, idle m) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun m _ => matrix m)
  have regroup : (∏ m, pair m) =
      ∏ b : PairIndex ps, ∏ i : Fin (rightSites ps b).length,
        ∏ m : Links.Masks ((rightSites ps b).get i), pair ⟨b,i,m⟩ := by
    simp only [Fintype.prod_sigma]
  rw [numberedMaskInput, coherent_loaded_native_mask_product ps cut x _ _ sel zero, ← mul_assoc, split, regroup]
  rfl

end
end DepthReduction.Efficient.ProbeSix.Placement

module

public import DepthReduction.Efficient.ProbeSixRightRoute
public import DepthReduction.Efficient.ProbeSixReadoutCoordinates
public import DepthReduction.Efficient.ProbeSixRouteBlocks

/-! # Contract the actual loader, warmup and odd H within one right mask -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix

open Circuit NativeBank OwnerKernels Pairing ProbeProgram ProbeProgram.Links
open RightReadout (Swap Idle endpoint hot delta)
open Pairing.Preparation.SiteBellReadout (oddPorts)
open Slots (scale phase)
open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A))
    (m : ReceivingMask rs)

abbrev MaskCoordinateJobs := Swap m.2.val × GroupIndex cut ls rs m.1 m.2

def maskJobWord (x : MaskCoordinates cut ls rs m → Bool) : MaskJobWords cut ls rs m.1 m.2 :=
  fun e p r => x (.inr ((e,p),r))

def maskLoaderColumn (q : ZMod (2^arity rs m.1)) (x : MaskCoordinates cut ls rs m → Bool) : ℂ :=
  ∑ l : EigenLabels rs m.1 m.2,
    loadedMaskWeight rs m.1 m.2 q l (x ∘ Sum.inl) *
      ∏ p : MaskCoordinateJobs cut ls rs m, basis (Placement.eigenWord (l p.1).1 (l p.1).2)
        (fun r => x (.inr (p,r)))

def maskWarmCut : Finset (MaskCoordinates cut ls rs m) :=
  Finset.univ.filter (Sum.elim (fun _ => false) fun p => Placement.innerPorts p.2)

def maskOddCut : Finset (MaskCoordinates cut ls rs m) :=
  Finset.univ.filter (Sum.elim (fun p : Fin (2^arity rs m.1) => p.val%2 == 1) (fun _ => false))

private def wordLayout :
    ((Fin (2^arity rs m.1) → Bool) × ((MaskCoordinateJobs cut ls rs m) → Ports → Bool)) ≃
      (MaskCoordinates cut ls rs m → Bool) where
  toFun u := Sum.elim u.1 (fun p => u.2 p.1 p.2)
  invFun z := (z ∘ Sum.inl,fun p r => z (.inr (p,r)))
  left_inv u := by rcases u; rfl
  right_inv z := by funext p; cases p <;> rfl

private theorem empty_coefficient {W : Type} [Fintype W] (x y : W → Bool) :
    (∏ p : W, if y p = x p then (1 : ℂ) else 0) = basis x y := by
  simp [basis,funext_iff,Finset.prod_ite_zero]

private def portWarmCut : Finset Ports := Finset.univ.filter (fun p => Placement.innerPorts p = true)

private theorem port_warm_entry (l : Bool × Bool) (z : Ports → Bool) :
    CutKernel.entries portWarmCut (Placement.eigenWord l.1 l.2) z = jobWarmupWeight l z := by
  rw [CutKernel.entries,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,
    Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
  by_cases h : z 0 = l.1 <;> by_cases k : z 1 = l.2 <;>
    simp [portWarmCut,Placement.innerPorts,Placement.eigenWord,jobWarmupWeight,phase,h,k,pow_succ]
  ring

private theorem warm_entries (x z : MaskCoordinates cut ls rs m → Bool) :
    CutKernel.entries (maskWarmCut cut ls rs m) x z =
      basis (x ∘ Sum.inl) (z ∘ Sum.inl) *
      ∏ p : MaskCoordinateJobs cut ls rs m, CutKernel.entries portWarmCut
        (fun r => x (.inr (p,r))) (fun r => z (.inr (p,r))) := by
  unfold CutKernel.entries
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp only [maskWarmCut,portWarmCut,Finset.mem_filter,Finset.mem_univ,true_and,
    Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,ite_false]
  rw [empty_coefficient]
  rfl

private theorem odd_entries (x z : MaskCoordinates cut ls rs m → Bool) :
    CutKernel.entries (maskOddCut cut ls rs m) x z =
      CutKernel.entries (oddPorts (2^arity rs m.1)) (x ∘ Sum.inl) (z ∘ Sum.inl) *
      basis (x ∘ Sum.inr) (z ∘ Sum.inr) := by
  unfold CutKernel.entries
  rw [Fintype.prod_sum_type]
  simp only [maskOddCut,oddPorts,Finset.mem_filter,Finset.mem_univ,true_and,
    Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,ite_false]
  rw [empty_coefficient]
  rfl

set_option maxHeartbeats 800000 in
private theorem warm_mask_loader (q : ZMod (2^arity rs m.1)) (z : MaskCoordinates cut ls rs m → Bool) :
    (∑ x, maskLoaderColumn cut ls rs m q x * CutKernel.entries (maskWarmCut cut ls rs m) x z) =
      ∑ l : EigenLabels rs m.1 m.2, loadedMaskWeight rs m.1 m.2 q l (z ∘ Sum.inl) *
        ∏ p : MaskCoordinateJobs cut ls rs m, jobWarmupWeight (l p.1) (fun r => z (.inr (p,r))) := by
  let f (l : EigenLabels rs m.1 m.2) (x : MaskCoordinates cut ls rs m → Bool) :=
    (loadedMaskWeight rs m.1 m.2 q l (x ∘ Sum.inl) *
      ∏ p : MaskCoordinateJobs cut ls rs m, basis (Placement.eigenWord (l p.1).1 (l p.1).2)
        (fun r => x (.inr (p,r)))) * CutKernel.entries (maskWarmCut cut ls rs m) x z
  simp only [maskLoaderColumn,Finset.sum_mul]
  change (∑ x, ∑ l : EigenLabels rs m.1 m.2, f l x) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [← (wordLayout cut ls rs m).sum_comp (f l),Fintype.sum_prod_type]
  let d (x : Fin (2^arity rs m.1) → Bool) := loadedMaskWeight rs m.1 m.2 q l x
  let job (p : MaskCoordinateJobs cut ls rs m) (w : Ports → Bool) :=
    basis (Placement.eigenWord (l p.1).1 (l p.1).2) w *
      CutKernel.entries portWarmCut w (fun r => z (.inr (p,r)))
  have product_value (a : Fin (2^arity rs m.1) → Bool) (b : MaskCoordinateJobs cut ls rs m → Ports → Bool) :
      f l (wordLayout cut ls rs m (a,b)) =
        (d a * basis a (z ∘ Sum.inl)) * ∏ p, job p (b p) := by
    unfold f
    rw [warm_entries]
    change (d a * (∏ p : MaskCoordinateJobs cut ls rs m,
      basis (Placement.eigenWord (l p.1).1 (l p.1).2) (b p))) *
      (basis a (z ∘ Sum.inl) * ∏ p : MaskCoordinateJobs cut ls rs m,
        CutKernel.entries portWarmCut (b p) (fun r => z (.inr (p,r)))) = _
    simp only [job, Finset.prod_mul_distrib]
    ring
  simp only [product_value, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Fintype.prod_sum job]
  have eval (p : MaskCoordinateJobs cut ls rs m) : (∑ w, job p w) =
      jobWarmupWeight (l p.1) (fun r => z (.inr (p,r))) := by
    rw [← port_warm_entry]
    simp [job,basis]
  simp only [eval]
  suffices (∑ a : Fin (2^arity rs m.1) → Bool, d a * basis a (z ∘ Sum.inl)) =
      d (z ∘ Sum.inl) by rw [this]
  simp [basis, mul_ite]

set_option maxHeartbeats 800000 in
/-- Once the loader is expressed in copied Bell sectors, the actual warmup
and odd-side H kernels give the mask route column used in the normalized
right readout. Each untouched wire is carried through by its delta. -/
theorem mask_route_kernel (q : ZMod (2^arity rs m.1)) (z : MaskCoordinates cut ls rs m → Bool) :
    (∑ y : MaskCoordinates cut ls rs m → Bool,
      (∑ x : MaskCoordinates cut ls rs m → Bool, maskLoaderColumn cut ls rs m q x *
        CutKernel.entries (maskWarmCut cut ls rs m) x y) *
        CutKernel.entries (maskOddCut cut ls rs m) y z) =
      maskRouteInput cut ls rs m.1 m.2 q (z ∘ Sum.inl) (maskJobWord cut ls rs m z) := by
  simp_rw [warm_mask_loader, odd_entries, Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold maskRouteInput
  apply Finset.sum_congr rfl
  intro l _
  let d (x : Fin (2^arity rs m.1) → Bool) :=
    loadedMaskWeight rs m.1 m.2 q l x * CutKernel.entries (oddPorts (2^arity rs m.1)) x (z ∘ Sum.inl)
  let w (b : MaskCoordinateJobs cut ls rs m → Ports → Bool) :=
    ∏ p : MaskCoordinateJobs cut ls rs m, jobWarmupWeight (l p.1) (b p)
  let f (y : MaskCoordinates cut ls rs m → Bool) :=
    (loadedMaskWeight rs m.1 m.2 q l (y ∘ Sum.inl) *
      ∏ p : MaskCoordinateJobs cut ls rs m, jobWarmupWeight (l p.1) (fun r => y (.inr (p,r)))) *
      (CutKernel.entries (oddPorts (2^arity rs m.1)) (y ∘ Sum.inl) (z ∘ Sum.inl) *
        basis (y ∘ Sum.inr) (z ∘ Sum.inr))
  change (∑ y, f y) = _
  rw [← (wordLayout cut ls rs m).sum_comp f,Fintype.sum_prod_type]
  have atWord (a : Fin (2^arity rs m.1) → Bool) (b : MaskCoordinateJobs cut ls rs m → Ports → Bool) :
      f (wordLayout cut ls rs m (a,b)) = d a * (w b * basis (fun p => b p.1 p.2) (z ∘ Sum.inr)) := by
    change (loadedMaskWeight rs m.1 m.2 q l a * w b) *
      (CutKernel.entries (oddPorts (2^arity rs m.1)) a (z ∘ Sum.inl) *
        basis (fun p => b p.1 p.2) (z ∘ Sum.inr)) = _
    dsimp only [d]
    ring
  simp only [atWord, ← Finset.mul_sum, ← Finset.sum_mul]
  let bw (p : MaskCoordinateJobs cut ls rs m) (r : Ports) := z (.inr (p,r))
  have spectator (b : MaskCoordinateJobs cut ls rs m → Ports → Bool) :
      basis (fun p => b p.1 p.2) (z ∘ Sum.inr) = (if bw = b then 1 else 0) := by
    have eq : z ∘ Sum.inr = (fun p => b p.1 p.2) ↔ bw = b := by
      constructor
      · intro h
        funext p r
        exact congrFun h (p,r)
      · intro h
        funext ⟨p,r⟩
        exact congrFun (congrFun h p) r
    simp only [basis,eq]
  simp only [spectator]
  have select : (∑ b, w b * (if bw = b then 1 else 0)) = w bw := by
    simp [mul_ite]
  rw [select]
  simp only [w,bw,Fintype.prod_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  exact mul_comm ..

end

namespace Placement

open RoundLayout CubicPreparation Preparation
open Preparation.SiteReadout.Right (bitsMask)

noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [DecidableEq A] (ps : List (Bank.Poly A)) (cut : ℕ → A → Bool)
    (b : PairIndex ps)

local notation "C" => innerCut ps cut b
local notation "L" => leftSites ps b
local notation "R" => rightSites ps b
local notation "U" => bothUnique ps cut b

abbrev PlacedMaskCoordinates (m : ReceivingMask R) := MaskCoordinates C L R m

def rawMaskCoordinate (m : ReceivingMask R) (q : PlacedMaskCoordinates ps cut b m) :
    SixRoundRaw ps cut b :=
  (componentLayout C L R U (.inr (.inl (some m))) q).val

theorem raw_mask_data_address (m : ReceivingMask R) (j : Fin (2^arity R m.1)) :
    routeRawAddress ps cut ⟨b,rawMaskCoordinate ps cut b m (.inl j)⟩ =
      maskPort ps cut ⟨⟨b,m.1,m.2⟩,j⟩ := by
  let nr : NumberedMask ps := ⟨b,m.1,m.2⟩
  have address := right_mask_raw_address ps cut nr j
  rw [six_round_addresses_named] at address
  exact (fromPhysical ps cut).injective (Sum.inl.inj address)

theorem raw_mask_job_address (m : ReceivingMask R) (e : Swap m.2.val)
    (k : GroupIndex C L R m.1 m.2) (p : Ports) :
    routeRawAddress ps cut ⟨b,rawMaskCoordinate ps cut b m (.inr ((e,k),p))⟩ =
      embed ps cut ⟨⟨b,m.1,m.2,groupIndex R m.1 m.2 e,k⟩,.inl (.inr p)⟩ := by
  rw [embed_port]
  apply congrArg (Sum.inl ∘ Sum.inl)
  apply Subtype.ext
  change sixName C L R (rawMaskCoordinate ps cut b m (.inr ((e,k),p))) =
    jobAddress C L R (groupJob C L R m.1 m.2 (groupIndex R m.1 m.2 e) k) p
  rw [rawMaskCoordinate, component_layout_mask, right_fourier_port_name]
  rfl

def maskLoadCoordinate (m : ReceivingMask R) (e : Swap m.2.val) :
    Bool ⊕ (GroupIndex C L R m.1 m.2 × Bool) → PlacedMaskCoordinates ps cut b m
  | .inl side => .inl (endpoint e side)
  | .inr (p,side) => .inr ((e,p),eigenPort side)

theorem raw_mask_loader_address (m : ReceivingMask R) (e : Swap m.2.val)
    (p : LoadArea ps cut (rightMaskGroup ps ⟨b,m.1,m.2⟩ e)) :
    routeRawAddress ps cut ⟨b,rawMaskCoordinate ps cut b m (maskLoadCoordinate ps cut b m e p)⟩ =
      loadPort ps cut (rightMaskGroup ps ⟨b,m.1,m.2⟩ e) p := by
  rcases p with side|⟨k,side⟩
  · exact (raw_mask_data_address ps cut b m (endpoint e side)).trans
      (maskPort_endpoint ps cut ⟨b,m.1,m.2⟩ e side)
  · exact raw_mask_job_address ps cut b m e k (eigenPort side)

/-- The actual warmup reaches precisely the four non-eigenbit port
coordinates of each job in this mask, and no Bell position. -/
theorem mask_warm_cut_mem (m : ReceivingMask R) (p : PlacedMaskCoordinates ps cut b m) :
    rawMaskCoordinate ps cut b m p ∈ rawCut ps cut (warmupMask ps cut) (some b) ↔
      p ∈ maskWarmCut C L R m := by
  change _ ∈ rawCut ps cut (warmupMask ps cut) (some b) ↔ _
  simp only [rawCut,maskWarmCut,Finset.mem_filter,Finset.mem_univ,true_and]
  change routeRawAddress ps cut ⟨b,rawMaskCoordinate ps cut b m p⟩ ∈ warmupMask ps cut ↔ _
  rcases p with q|⟨⟨e,k⟩,p⟩
  · rw [raw_mask_data_address]
    constructor
    · intro h
      obtain ⟨j,p,_,hit⟩ := warmup_mask_aux ps cut h
      exact (maskPort_outside_detector ps cut ⟨⟨b,m.1,m.2⟩,q⟩
        ⟨⟨j,.inl (.inr p)⟩,hit.symm⟩).elim
    · intro h
      cases h
  · rw [raw_mask_job_address]
    change _ ↔ decide (2 ≤ p.val) = true
    rw [decide_eq_true_eq]
    exact detector_port_mem_warmup ps cut _ p

/-- The actual odd Bell basis change is exactly the local odd-coordinate
Hadamard and is disjoint from every copied detector input. -/
theorem mask_odd_cut_mem (m : ReceivingMask R) (p : PlacedMaskCoordinates ps cut b m) :
    rawMaskCoordinate ps cut b m p ∈ rawCut ps cut (oddBellCut ps cut) (some b) ↔
      p ∈ maskOddCut C L R m := by
  simp only [rawCut,oddBellCut,maskOddCut,Finset.mem_filter,Finset.mem_univ,true_and]
  change oneHotBellMask ps cut (routeRawAddress ps cut ⟨b,rawMaskCoordinate ps cut b m p⟩) = true ↔ _
  rcases p with q|⟨⟨e,k⟩,p⟩
  · rw [raw_mask_data_address,right_mask_initial_h]
    rfl
  · rw [raw_mask_job_address,detector_initial_h]
    rfl

def maskLoadUsed (m : ReceivingMask R) : PlacedMaskCoordinates ps cut b m → Prop
  | .inl j => j ∈ Set.range (RightReadout.ports (2^arity R m.1) (m.2.val.length%2 == 1))
  | .inr (_,p) => p ∈ Set.range eigenPort

private theorem mask_load_image (m : ReceivingMask R) (p : PlacedMaskCoordinates ps cut b m) :
    p ∈ Set.range (fun z : Swap m.2.val × (Bool ⊕ (GroupIndex C L R m.1 m.2 × Bool)) =>
      maskLoadCoordinate ps cut b m z.1 z.2) ↔ maskLoadUsed ps cut b m p := by
  constructor
  · rintro ⟨⟨e,p⟩,rfl⟩
    rcases p with side|⟨k,side⟩
    · exact ⟨(e,side),rfl⟩
    · exact ⟨side,rfl⟩
  · rcases p with p|⟨⟨e,k⟩,p⟩
    · rintro ⟨⟨e,side⟩,hit⟩
      exact ⟨(e,.inl side),congrArg Sum.inl hit⟩
    · rintro ⟨side,rfl⟩
      exact ⟨(e,.inr (k,side)),rfl⟩

set_option maxHeartbeats 850000 in
/-- A port of this raw mask is loaded precisely when it is a moving Bell
endpoint or a detector eigenbit. -/
theorem mask_component_loader_range (m : ReceivingMask R) (p : PlacedMaskCoordinates ps cut b m) :
    routeRawAddress ps cut ⟨b,rawMaskCoordinate ps cut b m p⟩ ∈ Set.range
      (FamilyPreparation.embedding (LoadArea ps cut) (loaderEmbedding ps cut) (groups ps) (groups_nodup ps)) ↔
      maskLoadUsed ps cut b m p := by
  rw [FamilyPreparation.complete_range (LoadArea ps cut) (loaderEmbedding ps cut) (groups ps)
    (groups_nodup ps) (fun g => Finset.mem_toList.mpr (Finset.mem_univ g)),
    ← mask_load_image ps cut b m p]
  constructor
  · rintro ⟨⟨⟨d,k,n,sw⟩,u⟩,eq⟩
    obtain ⟨e,rfl⟩ := (Preparation.SiteReadout.Right.swapEquiv (rightSites ps d) k n).surjective sw
    have key := raw_mask_loader_address ps cut d (⟨k,n⟩ : ReceivingMask (rightSites ps d)) e u
    have raw := (routeRawAddress ps cut).injective (key.trans eq)
    have db : d = b := congrArg Sigma.fst raw
    subst d
    have same : rawMaskCoordinate ps cut b ⟨k,n⟩ (maskLoadCoordinate ps cut b ⟨k,n⟩ e u) =
        rawMaskCoordinate ps cut b m p :=
      eq_of_heq (Sigma.mk.inj_iff.mp raw).2
    have owner (m : ReceivingMask R) (p : PlacedMaskCoordinates ps cut b m) :
        rawReadoutOwner C L R U (rawMaskCoordinate ps cut b m p) = .inr (.inl (some m)) :=
      (componentLayout C L R U (.inr (.inl (some m))) p).property
    have tagged := congrArg (rawReadoutOwner C L R U) same
    rw [owner,owner] at tagged
    have mn : (⟨k,n⟩ : ReceivingMask R) = m :=
      Option.some.inj (Sum.inl.inj (Sum.inr.inj tagged))
    subst m
    have point : maskLoadCoordinate ps cut b ⟨k,n⟩ e u = p := by
      apply (componentLayout C L R U (.inr (.inl (some ⟨k,n⟩)))).injective
      exact Subtype.ext same
    exact ⟨(e,u),point⟩
  · rintro ⟨⟨e,u⟩,rfl⟩
    exact ⟨⟨rightMaskGroup ps ⟨b,m.1,m.2⟩ e,u⟩,(raw_mask_loader_address ps cut b m e u).symm⟩

/-- Restrict the actual loader matrix to one independent mask owner. -/
def placedMaskLoadKernel (m : ReceivingMask R) : Kernel (PlacedMaskCoordinates ps cut b m) := fun x y =>
  (∏ e : Swap m.2.val, run (localLoader ps cut (rightMaskGroup ps ⟨b,m.1,m.2⟩ e))
    (basis (x ∘ maskLoadCoordinate ps cut b m e)) (y ∘ maskLoadCoordinate ps cut b m e)) *
    ∏ p : PlacedMaskCoordinates ps cut b m, if maskLoadUsed ps cut b m p then 1 else if y p = x p then 1 else 0

def placedMaskInput (t : SignTuples ps) (m : ReceivingMask R) : PlacedMaskCoordinates ps cut b m → Bool :=
  fun p => placedSampleWord ps cut t (routeRawAddress ps cut ⟨b,rawMaskCoordinate ps cut b m p⟩)

theorem placed_mask_input_bell (t : SignTuples ps) (m : ReceivingMask R) (j : Fin (2^arity R m.1)) :
    placedMaskInput ps cut b t m (.inl j) = hot (tupleMaskInput ps t ⟨b,m.1,m.2⟩) j := by
  unfold placedMaskInput
  rw [raw_mask_data_address]
  exact sample_mask_hot ps cut t ⟨b,m.1,m.2⟩ j

theorem placed_mask_input_job (t : SignTuples ps) (m : ReceivingMask R) (e : Swap m.2.val)
    (k : GroupIndex C L R m.1 m.2) (p : Ports) :
    placedMaskInput ps cut b t m (.inr ((e,k),p)) = false := by
  unfold placedMaskInput
  rw [raw_mask_job_address]
  exact sampled_detector_blank ps cut t _ _

private theorem product_off {W : Type} [Fintype W] (s : Set W) [DecidablePred (· ∈ s)]
    (f : W → ℂ) :
    (∏ w : W, if w ∈ s then (1 : ℂ) else f w) = ∏ w : {w // w ∉ s}, f w.val := by
  let g (w : W) := if w ∈ s then (1 : ℂ) else f w
  change (∏ w : W, g w) = _
  rw [← (Equiv.sumCompl (· ∈ s)).prod_comp g,Fintype.prod_sum_type]
  change (∏ w : {w // w ∈ s}, g w.val) * (∏ w : {w // w ∉ s}, g w.val) = _
  have on : (∏ w : {w // w ∈ s}, g w.val) = 1 := by
    exact Finset.prod_eq_one fun w _ => ite_eq_left w.property
  rw [on,one_mul]
  exact Finset.prod_congr rfl (fun w _ => ite_eq_right w.property)

private theorem eigen_basis (l : Bool × Bool) (z : Ports → Bool) :
    ((∏ b : Bool, delta (Load.bits l.1 l.2 b) (z (eigenPort b))) *
      ∏ r : Ports, if r ∈ Set.range eigenPort then (1 : ℂ) else delta false (z r)) =
      basis (eigenWord l.1 l.2) z := by
  let p : Bool ↪ Ports := ⟨eigenPort,eigenPort_injective⟩
  let d (r : Ports) := delta (eigenWord l.1 l.2 r) (z r)
  let e := (Equiv.sumCongr (Equiv.ofInjective p p.injective) (Equiv.refl _)).trans (Equiv.sumCompl _)
  have join : (∏ r : Ports, d r) =
      (∏ b : Bool, d (eigenPort b)) * ∏ r : {r // r ∉ Set.range eigenPort}, d r.val := by
    exact (e.prod_comp d).symm.trans (Fintype.prod_sum_type (d ∘ e))
  have all : (∏ r : Ports, d r) = basis (eigenWord l.1 l.2) z := empty_coefficient _ _
  rw [← all,join]
  refine Eq.trans (congrArg ((∏ b : Bool, delta (Load.bits l.1 l.2 b) (z (eigenPort b))) * ·)
    (product_off (Set.range eigenPort) (fun r => delta false (z r)))) ?_
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro b _
    cases b <;> rfl
  · apply Finset.prod_congr rfl
    intro r _
    have z0 : r.val ≠ 0 := fun h => r.property ⟨false,h.symm⟩
    have z1 : r.val ≠ 1 := fun h => r.property ⟨true,h.symm⟩
    simp only [d,eigenWord,z0,z1,ite_false]

set_option maxHeartbeats 1500000 in
/-- The actual owner-managed mask loader on the occupied sample gives
exactly the coherent Bell-sector column, with the private copies fixed
and every idle mask position preserved. -/
theorem placed_mask_load_kernel (t : SignTuples ps) (m : ReceivingMask R)
    (y : PlacedMaskCoordinates ps cut b m → Bool) :
    placedMaskLoadKernel ps cut b m (placedMaskInput ps cut b t m) y =
      maskLoaderColumn C L R m (tupleMaskInput ps t ⟨b,m.1,m.2⟩) y := by
  let n : NumberedMask ps := ⟨b,m.1,m.2⟩
  let q := tupleMaskInput ps t n
  let pair (e : Swap m.2.val) (l : Bool × Bool) :=
    SwapReadout.encode (occupiedPair R m.1 m.2 e q) l.1 l.2 *
      Load.bell l.1 l.2 (fun side => y (.inl (endpoint e side)))
  let copied (e : Swap m.2.val) (l : Bool × Bool) :=
    ∏ p : GroupIndex C L R m.1 m.2, ∏ side : Bool,
      delta (Load.bits l.1 l.2 side) (y (.inr ((e,p),eigenPort side)))
  have each (e : Swap m.2.val) :
      run (localLoader ps cut (rightMaskGroup ps n e))
        (basis (placedMaskInput ps cut b t m ∘ maskLoadCoordinate ps cut b m e))
        (y ∘ maskLoadCoordinate ps cut b m e) =
      ∑ l : Bool × Bool, pair e l * copied e l := by
    have input : placedMaskInput ps cut b t m ∘ maskLoadCoordinate ps cut b m e =
        placedSampleWord ps cut t ∘ loadPort ps cut (rightMaskGroup ps n e) := by
      funext p
      exact congrArg (placedSampleWord ps cut t) (raw_mask_loader_address ps cut b m e p)
    rw [input,placed_mask_loader_column]
    apply Finset.sum_congr rfl
    intro l _
    apply congrArg (pair e l * ·)
    rw [← empty_coefficient,Fintype.prod_prod_type]
    rfl
  let keep := ∏ p : PlacedMaskCoordinates ps cut b m, if maskLoadUsed ps cut b m p then (1 : ℂ)
    else if y p = placedMaskInput ps cut b t m p then 1 else 0
  have entries : placedMaskLoadKernel ps cut b m (placedMaskInput ps cut b t m) y =
      (∏ e : Swap m.2.val, ∑ l : Bool × Bool, pair e l * copied e l) * keep :=
    congrArg (· * keep) (Finset.prod_congr rfl (fun e _ => each e))
  rw [entries,Fintype.prod_sum (fun (e : Swap m.2.val) (l : Bool × Bool) => pair e l * copied e l),Finset.sum_mul]
  unfold maskLoaderColumn
  apply Finset.sum_congr rfl
  intro l _
  have idle (j : Fin (2^arity R m.1)) :
      (if maskLoadUsed ps cut b m (.inl j) then (1 : ℂ)
        else if y (.inl j) = placedMaskInput ps cut b t m (.inl j) then 1 else 0) =
      if j ∈ Set.range (RightReadout.ports (2^arity R m.1) (m.2.val.length%2 == 1)) then 1 else delta (hot q j) (y (.inl j)) := by
    rw [placed_mask_input_bell]
    by_cases h : j ∈ Set.range (RightReadout.ports (2^arity R m.1) (m.2.val.length%2 == 1)) <;>
      simp only [maskLoadUsed,delta,h,ite_true,ite_false,q,n]
  have detector (e : Swap m.2.val) (p : GroupIndex C L R m.1 m.2) (r : Ports) :
      (if maskLoadUsed ps cut b m (.inr ((e,p),r)) then (1 : ℂ)
        else if y (.inr ((e,p),r)) = placedMaskInput ps cut b t m (.inr ((e,p),r)) then 1 else 0) =
      if r ∈ Set.range eigenPort then 1 else delta false (y (.inr ((e,p),r))) := by
    rw [placed_mask_input_job]
    by_cases h : r ∈ Set.range eigenPort <;> simp only [maskLoadUsed,delta,h,ite_true,ite_false]
  have d :
      (∏ p : PlacedMaskCoordinates ps cut b m, if maskLoadUsed ps cut b m p then (1 : ℂ)
        else if y p = placedMaskInput ps cut b t m p then 1 else 0) =
      (∏ p : Idle m.2.val, delta (hot q p.val) (y (.inl p.val))) *
        ∏ e : Swap m.2.val, ∏ p : GroupIndex C L R m.1 m.2,
          ∏ r : Ports, if r ∈ Set.range eigenPort then 1 else delta false (y (.inr ((e,p),r))) := by
    rw [Fintype.prod_sum_type]
    apply congrArg₂ (· * ·)
    · exact (Finset.prod_congr rfl (fun j _ => idle j)).trans
        (product_off (Set.range (RightReadout.ports (2^arity R m.1) (m.2.val.length%2 == 1)))
          (fun j => delta (hot q j) (y (.inl j))))
    · rw [Fintype.prod_prod_type,Fintype.prod_prod_type]
      apply Finset.prod_congr rfl
      intro e _
      apply Finset.prod_congr rfl
      intro p _
      exact Finset.prod_congr rfl (fun r _ => detector e p r)
  rw [show keep = _ from d,Finset.prod_mul_distrib,loadedMaskWeight,Fintype.prod_prod_type]
  change (∏ e, pair e (l e)) * (∏ e, copied e (l e)) * _ =
    ((∏ e, pair e (l e)) * (∏ p : Idle m.2.val, delta (hot q p.val) (y (.inl p.val)))) *
      ∏ e : Swap m.2.val, ∏ p : GroupIndex C L R m.1 m.2,
        basis (eigenWord (l e).1 (l e).2) (fun r => y (.inr ((e,p),r)))
  have read :
      (∏ e, copied e (l e)) * (∏ e : Swap m.2.val, ∏ p : GroupIndex C L R m.1 m.2,
        ∏ r : Ports, if r ∈ Set.range eigenPort then 1 else delta false (y (.inr ((e,p),r)))) =
        ∏ e : Swap m.2.val, ∏ p : GroupIndex C L R m.1 m.2,
          basis (eigenWord (l e).1 (l e).2) (fun r => y (.inr ((e,p),r))) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro e _
    unfold copied
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    exact eigen_basis (l e) (fun r => y (.inr ((e,p),r)))
  rw [← read]
  ac_rfl

/-- The actual owner-local loading, detector warmup and odd-Bell H prepare
the right mask column used by the recorded cubic contraction. -/
theorem placed_mask_route_kernel (t : SignTuples ps) (m : ReceivingMask R)
    (z : PlacedMaskCoordinates ps cut b m → Bool) :
    convolve (convolve (placedMaskLoadKernel ps cut b m)
        (CutKernel.entries (maskWarmCut C L R m))) (CutKernel.entries (maskOddCut C L R m))
      (placedMaskInput ps cut b t m) z =
      maskRouteInput C L R m.1 m.2 (tupleMaskInput ps t ⟨b,m.1,m.2⟩)
        (z ∘ Sum.inl) (maskJobWord C L R m z) := by
  unfold OwnerKernels.convolve
  simp only [placed_mask_load_kernel]
  exact mask_route_kernel C L R m _ z

end
end Placement
end DepthReduction.Efficient.ProbeSix

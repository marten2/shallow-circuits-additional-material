module

public import DepthReduction.Efficient.ProbeSixBellResolution
public import DepthReduction.Efficient.ProbeSixMask

/-! # Factor the physical detector column over the endpoint pairs -/

public section

namespace DepthReduction.Efficient.ProbeSix.Placement

open Circuit NativeBank FamilyPreparation
open Pairing RoundLayout ProbeProgram

noncomputable section

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [DecidableEq A] (ps : List (Bank.Poly A)) (cut : ℕ → A → Bool)

/-- An input on the data pairs and an independent, arbitrary spectator ket. -/
def endpointInput (ψ : RoundGroup ps → Ket Bool) (φ : Ket (BellSpectator ps cut)) :
    Ket (Unused ps cut) := fun y =>
  (∏ g, ψ g (y ∘ dataUnused ps cut g)) * φ (y ∘ otherDetector ps cut)

theorem endpoint_input_at (ψ : RoundGroup ps → Ket Bool) (φ : Ket (BellSpectator ps cut))
    (y : Unused ps cut → Bool) :
    endpointInput ps cut ψ φ y =
      (∏ g, ψ g (y ∘ dataUnused ps cut g)) * φ (y ∘ otherDetector ps cut) := by rfl

private def pairEncode (ψ : Ket Bool) (l : Bool × Bool) : ℂ :=
  SwapReadout.encode (fun a b => ψ (Load.bits a b)) l.1 l.2

private theorem pairDecode (ψ : Ket Bool) (y : Bool → Bool) :
    (∑ l : Bool × Bool, Load.bell l.1 l.2 y * pairEncode ψ l) = ψ y := by
  rw [Fintype.sum_prod_type]
  have h := congrFun (congrFun
    (SwapReadout.decode_encode (fun a b => ψ (Load.bits a b))) (y false)) (y true)
  have bits : Load.bits (y false) (y true) = y := by
    funext b
    cases b <;> rfl
  rw [bits] at h
  simpa only [SwapReadout.decode, Load.bell, pairEncode] using h

omit [DecidableEq A] in
private theorem group_product (f : RoundGroup ps → ℂ) :
    ((groups ps).map f).prod = ∏ g, f g := by
  classical
  rw [← List.prod_toFinset _ (groups_nodup ps)]
  simp [groups]

private def endpointCoefficients (ψ : RoundGroup ps → Ket Bool) (φ : Ket (BellSpectator ps cut))
    (l : RoundGroup ps → Bool × Bool) : Ket (BellSpectator ps cut) :=
  fun θ => (∏ g, pairEncode (ψ g) (l g)) * φ θ

private theorem endpoint_expansion (ψ : RoundGroup ps → Ket Bool) (φ : Ket (BellSpectator ps cut)) :
    endpointInput ps cut ψ φ = ∑ l : RoundGroup ps → Bool × Bool,
      bellSpectator ps cut (fun g => (l g).1) (fun g => (l g).2) (endpointCoefficients ps cut ψ φ l) := by
  classical
  funext y
  simp only [Finset.sum_apply, endpointInput, bellSpectator, endpointCoefficients, group_product,
    ← mul_assoc, ← Finset.sum_mul, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (g : RoundGroup ps) (l : Bool × Bool) =>
    Load.bell l.1 l.2 (y ∘ dataUnused ps cut g) * pairEncode (ψ g) l)]
  simp only [pairDecode]

private def groupWeight (g : RoundGroup ps) (v : Wire → Bool) (l : Bool × Bool) : ℂ :=
  ∏ p : Predicate ps cut g, localWeight ps cut (groupJobs ps cut ⟨g,p⟩) v l.1 l.2

private theorem weight_partition (v : Wire → Bool) (l : RoundGroup ps → Bool × Bool) :
    ((jobs ps cut).map (fun j => localWeight ps cut j v
      (l (jobGroup ps cut j)).1 (l (jobGroup ps cut j)).2)).prod =
      ∏ g, groupWeight ps cut g v (l g) := by
  classical
  rw [← List.prod_toFinset _ (jobs_nodup ps cut), jobs, Finset.toList_toFinset]
  rw [← (groupJobs ps cut).prod_comp, Fintype.prod_sigma]
  unfold groupWeight
  apply Finset.prod_congr rfl
  intro g _
  apply Finset.prod_congr rfl
  intro p _
  have label : jobGroup ps cut (groupJobs ps cut ⟨g,p⟩) = g :=
    congrArg Sigma.fst ((groupJobs ps cut).symm_apply_apply ⟨g,p⟩)
  rw [label]

/-- The transfer coefficient on a physical pair, after multiplying the
native detector weights for every job sharing that pair. -/
def endpointTransfer (g : RoundGroup ps) (v : Wire → Bool) (ψ : Ket Bool) (y : Bool → Bool) : ℂ :=
  ∑ l : Bool × Bool, groupWeight ps cut g v l * Load.bell l.1 l.2 y * pairEncode ψ l

/-- The whole physical detector column factors into one transfer for each
endpoint pair, with the spectator amplitude carried through. -/
theorem coherent_loaded_native_endpoint_product (x : Physical ps cut → Bool)
    (ψ : RoundGroup ps → Ket Bool) (φ : Ket (BellSpectator ps cut))
    (sel : SelectorsAgree ps cut x) (zero : ScratchZero ps cut x) :
    run (loadedReadoutClocks ps cut).program
      (cold ps cut (fun _ => false) (fun _ => false) (fun _ => false) (endpointInput ps cut ψ φ)) x =
    (∏ g, endpointTransfer ps cut g (value ps cut x) (ψ g) (x ∘ dataPort ps cut g)) *
      φ (x ∘ Subtype.val) := by
  classical
  rw [endpoint_expansion ps cut ψ φ, coherent_loaded_native_sum ps cut x _ sel zero]
  simp only [bellSpectator, endpointCoefficients, group_product, weight_partition]
  simp only [← mul_assoc, ← Finset.sum_mul, ← Finset.prod_mul_distrib]
  unfold endpointTransfer
  rw [Fintype.prod_sum (fun (g : RoundGroup ps) (l : Bool × Bool) =>
    groupWeight ps cut g (value ps cut x) l * Load.bell l.1 l.2 (x ∘ dataPort ps cut g) * pairEncode (ψ g) l)]
  rfl

/-- The local factor on the actual data pair equals the native transfer
used by the symbolic mask calculation. -/
theorem endpointTransfer_maskPair (b : PairIndex ps) (i : Fin (rightSites ps b).length)
    (m : Links.Masks ((rightSites ps b).get i)) (e : RightReadout.Swap m.val)
    (v : Wire → Bool) (ψ : Ket Bool) (y : Bool → Bool) :
    endpointTransfer ps cut ⟨b,i,m,ProbeSix.groupIndex (rightSites ps b) i m e⟩ v ψ y =
      ProbeSix.maskPair (innerCut ps cut b) (leftSites ps b) (rightSites ps b) i m e v
        (fun a b => ψ (Load.bits a b)) (y false) (y true) := by
  let k := innerCut ps cut b
  let ls := leftSites ps b
  let rs := rightSites ps b
  let sw := ProbeSix.groupIndex rs i m e
  let g : RoundGroup ps := ⟨b,i,m,sw⟩
  let input : SwapReadout.PairKet := fun a b => ψ (Load.bits a b)
  let weight : SwapReadout.PairKet := fun a b => groupWeight ps cut g v (a,b)
  have group_column (a b : Bool) : weight a b =
      ((ProbeSix.groupJobs k ls rs i m sw).map (fun j => ProbeSix.jobWeight k ls rs j v a b)).prod := by
    let f (p : GroupIndex k ls rs i m) := ProbeSix.jobWeight k ls rs (groupJob k ls rs i m sw p) v a b
    calc
      weight a b = ∏ p, f p := rfl
      _ = ((List.finRange (GroupTerms k ls rs i m).length).map f).prod := by
        rw [← List.ofFn_eq_map (f := f), List.prod_ofFn]
      _ = _ := by simp only [ProbeSix.groupJobs, List.map_map, Function.comp_def, f]
  have evaluated := SwapReadout.contracted (Bank.eval (GroupTerms k ls rs i m) v)
    (Bank.eval (groupError k ls rs i m sw false) v) (Bank.eval (groupError k ls rs i m sw true) v)
    input (groupScalar k ls rs i m sw v) weight
    (fun a b => (group_column a b).trans (group_weights_exact k ls rs i m sw v a b))
  change endpointTransfer ps cut g v ψ y = ProbeSix.maskPair k ls rs i m e v input (y false) (y true)
  rw [ProbeSix.maskPair, loaded_group_exact]
  rw [← congrFun (congrFun evaluated (y false)) (y true)]
  simp only [endpointTransfer, Fintype.sum_prod_type, SwapReadout.decode, Load.bell]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  unfold input weight pairEncode
  ac_rfl

/-- On a computational-basis input, the native transfer is exactly the
pair factor used in `ProbeSix.maskMatrix`. -/
theorem endpointTransfer_maskPair_basis (b : PairIndex ps) (i : Fin (rightSites ps b).length)
    (m : Links.Masks ((rightSites ps b).get i)) (e : RightReadout.Swap m.val)
    (v : Wire → Bool) (z y : Bool → Bool) :
    endpointTransfer ps cut ⟨b,i,m,ProbeSix.groupIndex (rightSites ps b) i m e⟩ v (basis z) y =
      ProbeSix.maskPair (innerCut ps cut b) (leftSites ps b) (rightSites ps b) i m e v
        (fun a b => RightReadout.delta (z false) a * RightReadout.delta (z true) b) (y false) (y true) := by
  rw [endpointTransfer_maskPair]
  have input : (fun a b => basis z (Load.bits a b)) =
      fun a b => RightReadout.delta (z false) a * RightReadout.delta (z true) b := by
    funext a b
    have equal : Load.bits a b = z ↔ a = z false ∧ b = z true := by
      constructor
      · intro h
        exact ⟨congrFun h false, congrFun h true⟩
      · rintro ⟨first, second⟩
        funext side
        cases side
        · exact first
        · exact second
    simp only [basis, RightReadout.delta, equal]
    by_cases first : a = z false <;> by_cases second : b = z true <;> simp [first, second]
  rw [input]


private def swapHeads (b : PairIndex ps) (i : Fin (rightSites ps b).length)
    (m : Links.Masks ((rightSites ps b).get i)) :
    RightReadout.Swap m.val ≃ Links.Swaps ((rightSites ps b).get i) m :=
  Equiv.ofBijective (ProbeSix.groupIndex (rightSites ps b) i m) ⟨by
    intro e f h
    have first : e.val.1 = f.val.1 := congrArg Subtype.val h
    apply Subtype.ext
    refine Prod.ext first ?_
    rw [(RightReadout.edge_spec e).2.2.1, (RightReadout.edge_spec f).2.2.1, first], by
    intro sw
    obtain ⟨e, he, head⟩ := List.mem_map.mp (List.mem_toFinset.mp sw.property)
    exact ⟨⟨e,List.mem_toFinset.mpr he⟩, Subtype.ext head⟩⟩

/-- The physical column on a computational word, indexed directly by the
transpositions of each mask. Every other output remains in the spectator amplitude. -/
theorem coherent_loaded_native_mask_product (x : Physical ps cut → Bool)
    (z : RoundGroup ps → Bool → Bool) (φ : Ket (BellSpectator ps cut))
    (sel : SelectorsAgree ps cut x) (zero : ScratchZero ps cut x) :
    run (loadedReadoutClocks ps cut).program
      (cold ps cut (fun _ => false) (fun _ => false) (fun _ => false)
        (endpointInput ps cut (fun g => basis (z g)) φ)) x =
      (∏ b : PairIndex ps, ∏ i : Fin (rightSites ps b).length,
        ∏ m : Links.Masks ((rightSites ps b).get i), ∏ e : RightReadout.Swap m.val,
          let g : RoundGroup ps := ⟨b,i,m,ProbeSix.groupIndex (rightSites ps b) i m e⟩
          ProbeSix.maskPair (innerCut ps cut b) (leftSites ps b) (rightSites ps b) i m e (value ps cut x)
            (fun a b => RightReadout.delta (z g false) a * RightReadout.delta (z g true) b)
            (x (dataPort ps cut g false)) (x (dataPort ps cut g true))) * φ (x ∘ Subtype.val) := by
  classical
  rw [coherent_loaded_native_endpoint_product ps cut x (fun g => basis (z g)) φ sel zero]
  congr 1
  simp only [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro b _
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro m _
  rw [← (swapHeads ps b i m).prod_comp]
  apply Finset.prod_congr rfl
  intro e _
  exact endpointTransfer_maskPair_basis ps cut b i m e (value ps cut x) _ _

end
end DepthReduction.Efficient.ProbeSix.Placement

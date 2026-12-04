module

public import DepthReduction.BlockResidual

/-! # Site factors of the pairing round in the physical block layout -/

@[expose] public section
namespace DepthReduction.Pairing.BlockResidual
open Bank Slots Circuit TerminalChain NativeBank Paper.Composition RoundLayout RoundWriteKernel
open FixedTranscript NamedWriteMatrix Preparation SlotSupport JointWrites
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
variable (s : RoundState) (b : Pair s)

abbrev lefts := leftSites s.chain.banks b
abbrev rights := rightSites s.chain.banks b
abbrev crossing := innerCut s.chain.banks s.chain.cut b
abbrev Sites := SiteReadout.Index (lefts s b) (rights s b)
abbrev Fiber (i : Sites s b) := SiteReadout.Fiber (crossing s b) (lefts s b) (rights s b) i
abbrev SiteProduct := (i : Sites s b) → Ket (Fiber s b i)

theorem sites_distinct : ((lefts s b ++ rights s b).map OldSite.id).Nodup := TerminalWrites.numbered_ids ..

theorem writes_checked (out : s.fresh.Wire → Bool) (h : FixedTranscript.supported s out) :
    record s out ∘ Subtype.val = Junction.Fourier.labels
      (Function.Embedding.subtype (· ∈ Fourier.targetNames (rows s b))) (rows s b) (record s out) := by
  let i := blockClock s.chain.banks s.chain.cut b
  have pass := (h i).1
  have same : ((NamedWriteMatrix.banks s).get i).rows = rows s b := rows_at s.chain.banks s.chain.cut b
  rw [same] at pass
  have unique : ((rows s b).flatMap Junction.Row.targets).Nodup :=
    Fourier.distinct_targets _ _ _ _ _ (sites_distinct s b)
  funext w
  obtain ⟨r,hr,hw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp w.property)
  exact (pass r hr w.val hw).trans (Fourier.value_of_owned _ _ r hr w hw unique).symm

def localPrepared (f : SiteProduct s b) (word : Bits s b → Bool) :=
  let ψ := fun z : PaperRaw (crossing s b) (lefts s b) (rights s b) → Bool =>
    ∏ i : Sites s b, f i (fun q => z q.val)
  run (slottedPaper (crossing s b) (lefts s b) (rights s b)) (cleanInput (cleanInput ψ)) (Sum.elim word (fun _ => false))

def siteFactor (out : s.fresh.Wire → Bool) (i : Sites s b) (f : Ket (Fiber s b i)) :=
  ∑ z, SiteReadout.row (crossing s b) (lefts s b) (rights s b) (record s out) (record s out) i z * f z

open scoped Classical in
/-- For the fixed physical record, the actual slot/shear preparation
followed by its global block row contracts to the product of native site
rows. The incoming frame and the equality on all write controls are
obtained directly from the generated stage. -/
theorem local_sites (out : s.fresh.Wire → Bool) (keep : FixedTranscript.supported s out) (f : SiteProduct s b) :
    (∑ word, localPrepared s b f word * blockRow s out b word) =
      if agrees (fun p : Port (crossing s b) (lefts s b) (rights s b) => p.1) (observed s out b)
      then ∏ i : Sites s b, siteFactor s b out i (f i) else 0 := by
  classical
  let cut := crossing s b
  let ls := lefts s b
  let rs := rights s b
  let v := record s out
  let ψ := fun z : PaperRaw cut ls rs → Bool => ∏ i : Sites s b, f i (fun q => z q.val)
  let I := ((RoundLayout.interface s.chain.banks s.chain.cut b).choose_spec).choose_spec
  let st (z : (Bits s b ⊕ BlockWork s.chain.banks s.chain.cut b) → Bool) :=
    phase (Junction.Fourier.graph (rows s b) (sampled s out b (z ∘ Sum.inl))) *
      run (slottedPaper cut ls rs) (cleanInput (cleanInput ψ)) z
  have observation : v ∘ SlotSupport.names cut ls rs = observed s out b := funext (read_raw s out b)
  have sum := SiteReadout.native_sites cut ls rs (s.chain.cut (2*b.val)) b.val (local_owners s.chain.banks b)
    (previous s.chain.banks s.chain.cut b) (previous_valid s.chain.banks s.chain.cut b).stage I (sites_distinct s b)
    v v (writes_checked s b out keep) f
  change run (parallel [SignedCube.uniformLayer] []) st (Sum.elim (v ∘ SlotSupport.names cut ls rs) (fun _ => false)) =
    (if agrees _ (v ∘ SlotSupport.names cut ls rs) then _ else 0) at sum
  rw [observation] at sum
  apply Eq.trans _ sum
  have slice := congrFun (Spectator.parallel_slice [SignedCube.uniformLayer] st (fun _ => false)) (observed s out b)
  apply Eq.trans _ slice.symm
  rw [show run [SignedCube.uniformLayer] (Spectator.slice st (fun _ => false)) (observed s out b) = _ from transform_sum ..]
  apply Finset.sum_congr rfl; intro z _
  change localPrepared s b f z * (blockPhase s out b z * coefficient z (observed s out b)) =
    (blockPhase s out b z * localPrepared s b f z) * coefficient z (observed s out b)
  ring

open scoped Classical in
theorem family_sites (out : s.fresh.Wire → Bool) (keep : FixedTranscript.supported s out)
    (f : (b : Pair s) → SiteProduct s b) :
    (∑ xs : Fields s, (∏ b : Pair s, localPrepared s b (f b) (xs b)) * ∏ b : Pair s, blockRow s out b (xs b)) =
      if ∀ b : Pair s, agrees (fun p : Port (crossing s b) (lefts s b) (rights s b) => p.1) (observed s out b)
      then ∏ b : Pair s, ∏ i : Sites s b, siteFactor s b out i (f b i) else 0 := by
  classical
  simp only [←Finset.prod_mul_distrib,← Fintype.prod_sum (fun (b : Pair s) x =>
    localPrepared s b (f b) x * blockRow s out b x),local_sites s _ out keep,
    Finset.prod_ite_zero,Finset.mem_univ,true_implies]

end
end DepthReduction.Pairing.BlockResidual

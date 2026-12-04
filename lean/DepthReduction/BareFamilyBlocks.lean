module

public import DepthReduction.BareSiteResource
public import DepthReduction.BellBlockPartition
public import DepthReduction.BlockResidualSites

/-! # Actual native sign and probe inputs to the complete block row sum -/

@[expose] public section
namespace DepthReduction.Pairing.BlockResidual
open Bank Circuit NativeBank Paper.Composition RoundLayout Preparation RoundEntrance.Placed
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable (s : RoundState)

def signSites (a : s.fresh.Wire → Bool) (b : Pair s) : SiteProduct s b := probeSite s.chain.banks s.chain.cut b a

def scratch (e : Exterior s → Bool) (b : Pair s) : BlockWork s.chain.banks s.chain.cut b → Bool :=
  fun q => external s e (blockRegisters s.chain.banks s.chain.cut ⟨b,.inr q⟩)

def spareWeight (e : Exterior s → Bool) (a : s.fresh.Wire → Bool) : ℂ :=
  let ps := s.chain.banks
  let cut := s.chain.cut
  let ids := List.finRange ((ps.length+1)/2)
  (∏ b : Pair s, basis (fun _ => false) (scratch s e b)) *
    FamilyPreparation.idleEntry (blockFamily ps cut) (blockRegisters ps cut) ids (List.nodup_finRange _)
      a (clearProbes ps cut (external s e))

private theorem no_probe (b : Pair s) (u : blockFamily s.chain.banks s.chain.cut b) :
    blockRegisters s.chain.banks s.chain.cut ⟨b,u⟩ ∉ probePorts s.chain.banks s.chain.cut := by
  rintro hit
  obtain ⟨a,_,eq⟩ := List.mem_map.mp hit
  rcases u with bits|work
  · have names := congrArg Subtype.val (Sum.inl.inj eq)
    change Wire.pauliZ _ _ = blockName _ _ ⟨b,bits⟩ at names
    have read : Adaptive.readWire (blockName _ _ ⟨b,bits⟩) := Adaptive.named_read _ _ _ bits
    rw [←names] at read; exact read
  · cases eq

private theorem wordBlock (e : Exterior s → Bool) (xs : Fields s) (b : Pair s) :
    (fun q => clearProbes s.chain.banks s.chain.cut (assemble s e xs) (blockRegisters s.chain.banks s.chain.cut ⟨b,q⟩)) =
      Sum.elim (xs b) (scratch s e b) := by
  funext u
  simp only [clearProbes,ite_eq_right (no_probe s b u)]
  rcases u with bits|work
  · exact assemble_at s e xs b bits
  · apply assemble_found
    rintro ⟨⟨c,w⟩,eq⟩; cases eq

private theorem column_local (e : Exterior s → Bool) (xs : Fields s) (b : Pair s) (a : s.fresh.Wire → Bool)
    (nz : signProduct s.chain.banks s.chain.cut a ≠ 0) :
    slottedColumn s.chain.banks s.chain.cut b a
      (fun q => clearProbes s.chain.banks s.chain.cut (assemble s e xs) (blockRegisters s.chain.banks s.chain.cut ⟨b,q⟩)) =
      localPrepared s b (signSites s a b) (xs b) * basis (fun _ => false) (scratch s e b) := by
  rw [wordBlock,slotted_sites _ _ b a nz]
  let ψ : Ket (RawBlock s.chain.banks s.chain.cut b) := fun v => ∏ i, signSites s a b i (fun q => v q.val)
  let U := slottedPaper (crossing s b) (lefts s b) (rights s b)
  change run U (cleanInput (cleanInput ψ)) (Sum.elim (xs b) (scratch s e b)) =
    run U (cleanInput (cleanInput ψ)) (Sum.elim (xs b) (fun _ => false)) * _
  have eq := slotted_exact (crossing s b) (lefts s b) (rights s b) ψ
  apply (congrFun eq _).trans
  rw [show run U (cleanInput (cleanInput ψ)) (Sum.elim (xs b) (fun _ => false)) = _ from congrFun eq _]
  rw [clean_tensor]
  change _ * basis (fun _ => false) (scratch s e b) = (_ * basis (fun _ => false) (fun _ => false)) * _
  simp [basis]

private theorem idle_out (e : Exterior s → Bool) (xs : Fields s) (a : s.fresh.Wire → Bool) :
    let ps := s.chain.banks
    let cut := s.chain.cut
    let ids := List.finRange ((ps.length+1)/2)
    FamilyPreparation.idleEntry (blockFamily ps cut) (blockRegisters ps cut) ids (List.nodup_finRange _) a
      (clearProbes ps cut (assemble s e xs)) =
    FamilyPreparation.idleEntry (blockFamily ps cut) (blockRegisters ps cut) ids (List.nodup_finRange _) a
      (clearProbes ps cut (external s e)) := by
  intro ps cut ids
  apply congrArg (basis _)
  funext q
  have off : q.val ∉ Set.range (blockRegisters ps cut) := by
    exact fun h => q.property ((Set.ext_iff.mp (FamilyPreparation.complete_range _ _ ids _ (fun i => List.mem_finRange i)) q.val).mpr h)
  have no : q.val ∉ Set.range (place s) := by
    rintro ⟨⟨b,w⟩,eq⟩; exact off ⟨⟨b,.inl w⟩,eq⟩
  simp only [clearProbes,assemble_found s e xs no]

theorem exterior_preparation (e : Exterior s → Bool) (xs : Fields s) :
    beforeWrite s.chain.banks s.chain.cut (clearProbes s.chain.banks s.chain.cut (assemble s e xs)) =
      ∑ a : s.fresh.Wire → Bool, (signProduct s.chain.banks s.chain.cut a * spareWeight s e a) *
        ∏ b : Pair s, localPrepared s b (signSites s a b) (xs b) := by
  rw [beforeWrite_sites]
  apply Finset.sum_congr rfl; intro a _
  by_cases nz : signProduct s.chain.banks s.chain.cut a = 0
  · simp [nz]
  rw [← Fin.prod_univ_def]
  simp only [column_local s e xs _ a nz,Finset.prod_mul_distrib,spareWeight]
  rw [idle_out s e xs a]
  ring

def exteriorInput (f e : Exterior s → Bool) (a : s.fresh.Wire → Bool) (x y : s.old.Wire → Bool) : ℂ :=
  (Slots.scale ^ (allAxes s.chain.banks).length * (signProduct s.chain.banks s.chain.cut a * spareWeight s f a)) *
    (ExtractionClifford.word s.inputAxes (external s f) (basis x) y * s.freshColumn (external s f) (external s e))

/-- The actual native prepared entrance is a sum of the exact product
inputs required by the spatial measurement contraction. Its remaining
coefficient is independent of every local raw/slot word. -/
theorem bare_sites (e : Exterior s → Bool) (xs : Fields s) (x y : s.old.Wire → Bool) :
    s.bareEntrance x (Sum.elim y (assemble s e xs)) =
      ∑ f : Exterior s → Bool, ∑ a : s.fresh.Wire → Bool,
        exteriorInput s f e a x y * ∏ b : Pair s, localPrepared s b (signSites s a b) (xs b) := by
  rw [bare_flat]
  apply Finset.sum_congr rfl; intro f _
  rw [beforeWriteFront_value,exterior_preparation,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a _; unfold exteriorInput; ring

end
end DepthReduction.Pairing.BlockResidual

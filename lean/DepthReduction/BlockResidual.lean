module

public import DepthReduction.ResidualStages
public import DepthReduction.PassWriteContraction
public import DepthReduction.SiteReadoutPartition

/-! # Reindexing the physical pairing amplitude by its old bank pairs -/

@[expose] public section
namespace DepthReduction.Pairing.BlockResidual
open Bank Slots Circuit TerminalChain NativeBank Paper.Composition RoundLayout RoundWriteKernel
open FixedTranscript NamedWriteMatrix Preparation SlotSupport JointWrites
noncomputable section
set_option maxHeartbeats 250000
set_option synthInstance.maxSize 4096
variable (s : RoundState)

abbrev Pair := PairIndex s.chain.banks
abbrev Bits (b : Pair s) := BlockBits s.chain.banks s.chain.cut b
abbrev AllBits := (b : Pair s) × Bits s b
abbrev Fields := (b : Pair s) → Bits s b → Bool

def place : AllBits s ↪ s.fresh.Wire := (RoundLayout.block s.chain.banks s.chain.cut).trans Function.Embedding.inl
abbrev Exterior := {q : s.fresh.Wire // q ∉ Set.range (place s)}
def physical : AllBits s ⊕ Exterior s ≃ s.fresh.Wire :=
  (Equiv.sumCongr (Equiv.ofInjective _ (place s).injective) (Equiv.refl _)).trans (Equiv.sumCompl _)

def assemble (ext : Exterior s → Bool) (xs : Fields s) : s.fresh.Wire → Bool :=
  Sum.elim (fun v : AllBits s => xs v.1 v.2) ext ∘ (physical s).symm

theorem assemble_at (ext : Exterior s → Bool) (xs : Fields s) (b : Pair s) (q : Bits s b) :
    assemble s ext xs (place s ⟨b,q⟩) = xs b q := by
  change Sum.elim _ _ ((physical s).symm (physical s (.inl ⟨b,q⟩))) = _
  rw [Equiv.symm_apply_apply]; rfl

theorem assemble_ext (ext : Exterior s → Bool) (xs : Fields s) (q : Exterior s) :
    assemble s ext xs q.val = ext q := by
  change Sum.elim _ _ ((physical s).symm (physical s (.inr q))) = _
  rw [Equiv.symm_apply_apply]; rfl

def partition : ((Exterior s → Bool) × Fields s) ≃ (s.fresh.Wire → Bool) where
  toFun z := assemble s z.1 z.2
  invFun v := (fun q => v q.val, fun b q => v (place s ⟨b,q⟩))
  left_inv z := by ext <;> first | apply assemble_ext | apply assemble_at
  right_inv v := by
    funext q; obtain ⟨i,rfl⟩ := (physical s).surjective q
    cases i with
    | inl p => exact assemble_at s _ _ p.1 p.2
    | inr h => exact assemble_ext s _ _ h

def physicalName (b : Pair s) := SlotSupport.names (innerCut s.chain.banks s.chain.cut b)
  (leftSites s.chain.banks b) (rightSites s.chain.banks b)

theorem read_raw (z : s.fresh.Wire → Bool) (b : Pair s) (q : Bits s b) :
    raw s (into s z) (physicalName s b q) = z (place s ⟨b,q⟩) := by
  have hit := (RoundLayout.block s.chain.banks s.chain.cut ⟨b,q⟩).property
  change (if h : blockName _ _ ⟨b,q⟩ ∈ RoundLayout.names s.chain.banks s.chain.cut then
    z (.inl ⟨_,h⟩) else false) = _
  split <;> first | rfl | contradiction

theorem unwritten (v : AllBits s) : place s v ∉ Set.range (address s) := by
  intro h
  obtain ⟨a,eq⟩ := h
  have hit : place s v ∈ NamedWriteMatrix.selected s := Finset.mem_map.mpr ⟨a,Finset.mem_univ _,eq⟩
  have test := (RoundWriteClocks.mem_targets _ _ _ _).mp ((selected_eq s) ▸ hit)
  have read := Adaptive.named_read (innerCut s.chain.banks s.chain.cut v.1)
    (leftSites s.chain.banks v.1) (rightSites s.chain.banks v.1) v.2
  change RoundWriteClocks.startBit (physicalName s v.1 v.2) = true at test
  change Adaptive.readWire (physicalName s v.1 v.2) at read
  generalize physicalName s v.1 v.2 = w at test read
  cases w <;> simp_all [RoundWriteClocks.startBit,Adaptive.readWire]

private theorem internal_bit (v : AllBits s) : place s v ∈ internal s := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,v.1.val+1,by omega,?_,?_⟩
  · rw [clock_length]; have lt := v.1.isLt; omega
  · exact Adaptive.names_cut (innerCut s.chain.banks s.chain.cut v.1) (leftSites s.chain.banks v.1)
      (rightSites s.chain.banks v.1) v.1.val (local_owners s.chain.banks v.1) v.2

def passivePlace : AllBits s ↪ offWrite s :=
  ⟨fun v => ⟨place s v,unwritten s v⟩,fun _ _ eq => (place s).injective (congrArg Subtype.val eq)⟩

abbrev Passive := {p : offWrite s // p ∉ Set.range (passivePlace s)}

def passiveLayout : (AllBits s ⊕ Passive s) ≃ offWrite s :=
  (Equiv.sumCongr (Equiv.ofInjective _ (passivePlace s).injective) (Equiv.refl _)).trans (Equiv.sumCompl _)

def outside (p : Passive s) : Exterior s := ⟨p.val.val,by
  rintro ⟨v,eq⟩; exact p.property ⟨v,Subtype.ext eq⟩⟩

def externalWeight (ext : Exterior s → Bool) (out : s.fresh.Wire → Bool) :=
  ∏ p : Passive s, let q := p.val.val
    if q ∈ internal s ∪ NamedWriteMatrix.terminal s then scale * phase (ext (outside s p) && out q)
    else if out q = ext (outside s p) then 1 else 0

def observed (out : s.fresh.Wire → Bool) (b : Pair s) (q : Bits s b) := out (place s ⟨b,q⟩)

section
variable {A B : Type} {F : A → Type} {C : Type} [Fintype A] [∀ a, Fintype (F a)] [Fintype B] [Fintype C]

private theorem split_prod_basis (e : ((b : A) × F b) ⊕ B ≃ C) (f : C → ℂ) (g : (b : A) → F b → ℂ) (h : B → ℂ)
    (on : ∀ b x, f (e (.inl ⟨b,x⟩)) = g b x) (off : ∀ x, f (e (.inr x)) = h x) :
    (∏ q, f q) = (∏ b, ∏ x, g b x) * ∏ q, h q := by
  rw [←e.prod_comp f,Fintype.prod_sum_type,Fintype.prod_sigma]
  simp only [on,off]
end

theorem remainder_blocks (ext : Exterior s → Bool) (xs : Fields s) (out : s.fresh.Wire → Bool) :
    remainder s (assemble s ext xs) out =
      (∏ b : Pair s, coefficient (xs b) (observed s out b)) * externalWeight s ext out := by
  classical
  let T := internal s ∪ NamedWriteMatrix.terminal s
  let F (p : offWrite s) := boundaryWeight s T (assemble s ext xs) out p.val
  let G (b : Pair s) (q : Bits s b) := scale * phase (xs b q && observed s out b q)
  let H (p : Passive s) := let q := p.val.val
    if q ∈ T then scale * phase (ext (outside s p) && out q) else if out q = ext (outside s p) then 1 else (0 : ℂ)
  have on (b : Pair s) (q : Bits s b) : F (passiveLayout s (.inl ⟨b,q⟩)) = G b q := by
    have h : place s ⟨b,q⟩ ∈ T := Finset.mem_union_left _ (internal_bit s ⟨b,q⟩)
    change boundaryWeight s T (assemble s ext xs) out (place s ⟨b,q⟩) = _
    simp only [boundaryWeight,ite_eq_left h,assemble_at]; rfl
  have off (q : Passive s) : F (passiveLayout s (.inr q)) = H q := by
    change boundaryWeight s T (assemble s ext xs) out (outside s q).val = _
    simp only [boundaryWeight,assemble_ext]; rfl
  exact split_prod_basis (passiveLayout s) F G H on off

def record (out : s.fresh.Wire → Bool) := raw s (into s out)

def sampled (out : s.fresh.Wire → Bool) (b : Pair s) (word : Bits s b → Bool) := Adaptive.sample
  (innerCut s.chain.banks s.chain.cut b) (leftSites s.chain.banks b) (rightSites s.chain.banks b) (record s out) word

def rows (b : Pair s) := (makeBlock (s.chain.cut (2*b.val)) (innerCut s.chain.banks s.chain.cut b)
  (leftSites s.chain.banks b) (rightSites s.chain.banks b) (previous s.chain.banks s.chain.cut b).outgoing).rows

def blockPhase (out : s.fresh.Wire → Bool) (b : Pair s) (word : Bits s b → Bool) :=
  phase (Junction.Fourier.graph (rows s b) (sampled s out b word))

def blockRow (out : s.fresh.Wire → Bool) (b : Pair s) (word : Bits s b → Bool) :=
  blockPhase s out b word * coefficient word (observed s out b)

theorem phases (ext : Exterior s → Bool) (xs : Fields s) (out : s.fresh.Wire → Bool) :
    (∏ i : Clock (NamedWriteMatrix.banks s), phase (FixedTranscript.graph ((NamedWriteMatrix.banks s).get i)
      (record s out) (raw s (into s (assemble s ext xs))))) = ∏ b : Pair s, blockPhase s out b (xs b) := by
  classical
  rw [phase_product s.chain.banks s.chain.cut (record s out) (raw s (into s (assemble s ext xs)))]
  apply Finset.prod_congr rfl; intro b _
  let i := blockClock s.chain.banks s.chain.cut b
  let v := record s out
  let w := raw s (into s (assemble s ext xs))
  let z := sampled s out b (xs b)
  let p := previous s.chain.banks s.chain.cut b
  let ls := leftSites s.chain.banks b
  let rs := rightSites s.chain.banks b
  let cut := innerCut s.chain.banks s.chain.cut b
  obtain ⟨d,a,I⟩ := RoundLayout.interface s.chain.banks s.chain.cut b
  have eq (q : Bits s b) : w (physicalName s b q) = z (physicalName s b q) := by
    have h1 := read_raw s (assemble s ext xs) b q
    have h2 := assemble_at s ext xs b q
    have h3 := congrFun (Adaptive.sample_named cut ls rs I v (xs b)) q
    dsimp only [Function.comp_apply,cut,ls,rs,v] at h3
    dsimp only [physicalName] at h1
    dsimp only [w,z,sampled,physicalName]
    exact (h1.trans h2).trans h3.symm
  apply congrArg phase
  change External.weightedGraph ((NamedWriteMatrix.banks s).get i).rows v w = _
  rw [rows_at s.chain.banks s.chain.cut b]
  apply (External.weighted_congr (s.chain.cut (2*b.val)) cut ls rs p.outgoing I.leftUnique v w z eq).trans
  apply congrArg Junction.parity; apply List.map_congr_left; intro r hr
  apply congrArg (· && _)
  apply TerminalWrites.eval_eq; intro m hm t ht
  have past := (FixedTranscript.labels_at s.chain.cut s.chain.banks i).1 r (by rw [rows_at s.chain.banks s.chain.cut b]; exact hr)
  exact (Adaptive.sample_prior cut ls rs b.val (local_owners s.chain.banks b) v (xs b) t (((past m hm).2 t ht).2)).symm

open scoped Classical in
theorem kernel_blocks (F : Ket s.fresh.Wire) (out : s.fresh.Wire → Bool) :
    (∑ z, F z * ((∏ i : Clock (NamedWriteMatrix.banks s),
      phase (FixedTranscript.graph ((NamedWriteMatrix.banks s).get i) (record s out) (raw s (into s z)))) *
      remainder s z out)) =
      ∑ ext : Exterior s → Bool, externalWeight s ext out * ∑ xs : Fields s,
        F (assemble s ext xs) * ∏ b : Pair s, blockRow s out b (xs b) := by
  classical
  rw [←(partition s).sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro ext _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro xs _
  change F (assemble s ext xs) * ((∏ i : Clock (NamedWriteMatrix.banks s),
    phase (FixedTranscript.graph ((NamedWriteMatrix.banks s).get i) (record s out) (raw s (into s (assemble s ext xs))))) *
    remainder s (assemble s ext xs) out) = _
  rw [phases s ext xs out,remainder_blocks s ext xs out,show (∏ b : Pair s, blockRow s out b (xs b)) =
    (∏ b : Pair s, blockPhase s out b (xs b)) * (∏ b : Pair s, coefficient (xs b) (observed s out b)) from Finset.prod_mul_distrib]
  ring


open scoped Classical in
theorem residual_blocks (F : Ket s.fresh.Wire) (out : s.fresh.Wire → Bool) :
    (∑ z, F z * s.graphWeight z out) = if FixedTranscript.supported s out then
      ∑ ext : Exterior s → Bool, externalWeight s ext out * ∑ xs : Fields s,
        F (assemble s ext xs) * ∏ b : Pair s, blockRow s out b (xs b)
    else 0 := by
  classical
  by_cases keep : FixedTranscript.supported s out
  · simp only [RoundState.graphWeight,ite_eq_left keep]
    exact kernel_blocks s F out
  · simp [RoundState.graphWeight,keep]

open scoped Classical in
/-- In the remaining circuit sum, each complete physical block contributes
its own graph row and normalized Hadamard character. Scratch, input halves,
and every other external name are retained. The weight is the actual
prepared resource after its native coherent entrance. -/
theorem measured_blocks (x y : s.old.Wire → Bool) (out : s.fresh.Wire → Bool) :
    s.measuredEntry x (Sum.elim y out) = if FixedTranscript.supported s out then
      ∑ ext : Exterior s → Bool, externalWeight s ext out * ∑ xs : Fields s,
        s.bareEntrance x (Sum.elim y (assemble s ext xs)) * ∏ b : Pair s, blockRow s out b (xs b)
    else 0 := (s.measured_graph x y out).trans (residual_blocks s _ out)

end
end DepthReduction.Pairing.BlockResidual

module

public import DepthReduction.Uniform.TerminalMergeCompactEntrySource
public import DepthReduction.Uniform.TerminalMergeOverlayControl

/-! # Exact gate alphabet of the emitted compact entry -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Manuscript.Pair Paper.Composition TerminalInput
open ShorIntervalTreeClock (gates family_gates portEmbedding)

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

def CompactEntryGate {W : Type} [DecidableEq W] (g : Gate W) : Prop :=
  (∃ w, g = Gate.H w) ∨ ∃ u v h, g = Gate.cnot u v h

theorem CompactEntryGate.rename {W Z : Type} [DecidableEq W] [DecidableEq Z]
    {g : Gate W} (good : CompactEntryGate g) (e : W ↪ Z) : CompactEntryGate (g.rename e) := by
  rcases good with ⟨w,rfl⟩ | ⟨u,v,h,rfl⟩
  · exact Or.inl ⟨_,rfl⟩
  · exact Or.inr ⟨_,_,_,rfl⟩

theorem CompactEntryGate.legal {n : ℕ} {g : Gate (Fin n)} (good : CompactEntryGate g) :
    RuntimeEntryOverlay.Legal (GateCode.encode g) := by
  rcases good with ⟨w,rfl⟩ | ⟨u,v,h,rfl⟩
  · exact Or.inl ⟨_,rfl⟩
  · exact Or.inr ⟨_,_,rfl⟩

section Physical

variable (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (hd : IsHD s.chain) (ro : NoReadOnly s.chain)

private theorem physicalCompactBell_gate (k : ℕ) {g : Gate (Fin (PhysicalEntryWidth s))}
    (mem : g ∈ gates (physicalCompactBell s h rows old inj hd ro) k) : CompactEntryGate g := by
  rw [physicalCompactBell,family_gates] at mem
  obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
  apply CompactEntryGate.rename
  rcases k with _ | _ | k
  · change a ∈ [Gate.cnot false true _] at ha
    obtain rfl := List.mem_singleton.mp ha
    exact Or.inr ⟨_,_,_,rfl⟩
  · change a ∈ [Gate.H false] at ha
    obtain rfl := List.mem_singleton.mp ha
    exact Or.inl ⟨_,rfl⟩
  · simp [gates,Teleport.bellMeasure,idle] at ha

theorem physicalCompactEnter_alphabet {l : Layer (Fin (PhysicalEntryWidth s))}
    (hl : l ∈ physicalCompactEnter s h rows old inj hd ro) {g : Gate (Fin (PhysicalEntryWidth s))}
    (hg : g ∈ l.gates) : CompactEntryGate g := by
  simp only [physicalCompactEnter,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl
  · obtain ⟨w,_,rfl⟩ := List.mem_map.mp hg
    exact Or.inl ⟨_,rfl⟩
  · exact physicalCompactBell_gate s h rows old inj hd ro 0 hg
  · exact physicalCompactBell_gate s h rows old inj hd ro 1 hg

end Physical

/-- This applies also to the runtime controller's final ambient address map. -/
theorem compactEntry_renamed_clocks_legal {W : Type} [DecidableEq W] (p : Program W)
    (good : ∀ l ∈ p, ∀ g ∈ l.gates, CompactEntryGate g) {n : ℕ} (e : W ↪ Fin n)
    {row : List GateCode} (hrow : row ∈ (encode (p.map (Layer.rename e))).clocks)
    {code : GateCode} (member : code ∈ row) : RuntimeEntryOverlay.Legal code := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hrow
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ht
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp member
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  exact ((good l hl g hg).rename e).legal

/-- Every successfully parsed program is the physical compact witness on the
source-numbered chart, so every occurrence belongs to the controller alphabet. -/
theorem PreparationOperand.compactEntry_alphabet {b : ℕ} {w : Query} (a : PreparationOperand b w)
    (p : Program (Fin (CanonicalMergeOldWidth a.state)))
    (parsed : read ((rawCompactPhysicalEnterCode b w).output a.tape).toList =
      some ⟨CanonicalMergeOldWidth a.state,p⟩) :
    ∀ l ∈ p, ∀ g ∈ l.gates, CompactEntryGate g := by
  let old := fun v : a.state.chain.Register => a.name v.val
  have inj : Function.Injective old := a.injectiveName.comp Subtype.val_injective
  obtain ⟨bs,h,trace⟩ := a.extracted.source_numbering
  dsimp only at trace
  let rows := factorExpandedBanks h
  let actual := physicalCompactEnter a.state h rows old inj a.hadamard a.noReadOnly
  have bytes := rawCompactPhysicalEnterCode_output b w a.state a.name a.injectiveName a.cuts a.cutTable
    a.hadamard a.noReadOnly a.degree a.widthExact h trace.1
  have clocks : compactExteriorInputClocks a.state h old inj = (encode actual).clocks :=
    (physicalCompactEnter_clocks a.state h rows old inj a.hadamard a.noReadOnly).symm
  change (rawCompactPhysicalEnterCode b w).output a.tape = _ at bytes
  rw [clocks] at bytes
  rw [bytes, Input.toList_ofList] at parsed
  have eq := (read_encode_bits actual).symm.trans parsed
  have same : actual = p := eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj eq)).2
  rw [← same]
  exact fun _ hl _ hg => physicalCompactEnter_alphabet a.state h rows old inj a.hadamard a.noReadOnly hl hg

end
end DepthReduction.Uniform.TerminalMergeReceiver

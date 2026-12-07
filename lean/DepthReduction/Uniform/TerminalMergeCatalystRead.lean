module

public import DepthReduction.Uniform.TerminalMergeCatalystDecode
public import DepthReduction.Uniform.TerminalMergeCatalystProgram

/-! # The real serialized catalyst circuit has a well-formed native decoding -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  CatalystSplitting TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

def canonicalSignLayer (s : RoundState) (old : s.chain.Register → ℕ) (inj : Function.Injective old) (cap : ℕ) :
    Layer (Fin (CanonicalMergeWidth s)) := by
  let place := canonicalCatalystAllocation old inj (CanonicalMergeOldWidth s)
  let sign := fun a => place (.inr (.inl (canonicalSignSlot a)))
  refine ⟨(catalystSiteRoster old cap).map (fun a => Gate.S (sign a)),?_⟩
  apply List.Pairwise.map (R := (· ≠ ·))
  · intro a b apart
    apply Finset.disjoint_singleton.mpr
    intro same
    have eq := place.injective same
    exact apart (congrArg Sigma.fst (Sum.inl.inj (Sum.inr.inj eq)))
  · exact catalystSiteRoster_nodup old inj cap

/-- The real preparation program, with the seed row in ascending physical
address order and the tail in source catalyst-site order. -/
def canonicalCatalystNativeProgram (bound : ℕ) (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (cap : ℕ) : Program (Fin (CanonicalMergeWidth s)) :=
  let sites := catalystSiteRoster old cap
  let sign := canonicalSignLayer s old inj cap
  canonicalSeedHLayer s.chain (CanonicalMergeOldWidth s) :: sign :: sign ::
    (List.range (catDepth (max bound 5)-3)).map (fun j =>
      combinedCanonicalTemplateLayer s h rows order old inj sites (catalystSiteRoster_nodup old inj cap) (3+j))

theorem canonicalCatalystProgramCode_decode (bound : ℕ) (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (cap : ℕ) :
    (canonicalCatalystProgramCode bound s h rows order old inj cap).decode =
      some (canonicalCatalystNativeProgram bound s h rows order old inj cap) := by
  let sites := catalystSiteRoster old cap
  let nd := catalystSiteRoster_nodup old inj cap
  let sign := canonicalSignLayer s old inj cap
  let seed := canonicalSeedHLayer s.chain (CanonicalMergeOldWidth s)
  let raw := fun j => sites.flatMap (fun a => placedCanonicalTemplateCodes s h rows order old inj a (3+j))
  let decode := decodeClock (CanonicalMergeWidth s)
  have exactTail (xs : List ℕ) : (xs.map raw).mapM decode = some (xs.map (fun j =>
      combinedCanonicalTemplateLayer s h rows order old inj sites nd (3+j))) := by
    induction xs with
    | nil => rfl
    | cons j xs ih =>
      rw [List.map_cons,List.map_cons,List.mapM_cons,
        show decode (raw j) = _ from combinedCanonicalTemplateLayer_decode s h rows order old inj sites nd (3+j),ih]
      rfl
  have encodedSign : (sites.map fun a => GateCode.S
      (canonicalCatalystAllocation old inj (CanonicalMergeOldWidth s) (.inr (.inl (canonicalSignSlot a)))).val) =
      sign.gates.map GateCode.encode := by simp [sign,canonicalSignLayer,sites,List.map_map,Function.comp_def,GateCode.encode]
  change ((seed.gates.map GateCode.encode) :: (sites.map _) :: (sites.map _) ::
    (List.range (catDepth (max bound 5)-3)).map raw).mapM decode = _
  rw [encodedSign]
  simp only [List.mapM_cons,show decode (seed.gates.map GateCode.encode) = some seed from decodeClock_encode seed,
    show decode (sign.gates.map GateCode.encode) = some sign from decodeClock_encode sign,exactTail]
  rfl

theorem canonicalCatalystNativeProgram_depth (bound : ℕ) (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (cap : ℕ) :
    depth (canonicalCatalystNativeProgram bound s h rows order old inj cap) = catDepth (max bound 5) := by
  simp only [canonicalCatalystNativeProgram,depth,List.length_cons,List.length_map,List.length_range]
  unfold catDepth
  omega

theorem rawCanonicalCatalystProgram_read (bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth ambient : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (bounded : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun x : s.chain.Register => name x.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain))
    (base : ambient.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = CanonicalMergeOldWidth s) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun w : s.chain.Register => name w.val
    let oldInj := inj.comp (Subtype.val_injective (p := fun v => v ∈ s.chain.wires))
    read ((rawCanonicalCatalystProgram bound banks oldWidth retiredWidth ambient).output t).toList =
      some ⟨CanonicalMergeWidth s, canonicalCatalystNativeProgram bound s h rows order old oldInj
        ((graphKeyLimitQuery bound).eval t 0)⟩ := by
  dsimp only
  rw [rawCanonicalCatalystProgram_output bound banks oldWidth retiredWidth ambient s name inj cuts table hd hro bounded
    h rows order bankExact oldExact retExact base, Input.toList_ofList,read_bits,
    canonicalCatalystProgramCode_decode]
  rfl

end

end DepthReduction.Uniform.TerminalMergeReceiver

module

public import DepthReduction.Uniform.TerminalMergeCatalystLoad
public import DepthReduction.Uniform.LiteralTape

/-! # Assemble the complete padded catalyst circuit on the original raw input -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  CatalystSplitting TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream SerializedScan

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private def catalystClockTail {A : Type} (emit : A → Transducer) : List A → Transducer
  | [] => literalTape []
  | a::rest => (emit a).append (catalystClockTail emit rest)

private theorem catalystClockTail_output {A : Type} (emit : A → Transducer) (t : Input)
    (encode : A → List Bool) (xs : List A) (exact : ∀ a ∈ xs, (emit a).output t = Input.ofList (encode a)) :
    (catalystClockTail emit xs).output t = Input.ofList (xs.flatMap encode) := by
  induction xs with
  | nil => exact literalTape_output [] t
  | cons a xs ih =>
    rw [catalystClockTail,Transducer.append_output,exact a (by simp),ih (fun b h => exact b (by simp [h])),
      Input.append_ofList,List.flatMap_cons]

@[no_expose] def rawCanonicalCatalystWidth (bound : ℕ) (ambient : Query) : Query :=
  .addLengths ambient (.addLengths (rawCatalystTotalWidthQuery bound canonicalSeedWidth)
    (rawCatalystTotalWidthQuery bound canonicalWorkWidth))

theorem rawCanonicalCatalystWidth_eval (bound : ℕ) (ambient : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (bounded : DegreeLE s.chain bound)
    (base : ambient.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = CanonicalMergeOldWidth s) :
    (rawCanonicalCatalystWidth bound ambient).eval (mergeTape cuts (encodedBanks s.chain name)) 0 = CanonicalMergeWidth s := by
  change ambient.eval _ 0 + ((rawCatalystTotalWidthQuery bound canonicalSeedWidth).eval _ 0 +
    (rawCatalystTotalWidthQuery bound canonicalWorkWidth).eval _ 0) = _
  rw [base,rawCatalystTotalWidthQuery_eval bound _ s.chain name inj cuts table hd hro bounded,
    rawCatalystTotalWidthQuery_eval bound _ s.chain name inj cuts table hd hro bounded]

/-- Write a full native circuit. The verified seed H and two sign S
streams are followed by the template load and erase on the same wires. -/
@[no_expose] def rawCanonicalCatalystProgram (bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth ambient : Query) : Transducer :=
  let depth := catDepth (max bound 5)
  let sign := rawCanonicalSignS bound ambient
  let tail := catalystClockTail (fun j => rawCanonicalCatalystClock bound (3+j) banks oldWidth retiredWidth ambient)
    (List.range (depth-3))
  (unaryStream (rawCanonicalCatalystWidth bound ambient)).append
    ((unaryStream (smallQuery depth)).append
      ((rawCanonicalSeedH bound ambient).append (sign.append (sign.append tail))))

/-- Pure native clock list described by the actual allocated template
wires. This is the specification of the emitted circuit. -/
def canonicalCatalystProgramCode (bound : ℕ) (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (cap : ℕ) : CircuitCode :=
  let seeds := (canonicalSeedHLayer s.chain (CanonicalMergeOldWidth s)).gates.map GateCode.encode
  let sites := catalystSiteRoster old cap
  let place := canonicalCatalystAllocation old inj (CanonicalMergeOldWidth s)
  let signs := sites.map fun a => GateCode.S (place (.inr (.inl (canonicalSignSlot a)))).val
  let tail := (List.range (catDepth (max bound 5)-3)).map fun j =>
    sites.flatMap fun a => placedCanonicalTemplateCodes s h rows order old inj a (3+j)
  ⟨CanonicalMergeWidth s,seeds :: signs :: signs :: tail⟩

theorem canonicalCatalystProgramCode_depth (bound : ℕ) (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (cap : ℕ) :
    (canonicalCatalystProgramCode bound s h rows order old inj cap).clocks.length = catDepth (max bound 5) := by
  unfold canonicalCatalystProgramCode
  simp only [List.length_cons,List.length_map,List.length_range]
  unfold catDepth
  omega

theorem rawCanonicalCatalystProgram_output (bound : ℕ) (banks : Transducer) (oldWidth retiredWidth ambient : Query)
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
    (rawCanonicalCatalystProgram bound banks oldWidth retiredWidth ambient).output t = Input.ofList
      (canonicalCatalystProgramCode bound s h rows order old oldInj ((graphKeyLimitQuery bound).eval t 0)).bits := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old := fun w : s.chain.Register => name w.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let cap := (graphKeyLimitQuery bound).eval t 0
  let code := canonicalCatalystProgramCode bound s h rows order old oldInj cap
  let tailRows := fun j => (catalystSiteRoster old cap).flatMap (fun a => placedCanonicalTemplateCodes s h rows order old oldInj a (3+j))
  have tail : (catalystClockTail (fun j => rawCanonicalCatalystClock bound (3+j) banks oldWidth retiredWidth ambient)
      (List.range (catDepth (max bound 5)-3))).output t =
      Input.ofList ((List.range (catDepth (max bound 5)-3)).flatMap (fun j => putList putGate (tailRows j))) := by
    apply catalystClockTail_output
    intro j _
    exact rawCanonicalCatalystClock_output bound (3+j) banks oldWidth retiredWidth ambient s name inj cuts table hd hro
      bounded h rows order bankExact oldExact retExact base
  have width := rawCanonicalCatalystWidth_eval bound ambient s name inj cuts table hd hro bounded base
  have seed := rawCanonicalSeedH_output bound ambient s.chain name inj cuts table hd hro bounded (CanonicalMergeOldWidth s) base
  have sign := rawCanonicalSignS_output bound ambient s.chain name inj cuts table hd hro bounded (CanonicalMergeOldWidth s) base
  change (rawCanonicalCatalystProgram bound banks oldWidth retiredWidth ambient).output t = Input.ofList code.bits
  simp only [rawCanonicalCatalystProgram,Transducer.append_output,unaryStream_output,smallQuery_eval,
    show (rawCanonicalCatalystWidth bound ambient).eval t 0 = _ from width,show (rawCanonicalSeedH bound ambient).output t = _ from seed,
    show (rawCanonicalSignS bound ambient).output t = _ from sign,tail,Input.append_ofList]
  unfold CircuitCode.bits
  conv_rhs => rw [putList]
  rw [show code.clocks.length = catDepth (max bound 5) from canonicalCatalystProgramCode_depth bound s h rows order old oldInj cap]
  simp only [code,canonicalCatalystProgramCode,putList,List.flatMap_cons,List.flatMap_map,List.append_assoc,
    tailRows,cap]
  rfl

theorem rawCanonicalCatalystProgram_workspace (bound : ℕ) (banks : Transducer) (oldWidth retiredWidth ambient : Query) :
    ∃ C, ∀ n, (rawCanonicalCatalystProgram bound banks oldWidth retiredWidth ambient).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawCanonicalCatalystProgram bound banks oldWidth retiredWidth ambient).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver

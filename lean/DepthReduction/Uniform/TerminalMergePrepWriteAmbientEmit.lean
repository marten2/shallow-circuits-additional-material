module

public import DepthReduction.Uniform.TerminalMergePrepWriteEmit

/-! # Emit the coherent-write circuit directly at the full physical width -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Paper.Composition TerminalInput TerminalMergeRecords
  TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut TerminalCompose
  TerminalSerializedChain SerializedScan TerminalOriginTape TerminalOrigins

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

/-- Increase the declared width. All payload wire IDs are unchanged. -/
@[no_expose] def prepWriteSandwichOnAmbient
    (bound : ℕ) (banks : Transducer) (oldWidth retiredWidth ambient : Query) : Transducer :=
  (unaryStream ambient).append
    ((suffixSerializer (unary 0 1)).comp (prepWriteSandwich bound banks oldWidth retiredWidth))

theorem encode_clock_prefix {W N : ℕ} (e : Fin W ↪ Fin N)
    (same : ∀ i, (e i).val = i.val) (p : Program (Fin W)) :
    (encode (p.map (Layer.rename e))).clocks = (encode p).clocks := by
  simp only [encode,List.map_map]
  apply List.map_congr_left
  intro l _
  change (l.gates.map (Gate.rename e)).map GateCode.encode = l.gates.map GateCode.encode
  rw [List.map_map]
  apply List.map_congr_left
  intro g _
  have check := encode_increasing_embedding id strictMono_id e same g
  have noChange (c : GateCode) : c.mapWires id = c := by cases c <;> simp [GateCode.mapWires]
  exact check.trans (noChange _)

/-- The placed native writer decodes with no external wire permutation
or gate roster. The supplied proof of the prefix bound is silent at runtime. -/
theorem prepWriteSandwichOnAmbient_readBank (bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth ambient : Query) (t : Input) {n N : ℕ} (p : Poly (Fin n))
    (wide : ambient.eval t 0 = N) (fits : n+(bankSlots p).length ≤ N)
    (cubic : ∀ term ∈ p, (term : List (Fin n)).length = 3)
    (bankBytes : (prepWritePhysicalBankEmitter bound banks oldWidth retiredWidth).output t =
      Input.ofList (putBank (p.map (List.map Fin.val))))
    (midBytes : (prepWriteNativeMiddleEmitter bound banks oldWidth retiredWidth).output t =
      Input.ofList (terminalBankCode p).bits) :
    let targets := (p.map (List.map Fin.val)).map fun r => r[2]?.getD 0
    let h := sortedBoundary (fun j : Fin (n+(bankSlots p).length) => decide (j.val ∈ targets))
    let P := [h] ++ terminalBankProgram p ++ [h]
    let e := Fin.castLEEmb fits
    read ((prepWriteSandwichOnAmbient bound banks oldWidth retiredWidth ambient).output t).toList =
      some ⟨N,P.map (Layer.rename e)⟩ := by
  let targets := (p.map (List.map Fin.val)).map fun r => r[2]?.getD 0
  let h := sortedBoundary (fun j : Fin (n+(bankSlots p).length) => decide (j.val ∈ targets))
  let P := [h] ++ terminalBankProgram p ++ [h]
  let e := Fin.castLEEmb fits
  have bytes := prepWriteSandwich_bank_output bound banks oldWidth retiredWidth t p cubic bankBytes midBytes
  change (prepWriteSandwich bound banks oldWidth retiredWidth).output t = Input.ofList (encode P).bits at bytes
  have output :
      (prepWriteSandwichOnAmbient bound banks oldWidth retiredWidth ambient).output t =
        Input.ofList (encode (P.map (Layer.rename e))).bits := by
    rw [prepWriteSandwichOnAmbient,Transducer.append_output,unaryStream_output,wide,Transducer.comp_output,bytes]
    rw [show (encode P).bits = putNat (n+(bankSlots p).length) ++ putList (putList putGate) (encode P).clocks
      from rfl,stripUnary_output,Input.append_ofList]
    change Input.ofList (putNat N ++ _) =
      Input.ofList (putNat N ++ putList (putList putGate) (encode (P.map (Layer.rename e))).clocks)
    rw [encode_clock_prefix e (fun _ => rfl) P]
  rw [output,Input.toList_ofList,read_encode_bits]

end

end DepthReduction.Uniform.TerminalMergeReceiver

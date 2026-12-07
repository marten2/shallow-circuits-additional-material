module

public import DepthReduction.Uniform.ShorResidueBankAssembly
public import DepthReduction.Uniform.ShorResidueTreePlacement
public import DepthReduction.Uniform.ShorResidueBankCopyAction

/-! # Exact decoding of the complete supplied-table CRT residue program -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open Circuit CircuitCode ShorUniform ShorIntervalSource TerminalSource

set_option backward.isDefEq.respectTransparency false

noncomputable section

private theorem mapWires_id (g : GateCode) : g.mapWires id = g := by
  cases g <;> simp [GateCode.mapWires,id]

private theorem copyRows_decode (src : Source) :
    let enc := encode [(generatedLayer (bankOrigin src)).rename finSumFinEquiv.toEmbedding]
    enc.clocks.mapM (decodeClock (residueNumberedWidth src)) = some [bankCopyLayer src] := by
  let p := [(generatedLayer (bankOrigin src)).rename finSumFinEquiv.toEmbedding]
  let e := (finCongr (bankCopyWidth src)).toEmbedding
  have same := clocks_decode_rename e id (fun q => rfl) (encode p).clocks p (decode_encode p)
  have rows : (List.map (List.map (GateCode.mapWires id)) (encode p).clocks) = (encode p).clocks := by
    simp only [show GateCode.mapWires id = id from funext mapWires_id,List.map_id_fun,List.map_id]
  rw [rows] at same
  simp only [p,List.map_cons,List.map_nil,Manuscript.Pair.layer_rename_rename] at same
  simpa only [e,bankCopyLayer,exponentChart,Equiv.trans_toEmbedding] using same

private theorem readRows {w : ℕ} (rows : List (List GateCode)) (p : Program (Fin w))
    (ok : read (⟨w,rows⟩ : CircuitCode).bits = some ⟨w,p⟩) :
    rows.mapM (decodeClock w) = some p := by
  rw [read_bits] at ok
  cases result : rows.mapM (decodeClock w) with
  | none =>
    change (rows.mapM (decodeClock w)).map _ = _ at ok
    simp [result] at ok
  | some q =>
    change (rows.mapM (decodeClock w)).map _ = _ at ok
    simp only [result,Option.map_some,Option.some.injEq,Sigma.mk.injEq,heq_eq_eq,true_and] at ok
    rw [ok]

/-- Exactly the physical schedule read from the emitted source, including
the repeated exponent, scatter, and flag-copy clocks and both tree traversals. -/
def physicalResidueBankProgram (src : Source) : Program (Fin (residueNumberedWidth src)) :=
  [bankCopyLayer src] ++ [bankScatterLayer src] ++ bankTreePass src true ++
    [bankFlagBroadcastLayer src] ++ bankLookupProgram src ++ [bankFlagBroadcastLayer src] ++
    bankTreePass src false ++ [bankScatterLayer src] ++ [bankCopyLayer src]

/-- The residue serializer decodes into the physical schedule on the
common bank using the canonical supplied-square input tape. -/
theorem emitPhysicalResidueBank_decode (src : Source) :
    read (emitPhysicalResidueBank.output src.tape).toList =
      some ⟨residueNumberedWidth src,physicalResidueBankProgram src⟩ := by
  have scatter := emitBankScatter_decode src
  rw [emitBankScatter_output,Input.toList_ofList] at scatter
  have s := readRows _ _ scatter
  have lookup := emitBankLookup_decode src
  rw [emitBankLookup_output,Input.toList_ofList] at lookup
  have l := readRows _ _ lookup
  have f : [placedLookupRows src .flagCopy].mapM (decodeClock (residueNumberedWidth src)) =
      some [bankFlagBroadcastLayer src] := by
    simp [List.mapM_cons,bankFlagBroadcastLayer_decode src]
  have u : (residueTreeCode src true).clocks.mapM (decodeClock (residueNumberedWidth src)) =
      some (bankTreePass src true) := residueTreeCode_decode src true
  have d : (residueTreeCode src false).clocks.mapM (decodeClock (residueNumberedWidth src)) =
      some (bankTreePass src false) := residueTreeCode_decode src false
  have payload : physicalResidueBankCode src =
      (⟨residueNumberedWidth src,(physicalResidueBankCode src).clocks⟩ : CircuitCode) :=
    congrArg (fun w => (⟨w,(physicalResidueBankCode src).clocks⟩ : CircuitCode))
      (physicalResidueBankCode_width src)
  rw [emitPhysicalResidueBank_output,Input.toList_ofList,payload,read_bits]
  change Option.map (@Sigma.mk Nat (fun w => Program (Fin w)) (residueNumberedWidth src))
    ((physicalResidueBankCode src).clocks.mapM (decodeClock (residueNumberedWidth src))) = _
  rw [physicalResidueBankCode_clocks]
  simp only [List.mapM_append,copyRows_decode src,s,u,l,f,d,physicalResidueBankProgram]
  rfl

/-- The non-tree part is eleven clocks; each pass through the tree
contributes thirteen clocks per level and a fixed leaf program. -/
theorem physicalResidueBankProgram_depth (src : Source) :
    depth (physicalResidueBankProgram src) =
      11+26*siteHeight src+leafClockCount true+leafClockCount false := by
  have up : (bankTreePass src true).length = 13*siteHeight src+leafClockCount true :=
    bankTreePass_depth src true
  have down : (bankTreePass src false).length = 13*siteHeight src+leafClockCount false :=
    bankTreePass_depth src false
  change (physicalResidueBankProgram src).length = _
  simp only [physicalResidueBankProgram,List.length_append,List.length_cons,List.length_nil,
    bankLookupProgram,List.length_ofFn,up,down]
  omega

/-- Every numbered wire belongs to the logical residue interface or to the
existing residue-bank workspace. -/
theorem physicalResidueBankProgram_width (src : Source) :
    residueNumberedWidth src = src.exponentWidth+
      Exact.ShorModExp.oddBankSize src.crtBound*lookupColumns src+Fintype.card (BankPrivate src) := by
  calc
    _ = Fintype.card (BankFrame src) := by simpa using (Fintype.card_congr (residueBankNumbering src)).symm
    _ = _ := by
      change Fintype.card (BankLogical src ⊕ BankPrivate src) = _
      simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]

/-- Total issued width, including logical wires and workspace, is polynomial
in the length of the actual supplied-table input. -/
theorem physicalResidueBankProgram_width_le (src : Source) :
    residueNumberedWidth src ≤ 1604*(src.tape.length+2)^21 := by
  let B := src.tape.length+2
  have p : 0 < B := by dsimp [B]; omega
  have exp : src.exponentWidth ≤ B := by dsimp [B]; rw [src.tape_length]; omega
  have cols : lookupColumns src ≤ B := by
    change src.crtBound+1 ≤ B
    dsimp [B]
    rw [Source.crtBound,src.tape_length]
    omega
  have sites : Exact.ShorModExp.oddBankSize src.crtBound ≤ B :=
    (Exact.ShorModExp.oddBankSize_bound _).trans cols
  have p₁ : B ≤ B^21 := calc
    B = B^1 := (pow_one B).symm
    _ ≤ _ := Nat.pow_le_pow_right p (by decide)
  have p₂ : B*B ≤ B^21 := by rw [← pow_two]; exact Nat.pow_le_pow_right p (by decide)
  have lo : src.exponentWidth+Exact.ShorModExp.oddBankSize src.crtBound*lookupColumns src ≤ B+B*B :=
    Nat.add_le_add exp (Nat.mul_le_mul sites cols)
  change residueNumberedWidth src ≤ 1604*B^21
  rw [physicalResidueBankProgram_width]
  calc
    _ ≤ B+B*B+1602*B^21 := Nat.add_le_add lo (residueBank_width src)
    _ ≤ B^21+B^21+1602*B^21 := Nat.add_le_add_right (Nat.add_le_add p₁ p₂) _
    _ = _ := by ring

/-- The actual emitted program has logarithmic ordinary depth and the
same logical and scratch widths as the residue bank. -/
theorem physicalResidueBankProgram_resources (src : Source) :
    depth (physicalResidueBankProgram src) ≤ 46+130*Nat.clog 2 (src.tape.length+2) ∧
      Fintype.card (BankPrivate src) ≤ 1602*(src.tape.length+2)^21 := by
  refine ⟨?_,residueBank_width src⟩
  have up : leafClockCount true ≤ 7 := by
    simpa only [leafClockCount,leafCodeSpec,ite_true,depth,encode,List.length_map,Nat.mul_zero,Nat.add_zero] using
      ShorCountTree.emittedCountUp_depth 0
  have down : leafClockCount false ≤ 28 := by
    simpa only [leafClockCount,leafCodeSpec,Bool.false_eq_true,ite_false,depth,encode,List.length_map,Nat.mul_zero,Nat.add_zero] using
      ShorCountTree.emittedCountDown_depth 0
  let B := src.tape.length+2
  have occ : siteOccurrences src ≤ B^5 := (Nat.le_add_left _ _).trans (copyWidth_le src)
  have fit : B^5 ≤ 2^(5*Nat.clog 2 B) := by
    rw [Nat.mul_comm 5,pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) B) 5
  have height : siteHeight src ≤ 5*Nat.clog 2 B := Nat.clog_le_of_le_pow (occ.trans fit)
  rw [physicalResidueBankProgram_depth]
  dsimp only [B] at height
  omega

end
end DepthReduction.Uniform.ShorResidueSource

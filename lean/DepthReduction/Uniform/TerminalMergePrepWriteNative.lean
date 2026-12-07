module

public import DepthReduction.Uniform.TerminalMergePrepWritePrefix
public import DepthReduction.Uniform.TerminalSerializedBank

/-! # Emit the scatter, cubic phase, and unload clocks of the write -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream TerminalSerializedBank TerminalOriginTape TerminalOrigins TerminalCompose

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Prepend the exact logical prefix width and compile the source's physical
cubic bank. The checked serializer puts the work immediately after that prefix. -/
@[no_expose] def prepWriteNativeMiddleEmitter (bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth : Query) : Transducer :=
  terminalBankSerializer.comp
    ((unaryStream (rawPrepWritePrefix bound banks oldWidth retiredWidth)).append
      (prepWritePhysicalBankEmitter bound banks oldWidth retiredWidth))

set_option maxHeartbeats 850000 in
theorem prepWriteNativeMiddleEmitter_output (bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (bounded : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun x : s.chain.Register => name x.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain)) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun x : s.chain.Register => name x.val
    let physical := fun x : Pos s.chain =>
      alignedPrepAmbient s h rows order old (inj.comp Subtype.val_injective) (wl x)
    ∃ (cubic : Poly (Pos s.chain)) (numbered : Poly (Fin (prepWritePrefix s h rows))),
      cubic.Perm (actualPrepWriteBank s.chain) ∧
      numbered.map (List.map Fin.val) = cubic.map (List.map (Fin.val ∘ physical)) ∧
      (prepWritePhysicalBankEmitter bound banks oldWidth retiredWidth).output t =
        Input.ofList (putBank (numbered.map (List.map Fin.val))) ∧
      (terminalBankCode numbered).clocks.length ≤ 11 ∧
      (terminalBankCode numbered).width =
        prepWritePrefix s h rows + (writeWidthQuery bound).eval t 0 ∧
      (prepWriteNativeMiddleEmitter bound banks oldWidth retiredWidth).output t =
        Input.ofList (terminalBankCode numbered).bits := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let old : c.Register → ℕ := fun x => name x.val
  let physical := fun x : Pos c => alignedPrepAmbient s h rows order old (inj.comp Subtype.val_injective) (wl x)
  obtain ⟨cubic,perm,raw⟩ := prepWritePhysicalBankEmitter_output bound banks oldWidth retiredWidth
    s name inj cuts table hd hro bounded h rows order bankExact oldExact retExact
  let n := prepWritePrefix s h rows
  have within (term : List (Pos c)) (present : term ∈ cubic) (x : Pos c) (mem : x ∈ term) :
      (physical x).val < n := by
    obtain ⟨J,w,rfl⟩ := actualPrepWriteBank_literal c term (perm.mem_iff.mp present) x mem
    exact prepWriteHead_below_prefix s h rows order old (inj.comp Subtype.val_injective) J w
  let numberTerm (term : {p // p ∈ cubic}) : List (Fin n) :=
    term.val.attach.map (fun x => ⟨(physical x.val).val,within term.val term.property x.val x.property⟩)
  let numbered := cubic.attach.map numberTerm
  have names : numbered.map (List.map Fin.val) = cubic.map (List.map (Fin.val ∘ physical)) := by
    simp only [numbered,List.map_map,Function.comp_def,numberTerm]
    let f := fun x : Pos c => (physical x).val
    calc
      _ = cubic.attach.map (fun x => x.val.map f) := by
        apply List.map_congr_left
        intro x _
        exact List.attach_map_val (l := x.val) (f := f)
      _ = _ := List.attach_map_val (l := cubic) (f := List.map f)
  have cubicTerms (term : List (Fin n)) (present : term ∈ numbered) : term.length = 3 := by
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp present
    simp only [numberTerm,List.length_map,List.length_attach]
    exact actualPrepWriteBank_cubic c q.val (perm.mem_iff.mp q.property)
  have lengthEq : numbered.length = cubic.length := by simp only [numbered,List.length_map,List.length_attach]
  have bankOut : (prepWritePhysicalBankEmitter bound banks oldWidth retiredWidth).output t =
      Input.ofList (putBank (numbered.map (List.map Fin.val))) := names.symm ▸ raw
  refine ⟨cubic,numbered,perm,names,bankOut,?_,?_,?_⟩
  · rw [terminalBankCode_depth]
    exact NativeBank.compile_depth_cubic numbered (fun term present => (cubicTerms term present).le)
      (fun term present nil => by simpa [nil] using cubicTerms term present)
  · change n + (bankSlots numbered).length = n + (writeWidthQuery bound).eval t 0
    rw [prepWriteBankSlots_length numbered cubicTerms,lengthEq,
      prepWriteRawWidth bound c name inj cuts table hd hro bounded cubic perm]
  · have prefixExact := rawPrepWritePrefix_eval bound banks oldWidth retiredWidth s name inj cuts table
      hd hro bounded h rows bankExact oldExact retExact
    change (prepWriteNativeMiddleEmitter bound banks oldWidth retiredWidth).output t = _
    rw [prepWriteNativeMiddleEmitter,Transducer.comp_output,Transducer.append_output,
      unaryStream_output,show (rawPrepWritePrefix bound banks oldWidth retiredWidth).eval t 0 = n from prefixExact,
      show (prepWritePhysicalBankEmitter bound banks oldWidth retiredWidth).output t = _ from raw,
      ← names,Input.append_ofList]
    exact terminalBankSerializer_output numbered (fun a ha => (cubicTerms a ha).trans_le (by decide))

end

end DepthReduction.Uniform.TerminalMergeReceiver

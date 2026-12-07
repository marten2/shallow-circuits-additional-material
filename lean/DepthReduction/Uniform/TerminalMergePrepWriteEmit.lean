module

public import DepthReduction.Uniform.TerminalMergePrepWriteNative
public import DepthReduction.Uniform.TerminalMergePrepWriteWidthFit
public import DepthReduction.Uniform.TerminalMergePrepWriteTargetH
public import DepthReduction.Uniform.TerminalMergePhysicalExterior

/-! # Join the emitted Fourier target rows and the cubic write bank -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Paper.Composition TerminalInput TerminalMergeRecords
  TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut TerminalCompose
  TerminalSerializedChain SerializedScan TerminalOriginTape TerminalOrigins HadamardFusion TerminalMergeBanks

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Add a count of one to a serialized row to use it as a clock-list stream. -/
@[no_expose] def oneWriteClock (row : Transducer) : Transducer :=
  (unaryStream (smallQuery 1)).append row

theorem oneWriteClock_output (row : Transducer) (t : Input) (gates : List GateCode)
    (bytes : row.output t = Input.ofList (putList putGate gates)) :
    (oneWriteClock row).output t = Input.ofList (putList (putList putGate) [gates]) := by
  rw [oneWriteClock,Transducer.append_output,unaryStream_output,smallQuery_eval,bytes,Input.append_ofList]
  simp [putList]

/-- Serialize the complete Hadamard, cubic bank, Hadamard sandwich.
The private write coordinates are immediately after the source-derived prefix. -/
@[no_expose] def prepWriteSandwich (bound : ℕ) (banks : Transducer) (oldWidth retiredWidth : Query) : Transducer :=
  let middle := prepWriteNativeMiddleEmitter bound banks oldWidth retiredWidth
  let width := queryThrough logicalWidthQuery middle
  let book := oneWriteClock (prepWriteTargetH (prepWritePhysicalBankEmitter bound banks oldWidth retiredWidth) width)
  let clocks := (suffixSerializer (unary 0 1)).comp middle
  (unaryStream width).append (countedClockAppend (countedClockAppend book clocks) book)

theorem prepWriteSandwich_bank_output (bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth : Query) (t : Input) {n : ℕ} (p : Poly (Fin n))
    (cubic : ∀ term ∈ p, (term : List (Fin n)).length = 3)
    (bankBytes : (prepWritePhysicalBankEmitter bound banks oldWidth retiredWidth).output t =
      Input.ofList (putBank (p.map (List.map Fin.val))))
    (midBytes : (prepWriteNativeMiddleEmitter bound banks oldWidth retiredWidth).output t =
      Input.ofList (terminalBankCode p).bits) :
    let targets := (p.map (List.map Fin.val)).map fun r => r[2]?.getD 0
    let h := sortedBoundary (fun j : Fin (n+(bankSlots p).length) => decide (j.val ∈ targets))
    (prepWriteSandwich bound banks oldWidth retiredWidth).output t =
      Input.ofList (encode ([h] ++ terminalBankProgram p ++ [h])).bits := by
  let code := terminalBankCode p
  let base := prepWritePhysicalBankEmitter bound banks oldWidth retiredWidth
  let mid := prepWriteNativeMiddleEmitter bound banks oldWidth retiredWidth
  let width := queryThrough logicalWidthQuery mid
  let clock := (suffixSerializer (unary 0 1)).comp mid
  let num := p.map (List.map Fin.val)
  let targets := num.map fun r => r[2]?.getD 0
  let h := sortedBoundary (fun j : Fin (n+(bankSlots p).length) => decide (j.val ∈ targets))
  let codes := h.gates.map GateCode.encode
  let book := oneWriteClock (prepWriteTargetH base width)
  have size : width.eval t 0 = n+(bankSlots p).length := by
    change logicalWidthQuery.eval (mid.output t) 0 = _
    rw [show mid.output t = Input.ofList code.bits from midBytes]
    exact readFirstUnary _ _
  have terms (r : List ℕ) (hr : r ∈ num) : r.length = 3 := by
    obtain ⟨term,member,rfl⟩ := List.mem_map.mp (show r ∈ p.map (List.map Fin.val) from hr)
    rw [List.length_map,cubic term member]
  have gates : book.output t = Input.ofList (putList (putList putGate) [codes]) :=
    oneWriteClock_output _ _ _ (prepWriteTargetH_output base width t num bankBytes terms _ size)
  have midClock : clock.output t = Input.ofList (putList (putList putGate) code.clocks) := by
    rw [show clock = (suffixSerializer (unary 0 1)).comp mid from rfl,Transducer.comp_output,
      show mid.output t = Input.ofList code.bits from midBytes]
    exact stripUnary_output _ _
  have composition := countedClockAppend_output _ book t _ _
    (countedClockAppend_output book clock t _ _ gates midClock) gates
  let prog := [h] ++ terminalBankProgram p ++ [h]
  have out : (prepWriteSandwich bound banks oldWidth retiredWidth).output t =
      Input.ofList (encode prog).bits := by
    rw [prepWriteSandwich,Transducer.append_output,unaryStream_output,show
      (queryThrough logicalWidthQuery mid).eval t 0 = _ from size,composition,Input.append_ofList]
    simp only [bits,encode,prog,List.map_append,List.map_cons,List.map_nil]
    rw [show (List.map (fun l : Layer (Fin (n+(bankSlots p).length)) => l.gates.map GateCode.encode)
        (terminalBankProgram p)) = code.clocks from congrArg CircuitCode.clocks (terminalBankCode_encode p)]
  exact out

private theorem prepWriteSandwich_readBank (bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth : Query) (t : Input) {n : ℕ} (p : Poly (Fin n))
    (cubic : ∀ term ∈ p, (term : List (Fin n)).length = 3)
    (bankBytes : (prepWritePhysicalBankEmitter bound banks oldWidth retiredWidth).output t =
      Input.ofList (putBank (p.map (List.map Fin.val))))
    (midBytes : (prepWriteNativeMiddleEmitter bound banks oldWidth retiredWidth).output t =
      Input.ofList (terminalBankCode p).bits) :
    let targets := (p.map (List.map Fin.val)).map fun r => r[2]?.getD 0
    let h := sortedBoundary (fun j : Fin (n+(bankSlots p).length) => decide (j.val ∈ targets))
    read ((prepWriteSandwich bound banks oldWidth retiredWidth).output t).toList =
      some ⟨n+(bankSlots p).length,[h] ++ terminalBankProgram p ++ [h]⟩ := by
  rw [prepWriteSandwich_bank_output bound banks oldWidth retiredWidth t p cubic bankBytes midBytes,
    Input.toList_ofList,read_encode_bits]

/-- The decoded sandwich is exact on its whole logical prefix and
returns the allocated write work to zero. -/
theorem prepWriteSandwich_action {n : ℕ} (p : Poly (Fin n)) (targets : List ℕ)
    (within : ∀ i ∈ targets, i < n) (ψ : Ket (Fin n)) :
    let lay := (Equiv.sumCongr (Equiv.refl (Fin n)) (bankNumbering p)).trans finSumFinEquiv
    let h := sortedBoundary (fun j : Fin (n+(bankSlots p).length) => decide (j.val ∈ targets))
    let small := sortedBoundary (fun j : Fin n => decide (j.val ∈ targets))
    run ([h] ++ terminalBankProgram p ++ [h]) (relabel lay (cleanInput ψ)) =
      relabel lay (cleanInput (run [small] (NativeBank.action p (run [small] ψ)))) := by
  let lay := (Equiv.sumCongr (Equiv.refl (Fin n)) (bankNumbering p)).trans finSumFinEquiv
  let h := sortedBoundary (fun j : Fin (n+(bankSlots p).length) => decide (j.val ∈ targets))
  let small := sortedBoundary (fun j : Fin n => decide (j.val ∈ targets))
  let e : Fin n ↪ Fin (n+(bankSlots p).length) := Function.Embedding.inl.trans lay.toEmbedding
  have gates (v : Ket (Fin (n+(bankSlots p).length))) : run [h] v = run [small.rename e] v := by
    apply hadamard_layer_eq
    · intro g mem
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp mem
      exact ⟨w,rfl⟩
    · intro g mem
      obtain ⟨w,inside,rfl⟩ := List.mem_map.mp mem
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp inside
      exact ⟨e a,rfl⟩
    · have wireH {m : ℕ} (ls : List (Fin m)) : wires (ls.map Gate.H) = ls := by
        induction ls <;> simp [wires]
      have mapH : (small.rename e).gates =
          (((List.finRange n).filter fun j : Fin n => decide (j.val ∈ targets)).map e).map Gate.H := by
        simp only [small,sortedBoundary,Layer.rename,List.map_map]
        rfl
      rw [show h.gates = ((List.finRange _).filter (fun j : Fin (n+(bankSlots p).length) =>
        decide (j.val ∈ targets))).map Gate.H from rfl, mapH,wireH,wireH]
      ext j
      simp only [List.mem_toFinset,List.mem_map,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
      constructor
      · intro haveJ
        let r : Fin n := ⟨j.val,within _ haveJ⟩
        exact ⟨r,haveJ,Fin.ext rfl⟩
      · rintro ⟨r,haveR,rfl⟩
        exact haveR
  have edge (v : Ket (Fin n)) :
      run [h] (relabel lay (cleanInput v)) = relabel lay (cleanInput (run [small] v)) := by
    rw [gates]
    have place : [small.rename e] =
        (parallel [small] ([] : Program (NativeBank.Work p))).map (Layer.rename lay.toEmbedding) := by
      rw [Manuscript.Pair.parallel_nil_eq,Manuscript.Pair.map_rename_rename]
      rfl
    rw [place,rename_run,logical_action]
  change run ([h] ++ terminalBankProgram p ++ [h]) (relabel lay (cleanInput ψ)) = _
  rw [run_append,run_append,edge,terminalBankProgram_action,NativeBank.compile_exact,edge]

/-- Decode the actual complete write schedule on the prefix and its
source-allocated scratch. Its length includes both Fourier bookends. -/
theorem prepWriteSandwich_read (bound : ℕ) (banks : Transducer) (oldWidth retiredWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) (bounded : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun x : s.chain.Register => name x.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain)) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let physical := fun x : Pos s.chain =>
      alignedPrepAmbient s h rows order (fun a => name a.val) (inj.comp Subtype.val_injective) (wl x)
    ∃ (cubic : Poly (Pos s.chain)) (numbered : Poly (Fin (prepWritePrefix s h rows))),
      let n := prepWritePrefix s h rows + (bankSlots numbered).length
      let targets := (numbered.map (List.map Fin.val)).map fun r => r[2]?.getD 0
      let gate := sortedBoundary (fun j : Fin n => decide (j.val ∈ targets))
      let p := [gate] ++ terminalBankProgram numbered ++ [gate]
      cubic.Perm (actualPrepWriteBank s.chain) ∧
      numbered.map (List.map Fin.val) = cubic.map (List.map (Fin.val ∘ physical)) ∧
      n = prepWritePrefix s h rows + (writeWidthQuery bound).eval t 0 ∧
      n ≤ (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain) ∧
      depth p ≤ 13 ∧
      read ((prepWriteSandwich bound banks oldWidth retiredWidth).output t).toList = some ⟨n,p⟩ ∧
      ∀ ψ : Ket (Fin (prepWritePrefix s h rows)),
        let lay := (Equiv.sumCongr (Equiv.refl _) (bankNumbering numbered)).trans finSumFinEquiv
        let small := sortedBoundary (fun j : Fin (prepWritePrefix s h rows) => decide (j.val ∈ targets))
        run p (relabel lay (cleanInput ψ)) =
          relabel lay (cleanInput (run [small] (NativeBank.action numbered (run [small] ψ)))) := by
  obtain ⟨cubic,numbered,permutation,numbers,raw,d,wide,mid⟩ :=
    prepWriteNativeMiddleEmitter_output bound banks oldWidth retiredWidth
      s name inj cuts table hd hro bounded h rows order bankExact oldExact retExact
  have third (term : List (Fin (prepWritePrefix s h rows))) (live : term ∈ numbered) : term.length = 3 := by
    have place : term.map Fin.val ∈ numbered.map (List.map Fin.val) := List.mem_map.mpr ⟨term,live,rfl⟩
    rw [numbers] at place
    obtain ⟨v,hv,same⟩ := List.mem_map.mp place
    have length := congrArg List.length same
    simpa only [List.length_map,actualPrepWriteBank_cubic _ _ (permutation.mem_iff.mp hv)] using length.symm
  have within : ∀ i ∈ (numbered.map (List.map Fin.val)).map (fun r => r[2]?.getD 0), i < prepWritePrefix s h rows := by
    intro i hi
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    have length : 2 < p.length := by rw [third p hp]; decide
    rw [List.getElem?_eq_getElem (by simp only [List.length_map]; exact length),
      Option.getD_some,List.getElem_map]
    exact (p[2]).isLt
  change prepWritePrefix s h rows + (bankSlots numbered).length = _ at wide
  have fits := prepWriteScratchFits s h rows order (fun x => name x.val)
    (inj.comp Subtype.val_injective) cubic permutation
  have work := prepWriteRawWidth bound s.chain name inj cuts table hd hro bounded cubic permutation
  refine ⟨cubic,numbered,permutation,numbers,wide,?_,?_,
    prepWriteSandwich_readBank _ _ _ _ _ _ third raw mid,prepWriteSandwich_action numbered _ within⟩
  · rw [wide,work]
    exact fits
  · have eq := congrArg (fun c : CircuitCode => c.clocks.length) (terminalBankCode_encode numbered)
    simp only [encode,List.length_map] at eq
    change depth (terminalBankProgram numbered) = _ at eq
    simp only [depth,List.length_append,List.length_cons,List.length_nil]
    change 1 + depth (terminalBankProgram numbered) + 1 ≤ 13
    omega

theorem prepWriteSandwich_workspace (bound : ℕ) (banks : Transducer) (oldWidth retiredWidth : Query) :
    ∃ C, ∀ n, (prepWriteSandwich bound banks oldWidth retiredWidth).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(prepWriteSandwich bound banks oldWidth retiredWidth).workspaceBits_le⟩


/-- The production write reader obtains the factor banks and scratch
layout from the same raw tape. -/
theorem rawPrepWriteSandwich_read (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) (bounded : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    ∃ (n : ℕ) (p : Program (Fin n)),
      n ≤ (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain) ∧
      depth p ≤ 13 ∧
      read ((prepWriteSandwich bound (rawExteriorBanks bound) oldWidth retiredWidthQuery).output t).toList =
        some ⟨n,p⟩ := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let old : c.Register → ℕ := fun a => name a.val
  obtain ⟨bs,h,symbolic⟩ := rawMergedBanks_output bound c name inj cuts table hd hro bounded
  let rows := factorExpandedBanks h
  have bankExact : (rawExteriorBanks bound).output t =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old)) := by
    rw [rawExteriorBanks,Transducer.comp_output,symbolic]
    exact factorPhysicalBanks_output old (inj.comp Subtype.val_injective) h
  obtain ⟨_,numbered,_,_,_,fits,d,bytes,_⟩ :=
    prepWriteSandwich_read bound (rawExteriorBanks bound) oldWidth retiredWidthQuery s
      name inj cuts table hd hro bounded h rows (factorExpandedBanks_perm h) bankExact oldExact
      (retiredWidthQuery_eval c name inj cuts table)
  exact ⟨prepWritePrefix s h rows + (bankSlots numbered).length,_,fits,d,bytes⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver

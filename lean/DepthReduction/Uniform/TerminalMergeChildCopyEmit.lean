module

public import DepthReduction.Uniform.TerminalMergeChildCopyLayer
public import DepthReduction.Uniform.TerminalMergeMiddleAddress

/-! # Exact child elimination clocks from the original parent operand -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Circuit.TerminalChain Manuscript Merge Paper.Composition TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalNamedCut TerminalSerializedChain TerminalMergeBanks
  TerminalMergeSchedule TerminalOrdinaryElimination TerminalMergeChildElimination ShorProductCoefficientStream
  ShorProductExtensionPacking

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000

/-- The suffix consists of one Hadamard clock and the same fanout as entry. -/
@[no_expose] def eliminationClockProgram (leave : Bool) (post : Transducer)
    (oldWidth : Query) (address : ℕ → Query → Query) : Transducer :=
  let width := oldWidth.addLengths (eliminationCopyCount post)
  let fan := eliminationFanoutRow post oldWidth address
  let rest := if leave then (eliminationHadamardRow post oldWidth).append fan else fan
  (unaryStream width).append ((unaryStream (smallQuery (if leave then 2 else 1))).append rest)

private theorem readEliminationSingle (width : ℕ) (fan : List GateCode) (p : Layer (Fin width))
    (decoded : decodeClock width fan = some p) :
    read (putNat width ++ (putNat 1 ++ putList putGate fan)) = some ⟨width,[p]⟩ := by
  have encoded : (CircuitCode.mk width [fan]).bits = putNat width ++ (putNat 1 ++ putList putGate fan) := by
    simp only [CircuitCode.bits,putList,List.length_cons,List.length_nil,Nat.zero_add,List.flatMap_cons,
      List.flatMap_nil,List.append_nil]
  rw [← encoded,read_bits,CircuitCode.decode,List.mapM_cons,decoded,List.mapM_nil]
  rfl

private theorem readEliminationDouble (width : ℕ) (had fan : List GateCode) (p q : Layer (Fin width))
    (hdec : decodeClock width had = some p) (fdec : decodeClock width fan = some q) :
    read (putNat width ++ (putNat 2 ++ (putList putGate had ++ putList putGate fan))) =
      some ⟨width,[p,q]⟩ := by
  have encoded : (CircuitCode.mk width [had,fan]).bits =
      putNat width ++ (putNat 2 ++ (putList putGate had ++ putList putGate fan)) := by
    simp only [CircuitCode.bits,putList,List.length_cons,List.length_nil,Nat.zero_add,List.flatMap_cons,
      List.flatMap_nil,List.append_nil]
  rw [← encoded,read_bits,CircuitCode.decode,List.mapM_cons,hdec]
  simp only [List.mapM_cons,fdec,List.mapM_nil]
  rfl

/-- The physical entry and exit bytes are generated at the actual width. -/
theorem eliminationClockProgram_read (leave : Bool) (post : Transducer) (oldWidth : Query)
    (address : ℕ → Query → Query) (t : Input) (a : RoundState) (name : a.chain.Name → ℕ)
    (inj : Function.Injective name) (hd : IsHD a.chain) {n : ℕ} (e : a.old.Wire ≃ Fin n)
    (oldExact : oldWidth.eval t 0 = n)
    (postEq : post.output t = mergeTape (encodedCuts (Elim.elimChain a.chain) (eliminatedName name))
      (rewrittenBanks a.chain name))
    (addressExact : ∀ w : a.chain.Register,
      (address (eliminationCopyLimit post).outputDegree (positionQuery (eliminationCopyLimit post).outputDegree)).eval t
        (name w.val) = (e (.inl w)).val) :
    let k := Fintype.card (Elim.roCopies a.chain)
    let fan := placedEliminationFanout e name inj
    let p := if leave then [eliminationHadamardLayer n k,fan] else [fan]
    read ((eliminationClockProgram leave post oldWidth address).output t).toList = some ⟨n+k,p⟩ := by
  intro k fan p
  let lim := eliminationPostLimit a.chain name
  let src := address (eliminationCopyLimit post).outputDegree (positionQuery (eliminationCopyLimit post).outputDegree)
  let fanCode := eliminationFanoutCodes a.chain name lim n (src.eval t)
  let keys := eliminationCopyRoster a.chain name lim
  let hadCode := keys.map (fun q => GateCode.H (n+keys.idxOf q))
  have width : (oldWidth.addLengths (eliminationCopyCount post)).eval t 0 = n+k := by
    change oldWidth.eval t 0 + (eliminationCopyCount post).eval t 0 = _
    rw [oldExact,eliminationCopyCount_eval post t a.chain name inj hd postEq]
  have fanBytes : (eliminationFanoutRow post oldWidth address).output t = Input.ofList (putList putGate fanCode) := by
    rw [eliminationFanoutRow_output post oldWidth address t a.chain name inj hd postEq]
    simp only [postEq,oldExact]
    rfl
  have hadBytes : (eliminationHadamardRow post oldWidth).output t = Input.ofList (putList putGate hadCode) := by
    rw [eliminationHadamardRow_output post oldWidth t a.chain name inj hd postEq]
    simp only [postEq,oldExact]
    rfl
  have fanRead : decodeClock (n+k) fanCode = some fan := eliminationFanoutCodes_decodes e name inj (src.eval t) addressExact
  have hadRead : decodeClock (n+k) hadCode = some (eliminationHadamardLayer n k) :=
    eliminationHadamardCodes_decodes a.chain name inj n
  rw [eliminationClockProgram,Transducer.append_output,Transducer.append_output,unaryStream_output,
    unaryStream_output,width,smallQuery_eval]
  cases leave
  · simp only [Bool.false_eq_true,ite_false,fanBytes,Input.append_ofList,Input.toList_ofList]
    exact readEliminationSingle (n+k) fanCode fan fanRead
  · simp only [ite_true,Transducer.append_output,hadBytes,fanBytes,Input.append_ofList,Input.toList_ofList]
    exact readEliminationDouble (n+k) hadCode fanCode (eliminationHadamardLayer n k) fan hadRead fanRead

/-- No additional operand is supplied here. The eliminated key stream and
the old fanout control positions both come from the parent merge tape. -/
@[no_expose] def rawChildEliminationClocks (leave : Bool) (bound : ℕ) (oldWidth : Query) : Transducer :=
  eliminationClockProgram leave (rawFirstMergeSuccessor bound) (oldWidth.addLengths (rawExteriorFreshWidth bound))
    (fun k key => middleDescriptorQuery k (rawExteriorBanks bound) oldWidth key)

set_option maxHeartbeats 510000 in
theorem rawChildEliminationClocks_read (leave : Bool) (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name) (cuts : List (List ℕ))
    (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (degree : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (symbolic : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun a : s.chain.Register => name a.val)))))) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun a : s.chain.Register => name a.val
    let oldInj := inj.comp Subtype.val_injective
    let rows := factorExpandedBanks h
    let order := factorExpandedBanks_perm h
    let child := factorChildState s rows
    let desc := factorPositionCode old
    let di := factorPositionCode_injective old oldInj
    let e := factorMiddleLayout s h rows order old oldInj
    let k := Fintype.card (Elim.roCopies child.chain)
    let N := CanonicalMergeOldWidth s+k
    let fan := placedEliminationFanout (a := child) e desc di
    let p := if leave then [eliminationHadamardLayer (CanonicalMergeOldWidth s) k,fan] else [fan]
    read ((rawChildEliminationClocks leave bound oldWidth).output t).toList = some ⟨N,p⟩ ∧
      ∀ ψ : Ket (Fin N), run p ψ = run
        (if leave then successorLeave (a := child) e (eliminationPostCopyNumbering child.chain desc di)
          else successorEnter (a := child) e (eliminationPostCopyNumbering child.chain desc di)) ψ := by
  intro t old oldInj rows order child desc di e k N fan p
  let post := rawFirstMergeSuccessor bound
  let baseWidth := oldWidth.addLengths (rawExteriorFreshWidth bound)
  have postEq := (rawFirstMergeSuccessor_output bound s name inj cuts h symbolic).1
  have bank : (rawExteriorBanks bound).output t = nestedNameTape (encodedBanks (factorChildChain rows) desc) := by
    rw [rawExteriorBanks,Transducer.comp_output,symbolic]
    exact factorPhysicalBanks_output old oldInj h
  have exactBase : baseWidth.eval t 0 = CanonicalMergeOldWidth s := by
    change oldWidth.eval t 0 + (rawExteriorFreshWidth bound).eval t 0 = _
    rw [oldExact,rawExteriorFreshWidth_eval bound s.chain name inj cuts table hd hro degree h bank]
  have hdChild : IsHD child.chain := factorChildChain_IsHD h rows order
  refine ⟨?_,?_⟩
  · apply eliminationClockProgram_read leave post baseWidth _ t child desc di hdChild e exactBase postEq
    intro w
    let kp := (eliminationCopyLimit post).outputDegree
    have boundName : desc w.val < (post.output t).length+1 := by
      by_cases ro : Elim.ReadOnly child.chain w.val
      · obtain ⟨v,hv⟩ := Elim.exists_site_of_wire w
        let copy : Elim.roCopies child.chain := ⟨(w,v),ro,hv⟩
        have hit := eliminationCopyCover child.chain desc copy
        have low : desc w.val ≤ eliminationCopyKey desc copy := (Nat.left_le_pair ..).trans (Nat.right_le_pair ..)
        rw [postEq]
        exact low.trans_lt hit
      · have hit := encodedName_fits (Elim.elimChain child.chain) (eliminatedName desc)
          (encodedCuts (Elim.elimChain child.chain) (eliminatedName desc)) ⟨.inl w,Elim.inl_mem_wires w ro⟩
        have low : desc w.val ≤ eliminatedName desc (.inl w) := Nat.right_le_pair 0 _
        rw [postEq]
        exact low.trans_lt hit
    have size : (eliminationCopyLimit post).eval t 0 = (post.output t).length+1 := eliminationCopyLimit_eval ..
    have cap : (post.output t).length+1 < (t.length+2)^kp := by
      rw [← size]
      exact (eliminationCopyLimit post).eval_lt t 0
    have room := boundName.trans cap
    have key := positionQuery_eval kp t (desc w.val) room
    exact middleDescriptorQuery_eval kp _ oldWidth _ s name inj cuts h rows order bank oldExact _ room w key
  · intro ψ
    have fanAct := placedEliminationFanout_action (a := child) e desc di
    cases leave
    · exact fanAct ψ
    · change run ([eliminationHadamardLayer (CanonicalMergeOldWidth s) k] ++ [fan]) ψ = _
      rw [run_append,fanAct,eliminationHadamardLayer_action (a := child) e desc di]
      rfl

theorem rawChildEliminationClocks_workspace (leave : Bool) (bound : ℕ) (oldWidth : Query) :
    ∃ C, ∀ n, (rawChildEliminationClocks leave bound oldWidth).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawChildEliminationClocks leave bound oldWidth).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver

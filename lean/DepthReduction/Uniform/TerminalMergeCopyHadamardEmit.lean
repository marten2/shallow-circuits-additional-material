module

public import DepthReduction.Uniform.TerminalMergeFactorDescriptorRank
public import DepthReduction.Uniform.TerminalMergeFactorScatter
public import DepthReduction.Manuscript.MergePassAux0

/-! # Physical native Hadamards on the copy encoder's output slots -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Paper.Composition TerminalInput TerminalMergeRecords
  TerminalNameFlatten TerminalNamedCut TerminalSourceNamedFrame TerminalCompose CircuitCode
  TerminalNameRank TerminalSeedSerialize ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries TerminalMergeSchedule TerminalSerializedChain TerminalMergeBanks ShorWideStream

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

private def eventOwner (source : Transducer) : Query :=
  queryThrough (eventProbe 2) (factorEventTape source)

private def copySlotTarget (source : Transducer) (slot : Query) : Query :=
  let owner := .arithAt .sub (eventOwner source) (smallQuery 1)
  chooseQuery (eqQuery slot (smallQuery 0)) (pairQuery (smallQuery 1) owner)
    (pairQuery (smallQuery 2) (pairQuery owner (.arithAt .sub slot (smallQuery 1))))

/-- Read the owner from the emitted source event and resolve its requested
slot in the actual transported allocation. Emit a native Hadamard record. -/
@[no_expose] def factorCopyHadamardAt (k : ℕ) (source banks : Transducer)
    (oldWidth slot : Query) : Transducer :=
  let physical := mergeFactorDescriptorPositionQuery k banks oldWidth (copySlotTarget source slot)
  indexedJoin k (indexedUnaryValue k (smallQuery 0)) (indexedUnaryValue k physical)

def copySlotResource {c : ActiveChain} (w : PairRes c) : FamilySlot w → Res c
  | none => .inl w
  | some i => .inr (.inl ⟨w,i⟩)

private theorem slotResource_position {c : ActiveChain} (w : PairRes c) (a : FamilySlot w) :
    Sum.inr (copySlotResource w a) = slotPosition w a := by
  cases a <;> rfl

/-- The gate's physical wire is the original encoder slot after routing,
including any change of the head in the emitted receiver order. -/
theorem factorCopyHadamardAt_output (k : ℕ) (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks s.chain)) (old : s.chain.Register → ℕ)
    (inj : Function.Injective old) (source banks : Transducer) (oldWidth slot : Query) (t : Input)
    (i : Fin (factorEvents old bs).length) (room : i.val < (t.length+2)^k)
    (sourceExact : source.output t = nestedNameTape (bs.map (List.map (List.map (factorSymbolicName old)))))
    (bankExact : banks.output t = nestedNameTape (factorEncodedBanks h old))
    (oldWidthExact : oldWidth.eval t 0 = (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (w : Copied s.chain) (d : Receiver s.chain)
    (event : (factorEvents old bs)[i.val] = (factorPairName old w.val + 1, receiverName old d))
    (j : Fin ((receivers s.chain w.val).length - 1 + 1)) (slotVal : slot.eval t i.val = j.val) :
    let a := (receiverSlotPerm h w.val).symm (finSuccEquiv _ j)
    indexedOutput k (factorCopyHadamardAt k source banks oldWidth slot) t i.val =
      Input.ofList (putGate (.H ((mergeFreshAmbient s h) (.inr (copySlotResource w.val a))).val)) := by
  let r := i.val
  let w' := w.val
  let b := finSuccEquiv _ j
  let a := (receiverSlotPerm h w').symm b
  let pos := copySlotResource w' a
  let target := copySlotTarget source slot
  have owner : (eventOwner source).eval t r = factorPairName old w' + 1 := by
    change (eventProbe 2).eval ((factorEventTape source).output t) i.val = _
    rw [factorEventTape_symbolic old source t bs sourceExact,(eventProbe_eval _ i).1,event]
  have ident : target.eval t r = factorPositionCode old (slotPosition w' b) := by
    rw [factorPositionCode_copy_slot]
    have choose : (eqQuery slot (smallQuery 0)).eval t r = (decide (j.val = 0)).toNat := by
      rw [eqQuery_eval,slotVal,smallQuery_eval]
    unfold target copySlotTarget copyName
    rw [chooseQuery_eval _ _ _ _ _ (by rw [choose]; exact Bool.toNat_le _),choose]
    have loc : slot.eval t r = j.val := slotVal
    by_cases zero : j.val = 0
    · simp [zero,pairQuery_eval,Query.eval,Arith.eval,owner,smallQuery_eval]
    · have hpos : 0 < j.val := by omega
      have inside : j.val - 1 < (receivers s.chain w').length - 1 := by
        have fit : j.val < (receivers s.chain w').length - 1 + 1 := j.isLt
        omega
      simp [zero,hpos,inside,pairQuery_eval,Query.eval,Arith.eval,loc,owner,smallQuery_eval]
  have positive : 0 < (receivers s.chain w').length := by
    have hw := w.property
    change 0 < (receivers s.chain w').length - 1 at hw
    omega
  have live : Sum.inr pos ∈ (Merge.mergeChain s.chain).wires := by
    rw [slotResource_position]
    exact familySlot_in_merge w' positive a
  have chart : factorPositionCode old (.inr (resourceRelabel h pos)) = factorPositionCode old (slotPosition w' b) := by
    rw [← receiverRelabel_fresh,slotResource_position,receiverRelabel_slotPosition]
    simp [a]
  have physical := mergeFactorDescriptorPositionQuery_eval k s h old inj banks oldWidth target t r room
    bankExact oldWidthExact pos live (ident.trans chart.symm)
  change indexedOutput k (factorCopyHadamardAt k source banks oldWidth slot) t r =
    Input.ofList (putGate (.H ((mergeFreshAmbient s h) (.inr pos)).val))
  rw [factorCopyHadamardAt,indexedJoin_output _ _ _ _ _ room,indexedUnaryValue_output _ _ _ _ room,
    indexedUnaryValue_output _ _ _ _ room,smallQuery_eval,physical,Input.append_ofList]
  rfl

private theorem slotIdx_surjective : ∀ k, Function.Surjective (slotIdx k)
  | 0 => by
    rintro (_ | i)
    · exact ⟨(),rfl⟩
    · exact Fin.elim0 i
  | k+1 => by
    rintro (_ | i)
    · obtain ⟨v,hv⟩ := slotIdx_surjective k none
      exact ⟨.inr v,by simp [slotIdx,hv]⟩
    · refine Fin.lastCases ?_ (fun u => ?_) i
      · exact ⟨.inl (),rfl⟩
      · obtain ⟨v,hv⟩ := slotIdx_surjective k (some u)
        exact ⟨.inr v,by simp [slotIdx,hv]⟩

private theorem singleHadamardLayer (k : ℕ) :
    ∃ l : Layer (NativeSlots.Wire k), NativeSlots.hadamards k = [l] ∧
      ∀ v, Gate.H v ∈ l.gates := by
  induction k with
  | zero =>
    refine ⟨(NativeSlots.oneH.headD idle),rfl,?_⟩
    rintro ⟨⟩
    simp [NativeSlots.oneH,Circuit.serial]
  | succ k ih =>
    obtain ⟨l,hl,mem⟩ := ih
    let first := NativeSlots.oneH.headD idle
    refine ⟨parallelLayer first l,?_,?_⟩
    · rw [NativeSlots.hadamards,hl]
      rfl
    · rintro (a | v)
      · cases a
        simp [parallelLayer,first,NativeSlots.oneH,Circuit.serial,Layer.rename,Gate.rename]
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨Gate.H v,mem v,rfl⟩)

/-- The selected resource is the placement of a genuine Hadamard in the
final clock of the manuscript's local copy encoder. -/
theorem copySlotResource_encoderHadamard {c : ActiveChain} (w : Copied c) (a : FamilySlot w.val) :
    ∃ (l : Layer (NativeSlots.Wire (nCopies c w.val))) (v : NativeSlots.Wire (nCopies c w.val)),
      NativeSlots.encode (nCopies c w.val) = NativeSlots.repetition (nCopies c w.val) ++ [l] ∧
      Gate.H v ∈ l.gates ∧ encPlace c ⟨w,v⟩ = copySlotResource w.val a := by
  obtain ⟨v,hv⟩ := slotIdx_surjective (nCopies c w.val) a
  obtain ⟨l,hl,mem⟩ := singleHadamardLayer (nCopies c w.val)
  refine ⟨l,v,?_,mem v,?_⟩
  · rw [NativeSlots.encode,hl]
  · simp only [encPlace,Function.Embedding.coeFn_mk,encPlaceFun,slotRes,hv]
    cases a <;> rfl


end DepthReduction.Uniform.TerminalMergeReceiver

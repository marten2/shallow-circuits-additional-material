module

public import DepthReduction.Uniform.TerminalMergeExtractionEndpoint
public import DepthReduction.Uniform.TerminalMergeExtractionRows

/-! # Emit the three ordered extraction frame shapes from raw pair flags -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Manuscript.Pair PairData Paper.Composition ExtractionClifford
  TerminalInput TerminalMergeRecords TerminalSeedSerialize TerminalSerializedChain TerminalMergeSchedule TerminalNameFlatten
  TerminalMergeBanks TerminalNamedCut SerializedScan ShorProductCoefficientStream ShorProductExtensionPacking ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

/-- At one output site the control is a fixed frame coordinate of its pair
or of the preceding pair. -/
inductive ExtractionControl
  | beta | preceding | port | lab | pre | retired (r : Ret)

/-- Evaluate the actual per-side interaction order. Optional axes are omitted. -/
def extractionFrameControls (first shared preceding retired : Bool) : List (ExtractionControl × Bool) :=
  if first then
    [(.retired .w0Z,false)] ++ (if preceding then [(.preceding,false)] else []) ++
      [(.beta,false),(.lab,true)]
  else if shared then
    [(.retired .w1Z,false),(.port,false),(.retired .w1X,true),(.pre,true),(.beta,true)]
  else
    [(.port,false)] ++ (if retired then [(.retired .w2X,true)] else []) ++ [(.beta,true)]

@[no_expose] def extractionNoRows : Transducer := ⟨smallQuery 0,smallQuery 0⟩

theorem extractionNoRows_output (k : ℕ) (t : Input) (i : ℕ) :
    indexedOutput k extractionNoRows t i = Input.ofList [] := by
  have empty : (indexedOutput k extractionNoRows t i).length = 0 := smallQuery_eval _ _ _
  apply Input.eq_of_read (show (indexedOutput k extractionNoRows t i).length = (Input.ofList []).length from empty)
  intro j
  rw [Input.read,dite_eq_right (by rw [empty]; omega)]
  rfl

private def extractionFixedRows (k : ℕ) (resolve : ExtractionControl → Query)
    (target : Query) : List (ExtractionControl × Bool) → Transducer
  | [] => extractionNoRows
  | x :: tail => indexedJoin k (extractionAxisRows k x.2 (resolve x.1) target)
      (extractionFixedRows k resolve target tail)

private theorem extractionFixedRows_output (k : ℕ) (resolve : ExtractionControl → Query)
    (target : Query) (t : Input) (i : ℕ) (room : i < (t.length+2)^k)
    (controls : List (ExtractionControl × Bool)) :
    indexedOutput k (extractionFixedRows k resolve target controls) t i =
      Input.ofList ((controls.flatMap (fun x =>
        extractionAxisClocks x.2 ((resolve x.1).eval t i) (target.eval t i))).flatMap (putList putGate)) := by
  induction controls with
  | nil => exact extractionNoRows_output k t i
  | cons x tail ih =>
    rw [extractionFixedRows,indexedJoin_output _ _ _ _ _ room,
      extractionAxisRows_output _ _ _ _ _ _ room,ih,Input.append_ofList]
    simp only [List.flatMap_cons,List.flatMap_append]

@[no_expose] def extractionResolvedSiteRows (k : ℕ) (resolve : ExtractionControl → Query)
    (target first shared previous retired : Query) : Transducer :=
  let emit := extractionFixedRows k resolve target
  indexedVariableChoice k first
    (indexedVariableChoice k previous (emit (extractionFrameControls true false true false))
      (emit (extractionFrameControls true false false false)))
    (indexedVariableChoice k shared (emit (extractionFrameControls false true false false))
      (indexedVariableChoice k retired (emit (extractionFrameControls false false false true))
        (emit (extractionFrameControls false false false false))))

theorem extractionResolvedSiteRows_output (k : ℕ) (resolve : ExtractionControl → Query)
    (target first shared previous retired : Query) (t : Input) (i : ℕ) (room : i < (t.length+2)^k)
    (f s p r : Bool) (hf : first.eval t i = f.toNat) (hs : shared.eval t i = s.toNat)
    (hp : previous.eval t i = p.toNat) (hr : retired.eval t i = r.toNat) :
    indexedOutput k (extractionResolvedSiteRows k resolve target first shared previous retired) t i =
      Input.ofList (((extractionFrameControls f s p r).flatMap (fun x =>
        extractionAxisClocks x.2 ((resolve x.1).eval t i) (target.eval t i))).flatMap (putList putGate)) := by
  unfold extractionResolvedSiteRows
  rw [indexedVariableChoice_output _ _ _ _ _ _ room f hf]
  cases f
  · simp only [Bool.false_eq_true,ite_false]
    rw [indexedVariableChoice_output _ _ _ _ _ _ room s hs]
    cases s
    · simp only [Bool.false_eq_true,ite_false]
      rw [indexedVariableChoice_output _ _ _ _ _ _ room r hr]
      cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
        exact extractionFixedRows_output k resolve target t i room _
    · simp only [ite_true]
      exact extractionFixedRows_output k resolve target t i room _
  · simp only [ite_true]
    rw [indexedVariableChoice_output _ _ _ _ _ _ room p hp]
    cases p <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
      exact extractionFixedRows_output k resolve target t i room _

/-- The guarded source query for the exact number of frame clocks. -/
@[no_expose] def extractionSiteClockCount (first shared previous retired : Query) : Query :=
  chooseQuery first (.arithAt .add (smallQuery 7) (.arithAt .mul (smallQuery 3) previous))
    (chooseQuery shared (smallQuery 9) (.arithAt .add (smallQuery 4) retired))

theorem extractionSiteClockCount_eval (first shared previous retired : Query)
    (t : Input) (i : ℕ) (f s p r : Bool) (hf : first.eval t i = f.toNat)
    (hs : shared.eval t i = s.toNat) (hp : previous.eval t i = p.toNat)
    (hr : retired.eval t i = r.toNat) (address : ExtractionControl → ℕ) (target : ℕ) :
    (extractionSiteClockCount first shared previous retired).eval t i =
      ((extractionFrameControls f s p r).flatMap fun x => extractionAxisClocks x.2 (address x.1) target).length := by
  unfold extractionSiteClockCount
  rw [chooseQuery_eval _ _ _ _ _ (hf ▸ Bool.toNat_le _),hf]
  cases f
  · rw [ite_eq_right (by decide : (false.toNat : ℕ) ≠ 1),
      chooseQuery_eval _ _ _ _ _ (hs ▸ Bool.toNat_le _),hs]
    cases s
    · simp only [Bool.toNat_false,Nat.zero_ne_one,ite_false,Query.eval,Arith.eval,smallQuery_eval,hr]
      cases r <;> rfl
    · rw [Bool.toNat_true,ite_eq_left rfl,smallQuery_eval]
      rfl
  · rw [Bool.toNat_true,ite_eq_left rfl]
    simp only [Query.eval,Arith.eval,smallQuery_eval,hp]
    cases p <;> rfl

/-- The remaining original copied-head resolver is named separately.
All endpoint and terminal-retirement coordinates are recovered from the
raw source and the actual emitted child bank. -/
def sourceExtractionControlQuery (k : ℕ) (banks : Transducer)
    (oldWidth retiredWidth pair wire : Query) (originalHead : Bool → Query) : ExtractionControl → Query
  | .beta => exteriorEndpointPositionQuery k banks oldWidth retiredWidth (extractionBetaCode pair wire)
  | .preceding => exteriorEndpointPositionQuery k banks oldWidth retiredWidth
      (exteriorPortCode (extractionPreviousPair pair) wire)
  | .port => exteriorEndpointPositionQuery k banks oldWidth retiredWidth (exteriorPortCode pair wire)
  | .lab => originalHead false
  | .pre => originalHead true
  | .retired r => extractionRetirePositionQuery k banks oldWidth (extractionRetireCode r pair wire)

/-- Scan selected output sites directly and emit actual frame bytes. The
original head is queried by its source pair and wire name in the two
branches that use it. -/
def rawExtractionClockList (banks : Transducer) (oldWidth retiredWidth : Query)
    (originalHead : ℕ → Bool → Query → Query → Query) : Transducer :=
  let count := exteriorPairCount
  let k := count.outputDegree
  let slot := positionQuery k
  let pair := exteriorSlotPair slot
  let target := exteriorSlotOld slot
  let wire := exteriorSlotWire k slot
  let first := firstLabelRouteQuery pair wire
  let shared := sharedPortPrepQuery pair wire
  let prev := extractionUsesPrevious pair wire
  let ret := firstRetiredRouteQuery .w2X pair wire
  let live := exteriorSwapAdmitted pair wire
  let resolve := sourceExtractionControlQuery k banks oldWidth retiredWidth pair wire
    (fun pre => originalHead k pre pair wire)
  extractionClockList count (chooseQuery live (extractionSiteClockCount first shared prev ret) (smallQuery 0))
    (indexedVariableChoice k live (extractionResolvedSiteRows k resolve target first shared prev ret) extractionNoRows)


/-- Semantic control selected by each guard in the source frame. The
default for a missing axis is never used by the selected frame list. -/
def extractionFrameResource {c : ActiveChain} (J : Fin (nPairs c)) (a : ActiveY c J) :
    ExtractionControl → Res c
  | .beta => betaRes J a
  | .preceding => (cInPorts J.val J.isLt a).headD (betaRes J a)
  | .port => headRes J (.port a) rfl
  | .lab => if h : ySide c J a = .y0 then headRes J (.lab ⟨a,h⟩) rfl else betaRes J a
  | .pre => if h : ySide c J a = .y1 then headRes J (.pre ⟨a,h⟩) rfl else betaRes J a
  | .retired r => if h : retActive c J.val r a = true then retRes J r a h else betaRes J a

theorem extractionFrameControls_axes {c : ActiveChain} (V : Type) [Fintype V] [DecidableEq V]
    (J : Fin (nPairs c)) (a : ActiveY c J) :
    (extractionFrameControls (decide (ySide c J a = .y0)) (decide (ySide c J a = .y1))
      (isTwoSided c J.val a.val.val) (retActive c J.val .w2X a)).map
        (fun x => (⟨.inl a.val,extractionFrameResource J a x.1,x.2⟩ : Axis (c.Register ⊕ V) (Res c))) =
      (axesOf V a.val J a).reverse := by
  cases side : ySide c J a
  case y0 =>
    have w0 : retActive c J.val .w0Z a = true := by simp [retActive,side]
    cases prev : isTwoSided c J.val a.val.val
    · have unused := extractionPreceding_off J a prev
      simp [extractionFrameControls,extractionFrameResource,axesOf,side,w0,unused]
      split <;> first | (rename_i bad; exact Side.noConfusion (side.symm.trans bad)) | simp_all
    · have one : ∃ w, cInPorts J.val J.isLt a = [w] := by
        rcases J with ⟨j,hj⟩
        cases j with
        | zero => contradiction
        | succ j =>
          change isTwoSided c (j+1) a.val.val = true at prev
          rw [cInPorts,dite_eq_left prev]
          exact ⟨_,rfl⟩
      obtain ⟨w,used⟩ := one
      simp [extractionFrameControls,extractionFrameResource,axesOf,side,w0,used]
      split <;> first | (rename_i bad; exact Side.noConfusion (side.symm.trans bad)) | simp_all
  case y1 =>
    have w1x : retActive c J.val .w1X a = true := by simp [retActive,side]
    have w1z : retActive c J.val .w1Z a = true := by simp [retActive,side]
    simp [extractionFrameControls,extractionFrameResource,axesOf,side,w1x,w1z]
    split <;> first | (rename_i bad; exact Side.noConfusion (side.symm.trans bad)) | simp_all
  case y2 =>
    cases hs : retActive c J.val .w2X a <;>
      simp [extractionFrameControls,extractionFrameResource,axesOf,side,hs] <;> (split <;> first | (rename_i bad; exact Side.noConfusion (side.symm.trans bad)) | simp_all)

theorem extractionFrameControls_nonempty {c : ActiveChain} (J : Fin (nPairs c)) (a : ActiveY c J) :
    extractionFrameControls (decide (ySide c J a = .y0)) (decide (ySide c J a = .y1))
      (isTwoSided c J.val a.val.val) (retActive c J.val .w2X a) ≠ [] := by
  cases ySide c J a <;> simp [extractionFrameControls]

end

end DepthReduction.Uniform.TerminalMergeReceiver

module

public import DepthReduction.Uniform.TerminalNamedCutSelect
public import DepthReduction.Uniform.TerminalNamedCutEmit
public import DepthReduction.Uniform.TerminalSerializedChain

/-! # The named bank and cut tape to the terminal chain tape

Cut names occupy the first bank. Numbering the entire nested tape
preserves the monomial banks' original rank chart, since every cut
name already occurs in those banks.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalNamedCut

open CircuitCode SerializedScan TerminalNameRank TerminalNameFlatten TerminalNamedBankEmit
  TerminalSerializedChain

def namedChainInput (spectators : ℕ) (cuts : List (List ℕ)) (banks : NamedBanks) : Input :=
  Input.ofList (putNat spectators ++ putList putBank (cuts::banks))

def nestedSource : Transducer := suffixSerializer (unary 0 1)

theorem nestedSource_output (spectators : ℕ) (cuts : List (List ℕ)) (banks : NamedBanks) :
    nestedSource.output (namedChainInput spectators cuts banks) = nestedNameTape (cuts::banks) := by
  apply suffixSerializer_output
  dsimp only
  intro pos _
  let input := namedChainInput spectators cuts banks
  let cap := (input.length+2)^3
  have grow : input.length+2 ≤ cap := by
    simpa [cap] using Nat.pow_le_pow_right (by omega : 0 < input.length+2) (by decide : 1 ≤ (3:ℕ))
  let hp : 0 < cap := by omega
  let s : Fin 4 → Fin cap := fun _ => ⟨0,hp⟩
  change ((unary 0 1).run hp input pos s 0).val = _
  simpa only [List.length_nil,Nat.zero_add] using
    (unary_correct input pos (by omega : 1 < cap) s
      0 1 (by decide) [] (putList putBank (cuts::banks)) spectators
      (by simp [input,namedChainInput]) (by omega) rfl).1

theorem readFirstUnary (width : ℕ) (tail : List Bool) :
    logicalWidthQuery.eval (Input.ofList (putNat width++tail)) 0 = width := by
  let input := Input.ofList (putNat width++tail)
  let cap := (input.length+2)^2
  have grow : input.length+2 ≤ cap := by
    simpa [cap] using Nat.pow_le_pow_right (by omega : 0 < input.length+2) (by decide : 1 ≤ (2:ℕ))
  let hp : 0 < cap := by omega
  let s : Fin 2 → Fin cap := fun _ => ⟨0,hp⟩
  let t := (unary 0 1).run hp input 0 s
  have h := (unary_correct input 0 (by omega : 1 < cap) s 0 1 (by decide) []
    tail width (by simp [input]) (by omega) rfl).2.1
  change (Function.update t 0 (t 1) 0).val = _
  rw [Function.update_self]
  exact h

def rankedSource : Transducer := rankedBankSerializer.comp nestedSource

def numberedCuts (cuts : List (List ℕ)) (banks : NamedBanks) : List (List ℕ) :=
  cuts.map (List.map (compactRanks banks))

theorem rankedSource_output (spectators : ℕ) (cuts : List (List ℕ)) (banks : NamedBanks)
    (known : cuts.flatten ⊆ flatNames banks) :
    rankedSource.output (namedChainInput spectators cuts banks) =
      nestedNameTape (numberedCuts cuts banks :: rankedBanks (compactRanks banks) banks) := by
  rw [rankedSource,Transducer.comp_output,nestedSource_output,rankedBankSerializer_withCuts cuts banks known]
  rfl

def queryThrough (outer : Query) (stage : Transducer) : Query :=
  .pullback outer stage.lengthQuery stage.bitQuery

def widthFromNames : Query :=
  .addLengths (queryThrough nestedNameCountQuery nestedSource) logicalWidthQuery

def namedWidth (spectators : ℕ) (banks : NamedBanks) : ℕ :=
  (flatNames banks).dedup.length+spectators

theorem widthFromNames_eval (spectators : ℕ) (cuts : List (List ℕ)) (banks : NamedBanks)
    (known : cuts.flatten ⊆ flatNames banks) :
    widthFromNames.eval (namedChainInput spectators cuts banks) 0 = namedWidth spectators banks := by
  change nestedNameCountQuery.eval (nestedSource.output (namedChainInput spectators cuts banks)) 0 +
    logicalWidthQuery.eval (Input.ofList (putNat spectators++putList putBank (cuts::banks))) 0 = _
  rw [nestedSource_output,nestedNameCountQuery_eval,readFirstUnary]
  change (cuts.flatten++flatNames banks).dedup.length+spectators = _
  rw [List.Subset.dedup_append_right known]
  rfl

def bankCount : Query :=
  .arithAt .sub (queryThrough logicalWidthQuery nestedSource) oneValue

theorem bankCount_eval (spectators : ℕ) (cuts : List (List ℕ)) (banks : NamedBanks) :
    bankCount.eval (namedChainInput spectators cuts banks) 0 = banks.length := by
  change logicalWidthQuery.eval (nestedSource.output (namedChainInput spectators cuts banks)) 0 - 1 = _
  rw [nestedSource_output]
  change logicalWidthQuery.eval (Input.ofList (putNat (cuts::banks).length ++
    (cuts::banks).flatMap putBank)) 0 - 1 = _
  rw [readFirstUnary]
  rfl

def chosenBank (j : Fin 4) : Transducer := (selectRankedBank (j.val+1)).comp rankedSource

def chosenRankCut (j : Fin 4) : Transducer :=
  (selectRankedTerm j.val).comp ((selectRankedBank 0).comp rankedSource)

theorem chosenBank_output (spectators : ℕ) (cuts : List (List ℕ)) (banks : NamedBanks)
    (known : cuts.flatten ⊆ flatNames banks) (j : Fin 4) :
    (chosenBank j).output (namedChainInput spectators cuts banks) =
      Input.ofList (((rankedBanks (compactRanks banks) banks)[j.val]?.map putBank).getD []) := by
  rw [chosenBank,Transducer.comp_output,rankedSource_output spectators cuts banks known,
    selectRankedBank_output _ _ (by have h := j.isLt; omega)]
  rfl

theorem chosenRankCut_output (spectators : ℕ) (cuts : List (List ℕ)) (banks : NamedBanks)
    (known : cuts.flatten ⊆ flatNames banks) (j : Fin 4) :
    (chosenRankCut j).output (namedChainInput spectators cuts banks) =
      Input.ofList (((numberedCuts cuts banks)[j.val]?.map putTerm).getD []) := by
  rw [chosenRankCut,Transducer.comp_output,Transducer.comp_output,
    rankedSource_output spectators cuts banks known,selectRankedBank_output _ _ (by decide)]
  change (selectRankedTerm j.val).output (Input.ofList (putBank (numberedCuts cuts banks))) = _
  exact selectRankedTerm_output _ _ (by have hi := j.isLt; omega)

def frameStream (data : Transducer) : Transducer := (unaryStream data.lengthQuery).append data

theorem frameStream_output (data : Transducer) (input : Input) (bytes : List Bool)
    (h : data.output input = Input.ofList bytes) :
    (frameStream data).output input = Input.ofList (putFrame bytes) := by
  have count : data.lengthQuery.eval input 0 = bytes.length := congrArg Input.length h
  rw [frameStream,Transducer.append_output,unaryStream_output,count,h,Input.append_ofList]
  rfl

def pairedFrame (j : Fin 4) : Transducer :=
  let width := unaryStream widthFromNames
  let bank := width.append (chosenBank j)
  let cut := namedCutRowSerializer.comp (width.append (chosenRankCut j))
  (suffixSerializer optionalSuffixStart).comp
    ((unaryStream (chosenBank j).lengthQuery).append ((frameStream bank).append (frameStream cut)))

def pairFields (width : ℕ) (p : List (List ℕ) × List ℕ) : List (List Bool) :=
  [putNat width ++ putBank p.1, putList putGate (hadamardRow (cutMask width p.2))]

theorem pairedFrame_missing (spectators : ℕ) (cuts : List (List ℕ)) (banks : NamedBanks)
    (known : cuts.flatten ⊆ flatNames banks) (j : Fin 4)
    (absent : (rankedBanks (compactRanks banks) banks)[j.val]? = none) :
    (pairedFrame j).output (namedChainInput spectators cuts banks) = Input.ofList [] := by
  let input := namedChainInput spectators cuts banks
  let width := unaryStream widthFromNames
  let bank := width.append (chosenBank j)
  let cut := namedCutRowSerializer.comp (width.append (chosenRankCut j))
  let tail := ((frameStream bank).append (frameStream cut)).output input
  have mark : (chosenBank j).lengthQuery.eval input 0 = 0 := by
    exact congrArg Input.length ((chosenBank_output spectators cuts banks known j).trans (by rw [absent]))
  change (suffixSerializer optionalSuffixStart).output
    (((unaryStream (chosenBank j).lengthQuery).append ((frameStream bank).append (frameStream cut))).output input) = _
  rw [Transducer.append_output,unaryStream_output,mark]
  change (suffixSerializer optionalSuffixStart).output ((Input.ofList (putNat 0)).append tail) = _
  conv_lhs => rw [← Input.ofList_toList tail,Input.append_ofList,optionalSuffix_output]
  rfl

theorem pairedFrame_present (spectators : ℕ) (cuts : List (List ℕ)) (banks : NamedBanks)
    (known : cuts.flatten ⊆ flatNames banks) (j : Fin 4) (p : List (List ℕ) × List ℕ)
    (atBank : (rankedBanks (compactRanks banks) banks)[j.val]? = some p.1)
    (atCut : (numberedCuts cuts banks)[j.val]? = some p.2) :
    (pairedFrame j).output (namedChainInput spectators cuts banks) =
      Input.ofList ((pairFields (namedWidth spectators banks) p).flatMap putFrame) := by
  let input := namedChainInput spectators cuts banks
  let n := namedWidth spectators banks
  let width := unaryStream widthFromNames
  let bank := width.append (chosenBank j)
  let cut := namedCutRowSerializer.comp (width.append (chosenRankCut j))
  have b : (chosenBank j).output input = Input.ofList (putBank p.1) := by
    change (chosenBank j).output (namedChainInput spectators cuts banks) = _
    rw [chosenBank_output spectators cuts banks known j,atBank]
    rfl
  have c : (chosenRankCut j).output input = Input.ofList (putTerm p.2) := by
    change (chosenRankCut j).output (namedChainInput spectators cuts banks) = _
    rw [chosenRankCut_output spectators cuts banks known j,atCut]
    rfl
  have tag : (chosenBank j).lengthQuery.eval input 0 = (putBank p.1).length := congrArg Input.length b
  have nonzero : 0 < (putBank p.1).length := by simp [putBank,putList,putNat]
  have w : width.output input = Input.ofList (putNat n) := by
    have h := unaryStream_output widthFromNames input
    change (unaryStream widthFromNames).output (namedChainInput spectators cuts banks) = _
    simpa only [input,widthFromNames_eval spectators cuts banks known,n] using h
  have framedBank : bank.output input = Input.ofList (putNat n++putBank p.1) := by
    change (width.append (chosenBank j)).output input = _
    rw [Transducer.append_output,w,b,Input.append_ofList]
  have framedCut : cut.output input = Input.ofList (putList putGate (hadamardRow (cutMask n p.2))) := by
    change (namedCutRowSerializer.comp (width.append (chosenRankCut j))).output input = _
    rw [Transducer.comp_output,Transducer.append_output,w,c,Input.append_ofList]
    exact namedCutRowSerializer_output n p.2
  change (suffixSerializer optionalSuffixStart).output
    (((unaryStream (chosenBank j).lengthQuery).append ((frameStream bank).append (frameStream cut))).output input) = _
  rw [Transducer.append_output,unaryStream_output,tag,Transducer.append_output,
    frameStream_output _ _ _ framedBank,frameStream_output _ _ _ framedCut,
    Input.append_ofList,Input.append_ofList,optionalSuffix_output,ite_eq_left nonzero]
  simp only [pairFields,n,List.flatMap_cons,List.flatMap_nil,List.append_nil]

def pairedPayload : (k : ℕ) → k ≤ 4 → Transducer
  | 0, _ => emptyStream
  | k+1, bound => (pairedPayload k (by omega)).append (pairedFrame ⟨k,by omega⟩)

theorem pairedPayload_output (spectators : ℕ) (cuts : List (List ℕ)) (banks : NamedBanks)
    (known : cuts.flatten ⊆ flatNames banks) (matchCount : cuts.length = banks.length)
    (k : ℕ) (bound : k ≤ 4) :
    let pairs := (rankedBanks (compactRanks banks) banks).zip (numberedCuts cuts banks)
    (pairedPayload k bound).output (namedChainInput spectators cuts banks) =
      Input.ofList ((pairs.take k).flatMap (fun p => (pairFields (namedWidth spectators banks) p).flatMap putFrame)) := by
  let b := rankedBanks (compactRanks banks) banks
  let c := numberedCuts cuts banks
  let pairs := b.zip c
  let record p := (pairFields (namedWidth spectators banks) p).flatMap putFrame
  have eq : b.length = c.length := by simp [b,c,rankedBanks,numberedCuts,matchCount]
  have size : pairs.length = b.length := by simp [pairs,List.length_zip,eq]
  change (pairedPayload k bound).output (namedChainInput spectators cuts banks) =
    Input.ofList ((pairs.take k).flatMap record)
  induction k with
  | zero =>
    apply Input.eq_of_read (by rfl)
    intro pos
    change (emptyStream.output (namedChainInput spectators cuts banks)).read pos = (Input.ofList []).read pos
    have h : ¬ pos < (emptyStream.output (namedChainInput spectators cuts banks)).length := Nat.not_lt_zero _
    have h' : ¬ pos < (Input.ofList []).length := Nat.not_lt_zero _
    simp only [Input.read,dite_eq_right h,dite_eq_right h']
  | succ k ih =>
    let j : Fin 4 := ⟨k,by omega⟩
    change ((pairedPayload k (by omega)).append (pairedFrame j)).output _ = _
    rw [Transducer.append_output,ih]
    by_cases inRange : k < pairs.length
    · let p := pairs[k]
      have pick : pairs[k]? = some p := List.getElem?_eq_getElem inRange
      obtain ⟨first,last⟩ := List.getElem?_zip_eq_some.mp pick
      have emission := pairedFrame_present spectators cuts banks known j p first last
      change (pairedFrame j).output _ = Input.ofList (record p) at emission
      rw [emission,Input.append_ofList,List.take_succ_eq_append_getElem inRange,List.flatMap_append]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,p]
    · have missing : b[k]? = none := List.getElem?_eq_none (by omega)
      rw [pairedFrame_missing spectators cuts banks known j missing,Input.append_ofList,List.append_nil,
        List.take_of_length_le (by omega),List.take_of_length_le (by omega)]

def namedChainFrameSerializer : Transducer :=
  ((unaryStream widthFromNames).append (unaryStream (.addLengths bankCount bankCount))).append
    (pairedPayload 4 (by decide))

/-- The complete frame adapter starts with named cuts and named banks. -/
theorem namedChainFrameSerializer_output (spectators : ℕ) (cuts : List (List ℕ)) (banks : NamedBanks)
    (known : cuts.flatten ⊆ flatNames banks) (matchCount : cuts.length = banks.length)
    (bounded : banks.length ≤ 4) :
    let pairs := (rankedBanks (compactRanks banks) banks).zip (numberedCuts cuts banks)
    namedChainFrameSerializer.output (namedChainInput spectators cuts banks) =
      frameTape (namedWidth spectators banks) (pairs.flatMap (pairFields (namedWidth spectators banks))) := by
  let pairs := (rankedBanks (compactRanks banks) banks).zip (numberedCuts cuts banks)
  have size : pairs.length = banks.length := by simp [pairs,rankedBanks,numberedCuts,matchCount]
  change namedChainFrameSerializer.output (namedChainInput spectators cuts banks) =
    frameTape (namedWidth spectators banks) (pairs.flatMap (pairFields (namedWidth spectators banks)))
  rw [namedChainFrameSerializer,Transducer.append_output,Transducer.append_output,
    unaryStream_output,unaryStream_output,widthFromNames_eval spectators cuts banks known,
    pairedPayload_output spectators cuts banks known matchCount]
  have count (n : ℕ) (xs : List (List (List ℕ) × List ℕ)) :
      (xs.flatMap (pairFields n)).length = xs.length+xs.length := by
    induction xs with
    | nil => rfl
    | cons p xs ih => simp [pairFields,ih]; omega
  have takes : ((rankedBanks (compactRanks banks) banks).zip (numberedCuts cuts banks)).take 4 = pairs :=
    List.take_of_length_le (size.trans_le bounded)
  simp only [Query.eval,bankCount_eval,takes,Input.append_ofList,frameTape,putList,
    List.flatMap_assoc,count,size,List.append_assoc]

def namedChainSerializer : Transducer := terminalChainSerializer.comp namedChainFrameSerializer

theorem namedChainSerializer_workspace :
    ∃ C : ℕ, ∀ size, namedChainSerializer.workspaceBits size ≤ C*Nat.clog 2 (size+2) :=
  ⟨_,namedChainSerializer.workspaceBits_le⟩

end DepthReduction.Uniform.TerminalNamedCut

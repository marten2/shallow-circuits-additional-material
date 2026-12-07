module

public import DepthReduction.Uniform.TerminalOrdinaryRetirementBanks

/-! # Place combined and retirement banks in their output rounds

A merged bank contains the current combined polynomial and the
previous pair's retirement polynomial. The edge banks have just
one of those two contributions, even when the pair count is zero.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Circuit CircuitCode Manuscript Merge TerminalNameFlatten TerminalSeedSerialize TerminalSerializedChain
  TerminalOrdinaryElimination ShorProductCoefficientStream ShorProductExtensionPacking ShorProductCandidateTape ShorWideStream

def indexedConditional (k : ℕ) (flag : Query) (yes no : Transducer) : Transducer :=
  let width := chooseQuery flag yes.lengthQuery no.lengthQuery
  let req := packedRequest k width.outputDegree
  let offset := packedOffset k width.outputDegree
  let choose := Query.reindex flag req
  let branch (m : Transducer) := Query.reindex m.bitQuery (packAddress m.lengthQuery.outputDegree req offset)
  ⟨width, .arithAt .add (.arithAt .mul choose (branch yes))
    (.arithAt .mul (.arithAt .sub (smallQuery 1) choose) (branch no))⟩

private theorem indexedConditional_output (k : ℕ) (flag : Query) (yes no : Transducer)
    (t : Input) (r : ℕ) (hr : r < (t.length+2)^k) (select : Bool)
    (flagValue : flag.eval t r = select.toNat) :
    indexedOutput k (indexedConditional k flag yes no) t r =
      if select then indexedOutput k yes t r else indexedOutput k no t r := by
  let width := chooseQuery flag yes.lengthQuery no.lengthQuery
  let a := indexedOutput k (indexedConditional k flag yes no) t r
  let y := indexedOutput k yes t r
  let n := indexedOutput k no t r
  let out := if select then y else n
  have len : a.length = width.eval t r := by
    change width.eval t (r%(t.length+2)^k) = width.eval t r
    rw [Nat.mod_eq_of_lt hr]
  have olen : out.length = width.eval t r := by
    have yL : y.length = yes.lengthQuery.eval t r := by
      change yes.lengthQuery.eval t (r%(t.length+2)^k) = _
      rw [Nat.mod_eq_of_lt hr]
    have nL : n.length = no.lengthQuery.eval t r := by
      change no.lengthQuery.eval t (r%(t.length+2)^k) = _
      rw [Nat.mod_eq_of_lt hr]
    have flagSmall : flag.eval t r ≤ 1 := flagValue ▸ Bool.toNat_le _
    dsimp only [width]
    rw [chooseQuery_eval _ _ _ _ _ flagSmall,flagValue]
    cases select <;> simp [out,yL,nL]
  apply Input.eq_of_read (len.trans olen.symm)
  intro i
  by_cases h : i < width.eval t r
  · have ai : i < a.length := by rwa [len]
    have fit : i < (t.length+2)^width.outputDegree := h.trans (width.eval_lt t r)
    let d := width.outputDegree
    let j := addressOf t d r i
    let req := packedRequest k d
    let loc := packedOffset k d
    let addr (m : Transducer) := packAddress m.lengthQuery.outputDegree req loc
    obtain ⟨rq,off⟩ := packedSplit_eval k d t r i hr fit
    have addrEq (m : Transducer) : (addr m).eval t j =
        Query.requestAddress k m.lengthQuery.outputDegree t.length r i := by
      change (packAddress m.lengthQuery.outputDegree req loc).eval t j = _
      rw [packAddress_eval,rq,off]
      simp only [Query.requestAddress,addressOf,Nat.mod_eq_of_lt hr]
    rw [Input.read,dite_eq_left ai]
    change ((flag.eval t (req.eval t (Query.requestAddress k d t.length r i)) *
      yes.bitQuery.eval t ((addr yes).eval t (Query.requestAddress k d t.length r i))) +
      (((smallQuery 1).eval t (Query.requestAddress k d t.length r i) -
        flag.eval t (req.eval t (Query.requestAddress k d t.length r i))) *
        no.bitQuery.eval t ((addr no).eval t (Query.requestAddress k d t.length r i)))).testBit 0 = _
    rw [show Query.requestAddress k d t.length r i = j by
      simp only [Query.requestAddress,addressOf,j,Nat.mod_eq_of_lt hr],
      rq,addrEq,addrEq,smallQuery_eval,flagValue]
    cases select
    · simp only [Bool.toNat_false,Nat.zero_mul,Nat.sub_zero,Nat.one_mul,Nat.zero_add]
      change _ = n.read i
      have inside : i < n.length := olen.symm ▸ h
      rw [Input.read,dite_eq_left inside]
      rfl
    · simp only [Bool.toNat_true,Nat.one_mul,Nat.sub_self,Nat.zero_mul,Nat.add_zero]
      change _ = y.read i
      have inside : i < y.length := olen.symm ▸ h
      rw [Input.read,dite_eq_left inside]
      rfl
  · rw [Input.read,dite_eq_right (by rwa [len]),Input.read,dite_eq_right (by rwa [olen])]

def mergedCount (pairs : Query) : Query := .arithAt .add (.reindex pairs (smallQuery 0)) (smallQuery 1)

def mergedBankRow (k : ℕ) (pairs : Query) (combined retirement : Transducer) : Transducer :=
  let i := positionQuery k
  let blank := indexedUnaryValue k (smallQuery 0)
  let before := lessQuery i (.reindex pairs (smallQuery 0))
  let after := lessQuery (smallQuery 0) i
  indexedTermAppend k (indexedConditional k before combined blank)
    (indexedConditional k after (reindexTape k retirement (priorBoundary i)) blank)

def mergedBankTape (pairs : Query) (combined retirement : Transducer) : Transducer :=
  let count := mergedCount pairs
  indexedRecordList count (mergedBankRow count.outputDegree pairs combined retirement)

def priorPair {N : ℕ} (j : Fin (N+1)) (positive : j.val ≠ 0) : Fin N :=
  ⟨j.val-1, by have := j.isLt; omega⟩

def placedMergedBanks {α : Type} (N : ℕ)
    (combined retirement : Fin N → List (List α)) : List (List (List α)) :=
  (List.finRange (N+1)).map (fun i =>
    (if h : i.val < N then combined ⟨i.val,h⟩ else []) ++
      (if h : i.val = 0 then [] else retirement (priorPair i h)))

theorem mergedBankTape_output (pairs : Query) (comb retire : Transducer) (t : Input) (N : ℕ)
    (count : pairs.eval t 0 = N) (combined retirement : Fin N → List (List ℕ))
    (combExact : ∀ J : Fin N, indexedOutput (mergedCount pairs).outputDegree comb t J.val =
      Input.ofList (putBank (combined J)))
    (retExact : ∀ J : Fin N, indexedOutput (mergedCount pairs).outputDegree retire t J.val =
      Input.ofList (putBank (retirement J))) :
    (mergedBankTape pairs comb retire).output t = nestedNameTape (placedMergedBanks N combined retirement) := by
  let m := mergedCount pairs
  let k := m.outputDegree
  let i := positionQuery k
  let blank := indexedUnaryValue k (smallQuery 0)
  have mval : m.eval t 0 = N+1 := by
    change pairs.eval t ((smallQuery 0).eval t 0)+(smallQuery 1).eval t 0 = _
    rw [smallQuery_eval,smallQuery_eval,count]
  have access (j : Fin (N+1)) : j.val < (t.length+2)^k := j.isLt.trans (mval ▸ m.eval_lt t 0)
  have row (j : Fin (N+1)) :
      indexedOutput k (mergedBankRow k pairs comb retire) t j.val =
        Input.ofList (putBank ((if h : j.val < N then combined ⟨j.val,h⟩ else []) ++
          (if h : j.val = 0 then [] else retirement (priorPair j h)))) := by
    have fit := access j
    have header : indexedOutput k blank t j.val = Input.ofList (putBank []) := by
      dsimp only [blank]
      rw [indexedUnaryValue_output _ _ _ _ fit,smallQuery_eval]
      rfl
    have leftFlag : (lessQuery i (.reindex pairs (smallQuery 0))).eval t j.val = (decide (j.val < N)).toNat := by
      rw [lessQuery_eval]
      change (decide (i.eval t j.val < pairs.eval t ((smallQuery 0).eval t j.val))).toNat = _
      rw [positionQuery_eval _ _ _ fit,smallQuery_eval,count]
    have rightFlag : (lessQuery (smallQuery 0) i).eval t j.val = (decide (0 < j.val)).toNat := by
      rw [lessQuery_eval,smallQuery_eval,positionQuery_eval _ _ _ fit]
    have left : indexedOutput k (indexedConditional k (lessQuery i (.reindex pairs (smallQuery 0))) comb blank)
        t j.val = Input.ofList (putBank (if h : j.val < N then combined ⟨j.val,h⟩ else [])) := by
      rw [indexedConditional_output _ _ _ _ _ _ fit _ leftFlag]
      by_cases inComb : j.val < N
      · rw [ite_eq_left (decide_eq_true inComb),dite_eq_left inComb]
        exact combExact ⟨j.val,inComb⟩
      · rw [ite_eq_right (by simpa only [decide_eq_true_eq] using inComb),dite_eq_right inComb,header]
    have right : indexedOutput k (indexedConditional k (lessQuery (smallQuery 0) i)
        (reindexTape k retire (priorBoundary i)) blank) t j.val =
        Input.ofList (putBank (if h : j.val = 0 then [] else retirement (priorPair j h))) := by
      rw [indexedConditional_output _ _ _ _ _ _ fit _ rightFlag]
      by_cases zero : j.val = 0
      · have notLive : decide (0 < j.val) ≠ true := by simp [zero]
        rw [ite_eq_right notLive,dite_eq_left zero,header]
      · have live : 0 < j.val := by omega
        rw [ite_eq_left (decide_eq_true live),dite_eq_right zero]
        have pred : (priorBoundary i).eval t j.val = j.val-1 := by
          change i.eval t j.val - (smallQuery 1).eval t j.val = _
          rw [positionQuery_eval _ _ _ fit,smallQuery_eval]
        rw [reindexTape_output k k _ _ _ _ _ fit (by omega) pred]
        exact retExact (priorPair j zero)
    exact indexedBankAppend_output k _ _ _ _ fit _ _ left right
  rw [mergedBankTape,indexedRecordList_output,mval]
  simp only [nestedNameTape,putList,placedMergedBanks,List.length_map,List.length_finRange,List.flatMap_map]
  apply congrArg (fun xs => Input.ofList (putNat (N+1)++xs))
  suffices (List.range (N+1)).map (fun j => (indexedOutput k (mergedBankRow k pairs comb retire) t j).toList) =
      (List.finRange (N+1)).map (fun j =>
        putBank ((if h : j.val < N then combined ⟨j.val,h⟩ else []) ++
          (if h : j.val = 0 then [] else retirement (priorPair j h)))) by
    exact congrArg List.flatten this
  apply List.ext_getElem (by simp)
  intro j hj _
  have admitted : j < N+1 := by simpa only [List.length_map,List.length_range] using hj
  simp only [List.getElem_map,List.getElem_range,List.getElem_finRange]
  rw [row ⟨j,admitted⟩,Input.toList_ofList]
  rfl

theorem placedMergedBanks_perm (c : ActiveChain)
    (combined retirement : Fin (nPairs c) → Poly (Sym c))
    (combPerm : ∀ j, (combined j).Perm (dCombSym c j))
    (retPerm : ∀ j, (retirement j).Perm (retWriter c j)) :
    List.Forall₂ List.Perm (placedMergedBanks (nPairs c) combined retirement) (symBanks c) := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp [placedMergedBanks,symBanks_length],?_⟩
  intro i left right
  have within : i < nPairs c+1 := by
    simpa only [symBanks_length] using right
  simp only [List.get_eq_getElem,placedMergedBanks,List.getElem_map,List.getElem_finRange]
  change ((if h : i < nPairs c then combined ⟨i,h⟩ else []) ++
    (if h : i = 0 then [] else retirement (priorPair ⟨i,within⟩ h))).Perm (symBanks c)[i]
  by_cases comb : i < nPairs c
  · have canonical : (symBanks c)[i] = symBank c ⟨i,comb⟩ := by
      have h := symBanks_getElem_lt c comb
      rwa [List.getElem?_eq_getElem right,Option.some.injEq] at h
    rw [canonical,symBank]
    have first : (if h : i < nPairs c then combined ⟨i,h⟩ else []).Perm (dCombSym c ⟨i,comb⟩) := by
      rw [dite_eq_left comb]
      exact combPerm ⟨i,comb⟩
    apply List.Perm.append first
    by_cases zero : i = 0
    · simp [zero]
    · exact (by simpa only [zero,dite_false,priorPair] using retPerm (priorPair ⟨i,within⟩ zero))
  · have last : i = nPairs c := by omega
    have canonical : (symBanks c)[i] = symLast c := by
      have h : (symBanks c)[i]? = some (symLast c) := by rw [last,symBanks_getElem_last]
      rwa [List.getElem?_eq_getElem right,Option.some.injEq] at h
    rw [canonical,dite_eq_right comb,List.nil_append]
    by_cases zero : i = 0
    · have nzero : nPairs c = 0 := last.symm.trans zero
      simp [symLast,zero,nzero]
    · have npos : 0 < nPairs c := by omega
      rw [dite_eq_right zero,symLast,dite_eq_left npos]
      have posEq : priorPair (N := nPairs c) ⟨i,within⟩ zero = ⟨nPairs c-1,by omega⟩ :=
        Fin.ext (congrArg (·-1) last)
      rw [posEq]
      exact retPerm ⟨nPairs c-1,by omega⟩

theorem placedMergedBanks_map {α β : Type} (N : ℕ)
    (combined retirement : Fin N → List (List α)) (name : α → β) :
    (placedMergedBanks N combined retirement).map (List.map (List.map name)) =
      placedMergedBanks N (fun J => (combined J).map (List.map name))
        (fun J => (retirement J).map (List.map name)) := by
  simp only [placedMergedBanks,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro j _
  simp only [List.map_append]
  congr 1 <;> split <;> rfl

theorem mergedBankTape_names (pairs : Query) (comb retire : Transducer) (t : Input)
    (c : ActiveChain) (count : pairs.eval t 0 = nPairs c)
    (combined retirement : Fin (nPairs c) → Poly (Sym c)) (name : Sym c → ℕ)
    (combExact : ∀ J, indexedOutput (mergedCount pairs).outputDegree comb t J.val =
      Input.ofList (putBank ((combined J).map (List.map name))))
    (retExact : ∀ J, indexedOutput (mergedCount pairs).outputDegree retire t J.val =
      Input.ofList (putBank ((retirement J).map (List.map name))))
    (combPerm : ∀ j, (combined j).Perm (dCombSym c j))
    (retPerm : ∀ j, (retirement j).Perm (retWriter c j)) :
    ∃ banks : List (Poly (Sym c)), List.Forall₂ List.Perm banks (symBanks c) ∧
      (mergedBankTape pairs comb retire).output t = nestedNameTape (banks.map (List.map (List.map name))) := by
  refine ⟨_,placedMergedBanks_perm c combined retirement combPerm retPerm,?_⟩
  rw [placedMergedBanks_map]
  exact mergedBankTape_output pairs comb retire t (nPairs c) count _ _ combExact retExact

end DepthReduction.Uniform.TerminalMergeSchedule

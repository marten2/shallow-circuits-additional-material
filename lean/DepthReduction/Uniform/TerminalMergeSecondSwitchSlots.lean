module

public import DepthReduction.Uniform.TerminalMergeSecondSwitchRouting
public import DepthReduction.Uniform.TerminalMergeSecondModulus

/-! # Decode and route every literal slot of an emitted inner factor -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeBanks TerminalMergeReceiver
  TerminalSeedSerialize PairingQueries

private theorem tagChoice_eval (tag : ℕ) (key yes no : Query) (t : Input) (i : ℕ) :
    (chooseQuery (eqQuery key (smallQuery tag)) yes no).eval t i =
      if key.eval t i = tag then yes.eval t i else no.eval t i := by
  have test : (eqQuery key (smallQuery tag)).eval t i = (decide (key.eval t i = tag)).toNat := by
    rw [eqQuery_eval,smallQuery_eval]
  rw [chooseQuery_eval _ _ _ _ _ (test ▸ Bool.toNat_le _),test]
  by_cases h : key.eval t i = tag <;> simp [h]

def decodedHost (pair right : Query) : Query :=
  pairQuery (smallQuery 1) (pairQuery (.arithAt .add (.arithAt .mul (smallQuery 2) pair) (smallQuery 1)) right)

def decodedEdge (pair left right : Query) : Query :=
  let even := Query.arithAt .mul (smallQuery 2) pair
  let odd := Query.arithAt .add even (smallQuery 1)
  pairQuery (smallQuery 0) (pairQuery (pairQuery even left) (pairQuery odd right))

theorem decodedHost_eval (c : ActiveChain) (old : c.Register → ℕ) (J : Fin (nPairs c))
    (m : (pairData c J).T2) (pair right : Query) (t : Input) (i : ℕ)
    (jVal : pair.eval t i = J.val) (mVal : right.eval t i = m.val.val) :
    (decodedHost pair right).eval t i = receiverName old (.host (mono2 c J m)) := by
  simp only [decodedHost,pairQuery_eval,Query.eval,Arith.eval,smallQuery_eval,jVal,mVal,receiverName,monoName,mono2]

theorem decodedEdge_eval (c : ActiveChain) (old : c.Register → ℕ) (J : Fin (nPairs c))
    (a : (pairData c J).T1) (m : (pairData c J).T2) (pair left right : Query) (t : Input) (i : ℕ)
    (jVal : pair.eval t i = J.val) (aVal : left.eval t i = a.val.val) (mVal : right.eval t i = m.val.val) :
    (decodedEdge pair left right).eval t i = receiverName old (.edge (mono1 c J a) (mono2 c J m)) := by
  simp only [decodedEdge,pairQuery_eval,Query.eval,Arith.eval,smallQuery_eval,jVal,aVal,mVal,receiverName,monoName,mono1,mono2]

def factorOuter1Query (bound degree : ℕ) (pair right mono subset u : Query) (getFirst : Bool) : Query :=
  let modulus := modulusQuery bound (arityQuery degree pair mono)
  let coord := if getFirst then u else bEndpointQuery modulus u
  switchOuter1Query pair (decodedEdge pair mono right) mono subset coord

def factorEdgeSlotQuery (degree : ℕ) (pair right mono subset u v literal slot : Query) : Query :=
  let receiver := decodedEdge pair mono right
  let label := mergeLiteralQuery degree pair mono literal
  chooseQuery (eqQuery slot (smallQuery 0)) (switchOuter1Query pair receiver mono subset u)
    (chooseQuery (eqQuery slot (smallQuery 1)) (switchOuter1Query pair receiver mono subset v)
      (switchLabelQuery pair receiver label))

/-- Decode the chosen descriptor to the requested literal. Pair records
compute their B-partner from the actual left monomial arity. Edge records
look up their label through the original literal position. Native beta
uses the previous pair's work wire whenever the cut is two-sided. -/
@[no_expose] def switchLiteralQuery (bound degree : ℕ) (pair right factor slot : Query) : Query :=
  let tag := firstAt factor
  let key := secondAt factor
  let mono := firstAt key
  let tail := secondAt key
  let subset := firstAt tail
  let rest := secondAt tail
  let partner := secondAt rest
  chooseQuery (eqQuery tag (smallQuery 0)) (dataPositionQuery pair key)
    (chooseQuery (eqQuery tag (smallQuery 1)) (prePositionQuery pair (decodedHost pair right) key)
      (chooseQuery (eqQuery tag (smallQuery 2)) (portPositionQuery pair key)
        (chooseQuery (eqQuery tag (smallQuery 3))
          (chooseQuery (eqQuery slot (smallQuery 0))
            (factorOuter1Query bound degree pair right mono subset rest true)
            (factorOuter1Query bound degree pair right mono subset rest false))
          (factorEdgeSlotQuery degree pair right mono subset (firstAt rest) (firstAt partner)
            (secondAt partner) slot))))

private theorem factorOuter1Query_eval (bound degree : ℕ) (getFirst : Bool)
    (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (a : (pairData c J).T1) (m : (pairData c J).T2)
    (S : CatalystSplitting.Subsets ((pairData c J).k1 a))
    (u : ZMod (2^((pairData c J).k1 a))) (t : Input) (i : ℕ)
    (pair right mono subset uq : Query) (raw : t = mergeTape cuts (encodedBanks c name))
    (room : i < (t.length+2)^degree) (arity : (pairData c J).k1 a ≤ bound)
    (jVal : pair.eval t i = J.val) (mVal : right.eval t i = m.val.val)
    (aVal : mono.eval t i = a.val.val) (sVal : subset.eval t i = subsetName S) (uVal : uq.eval t i = u.val) :
    (factorOuter1Query bound degree pair right mono subset uq getFirst).eval t i =
      factorSymbolicName (fun b : c.Register => name b.val) (recvOr c J (.edge (mono1 c J a) (mono2 c J m))
        ((pairData c J).k1coord a S (if getFirst then u else ((pairData c J).catK1 a S).B u))) := by
  let mod := modulusQuery bound (arityQuery degree pair mono)
  have d := arityQuery_firstSource degree pair mono c name cuts hd hro J a t i raw room jVal aVal
  have n : mod.eval t i = 2^((pairData c J).k1 a) := by
    rw [show mod = modulusQuery bound (arityQuery degree pair mono) from rfl,
      modulusQuery_eval _ _ _ _ (d.symm ▸ arity),d]
  let receiver := decodedEdge pair mono right
  have rVal := decodedEdge_eval c (fun b : c.Register => name b.val) J a m pair mono right t i jVal aVal mVal
  cases getFirst
  · have vVal : (bEndpointQuery mod uq).eval t i = (((pairData c J).catK1 a S).B u).val := by
      rw [bEndpointQuery_eval,n,uVal,catalystB_val]
    exact switchOuter1Query_eval c (fun b => name b.val) J a S _ _ pair receiver mono subset
      (bEndpointQuery mod uq) t i jVal rVal aVal sVal vVal
  · exact switchOuter1Query_eval c (fun b => name b.val) J a S u _ pair receiver mono subset
      uq t i jVal rVal aVal sVal uVal

private theorem factorEdgeSlotQuery_eval (degree : ℕ)
    (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (hd : IsHD c) (hro : NoReadOnly c) (J : Fin (nPairs c)) (a : (pairData c J).T1) (m : (pairData c J).T2)
    (S : CatalystSplitting.Subsets ((pairData c J).k1 a))
    (u v : ZMod (2^((pairData c J).k1 a))) (p : Fin ((pairData c J).k1 a))
    (whereIn : Fin 3) (t : Input) (i : ℕ) (pair right mono subset uq vq literal slot : Query)
    (raw : t = mergeTape cuts (encodedBanks c name)) (room : i < (t.length+2)^degree)
    (jVal : pair.eval t i = J.val) (mVal : right.eval t i = m.val.val)
    (aVal : mono.eval t i = a.val.val) (sVal : subset.eval t i = subsetName S)
    (uVal : uq.eval t i = u.val) (vVal : vq.eval t i = v.val) (pVal : literal.eval t i = p.val)
    (idxVal : slot.eval t i = whereIn.val) :
    (factorEdgeSlotQuery degree pair right mono subset uq vq literal slot).eval t i =
      factorSymbolicName (fun b : c.Register => name b.val) (recvOr c J (.edge (mono1 c J a) (mono2 c J m))
        (((Lit.edge a S u v p).slots whereIn).wire)) := by
  let receiver := decodedEdge pair mono right
  have rVal := decodedEdge_eval c (fun b : c.Register => name b.val) J a m pair mono right t i jVal aVal mVal
  have label := mergeLiteralQuery_firstSource_eval degree pair mono literal
    c name cuts hd hro J a p t i raw room jVal aVal pVal
  fin_cases whereIn
  · simp only [factorEdgeSlotQuery,tagChoice_eval,idxVal]
    change (switchOuter1Query pair receiver mono subset uq).eval t i = _
    exact switchOuter1Query_eval c (fun b => name b.val) J a S u _ pair receiver mono subset uq t i
      jVal rVal aVal sVal uVal
  · simp only [factorEdgeSlotQuery,tagChoice_eval,idxVal]
    change (switchOuter1Query pair receiver mono subset vq).eval t i = _
    exact switchOuter1Query_eval c (fun b => name b.val) J a S v _ pair receiver mono subset vq t i
      jVal rVal aVal sVal vVal
  · simp only [factorEdgeSlotQuery,tagChoice_eval,idxVal]
    change (switchLabelQuery pair receiver (mergeLiteralQuery degree pair mono literal)).eval t i = _
    exact switchLabelQuery_eval c name cuts table J a p _ pair receiver _ t i raw jVal rVal label

theorem switchLiteralQuery_eval (bound degree : ℕ) (pair right factor slot : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (f : Lit (pairData c J)) (p : Fin f.t)
    (t : Input) (i : ℕ) (raw : t = mergeTape cuts (encodedBanks c name)) (room : i < (t.length+2)^degree)
    (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (jVal : pair.eval t i = J.val) (mVal : right.eval t i = m.val.val)
    (fVal : factor.eval t i = factorName (fun a : ActiveY c J => name a.val.val) f)
    (pVal : slot.eval t i = p.val) :
    (switchLiteralQuery bound degree pair right factor slot).eval t i =
      factorSymbolicName (fun a : c.Register => name a.val) (recvOr c J (factorReceiver c J m f) (f.slots p).wire) := by
  let tag := firstAt factor
  let key := secondAt factor
  let mono := firstAt key
  let tail := secondAt key
  let subset := firstAt tail
  let rest := secondAt tail
  let pr := secondAt rest
  have host := decodedHost_eval c (fun a : c.Register => name a.val) J m pair right t i jVal mVal
  unfold switchLiteralQuery
  cases f with
  | beta1 a =>
    have htag : tag.eval t i = 0 := by simp [tag,firstAt_eval,fVal,factorName]
    have wVal : key.eval t i = name a.val.val := by simp [key,secondAt_eval,fVal,factorName]
    simp only [tagChoice_eval,← show tag = firstAt factor from rfl,htag,ite_true]
    rw [show ((Lit.beta1 a).slots p).wire = .data a from rfl,recvOr_data_eq]
    exact dataPositionQuery_eval c name inj cuts table J a pair key t i raw jVal wVal
  | erase a =>
    have htag : tag.eval t i = 1 := by simp [tag,firstAt_eval,fVal,factorName]
    have wVal : key.eval t i = name a.val.val.val := by simp [key,secondAt_eval,fVal,factorName]
    simp only [tagChoice_eval,← show tag = firstAt factor from rfl,htag,Nat.one_ne_zero,ite_false,ite_true]
    exact prePositionQuery_eval c (fun b => name b.val) J a _ pair (decodedHost pair right) key t i jVal host wVal
  | alpha2 a =>
    have htag : tag.eval t i = 2 := by simp [tag,firstAt_eval,fVal,factorName]
    have wVal : key.eval t i = name a.val.val := by simp [key,secondAt_eval,fVal,factorName]
    simp only [tagChoice_eval,← show tag = firstAt factor from rfl,htag,show (2:ℕ) ≠ 0 by decide,
      show (2:ℕ) ≠ 1 by decide,ite_false,ite_true]
    exact portPositionQuery_eval c (fun b => name b.val) J a _ pair key t i jVal wVal
  | pair a S u =>
    have htag : tag.eval t i = 3 := by simp [tag,firstAt_eval,fVal,factorName]
    have aVal : mono.eval t i = a.val.val := by simp [mono,key,firstAt_eval,secondAt_eval,fVal,factorName]
    have sVal : subset.eval t i = subsetName S := by simp [subset,tail,key,firstAt_eval,secondAt_eval,fVal,factorName]
    have uVal : rest.eval t i = u.val := by simp [rest,tail,key,secondAt_eval,fVal,factorName]
    simp only [tagChoice_eval,← show tag = firstAt factor from rfl,htag,show (3:ℕ) ≠ 0 by decide,
      show (3:ℕ) ≠ 1 by decide,show (3:ℕ) ≠ 2 by decide,ite_false,ite_true]
    change Fin 2 at p
    fin_cases p
    · simp only [pVal]
      change (factorOuter1Query bound degree pair right mono subset rest true).eval t i = _
      exact factorOuter1Query_eval bound degree true c name cuts hd hro J a m S u t i
        pair right mono subset rest raw room (leftArity a) jVal mVal aVal sVal uVal
    · simp only [pVal]
      change (factorOuter1Query bound degree pair right mono subset rest false).eval t i = _
      exact factorOuter1Query_eval bound degree false c name cuts hd hro J a m S u t i
        pair right mono subset rest raw room (leftArity a) jVal mVal aVal sVal uVal
  | edge a S u v q =>
    have htag : tag.eval t i = 4 := by simp [tag,firstAt_eval,fVal,factorName]
    have aVal : mono.eval t i = a.val.val := by simp [mono,key,firstAt_eval,secondAt_eval,fVal,factorName]
    have sVal : subset.eval t i = subsetName S := by simp [subset,tail,key,firstAt_eval,secondAt_eval,fVal,factorName]
    have uVal : (firstAt rest).eval t i = u.val := by simp [rest,tail,key,firstAt_eval,secondAt_eval,fVal,factorName]
    have vVal : (firstAt pr).eval t i = v.val := by simp [pr,rest,tail,key,firstAt_eval,secondAt_eval,fVal,factorName]
    have qVal : (secondAt pr).eval t i = q.val := by simp [pr,rest,tail,key,secondAt_eval,fVal,factorName]
    simp only [tagChoice_eval,← show tag = firstAt factor from rfl,htag,show (4:ℕ) ≠ 0 by decide,
      show (4:ℕ) ≠ 1 by decide,show (4:ℕ) ≠ 2 by decide,show (4:ℕ) ≠ 3 by decide,ite_false]
    exact factorEdgeSlotQuery_eval degree c name cuts table hd hro J a m S u v q p t i
      pair right mono subset (firstAt rest) (firstAt pr) (secondAt pr) slot raw room jVal mVal aVal sVal uVal vVal qVal pVal

end DepthReduction.Uniform.TerminalMergeSchedule

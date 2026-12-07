module

public import DepthReduction.Uniform.TerminalMergeCombinedEdgeM2Bank
public import DepthReduction.Uniform.TerminalMergeCombinedRoutes

/-! # Source label rows including the nonlinear incoming frame -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeReceiver TerminalMergeBanks
  TerminalSeedSerialize TerminalSerializedChain TerminalNameFlatten ShorProductExtensionPacking
  ShorProductCoefficientStream TerminalOrdinaryElimination

noncomputable section

open scoped Classical

def labelMonoNameQuery (pair mono : Query) : Query :=
  pairQuery (.arithAt .mul (smallQuery 2) pair) mono

theorem labelMonoNameQuery_eval (pair mono : Query) (c : ActiveChain) (J : Fin (nPairs c))
    (m : (pairData c J).T1) (t : Input) (i : ℕ)
    (jVal : pair.eval t i = J.val) (mVal : mono.eval t i = m.val.val) :
    (labelMonoNameQuery pair mono).eval t i = monoName (mono1 c J m) := by
  simp [labelMonoNameQuery,pairQuery_eval,Query.eval,Arith.eval,smallQuery_eval,jVal,mVal,monoName,mono1]

private def labelEmpty (k : ℕ) : Transducer := indexedUnaryValue k (smallQuery 0)

private theorem labelEmpty_output (k : ℕ) (t : Input) (i : ℕ) (fit : i < (t.length+2)^k) :
    indexedOutput k (labelEmpty k) t i = Input.ofList (putBank []) := by
  rw [labelEmpty,indexedUnaryValue_output _ _ _ _ fit,smallQuery_eval]
  rfl

private def labelOldBank (k : ℕ) (target : Query) : Transducer :=
  labelSingletonBank k (pairQuery (smallQuery 0) target)

private def labelPrev (pair : Query) : Query := .arithAt .sub pair (smallQuery 1)

@[no_expose] def labelV0Tape (bound k : ℕ) (pair target : Query) (source : Option Query) : Transducer :=
  let port := labelSingletonBank k (labelPortQuery pair target)
  let old := labelOldBank k target
  let tail := labelM2Tape bound k (labelPrev pair) target source
  let on := labelCrossQuery pair target
  indexedTermAppend k port (indexedVariableChoice k on (indexedTermAppend k old tail) (labelEmpty k))

theorem labelV0Tape_output (bound k : ℕ) (pair target : Query) (source : Option Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (leftArity : ∀ (K : Fin (nPairs c)) (a : (pairData c K).T1), (pairData c K).k1 a ≤ bound)
    (rightArity : ∀ (K : Fin (nPairs c)) (m : (pairData c K).T2), (pairData c K).k2 m ≤ bound)
    (J : Fin (nPairs c)) (a : ActiveY c J) (ctx : LabelCtx) (t : Input) (i : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (fit : i < (t.length+2)^k)
    (jVal : pair.eval t i = J.val) (aVal : target.eval t i = name a.val.val)
    (ctxVal : labelContextMatch source ctx t i) :
    ∃ rows : Poly (Sym c), rows.Perm (v0Sym c J a ctx) ∧
      indexedOutput k (labelV0Tape bound k pair target source) t i =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a : c.Register => name a.val))))) := by
  let names := factorSymbolicName (fun a : c.Register => name a.val)
  let port := pairPos c J (.port a)
  have portName : (labelPortQuery pair target).eval t i = names port := by
    change (labelPortQuery pair target).eval t i = factorSymbolicName (fun a : c.Register => name a.val) port
    rw [factorSymbolicName_eq_of_not_inner _ _ (show innerNamedWire port = false from rfl)]
    exact labelPortQuery_eval c (fun a : c.Register => name a.val) J a pair target t i jVal aVal
  have portOut : indexedOutput k (labelSingletonBank k (labelPortQuery pair target)) t i =
      Input.ofList (putBank [[names port]]) := by
    rw [labelSingletonBank_output _ _ _ _ fit,portName]
  have cross := labelCrossQuery_eval c name inj cuts table J a.val pair target t i raw jVal aVal
  by_cases live : isTwoSided c J a.val.val = true
  · rcases J with ⟨_ | n,hJ⟩
    · simp [isTwoSided] at live
    let J : Fin (nPairs c) := ⟨n+1,hJ⟩
    let K : Fin (nPairs c) := ⟨n,by omega⟩
    let b := prevY a live
    have bVal : target.eval t i = name b.val.val := aVal
    have prevVal : (labelPrev pair).eval t i = K.val := by
      simp [labelPrev,Query.eval,Arith.eval,smallQuery_eval,jVal,K]
    obtain ⟨bs,perm,tail⟩ := labelM2Tape_output bound k (labelPrev pair) target source c name inj cuts table hd hro K b ctx
      t i raw fit (leftArity K) (rightArity K) prevVal bVal ctxVal
    have beta : indexedOutput k (labelOldBank k target) t i = Input.ofList (putBank [[names (.old a.val)]]) := by
      rw [labelOldBank,labelSingletonBank_output _ _ _ _ fit,pairQuery_eval,smallQuery_eval,aVal]
      rfl
    have rest := indexedBankAppend_output k _ _ t i fit _ _ beta tail
    have on : (labelCrossQuery pair target).eval t i = true.toNat := by rw [cross,live]
    have restOut : indexedOutput k (indexedVariableChoice k (labelCrossQuery pair target)
        (indexedTermAppend k (labelOldBank k target) (labelM2Tape bound k (labelPrev pair) target source))
        (labelEmpty k)) t i = Input.ofList (putBank ([[names (.old a.val)]] ++ bs.map (List.map names))) := by
      rw [indexedVariableChoice_output _ _ _ _ _ _ fit true on,ite_eq_left rfl]
      exact rest
    refine ⟨[port] :: [Sym.old a.val] :: bs,?_,
      indexedBankAppend_output k _ _ t i fit _ _ portOut restOut⟩
    have v := v0Sym_affine c hd J a ctx
    rw [v]
    have tailEq : labelNonlinear c J J.isLt a ctx = m2AtR c K (ctxRecv c K b.val ctx) b := by
      simp only [J,labelNonlinear,live,dite_eq_left]
      rfl
    rw [tailEq]
    have liveJ : isTwoSided c J a.val.val = true := live
    simp only [affineLabel,liveJ,ite_true,lit,List.cons_append,List.nil_append]
    exact (perm.cons [Sym.old a.val]).cons [port]
  · have no : isTwoSided c J a.val.val = false := Bool.eq_false_iff.mpr live
    have off : (labelCrossQuery pair target).eval t i = false.toNat := by rw [cross,no]
    have restOut : indexedOutput k (indexedVariableChoice k (labelCrossQuery pair target)
        (indexedTermAppend k (labelOldBank k target) (labelM2Tape bound k (labelPrev pair) target source))
        (labelEmpty k)) t i = Input.ofList (putBank []) := by
      rw [indexedVariableChoice_output _ _ _ _ _ _ fit false off,ite_eq_right (by decide),labelEmpty_output k t i fit]
    refine ⟨[[port]],?_,indexedBankAppend_output k _ _ t i fit _ _ portOut restOut⟩
    rw [v0Sym_affine c hd J a ctx]
    have tailEq : labelNonlinear c J J.isLt a ctx = [] := by
      rcases J with ⟨_ | n,h⟩
      · rfl
      · simp [labelNonlinear,no]
    simp [affineLabel,lit,no,tailEq,port]

@[no_expose] def labelSymTape (bound k : ℕ) (pair mono literal : Query) : Transducer :=
  labelV0Tape bound k pair (mergeLiteralQuery k pair mono literal)
    (some (labelMonoNameQuery pair mono))

theorem labelSym_eq_v0 (c : ActiveChain) (J : Fin (nPairs c))
    (i : (pairData c J).T1) (p : Fin ((pairData c J).k1 i)) :
    labelSym c J i p = v0Sym c J ((pairData c J).wire1 i p) (.mono (mono1 c J i)) := by
  let a := (pairData c J).wire1 i p
  by_cases side : (pairData c J).side a = .y0
  · unfold labelSym
    change (match (pairData c J).side a with
        | .y0 => v0Sym c J a (.mono (mono1 c J i))
        | _ => lit (pairPos c J (.port a))) = _
    rw [side]
  · have no : isTwoSided c J a.val.val = false := by
      apply Bool.eq_false_iff.mpr
      intro crossed
      apply side
      apply ySide_y0.mpr
      rcases J with ⟨_ | n,h⟩
      · simp [isTwoSided] at crossed
      · exact ((isTwoSided_iff (c := c) n _).mp crossed).1
    have incoming : aInSym c J J.isLt a (.mono (mono1 c J i)) = [] := by
      rcases J with ⟨_ | n,h⟩
      · rfl
      · simp [aInSym,no]
    have label : labelSym c J i p = lit (pairPos c J (.port a)) := by
      unfold labelSym
      change (match (pairData c J).side a with
        | .y0 => v0Sym c J a (.mono (mono1 c J i))
        | _ => lit (pairPos c J (.port a))) = _
      cases h : (pairData c J).side a <;> first | exact False.elim (side h) | rfl
    rw [label]
    unfold v0Sym
    rw [incoming,List.append_nil]

theorem labelSymTape_output (bound k : ℕ) (pair mono literal : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (leftArity : ∀ (K : Fin (nPairs c)) (a : (pairData c K).T1), (pairData c K).k1 a ≤ bound)
    (rightArity : ∀ (K : Fin (nPairs c)) (m : (pairData c K).T2), (pairData c K).k2 m ≤ bound)
    (J : Fin (nPairs c)) (m : (pairData c J).T1) (p : Fin ((pairData c J).k1 m))
    (t : Input) (i : ℕ) (raw : t = mergeTape cuts (encodedBanks c name)) (fit : i < (t.length+2)^k)
    (jVal : pair.eval t i = J.val) (mVal : mono.eval t i = m.val.val) (pVal : literal.eval t i = p.val) :
    ∃ rows : Poly (Sym c), rows.Perm (labelSym c J m p) ∧
      indexedOutput k (labelSymTape bound k pair mono literal) t i =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a : c.Register => name a.val))))) := by
  rw [labelSym_eq_v0]
  exact labelV0Tape_output bound k pair (mergeLiteralQuery k pair mono literal)
    (some (labelMonoNameQuery pair mono)) c name inj cuts table hd hro leftArity rightArity
    J ((pairData c J).wire1 m p) (.mono (mono1 c J m)) t i raw fit jVal
    (mergeLiteralQuery_firstSource_eval k pair mono literal c name cuts hd hro J m p t i raw fit jVal mVal pVal)
    (labelMonoNameQuery_eval pair mono c J m t i jVal mVal)

end

end DepthReduction.Uniform.TerminalMergeSchedule

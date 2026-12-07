module

public import DepthReduction.Uniform.TerminalMergeSecondPieceEmit

/-! # Emit an outer κ₂ piece with its actual receiver

A combined label can read a previous pair's catalyst through an edge
or label receiver. The shift rows retain their own receivers, and only
the two outer base wires use the supplied receiver query.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeBanks TerminalMergeRecords TerminalMergeReceiver
  TerminalNameFlatten TerminalSeedSerialize TerminalOrdinaryElimination TerminalSerializedChain
  ShorProductExtensionPacking ShorWideStream ShorProductCoefficientStream

noncomputable section

def labelSingletonBank (k : ℕ) (wire : Query) : Transducer :=
  indexedJoin k (indexedUnaryValue k (smallQuery 1))
    (indexedJoin k (indexedUnaryValue k (smallQuery 1)) (indexedUnaryValue k wire))

theorem labelSingletonBank_output (k : ℕ) (wire : Query) (t : Input) (r : ℕ)
    (room : r < (t.length+2)^k) :
    indexedOutput k (labelSingletonBank k wire) t r = Input.ofList (putBank [[wire.eval t r]]) := by
  rw [labelSingletonBank,indexedJoin_output _ _ _ _ _ room,indexedJoin_output _ _ _ _ _ room,
    indexedUnaryValue_output _ _ _ _ room,indexedUnaryValue_output _ _ _ _ room,
    smallQuery_eval,Input.append_ofList,Input.append_ofList]
  simp [putBank,CircuitCode.putList,putTerm]

private def labelSideTape (z : Bool) (k bound : ℕ) (f : SecondCandidate)
    (receiver base alt : Query) : Transducer :=
  let v := outer2CoordQuery f.pair receiver f.monomial f.subset base
  let emit := innerShiftBankSerializer z k bound f.pair f.monomial f.subset
  indexedTermAppend k (indexedTermAppend k (labelSingletonBank k v) (emit base)) (emit alt)

@[no_expose] def labelPieceTape (k bound : ℕ) (f : SecondCandidate) (receiver : Query) : Transducer :=
  let v := bEndpointQuery f.modulus f.coord
  indexedBankProduct k (labelSideTape true k bound f receiver f.coord v)
    (labelSideTape false k bound f receiver v f.coord)

theorem labelProduct_map {A B : Type} (f : A → B) (a b : Poly A) :
    (Bank.mul a b).map (List.map f) = Bank.mul (a.map (List.map f)) (b.map (List.map f)) := by
  simp [Bank.mul,List.map_flatMap,List.flatMap_map,List.map_map,List.map_append,Function.comp_def]

theorem labelProduct_perm {A : Type} {a b d e : Poly A} (h : a.Perm d) (k : b.Perm e) :
    (Bank.mul a b).Perm (Bank.mul d e) :=
  h.flatMap (fun x _ => k.map (x ++ ·))

private theorem outerCoordChart (c : ActiveChain) (J : Fin (nPairs c)) (d : Receiver c)
    (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (u : ZMod (2^((pairData c J).k2 m))) :
    innerNamedWire (recvOr c J d ((pairData c J).k2coord m S u)) = false := by
  rw [recvOr,dite_eq_left (show ((pairData c J).k2coord m S u).isData = false ∧
    isCopied ((pairData c J).k2coord m S u) = true from ⟨rfl,rfl⟩)]
  rfl

private theorem labelSideTape_output (z : Bool) (k bound : ℕ)
    (f : SecondCandidate) (receiver base alt : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (d : Receiver c) (m : (pairData c J).T2)
    (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (b e : ZMod (2^((pairData c J).k2 m))) (t : Input) (r : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (room : r < (t.length+2)^k)
    (rightArity : (pairData c J).k2 m ≤ bound) (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (jVal : f.pair.eval t r = J.val) (mVal : f.monomial.eval t r = m.val.val)
    (sVal : f.subset.eval t r = subsetName S)
    (dVal : receiver.eval t r = receiverName (fun a : c.Register => name a.val) d)
    (first : base.eval t r = b.val) (second : alt.eval t r = e.val) :
    ∃ rows : Poly (Sym c),
      rows.Perm (lit (recvOr c J d ((pairData c J).k2coord m S b)) ++
        outerShiftTerms z c J m S b ++ outerShiftTerms z c J m S e) ∧
      indexedOutput k (labelSideTape z k bound f receiver base alt) t r =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a : c.Register => name a.val))))) := by
  let old : c.Register → ℕ := fun a => name a.val
  let v := outer2CoordQuery f.pair receiver f.monomial f.subset base
  let w := recvOr c J d ((pairData c J).k2coord m S b)
  obtain ⟨as,ha,left⟩ := innerShiftBankSerializer_writer z k bound f.pair f.monomial f.subset base
    c name inj cuts table hd hro J m S b t r raw room rightArity leftArity jVal mVal sVal first
  obtain ⟨bs,hb,right⟩ := innerShiftBankSerializer_writer z k bound f.pair f.monomial f.subset alt
    c name inj cuts table hd hro J m S e t r raw room rightArity leftArity jVal mVal sVal second
  have vName : v.eval t r = factorSymbolicName old w := by
    rw [factorSymbolicName_eq_of_not_inner _ _ (outerCoordChart c J d m S b)]
    exact outer2CoordQuery_eval c old J d m S b t r _ _ _ _ _ jVal dVal mVal sVal first
  have baseOut : indexedOutput k (labelSingletonBank k v) t r =
      Input.ofList (putBank [[factorSymbolicName old w]]) := by
    rw [labelSingletonBank_output _ _ _ _ room,vName]
  refine ⟨(lit w++as)++bs,((List.Perm.refl _).append ha).append hb,?_⟩
  have firstOut := indexedBankAppend_output k _ _ t r room _ _ baseOut left
  have total := indexedBankAppend_output k _ _ t r room _ _ firstOut right
  simpa only [labelSideTape,List.map_append,lit,List.map_cons,List.map_nil] using total

theorem labelPieceTape_output (k bound : ℕ) (f : SecondCandidate) (receiver : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (d : Receiver c) (m : (pairData c J).T2)
    (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (u : ZMod (2^((pairData c J).k2 m))) (t : Input) (r : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (room : r < (t.length+2)^k)
    (rightArity : (pairData c J).k2 m ≤ bound) (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (jVal : f.pair.eval t r = J.val) (mVal : f.monomial.eval t r = m.val.val)
    (sVal : f.subset.eval t r = subsetName S)
    (nVal : f.modulus.eval t r = 2^((pairData c J).k2 m)) (uVal : f.coord.eval t r = u.val)
    (dVal : receiver.eval t r = receiverName (fun a : c.Register => name a.val) d) :
    ∃ rows : Poly (Sym c), rows.Perm (secondPieceAt c J d m S u) ∧
      indexedOutput k (labelPieceTape k bound f receiver) t r =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a : c.Register => name a.val))))) := by
  let v := ((pairData c J).catK2 m S).B u
  let partner := bEndpointQuery f.modulus f.coord
  let names := factorSymbolicName (fun a : c.Register => name a.val)
  have partnerVal : partner.eval t r = v.val := by
    rw [bEndpointQuery_eval,nVal,uVal,catalystB_val]
  obtain ⟨ls,hl,lo⟩ := labelSideTape_output true k bound f receiver f.coord partner c name inj cuts table hd hro
    J d m S u v t r raw room rightArity leftArity jVal mVal sVal dVal uVal partnerVal
  obtain ⟨rs,hr,ro⟩ := labelSideTape_output false k bound f receiver partner f.coord c name inj cuts table hd hro
    J d m S v u t r raw room rightArity leftArity jVal mVal sVal dVal partnerVal uVal
  have lr := indexedBankProduct_output k _ _ t r room _ _ lo ro
  rw [← labelProduct_map] at lr
  exact ⟨Bank.mul ls rs,labelProduct_perm hl hr,lr⟩

end

end DepthReduction.Uniform.TerminalMergeSchedule

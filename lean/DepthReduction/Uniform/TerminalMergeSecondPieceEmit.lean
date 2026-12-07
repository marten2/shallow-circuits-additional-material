module

public import DepthReduction.Uniform.TerminalMergeSecondProduct
public import DepthReduction.Uniform.TerminalMergeSecondNameAgreement

/-! # Emit all second-stage terms at a selected outer even endpoint -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeBanks TerminalMergeRecords TerminalMergeReceiver
  TerminalNameFlatten TerminalSeedSerialize TerminalOrdinaryElimination TerminalSerializedChain
  ShorProductExtensionPacking ShorWideStream ShorProductCoefficientStream

noncomputable section

private def singletonRowBank (k : ℕ) (wire : Query) : Transducer :=
  indexedJoin k (indexedUnaryValue k (smallQuery 1))
    (indexedJoin k (indexedUnaryValue k (smallQuery 1)) (indexedUnaryValue k wire))

private theorem singletonRowBank_output (k : ℕ) (wire : Query) (t : Input) (r : ℕ)
    (room : r < (t.length+2)^k) :
    indexedOutput k (singletonRowBank k wire) t r = Input.ofList (putBank [[wire.eval t r]]) := by
  rw [singletonRowBank,indexedJoin_output _ _ _ _ _ room,indexedJoin_output _ _ _ _ _ room,
    indexedUnaryValue_output _ _ _ _ room,indexedUnaryValue_output _ _ _ _ room,
    smallQuery_eval,Input.append_ofList,Input.append_ofList]
  simp [putBank,CircuitCode.putList,putTerm]

private def secondSideBank (z : Bool) (k bound : ℕ) (tag : Ret) (f : SecondCandidate)
    (base alt : Query) : Transducer :=
  let v := secondCoordQuery f.pair (smallQuery (retTag tag)) f.target f.monomial f.subset base
  let emit := innerShiftBankSerializer z k bound f.pair f.monomial f.subset
  indexedTermAppend k (indexedTermAppend k (singletonRowBank k v) (emit base)) (emit alt)

/-- Emit the base term, four mixed products, and four double-shift
products at an addressed outer endpoint, each carrying its retirement
target. Either shifted bank may be empty. -/
@[no_expose] def secondPieceAtSerializer (k bound : ℕ) (tag : Ret) (f : SecondCandidate) : Transducer :=
  let v := bEndpointQuery f.modulus f.coord
  let l := secondSideBank true k bound tag f f.coord v
  let r := secondSideBank false k bound tag f v f.coord
  let target := firstTargetQuery f.pair (smallQuery (retTag tag)) f.target
  indexedBankProduct k (indexedBankProduct k l r) (singletonRowBank k target)

private theorem sideChart (c : ActiveChain) (J : Fin (nPairs c))
    (d : Receiver c) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (u : ZMod (2^((pairData c J).k2 m))) :
    innerNamedWire (recvOr c J d ((pairData c J).k2coord m S u)) = false := by
  rw [recvOr,dite_eq_left (show ((pairData c J).k2coord m S u).isData = false ∧
    isCopied ((pairData c J).k2coord m S u) = true from ⟨rfl,rfl⟩)]
  rfl

private theorem productMap {A B : Type} (f : A → B) (a b : Poly A) :
    (Bank.mul a b).map (List.map f) = Bank.mul (a.map (List.map f)) (b.map (List.map f)) := by
  simp [Bank.mul,List.map_flatMap,List.flatMap_map,List.map_map,List.map_append,Function.comp_def]

private theorem productPermutation {A : Type} {a b d e : Poly A} (h : a.Perm d) (k : b.Perm e) :
    (Bank.mul a b).Perm (Bank.mul d e) :=
  h.flatMap (fun x _ => k.map (x ++ ·))

private theorem productSingleton {A : Type} (xs : Poly A) (w : A) :
    Bank.mul xs [[w]] = xs.map (· ++ [w]) := List.map_eq_flatMap.symm

def secondPieceAt (c : ActiveChain) (J : Fin (nPairs c)) (d : Receiver c)
    (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (u : ZMod (2^((pairData c J).k2 m))) : Poly (Sym c) :=
  let P := pairData c J
  let v := (P.catK2 m S).B u
  let wire := fun w => lit (recvOr c J d (P.k2coord m S w))
  Bank.mul (wire u ++ outerShiftTerms true c J m S u ++ outerShiftTerms true c J m S v)
    (wire v ++ outerShiftTerms false c J m S v ++ outerShiftTerms false c J m S u)

private theorem secondSideBank_writer (z : Bool) (k bound : ℕ) (tag : Ret) (f : SecondCandidate)
    (base alt : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (a : ActiveY c J) (m : (pairData c J).T2)
    (S : CatalystSplitting.Subsets ((pairData c J).k2 m)) (p : Fin ((pairData c J).k2 m))
    (u b d : ZMod (2^((pairData c J).k2 m))) (t : Input) (r : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (room : r < (t.length+2)^k)
    (rightArity : (pairData c J).k2 m ≤ bound) (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (fields : f.Matches c name J a m S p u t r) (first : base.eval t r = b.val) (second : alt.eval t r = d.val) :
    ∃ rows : Poly (Sym c),
      rows.Perm (lit (recvOr c J (.ret tag J a.val) ((pairData c J).k2coord m S b)) ++
        outerShiftTerms z c J m S b ++ outerShiftTerms z c J m S d) ∧
      indexedOutput k (secondSideBank z k bound tag f base alt) t r =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a : c.Register => name a.val))))) := by
  let old : c.Register → ℕ := fun a => name a.val
  let v := secondCoordQuery f.pair (smallQuery (retTag tag)) f.target f.monomial f.subset base
  let w := recvOr c J (.ret tag J a.val) ((pairData c J).k2coord m S b)
  let emit := innerShiftBankSerializer z k bound f.pair f.monomial f.subset
  obtain ⟨as,ha,left⟩ := innerShiftBankSerializer_writer z k bound f.pair f.monomial f.subset base
    c name inj cuts table hd hro J m S b t r raw room rightArity leftArity
    fields.pair fields.monomial fields.subset first
  obtain ⟨bs,hb,right⟩ := innerShiftBankSerializer_writer z k bound f.pair f.monomial f.subset alt
    c name inj cuts table hd hro J m S d t r raw room rightArity leftArity
    fields.pair fields.monomial fields.subset second
  have vName : v.eval t r = factorSymbolicName old w := by
    rw [factorSymbolicName_eq_of_not_inner _ _ (sideChart c J _ _ _ _)]
    exact secondCoordQuery_eval c old J tag a m S b t r _ _ _ _ _ _
      fields.pair (smallQuery_eval _ _ _) fields.target fields.monomial fields.subset first
  have baseOut : indexedOutput k (singletonRowBank k v) t r =
      Input.ofList (putBank [[factorSymbolicName old w]]) := by
    rw [singletonRowBank_output _ _ _ _ room,vName]
  refine ⟨(lit w++as)++bs,((List.Perm.refl _).append ha).append hb,?_⟩
  have firstOut := indexedBankAppend_output k _ _ t r room _ _ baseOut left
  have total := indexedBankAppend_output k _ _ t r room _ _ firstOut right
  simpa only [secondSideBank,List.map_append,lit,List.map_cons,List.map_nil] using total

theorem secondPieceAtSerializer_output (k bound : ℕ) (tag : Ret) (f : SecondCandidate)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (a : ActiveY c J) (m : (pairData c J).T2)
    (S : CatalystSplitting.Subsets ((pairData c J).k2 m)) (p : Fin ((pairData c J).k2 m))
    (u : ZMod (2^((pairData c J).k2 m))) (t : Input) (r : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (room : r < (t.length+2)^k)
    (rightArity : (pairData c J).k2 m ≤ bound) (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (fields : f.Matches c name J a m S p u t r) (active : retActive c J tag a = true) :
    let target : Sym c := .ret ⟨J,⟨(tag,a),active⟩⟩
    ∃ rows : Poly (Sym c), rows.Perm
      ((secondPieceAt c J (.ret tag J a.val) m S u).map (· ++ [target])) ∧
      indexedOutput k (secondPieceAtSerializer k bound tag f) t r =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a : c.Register => name a.val))))) := by
  let P := pairData c J
  let old : c.Register → ℕ := fun a => name a.val
  let v := (P.catK2 m S).B u
  let partner := bEndpointQuery f.modulus f.coord
  let target : Sym c := .ret ⟨J,⟨(tag,a),active⟩⟩
  let toName := factorSymbolicName old
  have partnerVal : partner.eval t r = v.val := by
    rw [bEndpointQuery_eval,fields.modulus,fields.coord,catalystB_val]
  obtain ⟨ls,hl,lo⟩ := secondSideBank_writer true k bound tag f f.coord partner
    c name inj cuts table hd hro J a m S p u u v t r raw room rightArity leftArity fields fields.coord partnerVal
  obtain ⟨rs,hr,ro⟩ := secondSideBank_writer false k bound tag f partner f.coord
    c name inj cuts table hd hro J a m S p u v u t r raw room rightArity leftArity fields partnerVal fields.coord
  have targetVal : (firstTargetQuery f.pair (smallQuery (retTag tag)) f.target).eval t r =
      toName target :=
    firstTargetQuery_eval c old J tag a active t r _ _ _ fields.pair (smallQuery_eval _ _ _) fields.target
  have last : indexedOutput k (singletonRowBank k (firstTargetQuery f.pair (smallQuery (retTag tag)) f.target)) t r =
      Input.ofList (putBank [[toName target]]) := by
    rw [singletonRowBank_output _ _ _ _ room,targetVal]
  have lr := indexedBankProduct_output k _ _ t r room _ _ lo ro
  rw [← productMap] at lr
  have all := indexedBankProduct_output k _ _ t r room _ _ lr last
  refine ⟨(Bank.mul ls rs).map (· ++ [target]),(productPermutation hl hr).map _,?_⟩
  change indexedOutput k (secondPieceAtSerializer k bound tag f) t r =
    Input.ofList (putBank (((Bank.mul ls rs).map (· ++ [target])).map (List.map toName)))
  simpa only [secondPieceAtSerializer,productSingleton,List.map_map,Function.comp_def,
    List.map_append,List.map_cons,List.map_nil,partner,toName,old] using all

/-- All pieces are requested by the same four source coordinates as the
base arm. The monomial, target, subset, modulus, and literal bits are
computed from the source; inner terms need no input tape of their own. -/
@[no_expose] def scheduledSecondPieceSerializer (bound pairDegree slotDegree : ℕ) (tag : Ret) : Transducer :=
  secondPieceAtSerializer (pairDegree+slotDegree) bound tag
    (scheduledSecondFields bound (pairDegree+slotDegree) (packedRequest pairDegree slotDegree)
      (packedOffset pairDegree slotDegree))

theorem scheduledSecondPieceSerializer_output (bound pairDegree slotDegree : ℕ)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name) (cuts : List (List ℕ))
    (hd : IsHD c) (hro : NoReadOnly c) (table : CutTable c name cuts)
    (J : Fin (nPairs c)) (tag : Ret) (m : (pairData c J).T2)
    (S : CatalystSplitting.Subsets ((pairData c J).k2 m)) (p : Fin ((pairData c J).k2 m))
    (u : ZMod (2^((pairData c J).k2 m))) (t : Input) (raw : t = mergeTape cuts (encodedBanks c name))
    (pairFit : J.val < (t.length+2)^pairDegree)
    (slotFit : slotIndex bound m.val.val (subsetName S) p.val (u.val/2) < (t.length+2)^slotDegree)
    (degreeFit : (pairData c J).k2 m ≤ bound) (even : Popout.oddBit ((pairData c J).k2_pos m) u = false)
    (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (active : retActive c J tag ((pairData c J).wire2 m p) = true) :
    let a := (pairData c J).wire2 m p
    let target : Sym c := .ret ⟨J,⟨(tag,a),active⟩⟩
    let idx := addressOf t slotDegree J.val (slotIndex bound m.val.val (subsetName S) p.val (u.val/2))
    ∃ rows : Poly (Sym c), rows.Perm
      ((secondPieceAt c J (.ret tag J a.val) m S u).map (· ++ [target])) ∧
      indexedOutput (pairDegree+slotDegree) (scheduledSecondPieceSerializer bound pairDegree slotDegree tag) t idx =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a : c.Register => name a.val))))) := by
  let slot := slotIndex bound m.val.val (subsetName S) p.val (u.val/2)
  let idx := addressOf t slotDegree J.val slot
  have fit : idx < (t.length+2)^(pairDegree+slotDegree) := by
    simpa only [idx,addressOf,Query.requestAddress,Nat.mod_eq_of_lt pairFit] using
      Query.requestAddress_lt (degree := pairDegree) (request := J.val) slotFit
  obtain ⟨jVal,slotVal⟩ := packedSplit_eval pairDegree slotDegree t J.val slot pairFit slotFit
  exact secondPieceAtSerializer_output _ bound tag _ c name inj cuts table hd hro J _ m S p u t idx
    raw fit degreeFit leftArity
    (scheduledSecondFields_matches bound _ _ _ c name cuts hd hro J m S p u t idx raw fit
      jVal degreeFit even slotVal) active

end

end DepthReduction.Uniform.TerminalMergeSchedule

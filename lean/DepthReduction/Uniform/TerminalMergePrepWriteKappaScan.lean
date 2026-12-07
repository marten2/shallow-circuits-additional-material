module

public import DepthReduction.Uniform.TerminalMergePrepWriteKappaRectangle
public import DepthReduction.Uniform.TerminalMergePrepWritePre

/-! # Emit every left catalyst write row from the actual source pair -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false

def prepWriteKappaTarget (pair mono mask coord : Query) : Query :=
  pairQuery pair (pairQuery (smallQuery 5) (pairQuery mono (pairQuery mask coord)))

theorem prepWriteKappaTarget_eval (pair mono mask coord : Query) (c : ActiveChain)
    (old : c.Register → ℕ) (J : Fin (nPairs c)) (b : PrepWriteKappaTarget (pairData c J))
    (t : Input) (i : ℕ) (jVal : pair.eval t i = J.val) (mVal : mono.eval t i = b.1.val.val)
    (sVal : mask.eval t i = subsetName b.2.1) (uVal : coord.eval t i = b.2.2.val) :
    (prepWriteKappaTarget pair mono mask coord).eval t i =
      factorPairName old ⟨J,(pairData c J).uFEa (.inr (.inr b))⟩ := by
  simp only [prepWriteKappaTarget,pairQuery_eval,smallQuery_eval,jVal,mVal,sVal,uVal]
  rfl

private def prepWriteKappaCount (k bound : ℕ) (pair : Query) : Query :=
  .arithAt .mul (.arithAt .mul (bankSizeQuery k pair) (smallQuery (2^bound))) (smallQuery (2^bound))

private def prepWriteKappaFields (k bound : ℕ) (pair : Query) : Query × Query × Query × Query :=
  let d := (prepWriteKappaCount k bound pair).outputDegree
  let slot := packedOffset k d
  let u := smallQuery (2^bound)
  let quotient := Query.arithAt .div slot u
  (.reindex pair (packedRequest k d),.arithAt .div quotient u,.arithAt .mod quotient u,.arithAt .mod slot u)

private def prepWriteKappaGuard (k bound : ℕ) (pair mono mask coord : Query) : Query :=
  let u := modulusQuery bound (allocationTermArity false k pair mono)
  andQuery (lessQuery (smallQuery 0) mask) (andQuery (lessQuery mask u) (lessQuery coord u))

private def prepWriteKappaSlot (k bound : ℕ) (pair : Query) : Transducer :=
  let d := (prepWriteKappaCount k bound pair).outputDegree
  let (p,m,s,u) := prepWriteKappaFields k bound pair
  let K := k+d
  indexedVariableChoice K (prepWriteKappaGuard K bound p m s u)
    (prepWriteRowEmitter K bound p (prepWriteKappaTarget p m s u))
    (indexedUnaryValue K (smallQuery 0))

/-- The scan emits exactly one Φ row per left catalyst coordinate whose
subset mask is nonempty, including empty Φ rows. -/
@[no_expose] def prepWriteKappaPairEmitter (k bound : ℕ) (pair : Query) : Transducer :=
  phiFlatten k (prepWriteKappaCount k bound pair) (prepWriteKappaSlot k bound pair)

def prepWriteKappaRow (c : ActiveChain) (J : Fin (nPairs c)) (b : PrepWriteKappaTarget (pairData c J)) :
    Poly (Pos c) :=
  let f : (pairData c J).RecT := .inr b
  rename (prepWriteTargetPosition c J) (CoherentWrite.row ((pairData c J).uFRows f) f)

def prepWriteKappaPair (c : ActiveChain) (J : Fin (nPairs c)) : Poly (Pos c) :=
  (Finset.univ : Finset (PrepWriteKappaTarget (pairData c J))).toList.flatMap (prepWriteKappaRow c J)

set_option maxHeartbeats 850000 in
theorem prepWriteKappaPairEmitter_output (k bound : ℕ) (pair : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (degree : DegreeLE c bound) (J : Fin (nPairs c)) (t : Input) (r : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (room : r < (t.length+2)^k)
    (jVal : pair.eval t r = J.val) :
    let old := fun a : c.Register => name a.val
    ∃ cubic : Poly (Pos c), cubic.Perm (prepWriteKappaPair c J) ∧
      indexedOutput k (prepWriteKappaPairEmitter k bound pair) t r =
        Input.ofList (putBank (cubic.map (List.map (factorPositionCode old)))) := by
  let P := pairData c J
  let count := prepWriteKappaCount k bound pair
  let d := count.outputDegree
  let U := 2^bound
  let n := P.D1.length*U*U
  let K := k+d
  let old : c.Register → ℕ := fun a => name a.val
  let model := fun j => ((prepWriteKappaAt P bound j).map (prepWriteKappaRow c J)).getD []
  have size : count.eval t r = n := by
    change (bankSizeQuery k pair).eval t r * (smallQuery U).eval t r * (smallQuery U).eval t r = _
    rw [bankSizeQuery_eval k pair c name cuts hd hro J t r raw room jVal,smallQuery_eval]
  have atSlot (j : Fin n) : ∃ cubic : Poly (Pos c), cubic.Perm (model j.val) ∧
      indexedOutput K (prepWriteKappaSlot k bound pair) t (addressOf t d r j.val) =
        Input.ofList (putBank (cubic.map (List.map (factorPositionCode old)))) := by
    let atPos := addressOf t d r j.val
    have fits : j.val < (t.length+2)^d := j.isLt.trans (size ▸ count.eval_lt t r)
    have idx : atPos < (t.length+2)^K := by
      simpa only [atPos,K,addressOf,Query.requestAddress,Nat.mod_eq_of_lt room] using
        Query.requestAddress_lt (degree := k) (request := r) fits
    obtain ⟨rq,slot⟩ := packedSplit_eval k d t r j.val room fits
    let fields := prepWriteKappaFields k bound pair
    let p := fields.1
    let m := fields.2.1
    let s := fields.2.2.1
    let u := fields.2.2.2
    let mono := j.val/U/U
    let mask := j.val/U%U
    let coord := j.val%U
    have jCode : p.eval t atPos = J.val := (congrArg (pair.eval t) rq).trans jVal
    have mCode : m.eval t atPos = mono := by
      change ((packedOffset k d).eval t atPos/(smallQuery U).eval t atPos)/(smallQuery U).eval t atPos = _
      rw [slot,smallQuery_eval]
    have sCode : s.eval t atPos = mask := by
      change ((packedOffset k d).eval t atPos/(smallQuery U).eval t atPos)%(smallQuery U).eval t atPos = _
      rw [slot,smallQuery_eval]
    have uCode : u.eval t atPos = coord := by
      change (packedOffset k d).eval t atPos%(smallQuery U).eval t atPos = _
      rw [slot,smallQuery_eval]
    have pos : 0 < U := Nat.two_pow_pos _
    have mon : mono < P.D1.length := by
      apply (Nat.div_lt_iff_lt_mul pos).mpr
      exact (Nat.div_lt_iff_lt_mul pos).mpr j.isLt
    let row := P.D1.get ⟨mono,mon⟩
    have lengthCode : (allocationTermArity false K p m).eval t atPos = row.length := by
      rw [allocationTermArity_eval false K p m c name cuts hd hro J t atPos mono raw idx jCode mCode]
      change (P.D1[mono]?.getD []).length = _
      rw [List.getElem?_eq_getElem mon,Option.getD_some]
      rfl
    have rowMem : row ∈ pairBank c J.val (2*J.val) := List.get_mem P.D1 ⟨mono,mon⟩
    have degreeRow : row.length ≤ bound := length_le_of_mem_pairBank degree rowMem
    have modVal : (modulusQuery bound (allocationTermArity false K p m)).eval t atPos = 2^row.length := by
      rw [modulusQuery_eval _ _ _ _ (lengthCode.symm ▸ degreeRow),lengthCode]
    let guard := prepWriteKappaGuard K bound p m s u
    have maskOn : (lessQuery (smallQuery 0) s).eval t atPos = (decide (0 < mask)).toNat := by
      rw [lessQuery_eval,smallQuery_eval,sCode]
    have maskFit : (lessQuery s (modulusQuery bound (allocationTermArity false K p m))).eval t atPos =
        (decide (mask < 2^row.length)).toNat := by
      rw [lessQuery_eval,sCode,modVal]
    have coordFit : (lessQuery u (modulusQuery bound (allocationTermArity false K p m))).eval t atPos =
        (decide (coord < 2^row.length)).toNat := by
      rw [lessQuery_eval,uCode,modVal]
    have selected : guard.eval t atPos = (prepWriteKappaAt P bound j.val).isSome.toNat := by
      change (andQuery _ (andQuery _ _)).eval t atPos = _
      rw [andQuery_eval maskOn (andQuery_eval maskFit coordFit),prepWriteKappaAt_isSome P bound j.val mon]
      simp only [Bool.decide_and,mask,coord,row,mono,U]
    change ∃ cubic : Poly (Pos c), cubic.Perm (model j.val) ∧
      indexedOutput K (indexedVariableChoice K guard (prepWriteRowEmitter K bound p (prepWriteKappaTarget p m s u))
        (indexedUnaryValue K (smallQuery 0))) t atPos = _
    rw [indexedVariableChoice_output _ _ _ _ _ _ idx _ selected]
    cases e : prepWriteKappaAt P bound j.val with
    | none =>
      refine ⟨[],by simp [model,e],?_⟩
      simp only [Option.isSome_none,Bool.false_eq_true,ite_false,List.map_nil]
      rw [indexedUnaryValue_output _ _ _ _ idx,smallQuery_eval]
      rfl
    | some b =>
      obtain ⟨mVal,sVal,uVal⟩ := prepWriteKappaAt_fields P bound j.val b e
      have target := prepWriteKappaTarget_eval p m s u c old J b t atPos jCode
        (mCode.trans mVal.symm) (sCode.trans sVal.symm) (uCode.trans uVal.symm)
      obtain ⟨cubic,perm,bytes⟩ := prepWriteRowEmitter_output K bound p (prepWriteKappaTarget p m s u)
        c name inj cuts table hd hro J (.inr b) t atPos raw idx (Width.k1_le degree J) (Width.k2_le degree J) jCode target
      refine ⟨rename (prepWriteTargetPosition c J) cubic,?_ ,?_⟩
      · simpa only [model,e,Option.map_some,Option.getD_some,prepWriteKappaRow,rename] using perm.map (List.map (prepWriteTargetPosition c J))
      · rw [Option.isSome_some,ite_eq_left rfl,bytes]
        simp only [rename,List.map_map,Function.comp_def,prepWriteTargetPosition,old]
        rfl
  let built := fun j => Classical.choose (atSlot j)
  let poly := (List.finRange n).flatMap built
  have center : indexedOutput k (prepWriteKappaPairEmitter k bound pair) t r =
      Input.ofList (putBank ((List.finRange n).flatMap (fun j => (built j).map (List.map (factorPositionCode old))))) :=
    phiFlatten_output _ _ _ _ _ _ room size _ (fun j => (Classical.choose_spec (atSlot j)).2)
  refine ⟨poly,?_,?_⟩
  · have same := (List.Perm.refl (List.finRange n)).flatMap (fun j _ => (Classical.choose_spec (atSlot j)).1)
    apply same.trans
    have shape : ((List.finRange n).flatMap (fun i => model i.val)) =
        ((List.range n).filterMap (prepWriteKappaAt P bound)).flatMap (prepWriteKappaRow c J) := by
      rw [List.filterMap_eq_flatMap_toList,List.flatMap_assoc,← List.map_coe_finRange_eq_range,List.flatMap_map]
      apply List.flatMap_congr
      intro i _
      cases e : prepWriteKappaAt P bound i.val <;> simp [model,e]
    rw [shape]
    exact (prepWriteKappaAt_perm P bound (Width.k1_le degree J)).flatMap (fun _ _ => List.Perm.refl _)
  · change _ = Input.ofList (putBank (poly.map (List.map (factorPositionCode old))))
    rw [center,show poly = _ from rfl,List.map_flatMap]

end

end DepthReduction.Uniform.TerminalMergeReceiver

module

public import DepthReduction.Uniform.TerminalMergeCombinedPhiRecords
public import DepthReduction.Uniform.TerminalMergeCombinedEdgeKeys
public import DepthReduction.Uniform.TerminalMergeBankIndexed
public import DepthReduction.Uniform.TerminalMergeSecondInnerRectangle

/-! # Source queries for the quadratic contribution of an inner record slot -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeBanks TerminalSeedSerialize
  TerminalNameFlatten TerminalMergeReceiver ShorProductCoefficientStream ShorProductExtensionPacking

noncomputable section

open scoped Classical

/-- The inner catalyst wires are read at the same position in the
combined diagonal and in the receiver-specific switch. -/
theorem ownSym_kinCoord (c : ActiveChain) (J : Fin (nPairs c))
    (d : Receiver c) (x : (pairData c J).InnerIdx)
    (S : CatalystSplitting.Subsets ((pairData c J).tOf x+2))
    (u : ZMod (2^((pairData c J).tOf x+2))) :
    ownSym c J ((pairData c J).kinCoord x S u) =
      recvOr c J d ((pairData c J).kinCoord x S u) := rfl

/-- Encode the two edges at an even vertex by replacing its low bit with
the arm. The switch comparison omits cancelled edges. -/
def phiEdgeKey {k : ℕ} (hk : 1 ≤ k) (S : CatalystSplitting.Subsets k)
    (j : ℕ) : Option (ZMod (2^k) × Bool) :=
  let key := (((2*(j/2) : ℕ) : ZMod (2^k)), decide (j%2 = 1))
  if j < 2^k ∧ innerEdgeLive hk S key then some key else none

theorem phiKey_val {k : ℕ} (j : ℕ) (hj : j < 2^k) :
    (((2*(j/2) : ℕ) : ZMod (2^k))).val = 2*(j/2) := by
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt]
  omega

theorem phiEdgeKeys_perm {k : ℕ} (hk : 1 ≤ k) (S : CatalystSplitting.Subsets k) :
    ((List.range (2^k)).filterMap (phiEdgeKey hk S)).Perm
      (Finset.univ.filter (innerEdgeLive hk S)).toList := by
  apply (List.perm_ext_iff_of_nodup _ (Finset.nodup_toList _)).mpr
  · rintro ⟨u,a⟩
    simp only [List.mem_filterMap,List.mem_range,Finset.mem_toList,Finset.mem_filter,
      Finset.mem_univ,true_and]
    constructor
    · rintro ⟨j,_,hit⟩
      unfold phiEdgeKey at hit
      dsimp only at hit
      split at hit
      · rename_i live
        cases hit
        exact live.2
      · cases hit
    · intro live
      have even := live.1
      rw [oddBit_eq,decide_eq_false_iff_not] at even
      change ¬ u.val % 2 = 1 at even
      have split : 2*(u.val/2) = u.val := by omega
      have bound : u.val+a.toNat < 2^k := by
        obtain ⟨b,hb⟩ := Popout.two_dvd_pow hk
        have fit := u.val_lt
        have arm := Bool.toNat_le a
        omega
      refine ⟨u.val+a.toNat,bound,?_⟩
      have recover : 2*((u.val+a.toNat)/2) = u.val := by
        have arm := Bool.toNat_le a
        omega
      have side : decide ((u.val+a.toNat)%2=1) = a := by
        cases a
        · simp only [Bool.toNat_false,Nat.add_zero,decide_eq_false_iff_not]
          exact even
        · simp only [Bool.toNat_true,decide_eq_true_iff]
          omega
      simp only [phiEdgeKey,recover,side,ZMod.natCast_zmod_val,bound,live,and_self,ite_true]
  · apply List.nodup_range.filterMap
    intro i j w hwi hwj
    have shape (p : ℕ) (hp : w ∈ phiEdgeKey hk S p) :
        p < 2^k ∧ w = (((2*(p/2) : ℕ) : ZMod (2^k)),decide (p%2=1)) := by
      have e := Option.mem_def.mp hp
      unfold phiEdgeKey at e
      dsimp only at e
      split at e
      · rename_i live
        exact ⟨live.1,(Option.some.inj e).symm⟩
      · cases e
    obtain ⟨ifit,hi⟩ := shape i hwi
    obtain ⟨jfit,hj⟩ := shape j hwj
    have eq := hi.symm.trans hj
    have coords := congrArg (fun p : ZMod (2^k) × Bool => p.1.val) eq
    change (((2*(i/2) : ℕ) : ZMod (2^k))).val = (((2*(j/2) : ℕ) : ZMod (2^k))).val at coords
    rw [phiKey_val i ifit,phiKey_val j jfit] at coords
    have tags := congrArg Prod.snd eq
    change decide (i%2=1) = decide (j%2=1) at tags
    have remains : i%2 = j%2 := by
      by_contra ne
      have a : i%2 < 2 := Nat.mod_lt _ (by decide)
      have b : j%2 < 2 := Nat.mod_lt _ (by decide)
      by_cases h : i%2=1
      · have h' : ¬ j%2=1 := by omega
        simp [h,h'] at tags
      · have h' : j%2=1 := by omega
        simp [h,h'] at tags
    omega

/-- The two wire labels of a single arm of the switch. -/
def phiEdgeRead (conjugated : Query) (f : InnerBaseFields) : TermQuery :=
  let coord := innerCoordQuery f.pair f.monomial f.outerSubset f.swap f.factor f.innerSubset
  ⟨smallQuery 2,fun i => if i.val = 0 then coord f.endpoint
    else coord (chooseQuery conjugated (innerSwitchPartnerQuery true f)
      (innerSwitchPartnerQuery false f))⟩

def phiEdgeTerm (c : ActiveChain) (J : Fin (nPairs c))
    (x : (pairData c J).InnerIdx) (S : CatalystSplitting.Subsets ((pairData c J).tOf x+2))
    (e : ZMod (2^((pairData c J).tOf x+2)) × ZMod (2^((pairData c J).tOf x+2))) :
    List (Sym c) :=
  let label := ownSym c J ∘ (pairData c J).kinCoord x S
  [label e.1,label e.2]

theorem phiEdgeRead_matches (c : ActiveChain) (old : c.Register → ℕ)
    (J : Fin (nPairs c)) (x : (pairData c J).InnerIdx)
    (S : CatalystSplitting.Subsets ((pairData c J).tOf x+2))
    (u : ZMod (2^((pairData c J).tOf x+2))) (a : Bool)
    (f : InnerBaseFields) (conj : Query) (t : Input) (i : ℕ)
    (jVal : f.pair.eval t i = J.val) (mVal : f.monomial.eval t i = x.1.val.val)
    (sVal : f.outerSubset.eval t i = subsetName x.2.1)
    (tVal : f.swap.eval t i = x.2.2.1.val.val)
    (rVal : f.factor.eval t i = factorName (fun w : ActiveY c J => old w.val) ((pairData c J).litOf x))
    (iVal : f.innerSubset.eval t i = subsetName S)
    (nVal : f.modulus.eval t i = 2^((pairData c J).tOf x+2)) (uVal : f.endpoint.eval t i = u.val)
    (aVal : conj.eval t i = a.toNat) :
    (phiEdgeRead conj f).Matches t i (factorSymbolicName old)
      (some (phiEdgeTerm c J x S (innerEdgeOf (Kernels.inner_hk _) S (u,a)))) := by
  let P := pairData c J
  have ab : conj.eval t i ≤ 1 := aVal ▸ Bool.toNat_le _
  have partner : (chooseQuery conj (innerSwitchPartnerQuery true f)
      (innerSwitchPartnerQuery false f)).eval t i = (innerSwitchPartner a P x S u).val := by
    rw [chooseQuery_eval _ _ _ _ _ ab,aVal]
    cases a
    · exact innerSwitchPartner_eval false P x S u f t i iVal nVal uVal
    · exact innerSwitchPartner_eval true P x S u f t i iVal nVal uVal
  have locate (q : Query) (v : ZMod (2^(P.tOf x+2))) (h : q.eval t i = v.val) :=
    innerCoordQuery_descriptor_eval c old J (inRecv c J x) x S v t i
      f.pair f.monomial f.outerSubset f.swap f.factor f.innerSubset q jVal mVal sVal tVal rVal iVal h
  change (phiEdgeRead conj f).Matches t i (factorSymbolicName old)
    (some [ownSym c J (P.kinCoord x S u),ownSym c J (P.kinCoord x S (innerSwitchPartner a P x S u))])
  refine ⟨by simp,by simp,by simp [phiEdgeRead],?_⟩
  intro j w atWord
  fin_cases j
  · have eq := Option.some.inj atWord
    subst w
    rw [ownSym_kinCoord c J (inRecv c J x)]
    exact locate f.endpoint u uVal
  · have eq := Option.some.inj atWord
    subst w
    rw [ownSym_kinCoord c J (inRecv c J x)]
    exact locate _ _ partner
  · cases atWord
  · cases atWord

/-- A bank request supplies the inner-factor and subset coordinates. Each
offset in that request supplies one even vertex and arm. -/
def phiSlotCandidate (k : ℕ) (f : InnerBaseFields) : TermQuery :=
  let d := f.modulus.outputDegree
  let request := fun q => Query.reindex q (packedRequest k d)
  let slot := packedOffset k d
  let endpoint := Query.arithAt .mul (smallQuery 2) (Query.arithAt .div slot (smallQuery 2))
  let arm := Query.arithAt .mod slot (smallQuery 2)
  let g : InnerBaseFields :=
    ⟨request f.pair,request f.monomial,request f.outerSubset,request f.swap,
      request f.factor,request f.innerSubset,request f.modulus,endpoint⟩
  (phiEdgeRead arm g).guard (switchActiveQuery g.modulus (maskCardQuery 5 g.innerSubset) g.endpoint)

def phiSlotEmitter (k : ℕ) (f : InnerBaseFields) : Transducer :=
  indexedCandidateBank k f.modulus (phiSlotCandidate k f)

theorem phiSlotEmitter_output (k : ℕ) (c : ActiveChain) (old : c.Register → ℕ)
    (J : Fin (nPairs c)) (x : (pairData c J).InnerIdx)
    (S : CatalystSplitting.Subsets ((pairData c J).tOf x+2))
    (f : InnerBaseFields) (t : Input) (b : ℕ) (room : b < (t.length+2)^k)
    (jVal : f.pair.eval t b = J.val) (mVal : f.monomial.eval t b = x.1.val.val)
    (sVal : f.outerSubset.eval t b = subsetName x.2.1)
    (tVal : f.swap.eval t b = x.2.2.1.val.val)
    (rVal : f.factor.eval t b = factorName (fun w : ActiveY c J => old w.val) ((pairData c J).litOf x))
    (iVal : f.innerSubset.eval t b = subsetName S)
    (nVal : f.modulus.eval t b = 2^((pairData c J).tOf x+2)) :
    ∃ rows : List (List (Sym c)),
      rows.Perm (rename (ownSym c J) (dqR ((pairData c J).catIn x S) ((pairData c J).kinCoord x S))) ∧
      indexedOutput k (phiSlotEmitter k f) t b =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName old)))) := by
  let P := pairData c J
  let h := Kernels.inner_hk (P.tOf x)
  let n := 2^(P.tOf x+2)
  let term := phiEdgeTerm c J x S ∘ innerEdgeOf h S
  let spec := fun j => (phiEdgeKey h S j).map term
  let rows := ((List.range n).filterMap (phiEdgeKey h S)).map term
  refine ⟨rows,?_,?_⟩
  · have perm := ((phiEdgeKeys_perm h S).map (innerEdgeOf h S)).trans (innerEdgeKeys_perm h S)
    have dest : rename (ownSym c J) (dqR (P.catIn x S) (P.kinCoord x S)) =
        (Popout.switchEdges h S).toList.map (phiEdgeTerm c J x S) := by
      simp only [rename,dqR,edgePoly,quadPoly,List.map_map,Function.comp_def,
        Prod.map_fst,Prod.map_snd,List.map_cons,List.map_nil]
      rfl
    rw [dest]
    simpa only [rows,term,List.map_map] using perm.map (phiEdgeTerm c J x S)
  · have mapSpec : (List.range n).filterMap spec = rows := by
      simp only [spec,rows,List.map_filterMap]
    rw [← mapSpec]
    apply indexedCandidateBank_output k f.modulus _ t b n room spec _ nVal
    intro j hj
    let d := f.modulus.outputDegree
    let pos := addressOf t d b j
    let u : ZMod (2^(P.tOf x+2)) := (2*(j/2) : ℕ)
    let a := decide (j%2=1)
    let lift := fun q => Query.reindex q (packedRequest k d)
    let off := packedOffset k d
    let endpoint := Query.arithAt .mul (smallQuery 2) (Query.arithAt .div off (smallQuery 2))
    let arm := Query.arithAt .mod off (smallQuery 2)
    let g : InnerBaseFields :=
      ⟨lift f.pair,lift f.monomial,lift f.outerSubset,lift f.swap,lift f.factor,lift f.innerSubset,lift f.modulus,endpoint⟩
    have cap : n < (t.length+2)^d := by
      change 2^(P.tOf x+2) < _
      rw [← nVal]
      exact f.modulus.eval_lt t b
    obtain ⟨req,offset⟩ := packedSplit_eval k d t b j room (hj.trans cap)
    have replay (q : Query) : (lift q).eval t pos = q.eval t b := by
      simp only [lift,Query.eval,pos,req]
    have point : endpoint.eval t pos = u.val := by
      rw [phiKey_val j hj]
      simp only [endpoint,Query.eval,Arith.eval,smallQuery_eval,off,pos,offset]
    have phase : arm.eval t pos = a.toNat := by
      simp only [arm,Query.eval,Arith.eval,smallQuery_eval,off,pos,offset,a]
      have rem := Nat.mod_lt j (by decide : 0 < 2)
      by_cases one : j%2=1
      · simp [one]
      · have zero : j%2=0 := by omega
        simp [zero]
    have even : Popout.oddBit h u = false := by
      rw [oddBit_eq,phiKey_val j hj,decide_eq_false_iff_not]
      omega
    have subsetVal : g.innerSubset.eval t pos = subsetName S := (replay _).trans iVal
    have sizeVal : g.modulus.eval t pos = n := (replay _).trans nVal
    have guard := switchActiveQuery_eval h S u g.modulus (maskCardQuery 5 g.innerSubset) endpoint t pos
      sizeVal (maskCardQuery_subset_eval _ _ _ _ _ (innerArity_le_five x) subsetVal) point
    have emit := phiEdgeRead_matches c old J x S u a g arm t pos ((replay _).trans jVal)
      ((replay _).trans mVal) ((replay _).trans sVal) ((replay _).trans tVal) ((replay _).trans rVal)
      subsetVal sizeVal point phase
    have checked := TermQuery.guard_matches t pos (factorSymbolicName old) _ _ _ _ guard emit
    have live :
        innerEdgeLive h S (u,a) ↔ (P.catIn x S).B u ≠ ((P.catIn x S).A*(P.catIn x S).B*(P.catIn x S).A) u :=
      ⟨fun he => he.2,fun he => ⟨even,he⟩⟩
    change (phiSlotCandidate k f).Matches t pos _ (spec j)
    have jFit : j < 2^(P.tOf x+2) := hj
    have target : spec j =
        if (P.catIn x S).B u ≠ ((P.catIn x S).A*(P.catIn x S).B*(P.catIn x S).A) u then
          some (term (u,a)) else none := by
      change (if j < 2^(P.tOf x+2) ∧ innerEdgeLive h S (u,a) then some (u,a) else none).map term = _
      simp only [live,jFit,true_and]
      split <;> rfl
    rw [target]
    simpa only [phiSlotCandidate,g,off,lift,endpoint,arm,d,term,Function.comp_def,decide_eq_true_eq]
      using checked

end

end DepthReduction.Uniform.TerminalMergeSchedule

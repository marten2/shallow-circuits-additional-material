module

public import DepthReduction.Uniform.TerminalMergeBankAssemble
public import DepthReduction.Uniform.TerminalMergeSecondMultiplicity

/-! # Source names for combined label writes

Enumerating numerical names below the unary tape size is sufficient.
A name is selected only when it lies on the left cut and is read by
the left bank. This test rejects names outside the active register.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalNameFlatten TerminalMergeRecords TerminalMergeReceiver
  TerminalSeedSerialize TerminalMergeBanks

noncomputable section

abbrev LabelWire (c : ActiveChain) (J : Fin (nPairs c)) :=
  {a : (pairData c J).Y // (pairData c J).side a = .y0}

def labelReadQuery (pair wire : Query) : Query :=
  .reindex (andQuery (atPairRow true false 0) (atPairRow false false 0)) (clockWireAddress pair wire)

def labelReadRaw (cuts : List (List ℕ)) (banks : NamedBanks) (j name : ℕ) : Bool :=
  rawCut cuts (2*j) name && rawUse banks (2*j) name

theorem labelReadQuery_eval (cuts : List (List ℕ)) (banks : NamedBanks)
    (pair wire : Query) (t : Input) (i j a : ℕ) (raw : t = mergeTape cuts banks)
    (jVal : pair.eval t i = j) (aVal : wire.eval t i = a)
    (fitJ : j ≤ t.length) (fitA : a < t.length+1) :
    (labelReadQuery pair wire).eval t i = (labelReadRaw cuts banks j a).toNat := by
  have h := andQuery_eval
    (atPairRow_eval cuts banks true false 0 j a (by simpa [raw] using fitJ) (by simpa [raw] using fitA) (by decide))
    (atPairRow_eval cuts banks false false 0 j a (by simpa [raw] using fitJ) (by simpa [raw] using fitA) (by decide))
  rw [labelReadQuery,Query.eval,clockWireAddress_eval,jVal,aVal,raw]
  change (andQuery (atPairRow true false 0) (atPairRow false false 0)).eval _ (mergePosition _ j a) = _
  simpa only [pairRowIndex,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero,labelReadRaw] using h

theorem rawUse_register (c : ActiveChain) (name : c.Name → ℕ) (i a : ℕ)
    (hit : rawUse (encodedBanks c name) i a = true) : ∃ r : c.Register, name r.val = a := by
  unfold rawUse at hit
  cases h : (encodedBanks c name)[i]? with
  | none => simp [h,usesBank] at hit
  | some bank =>
    rw [h,Option.getD_some] at hit
    obtain ⟨term,termMem,yes⟩ := List.any_eq_true.mp hit
    obtain ⟨m,mMem,mVal⟩ := List.any_eq_true.mp yes
    have bankMem : bank ∈ encodedBanks c name := List.mem_iff_getElem?.mpr ⟨i,h⟩
    obtain ⟨b,bMem,rfl⟩ := List.mem_map.mp bankMem
    obtain ⟨clause,clauseMem,rfl⟩ := List.mem_map.mp termMem
    obtain ⟨wire,wireMem,rfl⟩ := List.mem_map.mp mMem
    exact ⟨⟨wire,c.mem_wires bMem clauseMem wireMem⟩,of_decide_eq_true mVal⟩

theorem labelReadRaw_iff (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c)
    (J : Fin (nPairs c)) (a : ℕ) :
    labelReadRaw cuts (encodedBanks c name) J.val a = true ↔
      ∃ w : LabelWire c J, name w.val.val.val = a := by
  constructor
  · intro on
    obtain ⟨cut,read⟩ := Bool.and_eq_true_iff.mp on
    obtain ⟨r,hr⟩ := rawUse_register c name _ _ read
    rw [← hr,table] at cut
    rw [← hr,rawUse_encoded c name inj] at read
    have live : inPair c J r.val = true := by simp [inPair,cut,read]
    let w : ActiveY c J := ⟨r,live⟩
    have side : ySide c J w = .y0 := (ySide_y0).mpr cut
    exact ⟨⟨w,side⟩,hr⟩
  · rintro ⟨w,rfl⟩
    let r : c.Register := w.val.val
    have left : c.cut (2*J.val) r.val = true := (ySide_y0).mp w.property
    have unique (offset : ℕ) (positive : 0 < offset) :
        c.cut (2*J.val+offset) r.val = false := by
      cases hit : c.cut (2*J.val+offset) r.val
      · rfl
      · have h := hd.unique r.val _ _ left hit
        omega
    have live : inPair c J r.val = true := w.val.property
    have reads : uses c (2*J.val) r.val = true := by
      simpa only [inPair,left,unique 1 (by decide),unique 2 (by decide),Bool.true_and,
        Bool.or_false,Bool.false_and] using live
    change (rawCut cuts (2*J.val) (name r.val) && rawUse (encodedBanks c name) (2*J.val) (name r.val)) = true
    rw [table _ r,rawUse_encoded c name inj,left,reads]
    rfl

def labelPortQuery (j a : Query) : Query :=
  pairQuery (smallQuery 1) (pairQuery j (pairQuery (smallQuery 1) a))

def labelCopyQuery (j a : Query) : Query :=
  pairQuery (smallQuery 2) (pairQuery j (pairQuery (smallQuery 4) a))

theorem labelPortQuery_eval (c : ActiveChain) (old : c.Register → ℕ) (J : Fin (nPairs c))
    (w : (pairData c J).Y) (j a : Query) (t : Input) (i : ℕ)
    (jVal : j.eval t i = J.val) (aVal : a.eval t i = old w.val) :
    (labelPortQuery j a).eval t i = symbolicName old (pairPos c J (.port w)) := by
  simp only [labelPortQuery,pairQuery_eval,smallQuery_eval,jVal,aVal]
  rfl

theorem labelCopyQuery_eval (c : ActiveChain) (old : c.Register → ℕ) (J : Fin (nPairs c))
    (w : LabelWire c J) (j a : Query) (t : Input) (i : ℕ)
    (jVal : j.eval t i = J.val) (aVal : a.eval t i = old w.val.val) :
    (labelCopyQuery j a).eval t i = symbolicName old (ownSym c J (.lab w)) := by
  simp only [labelCopyQuery,pairQuery_eval,smallQuery_eval,jVal,aVal]
  rfl

def labelCrossQuery (pair wire : Query) : Query :=
  .reindex twoSidedQuery (clockWireAddress pair wire)

theorem labelCrossQuery_eval (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (J : Fin (nPairs c)) (r : c.Register) (pair wire : Query) (t : Input) (i : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name))
    (jVal : pair.eval t i = J.val) (aVal : wire.eval t i = name r.val) :
    (labelCrossQuery pair wire).eval t i = (isTwoSided c J r.val).toNat := by
  have route := (pairFieldQueries_eval cuts (encodedBanks c name) J.val (name r.val)
    (encodedPairIndex_fits c name cuts J) (encodedName_fits c name cuts r)).2.1
  rw [labelCrossQuery,Query.eval,clockWireAddress_eval,jVal,aVal,raw]
  change twoSidedQuery.eval _ (mergePosition _ J.val (name r.val)) = _
  rw [route]
  simp only [rawTwoSided,isTwoSided,table _ r,rawUse_encoded c name inj]

private theorem pairDataPos_old (c : ActiveChain) (J : Fin (nPairs c)) (a : ActiveY c J)
    (notCross : isTwoSided c J a.val.val = false) :
    pairPos c J (PairWire.data (P := pairData c J) a) = Sym.old a.val := by
  change dataPosN c J J.isLt a = _
  rcases J with ⟨_ | j, h⟩
  · rfl
  · simp only [dataPosN,notCross,Bool.false_eq_true,dite_false]

theorem betaInput_old (c : ActiveChain) (hd : IsHD c) {j : ℕ}
    (a : ActiveY c (j+1)) (cross : isTwoSided c (j+1) a.val.val = true) (hj : j < nPairs c) :
    pairPos c ⟨j,hj⟩ (PairWire.data (P := pairData c j) (prevY a cross)) = Sym.old a.val := by
  have current : c.cut (2*(j+1)) a.val.val = true := ((isTwoSided_iff (c := c) _ _).mp cross).1
  have cutBefore : c.cut (2*j) a.val.val = false := by
    cases h : c.cut (2*j) a.val.val
    · rfl
    · have e := hd.unique a.val.val _ _ h current
      omega
  apply pairDataPos_old
  simp [isTwoSided,prevY,cutBefore]

/-- The higher-degree incoming part of a label. The native beta term
is accounted for separately in the affine word. -/
def labelNonlinear (c : ActiveChain) : (j : ℕ) → j < nPairs c → ActiveY c j → LabelCtx → Poly (Sym c)
  | 0, _, _, _ => []
  | j+1, hj, a, ctx =>
    if h : isTwoSided c (j+1) a.val.val = true then
      m2AtR c ⟨j,by omega⟩ (ctxRecv c j a.val ctx) (prevY a h)
    else []

def affineLabel (c : ActiveChain) (J : Fin (nPairs c)) (a : ActiveY c J) : Poly (Sym c) :=
  lit (pairPos c J (.port a)) ++ (if isTwoSided c J a.val.val then lit (.old a.val) else [])

theorem v0Sym_affine (c : ActiveChain) (hd : IsHD c) (J : Fin (nPairs c)) (a : ActiveY c J)
    (ctx : LabelCtx) :
    v0Sym c J a ctx = affineLabel c J a ++ labelNonlinear c J J.isLt a ctx := by
  rcases J with ⟨_ | j, hj⟩
  · simp [v0Sym,affineLabel,labelNonlinear,aInSym,isTwoSided]
  · by_cases two : isTwoSided c (j+1) a.val.val = true
    · have old := betaInput_old c hd a two (by omega : j < nPairs c)
      simp only [v0Sym,affineLabel,labelNonlinear,aInSym,two,dite_true,ite_true,old,List.append_assoc]
    · simp [v0Sym,affineLabel,labelNonlinear,aInSym,two]

end

end DepthReduction.Uniform.TerminalMergeSchedule

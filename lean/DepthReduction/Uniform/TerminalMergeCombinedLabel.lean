module

public import DepthReduction.Uniform.TerminalMergeCombinedRoutes

/-! # Emit the affine part of the label-write bank

The source schedule ranges over numerical wire names. Each active
left-cut name writes a port term and writes the beta term precisely
when it receives an incoming frame. The nonlinear part uses the
preceding pair's second-stage polynomial and is a separate bank.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank CircuitCode Manuscript Merge Pair PairData TerminalNameFlatten TerminalMergeRecords TerminalMergeReceiver
  TerminalSeedSerialize TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking

noncomputable section

def labelAffineCount : Query := .arithAt .mul strideValue (smallQuery 2)

def labelAffineCandidate (k : ℕ) : TermQuery :=
  let d := labelAffineCount.outputDegree
  let j := packedRequest k d
  let slot := packedOffset k d
  let name := Query.arithAt .div slot (smallQuery 2)
  let beta := Query.arithAt .mod slot (smallQuery 2)
  let crossed := labelCrossQuery j name
  let enable := andQuery (labelReadQuery j name) (orQuery (notQuery beta) crossed)
  let left := chooseQuery beta (pairQuery (smallQuery 0) name) (labelPortQuery j name)
  (⟨smallQuery 2, fun i => if i.val = 0 then left else labelCopyQuery j name⟩ : TermQuery).guard enable

def labelAffineSerializer (k : ℕ) : Transducer :=
  indexedCandidateBank k labelAffineCount (labelAffineCandidate k)

def labelFromName (c : ActiveChain) (name : c.Name → ℕ) (J : Fin (nPairs c)) (a : ℕ) :
    Option (LabelWire c J) := by
  classical
  exact if h : ∃ w : LabelWire c J, name w.val.val.val = a then some h.choose else none

theorem labelFromName_eq_some (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (J : Fin (nPairs c)) (a : ℕ) (w : LabelWire c J) :
    labelFromName c name J a = some w ↔ name w.val.val.val = a := by
  classical
  unfold labelFromName
  split
  · rename_i h
    constructor
    · intro e
      have same : h.choose = w := Option.some.inj e
      exact same ▸ h.choose_spec
    · intro eq
      have same : h.choose = w := Subtype.ext (Subtype.ext (Subtype.ext (inj (h.choose_spec.trans eq.symm))))
      rw [same]
  · rename_i h
    exact ⟨by simp,fun e => (h ⟨w,e⟩).elim⟩

def labelAffineAt (c : ActiveChain) (J : Fin (nPairs c)) (w : LabelWire c J) (beta : ℕ) :
    Option (List (Sym c)) :=
  let dest := ownSym c J (.lab w)
  if beta = 0 then some [pairPos c J (.port w.val),dest]
  else if isTwoSided c J w.val.val.val then some [.old w.val.val,dest]
  else none

def labelAffineSpec (c : ActiveChain) (name : c.Name → ℕ) (J : Fin (nPairs c)) (s : ℕ) :
    Option (List (Sym c)) :=
  (labelFromName c name J (s/2)).bind (fun w => labelAffineAt c J w (s%2))

private theorem labelAffineCount_eval (t : Input) (i : ℕ) :
    labelAffineCount.eval t i = (t.length+1)*2 := by
  simp only [labelAffineCount,Query.eval,Arith.eval,strideValue_eval,smallQuery_eval]

set_option maxHeartbeats 600000 in
theorem labelAffineCandidate_matches (k : ℕ) (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c)
    (J : Fin (nPairs c)) (t : Input) (s : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (fit : J.val < (t.length+2)^k) (small : s < (t.length+1)*2) :
    (labelAffineCandidate k).Matches t (addressOf t labelAffineCount.outputDegree J.val s)
      (symbolicName (fun a => name a.val)) (labelAffineSpec c name J s) := by
  classical
  let d := labelAffineCount.outputDegree
  let pos := addressOf t d J.val s
  let j := packedRequest k d
  let slot := packedOffset k d
  let a := Query.arithAt .div slot (smallQuery 2)
  let beta := Query.arithAt .mod slot (smallQuery 2)
  let crossed := labelCrossQuery j a
  let enable := andQuery (labelReadQuery j a) (orQuery (notQuery beta) crossed)
  let left := chooseQuery beta (pairQuery (smallQuery 0) a) (labelPortQuery j a)
  let q : TermQuery := ⟨smallQuery 2, fun i => if i.val = 0 then left else labelCopyQuery j a⟩
  let R := labelReadRaw cuts (encodedBanks c name) J.val (s/2)
  have sFit : s < (t.length+2)^d := small.trans (labelAffineCount_eval t J.val ▸ labelAffineCount.eval_lt t J.val)
  obtain ⟨jVal,sVal⟩ := packedSplit_eval k d t J.val s fit sFit
  have valA : a.eval t pos = s/2 := by
    change slot.eval t pos / (smallQuery 2).eval t pos = _
    rw [sVal,smallQuery_eval]
  have valB : beta.eval t pos = s%2 := by
    change slot.eval t pos % (smallQuery 2).eval t pos = _
    rw [sVal,smallQuery_eval]
  have roomJ : J.val ≤ t.length := by rw [raw]; exact encodedPairIndex_fits c name cuts J
  have roomA : s/2 < t.length+1 := by omega
  have read := labelReadQuery_eval cuts (encodedBanks c name) j a t pos J.val (s/2) raw jVal valA roomJ roomA
  change (q.guard enable).Matches t pos (symbolicName (fun a => name a.val)) _
  cases found : labelFromName c name J (s/2) with
  | none =>
    have miss : R = false := by
      cases flag : R with
      | false => rfl
      | true =>
        obtain ⟨w,h⟩ := (labelReadRaw_iff c name inj cuts table hd J (s/2)).mp flag
        have e := (labelFromName_eq_some c name inj J (s/2) w).mpr h
        rw [found] at e
        cases e
    change (q.guard enable).Matches t pos _ ((labelFromName c name J (s/2)).bind _)
    rw [found,Option.bind_none]
    change enable.eval t pos * q.arity.eval t pos = 0
    change ((labelReadQuery j a).eval t pos * (orQuery (notQuery beta) crossed).eval t pos) *
      q.arity.eval t pos = 0
    change (labelReadQuery j a).eval t pos = R.toNat at read
    simp only [read,miss,Bool.toNat_false,Nat.zero_mul]
  | some w =>
    let r : c.Register := w.val.val
    have old : name r.val = s/2 := (labelFromName_eq_some c name inj J (s/2) w).mp found
    have live : R = true := (labelReadRaw_iff c name inj cuts table hd J (s/2)).mpr ⟨w,old⟩
    have va : a.eval t pos = name r.val := valA.trans old.symm
    have cross := labelCrossQuery_eval c name inj cuts table J r j a t pos raw jVal va
    have bit : beta.eval t pos = (decide (s%2 = 1)).toNat := by
      rw [valB]
      by_cases h : s%2 = 1
      · simp [h]
      · have z : s%2 = 0 := by omega
        simp [z]
    have enableEq := andQuery_eval (read.trans (congrArg Bool.toNat live))
      (orQuery_eval (notQuery_eval bit) cross)
    have port := labelPortQuery_eval c (fun a => name a.val) J w.val j a t pos jVal va
    have copy := labelCopyQuery_eval c (fun a => name a.val) J w j a t pos jVal va
    have leftEq : left.eval t pos = if s%2 = 1 then
        symbolicName (fun a => name a.val) (.old r) else symbolicName (fun a => name a.val) (pairPos c J (.port w.val)) := by
      dsimp only [left]
      rw [chooseQuery_eval _ _ _ _ _ (bit ▸ Bool.toNat_le _),bit,port,pairQuery_eval,smallQuery_eval,va]
      by_cases h : s%2 = 1 <;> simp [h,symbolicName]
    change (q.guard enable).Matches t pos _ ((labelFromName c name J (s/2)).bind _)
    rw [found,Option.bind_some]
    have active := (rfl : q.arity = smallQuery 2)
    have put (u : Sym c) (hLeft : left.eval t pos = symbolicName (fun a => name a.val) u)
        (hOn : enable.eval t pos = 1) :
        (q.guard enable).Matches t pos (symbolicName (fun a => name a.val))
          (some [u,ownSym c J (.lab w)]) := by
      have width : (q.guard enable).arity.eval t pos = 2 := by
        change enable.eval t pos * q.arity.eval t pos = 2
        rw [hOn,active,smallQuery_eval,Nat.one_mul]
      refine ⟨by simp,by simp,width,?_⟩
      intro i x hx
      fin_cases i
      · simp only [List.getElem?_cons_zero,Option.some.injEq] at hx
        simpa [TermQuery.guard,q,hx] using hLeft
      · simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at hx
        simpa [TermQuery.guard,q,hx] using copy
      · simp at hx
      · simp at hx
    by_cases h : s%2 = 0
    · rw [labelAffineAt,ite_eq_left h]
      apply put
      · simpa [h] using leftEq
      · simpa [h] using enableEq
    · have one : s%2 = 1 := by omega
      unfold labelAffineAt
      rw [ite_eq_right h]
      cases cros : isTwoSided c J r.val
      · simp only [Bool.false_eq_true,ite_false]
        change enable.eval t pos * q.arity.eval t pos = 0
        have off : enable.eval t pos = 0 := by simpa [one,cros] using enableEq
        rw [off,Nat.zero_mul]
      · simp only [ite_true]
        apply put
        · simpa [one] using leftEq
        · simpa [one,cros] using enableEq

def affineWriteBank (c : ActiveChain) (J : Fin (nPairs c)) : Poly (Sym c) :=
  (Finset.univ : Finset (LabelWire c J)).toList.flatMap fun w =>
    Bank.mul (affineLabel c J w.val) (lit (ownSym c J (.lab w)))

def nonlinearWriteBank (c : ActiveChain) (J : Fin (nPairs c)) : Poly (Sym c) :=
  (Finset.univ : Finset (LabelWire c J)).toList.flatMap fun w =>
    Bank.mul (labelNonlinear c J J.isLt w.val .write) (lit (ownSym c J (.lab w)))

private theorem affineLabelAt_write (c : ActiveChain) (J : Fin (nPairs c)) (w : LabelWire c J) :
    (List.range 2).filterMap (labelAffineAt c J w) =
      Bank.mul (affineLabel c J w.val) (lit (ownSym c J (.lab w))) := by
  rw [show List.range 2 = [0,1] by decide]
  cases cross : isTwoSided c J w.val.val.val <;>
    simp [labelAffineAt,affineLabel,cross,Bank.lit,Bank.mul]

private theorem labelChart_perm (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (J : Fin (nPairs c)) :
    ((List.range ((mergeTape cuts (encodedBanks c name)).length+1)).filterMap
      (labelFromName c name J)).Perm (Finset.univ : Finset (LabelWire c J)).toList := by
  classical
  have distinct : ((List.range ((mergeTape cuts (encodedBanks c name)).length+1)).filterMap
      (labelFromName c name J)).Nodup := by
    apply List.Nodup.filterMap _ List.nodup_range
    intro a b w ha hb
    exact ((labelFromName_eq_some c name inj J a w).mp ha).symm.trans
      ((labelFromName_eq_some c name inj J b w).mp hb)
  apply (List.perm_ext_iff_of_nodup distinct (Finset.nodup_toList _)).mpr
  intro w
  simp only [Finset.mem_toList,Finset.mem_univ,iff_true,List.mem_filterMap,List.mem_range]
  exact ⟨_,encodedName_fits c name cuts w.val.val,(labelFromName_eq_some c name inj J _ w).mpr rfl⟩

theorem labelAffineSpec_perm (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (J : Fin (nPairs c)) :
    let slots := (mergeTape cuts (encodedBanks c name)).length+1
    ((List.range (slots*2)).filterMap (labelAffineSpec c name J)).Perm (affineWriteBank c J) := by
  let rows := (mergeTape cuts (encodedBanks c name)).length+1
  have split := filterMap_grouped rows 2 (by decide) (fun i j =>
    (labelFromName c name J i).bind (fun w => labelAffineAt c J w j))
  change ((List.range (rows*2)).filterMap (fun s =>
    (labelFromName c name J (s/2)).bind (fun w => labelAffineAt c J w (s%2)))).Perm _
  rw [split]
  let term := fun w : LabelWire c J => Bank.mul (affineLabel c J w.val) (lit (ownSym c J (.lab w)))
  have h (xs : List ℕ) :
      xs.flatMap (fun j => (List.range 2).filterMap fun i =>
        (labelFromName c name J j).bind (fun w => labelAffineAt c J w i)) =
      (xs.filterMap (labelFromName c name J)).flatMap term := by
    induction xs with
    | nil => rfl
    | cons a as ih =>
      cases hw : labelFromName c name J a <;> simp [hw,ih,term,affineLabelAt_write]
  rw [h]
  exact (labelChart_perm c name inj cuts J).flatMap (fun w _ => List.Perm.refl (term w))

theorem labelAffineSerializer_output (k : ℕ) (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c)
    (J : Fin (nPairs c)) (t : Input) (raw : t = mergeTape cuts (encodedBanks c name))
    (fit : J.val < (t.length+2)^k) :
    ∃ emitted : Poly (Sym c), emitted.Perm (affineWriteBank c J) ∧
      indexedOutput k (labelAffineSerializer k) t J.val =
        Input.ofList (putBank (emitted.map (List.map (symbolicName (fun a => name a.val))))) := by
  let emitted := (List.range ((t.length+1)*2)).filterMap (labelAffineSpec c name J)
  refine ⟨emitted,?_,?_⟩
  · rw [show emitted = (List.range ((t.length+1)*2)).filterMap (labelAffineSpec c name J) from rfl,raw]
    exact labelAffineSpec_perm c name inj cuts J
  · exact indexedCandidateBank_output _ _ _ _ _ _ fit _ _ (labelAffineCount_eval t J.val)
      (fun s hs => labelAffineCandidate_matches k c name inj cuts table hd J t s raw fit hs)

private theorem affineAppend_perm {A B : Type} (ls : List A) (f g : A → List B) :
    (ls.flatMap f ++ ls.flatMap g).Perm (ls.flatMap fun a => f a ++ g a) := by
  induction ls with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons,List.append_assoc]
    apply List.Perm.append_left
    have swap : (as.flatMap f ++ g a ++ as.flatMap g).Perm
        (g a ++ as.flatMap f ++ as.flatMap g) := List.perm_append_comm.append_right _
    have move : (as.flatMap f ++ (g a ++ as.flatMap g)).Perm
        (g a ++ (as.flatMap f ++ as.flatMap g)) := by simpa only [List.append_assoc] using swap
    exact move.trans (ih.append_left (g a))

theorem labelWrite_parts_perm (c : ActiveChain) (hd : IsHD c) (J : Fin (nPairs c)) :
    (affineWriteBank c J ++ nonlinearWriteBank c J).Perm (labWriteSym c J) := by
  unfold affineWriteBank nonlinearWriteBank labWriteSym
  rw [Bank.sum,List.flatten_eq_flatMap,List.flatMap_map]
  apply (affineAppend_perm _ _ _).trans
  apply (List.Perm.refl _).flatMap
  intro w _
  rw [v0Sym_affine c hd]
  simp only [Bank.mul,List.flatMap_append,id_eq,List.Perm.refl]

theorem labelAffineSerializer_nocross (k : ℕ) (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c)
    (J : Fin (nPairs c)) (t : Input) (raw : t = mergeTape cuts (encodedBanks c name))
    (fit : J.val < (t.length+2)^k) (nocross : ∀ w : LabelWire c J, isTwoSided c J w.val.val.val = false) :
    ∃ emitted : Poly (Sym c), emitted.Perm (labWriteSym c J) ∧
      indexedOutput k (labelAffineSerializer k) t J.val =
        Input.ofList (putBank (emitted.map (List.map (symbolicName (fun a => name a.val))))) := by
  obtain ⟨out,perm,bytes⟩ := labelAffineSerializer_output k c name inj cuts table hd J t raw fit
  have vanish : nonlinearWriteBank c J = [] := by
    unfold nonlinearWriteBank
    apply List.flatMap_eq_nil_iff.mpr
    intro w _
    have empty : labelNonlinear c J J.isLt w.val .write = [] := by
      cases J with
      | mk j h =>
        cases j <;> simp [labelNonlinear,nocross w]
    simp [empty,Bank.mul]
  have full := labelWrite_parts_perm c hd J
  rw [vanish,List.append_nil] at full
  exact ⟨out,perm.trans full,bytes⟩

end

end DepthReduction.Uniform.TerminalMergeSchedule

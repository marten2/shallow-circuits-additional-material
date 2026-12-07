module

public import DepthReduction.Uniform.TerminalMergeKappaOne

/-! # Enumerate every selected κ₁ label occurrence of a raw pair -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeBanks TerminalMergeReceiver TerminalMergeRecords
  TerminalSeedSerialize TerminalNameFlatten TerminalSerializedChain
  ShorProductCoefficientStream ShorProductExtensionPacking ShorWideStream

noncomputable section

open scoped Classical

set_option backward.isDefEq.respectTransparency false

def kappaCount (k bound : ℕ) (pair : Query) : Query :=
  .arithAt .mul (.arithAt .mul (bankSizeQuery k pair) (smallQuery (2^bound))) (smallQuery (bound+1))

def kappaDecode (P : PairData) (bound mono mask literal : ℕ) : Option (KappaOneKey P) :=
  if hit : mono < P.D1.length then
    let d := (P.D1.get ⟨mono,hit⟩).length
    if fit : inRectangle bound d mask literal 0 then
      let m : P.T1 := ⟨⟨mono,hit⟩,List.ne_nil_of_length_pos (by have h := fit.2.1; omega)⟩
      let S := subsetFromName d mask fit.2.2.1 fit.2.2.2.1
      let p : Fin d := ⟨literal,fit.2.1⟩
      some ⟨m,S,p⟩
    else none
  else none

def kappaSlotDecode (P : PairData) (bound j : ℕ) : Option (KappaOneKey P) :=
  kappaDecode P bound (j/(bound+1)/2^bound) (j/(bound+1)%2^bound) (j%(bound+1))

def kappaSlotEmitter (k bound : ℕ) (pair : Query) : Transducer :=
  let d := (kappaCount k bound pair).outputDegree
  let pair := Query.reindex pair (packedRequest k d)
  let ord := packedOffset k d
  let slot := Query.arithAt .mul ord (smallQuery (2^bound))
  let K := k+d
  indexedVariableChoice K (slotGuard bound K pair slot)
    (kappaOnePair K bound pair (monomialOrdinal bound slot) (subsetOrdinal bound slot) (literalOrdinal bound slot))
    (indexedUnaryValue K (smallQuery 0))

def kappaEmitter (k bound : ℕ) (pair : Query) : Transducer :=
  phiFlatten k (kappaCount k bound pair) (kappaSlotEmitter k bound pair)

private theorem decode_kappa_source (P : PairData) (bound m s p : ℕ) (x : KappaOneKey P)
    (valid : kappaDecode P bound m s p = some x) :
    x.1.val.val = m ∧ subsetName x.2.1 = s ∧ x.2.2.val = p := by
  unfold kappaDecode at valid
  split at valid
  · dsimp only at valid
    split at valid
    · rename_i active
      cases valid
      exact ⟨rfl,subsetFromName_spec _ s active.2.2.1 active.2.2.2.1,rfl⟩
    · cases valid
  · cases valid

private theorem kappaDecode_test (P : PairData) (bound m s p : ℕ) :
    ((kappaDecode P bound m s p).isSome).toNat =
      if h : m < P.D1.length then (decide (inRectangle bound (P.D1.get ⟨m,h⟩).length s p 0)).toNat else 0 := by
  unfold kappaDecode
  by_cases h : m < P.D1.length
  · rw [dite_eq_left h,dite_eq_left h]
    dsimp only
    by_cases fit : inRectangle bound (P.D1.get ⟨m,h⟩).length s p 0
    · rw [dite_eq_left fit,decide_eq_true fit]
      rfl
    · rw [dite_eq_right fit,decide_eq_false fit]
      rfl
  · rw [dite_eq_right h,dite_eq_right h]
    rfl

private theorem kappaKeys_perm (P : PairData) (bound : ℕ) (left : ∀ a : P.T1, P.k1 a ≤ bound) :
    ((List.range (P.D1.length*2^bound*(bound+1))).filterMap (kappaSlotDecode P bound)).Perm
      (Finset.univ : Finset (KappaOneKey P)).toList := by
  let u := 2^bound
  let v := bound+1
  apply (List.perm_ext_iff_of_nodup _ (Finset.nodup_toList _)).mpr
  · intro x
    simp only [List.mem_filterMap,List.mem_range,Finset.mem_toList,Finset.mem_univ,iff_true]
    let m := x.1.val.val
    let s := subsetName x.2.1
    let p := x.2.2.val
    have sFit : s < u := (subsetName_lt x.2.1).trans_le (Nat.pow_le_pow_right (by decide) (left x.1))
    have pFit : p < v := x.2.2.isLt.trans_le ((left x.1).trans (Nat.le_succ _))
    let j := (m*u+s)*v+p
    have posU : 0 < u := Nat.two_pow_pos _
    have posV : 0 < v := Nat.succ_pos _
    have upper (a b scale digit : ℕ) (ab : a < b) (di : digit < scale) : a*scale+digit < b*scale := by
      calc
        _ < a*scale+scale := Nat.add_lt_add_left di _
        _ = (a+1)*scale := (Nat.succ_mul _ _).symm
        _ ≤ b*scale := Nat.mul_le_mul_right _ ab
    refine ⟨j,upper _ _ _ _ (upper _ _ _ _ x.1.val.isLt sFit) pFit,?_⟩
    have jDiv : j/v = m*u+s := by
      dsimp only [j]
      rw [Nat.mul_comm (m*u+s) v,Nat.mul_add_div posV,Nat.div_eq_of_lt pFit,Nat.add_zero]
    have jMod : j%v = p := by
      dsimp only [j]
      rw [Nat.mul_comm (m*u+s) v,Nat.mul_add_mod,Nat.mod_eq_of_lt pFit]
    change kappaDecode P bound (j/v/u) (j/v%u) (j%v) = some x
    rw [jDiv,jMod,Nat.mul_comm m u,Nat.mul_add_div posU,Nat.div_eq_of_lt sFit,Nat.add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt sFit]
    unfold kappaDecode
    rw [dite_eq_left x.1.val.isLt]
    dsimp only
    have active : inRectangle bound (P.D1.get ⟨m,x.1.val.isLt⟩).length s p 0 :=
      ⟨left x.1,x.2.2.isLt,subsetName_positive x.2.1,subsetName_lt x.2.1,by simp⟩
    rw [dite_eq_left active]
    have setEq : subsetFromName (P.k1 x.1) s active.2.2.1 active.2.2.2.1 = x.2.1 :=
      subsetName_injective (subsetFromName_spec _ _ _ _)
    exact congrArg some (by
      rcases x with ⟨m',S',p'⟩
      have eq : (subsetFromName (P.k1 m') s active.2.2.1 active.2.2.2.1,
          (⟨p,active.2.1⟩ : Fin (P.k1 m'))) = (S',p') :=
        Prod.ext setEq (Fin.ext rfl)
      exact congrArg (Sigma.mk m') eq)
  · apply List.nodup_range.filterMap
    intro i j x hi hj
    obtain ⟨mi,si,pi⟩ := decode_kappa_source P bound _ _ _ x (Option.mem_def.mp hi)
    obtain ⟨mj,sj,pj⟩ := decode_kappa_source P bound _ _ _ x (Option.mem_def.mp hj)
    have a : i/v/u = j/v/u := mi.symm.trans mj
    have b : i/v%u = j/v%u := si.symm.trans sj
    have c : i%v = j%v := pi.symm.trans pj
    have mid : i/v = j/v := by rw [← Nat.div_add_mod (i/v) u,← Nat.div_add_mod (j/v) u,a,b]
    rw [← Nat.div_add_mod i v,← Nat.div_add_mod j v,mid,c]

set_option maxHeartbeats 950000 in
theorem kappaEmitter_output (k bound : ℕ) (pair : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (left : ∀ (K : Fin (nPairs c)) (a : (pairData c K).T1), (pairData c K).k1 a ≤ bound)
    (right : ∀ (K : Fin (nPairs c)) (a : (pairData c K).T2), (pairData c K).k2 a ≤ bound)
    (J : Fin (nPairs c)) (t : Input) (r : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (room : r < (t.length+2)^k)
    (jVal : pair.eval t r = J.val) :
    ∃ rows : Poly (Sym c), rows.Perm (κ1SwSym c J) ∧
      indexedOutput k (kappaEmitter k bound pair) t r =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a => name a.val))))) := by
  let P := pairData c J
  let count := kappaCount k bound pair
  let d := count.outputDegree
  let n := P.D1.length*2^bound*(bound+1)
  let K := k+d
  let pair' := Query.reindex pair (packedRequest k d)
  let slot := Query.arithAt .mul (packedOffset k d) (smallQuery (2^bound))
  let m := monomialOrdinal bound slot
  let s := subsetOrdinal bound slot
  let p := literalOrdinal bound slot
  let guard := slotGuard bound K pair' slot
  let emit := kappaSlotEmitter k bound pair
  let names := factorSymbolicName (fun a : c.Register => name a.val)
  let opt := kappaSlotDecode P bound
  let row := fun x => if kappaOneSelected x then kappaOneRow c J x else []
  let spec := fun i => ((opt i).map row).getD []
  have size : count.eval t r = n := by
    simp only [count,kappaCount,Query.eval,Arith.eval,
      bankSizeQuery_eval k pair c name cuts hd hro J t r raw room jVal,smallQuery_eval,n]
    rfl
  have step (i : Fin n) : ∃ rows : Poly (Sym c), rows.Perm (spec i.val) ∧
      indexedOutput K emit t (addressOf t d r i.val) = Input.ofList (putBank (rows.map (List.map names))) := by
    let atPos := addressOf t d r i.val
    have fits : i.val < (t.length+2)^d := i.isLt.trans (size ▸ count.eval_lt t r)
    have idx : atPos < (t.length+2)^K := by
      simpa only [atPos,K,addressOf,Query.requestAddress,Nat.mod_eq_of_lt room] using
        Query.requestAddress_lt (degree := k) (request := r) fits
    obtain ⟨atReq,atOffset⟩ := packedSplit_eval k d t r i.val room fits
    let v := bound+1
    let u := 2^bound
    let a := i.val/v/u
    let b := i.val/v%u
    let c' := i.val%v
    have subFit : b < u := Nat.mod_lt _ (Nat.two_pow_pos _)
    have litFit : c' < v := Nat.mod_lt _ (Nat.succ_pos _)
    have addr : slot.eval t atPos = slotIndex bound a b c' 0 := by
      have join : (a*u+b)*v+c' = i.val := by
        dsimp only [a,b,c']
        have heal (x y : ℕ) : x/y*y+x%y = x := by rw [Nat.mul_comm,Nat.div_add_mod]
        rw [heal,heal]
      simp only [slot,Query.eval,Arith.eval,atPos,atOffset,smallQuery_eval,slotIndex,Nat.add_zero]
      exact congrArg (· * u) join.symm
    have jCode : pair'.eval t atPos = J.val := (congrArg (pair.eval t) atReq).trans jVal
    have enabled := slotGuard_eval bound K pair' slot c name cuts hd hro J t
      atPos a b c' 0 raw idx jCode addr subFit litFit (Nat.two_pow_pos _)
    have test : guard.eval t atPos = (opt i.val).isSome.toNat := by
      rw [show guard.eval t atPos = _ from enabled]
      exact (kappaDecode_test P bound a b c').symm
    change ∃ rows : Poly (Sym c), rows.Perm (spec i.val) ∧
      indexedOutput K (indexedVariableChoice K guard (kappaOnePair K bound pair' m s p)
        (indexedUnaryValue K (smallQuery 0))) t atPos = _
    rw [indexedVariableChoice_output _ _ _ _ _ _ idx _ test]
    cases e : opt i.val with
    | none =>
      refine ⟨[],by simp [spec,e],?_⟩
      simp only [Option.isSome_none,Bool.false_eq_true,ite_false,List.map_nil]
      rw [indexedUnaryValue_output _ _ _ _ idx,smallQuery_eval]
      rfl
    | some x =>
      obtain ⟨aCode,bCode,pCode⟩ := decode_kappa_source P bound a b c' x e
      obtain ⟨monoVal,maskVal,litVal,_⟩ := slotFields_eval bound a b c' 0 slot t atPos addr
        subFit litFit (Nat.two_pow_pos _)
      simp only [Option.isSome_some,ite_true,spec,e,Option.map_some,Option.getD_some,row]
      exact kappaOnePair_output K bound pair' m s p c name inj cuts table hd hro left right J x t atPos raw idx
        jCode (monoVal.trans aCode.symm) (maskVal.trans bCode.symm) (litVal.trans pCode.symm)
  let blocks := fun i => Classical.choose (step i)
  let rows := (List.finRange n).flatMap blocks
  refine ⟨rows,?_,?_⟩
  · have same := (List.Perm.refl (List.finRange n)).flatMap (fun i _ => (Classical.choose_spec (step i)).1)
    apply same.trans
    have indices : (List.finRange n).map Fin.val = List.range n := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp only [List.getElem_map,List.getElem_finRange,List.getElem_range,Fin.val_cast]
    have shape : ((List.finRange n).flatMap (fun i => spec i.val)) = ((List.range n).filterMap opt).flatMap row := by
      rw [List.filterMap_eq_flatMap_toList,List.flatMap_assoc,← indices,List.flatMap_map]
      apply List.flatMap_congr
      intro i _
      simp only [spec]
      cases opt i.val <;> simp
    rw [shape]
    apply ((kappaKeys_perm P bound (left J)).flatMap (f := row) (g := row) (fun _ _ => .refl _)).trans
    have del (l : List (KappaOneKey P)) :
        l.flatMap row = (l.filter (fun x => decide (kappaOneSelected x))).flatMap (kappaOneRow c J) := by
      induction l with
      | nil => rfl
      | cons x l ih =>
        by_cases h : kappaOneSelected x <;> simp [row,h,ih]
    rw [del]
    unfold κ1SwSym
    simp only [Bank.sum,List.flatten_eq_flatMap,List.flatMap_map,id_eq]
    apply List.Perm.flatMap
    · apply (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter _) (Finset.nodup_toList _)).mpr
      intro x
      simp [kappaOneSelected]
    · intro x _
      exact List.Perm.refl (kappaOneRow c J x)
  · have result := phiFlatten_output k count emit t r n room size
      (fun i => (blocks i).map (List.map names)) (fun i => (Classical.choose_spec (step i)).2)
    simpa only [kappaEmitter,count,emit,rows,List.map_flatMap] using result

end

end DepthReduction.Uniform.TerminalMergeSchedule

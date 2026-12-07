module

public import DepthReduction.Uniform.TerminalOrdinaryEliminationCutValid
public import DepthReduction.Uniform.ShorCRTBankRank

/-! # Count the actual retired wires in a raw merge frame

The bank scan validates each numeric name before consulting the cut
and retirement bits. Names occurring only in cuts cannot allocate
wires. Counts are taken over pair indices and numeric names, so
repeated occurrences of a wire in the old banks are counted once.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeRecords

set_option maxHeartbeats 250000

open Circuit CircuitCode SerializedScan TerminalNameFlatten TerminalNamedCut TerminalSerializedChain
  Manuscript Merge ShorCRTBankRank

/-- Skip the cut bank, then scan every old monomial bank for the name. -/
def probeRegisterCode : Code 12 :=
  .seq (unary 0 1) (.seq walkBank
    (.seq (.repeat (.arith .sub (.reg 1) (.const 1)) markBank) (.set 0 (.reg 7))))

def probeRegister : Query := .counter ⟨11,3,probeRegisterCode⟩

theorem probeRegister_eval (cuts : List (List ℕ)) (banks : NamedBanks) (index name : ℕ)
    (nameBound : name < (mergeTape cuts banks).length+1)
    (posBound : mergePosition (mergeTape cuts banks) index name < ((mergeTape cuts banks).length+2)^4) :
    probeRegister.eval (mergeTape cuts banks) (mergePosition (mergeTape cuts banks) index name) =
      (banks.any (usesBank name)).toNat := by
  let input := mergeTape cuts banks
  let cap := (input.length+2)^4
  let pos := mergePosition input index name
  have inputRoom : input.length+1 < cap := by
    have h : input.length+2 ≤ cap := by
      simpa [cap] using Nat.pow_le_pow_right (by omega : 0 < input.length+2) (by decide : 1 ≤ (4:ℕ))
    omega
  let hp : 0 < cap := by omega
  have large : 1 < cap := by omega
  let s : Fin 12 → Fin cap := fun _ => ⟨0,hp⟩
  let u := (unary 0 1).run hp input pos s
  let a := walkBank.run hp input pos u
  let front := putNat (banks.length+1)
  let pre := front++putBank cuts
  have header : input = Input.ofList ([]++putNat (banks.length+1)++(cuts::banks).flatMap putBank) := by
    simp only [input,mergeTape,nestedNameTape,putList,List.nil_append,List.length_cons]
  obtain ⟨cur,count,frame⟩ := unary_correct input pos large s 0 1 (by decide) []
    ((cuts::banks).flatMap putBank) (banks.length+1) header (by omega) rfl
  have first : input = Input.ofList (front++putBank cuts++banks.flatMap putBank) := by
    simpa only [front,List.nil_append,List.flatMap_cons,List.append_assoc] using header
  obtain ⟨cursor,keeps⟩ := walkBank_scans input pos large u front (banks.flatMap putBank) cuts first
    (by omega) (by simpa only [front,List.length_nil,Nat.zero_add] using cur)
  have aCur : (a 0).val = pre.length := by simpa only [pre,List.length_append] using cursor
  have aN : (a 1).val = banks.length+1 := (congrArg Fin.val (keeps 1 (by decide))).trans count
  have aFlag : (a 7).val = false.toNat := congrArg Fin.val
    ((keeps 7 (by decide)).trans (frame 7 (by decide) (by decide)))
  have key (h : 0 < cap) (v : Fin 12 → Fin cap) :
      (mergeName.eval h input pos v).val = name :=
    (mergeIndices input index name h v inputRoom nameBound posBound).2
  have edge : ((Expr.arith .sub (.reg 1) (.const 1)).eval hp input pos a).val = banks.length := by
    have n : banks.length+1 < cap := by rw [← aN]; exact (a 1).isLt
    have b : banks.length < cap := by omega
    simp [Expr.eval,Arith.eval,aN,Nat.mod_eq_of_lt large,Nat.mod_eq_of_lt b]
  have tape : input = Input.ofList (pre++banks.flatMap putBank++[]) := by
    simpa only [List.append_nil,pre] using first
  let v := (markBank.run hp input pos)^[((Expr.arith .sub (.reg 1) (.const 1)).eval hp input pos a).val] a
  have answer := (markEntries_correct input pos putBank (usesBank name) markBank
    (markBank_correct input pos name key) large a pre [] banks false tape (by omega) aCur aFlag).2
  change (Function.update v 0 (v 7) 0).val = _
  rw [Function.update_self]
  dsimp only [v]
  rw [edge]
  simpa only [Bool.false_or] using answer

theorem register_name_iff (c : ActiveChain) (name : c.Name → ℕ) (w : ℕ) :
    (encodedBanks c name).any (usesBank w) = true ↔ ∃ a : c.Register, name a.val = w := by
  simp only [encodedBanks,List.any_map,List.any_eq_true,usesBank,usesTerm,Function.comp_def,
    decide_eq_true_eq]
  constructor
  · rintro ⟨b,hb,term,ht,a,ha,eq⟩
    exact ⟨⟨a,by
      simp only [ActiveChain.wires,List.mem_toFinset,List.mem_flatMap,List.mem_flatten]
      exact ⟨b,hb,term,ht,ha⟩⟩,eq⟩
  · rintro ⟨⟨a,ha⟩,rfl⟩
    simp only [ActiveChain.wires,List.mem_toFinset,List.mem_flatMap,List.mem_flatten] at ha
    obtain ⟨b,hb,term,ht,ha⟩ := ha
    exact ⟨b,hb,term,ht,a,ha,rfl⟩

/-- The outer unary header counts the cut bank as well as the old banks. -/
def mergePairCount : Query := .arithAt .div logicalWidthQuery (numeral 2)

theorem mergePairCount_eval (cuts : List (List ℕ)) (banks : NamedBanks) :
    mergePairCount.eval (mergeTape cuts banks) 0 = (banks.length+1)/2 := by
  have header : logicalWidthQuery.eval (mergeTape cuts banks) 0 = banks.length+1 :=
    TerminalOrdinaryElimination.unaryHeader_eval _ _
  simp only [mergePairCount,Query.eval,Arith.eval,numeral_eval,header]

def rawPairSlots : Query := .arithAt .mul mergePairCount strideValue

theorem rawPairSlots_eval (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ)) :
    rawPairSlots.eval (mergeTape cuts (encodedBanks c name)) 0 =
      nPairs c * ((mergeTape cuts (encodedBanks c name)).length+1) := by
  change mergePairCount.eval _ 0 * strideValue.eval _ 0 = _
  rw [mergePairCount_eval,strideValue_eval]
  simp [encodedBanks,nPairs]

/-- Count a Boolean field over the actual registered names of each pair. -/
def countRawPairField (field : Query) : Query :=
  .pullback countOuter rawPairSlots (andQuery probeRegister field)

private theorem unpack (t : Input) (i : ℕ) :
    mergePosition t (i/(t.length+1)) (i%(t.length+1)) = i := by
  unfold mergePosition
  simpa [Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div i (t.length+1)

theorem countRawPairField_eval (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (field : Query)
    (pred : (J : Fin (nPairs c)) → c.Register → Bool)
    (fieldMatches : let t := mergeTape cuts (encodedBanks c name)
      ∀ J a, field.eval t (mergePosition t J.val (name a.val)) = (pred J a).toNat) :
    (countRawPairField field).eval (mergeTape cuts (encodedBanks c name)) 0 =
      Fintype.card (Σ J : Fin (nPairs c), {a : c.Register // pred J a = true}) := by
  classical
  let t := mergeTape cuts (encodedBanks c name)
  let σ := Σ J : Fin (nPairs c), {a : c.Register // pred J a = true}
  let v : Input := ⟨rawPairSlots.eval t 0, fun j => ((andQuery probeRegister field).eval t j.val).testBit 0⟩
  let f : σ → ℕ := fun x => mergePosition t x.1.val (name x.2.val.val)
  have len : v.length = nPairs c * (t.length+1) := rawPairSlots_eval c name cuts
  have address (J : Fin (nPairs c)) (a : c.Register) :
      mergePosition t J.val (name a.val) < v.length := by
    have fit : name a.val < t.length+1 := encodedName_fits c name cuts a
    rw [len]
    change J.val*(t.length+1)+name a.val < _
    calc
      _ < (J.val+1)*(t.length+1) := by rw [Nat.add_mul,Nat.one_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ J.isLt
  have reg (i : ℕ) (hi : i < v.length) :
      probeRegister.eval t i = ((encodedBanks c name).any (usesBank (i%(t.length+1)))).toNat := by
    let j := i/(t.length+1)
    let w := i%(t.length+1)
    have hw : w < t.length+1 := Nat.mod_lt _ (by omega)
    have hj : j < nPairs c := (Nat.div_lt_iff_lt_mul (by omega)).2 (len ▸ hi)
    have enough : j ≤ t.length :=
      encodedPairIndex_fits c name cuts ⟨j,hj⟩
    have bound := mergePosition_bound t j w (by omega) hw
    have eq := probeRegister_eval cuts (encodedBanks c name) j w hw bound
    rwa [show mergePosition t j w = i from unpack t i] at eq
  have bitmap (i : ℕ) (hi : i < v.length) :
      v.read i = (((encodedBanks c name).any (usesBank (i%(t.length+1)))).toNat *
        field.eval t i).testBit 0 := by
    rw [Input.read,dite_eq_left hi]
    change (probeRegister.eval t i * field.eval t i).testBit 0 = _
    rw [reg i hi]
  have pos_div (J : Fin (nPairs c)) (a : c.Register) :
      mergePosition t J.val (name a.val)/(t.length+1) = J.val := by
    have fit : name a.val < t.length+1 := encodedName_fits c name cuts a
    have x := Nat.div_eq_of_lt fit
    unfold mergePosition
    rw [Nat.mul_comm J.val,Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),x,Nat.zero_add]
  have pos_mod (J : Fin (nPairs c)) (a : c.Register) :
      mergePosition t J.val (name a.val)%(t.length+1) = name a.val := by
    have fit : name a.val < t.length+1 := encodedName_fits c name cuts a
    unfold mergePosition
    rw [Nat.mul_comm J.val,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt fit]
  have faithful : Function.Injective f := by
    intro x y he
    have jEq : x.1 = y.1 := by
      apply Fin.ext
      simpa only [f,pos_div] using congrArg (fun i => i/(t.length+1)) he
    rcases x with ⟨j,x⟩
    rcases y with ⟨k,y⟩
    change j = k at jEq
    subst k
    have aEq : x.val.val = y.val.val := inj (by
      simpa only [f,pos_mod] using congrArg (fun i => i%(t.length+1)) he)
    exact congrArg (Sigma.mk j) (Subtype.ext (Subtype.ext aEq))
  have keys : ((Finset.range v.length).filter fun i => v.read i) =
      (Finset.univ : Finset σ).image f := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨hi,active⟩
      let J : Fin (nPairs c) := ⟨i/(t.length+1),(Nat.div_lt_iff_lt_mul (by omega)).2 (len ▸ hi)⟩
      rw [bitmap i hi] at active
      cases hname : (encodedBanks c name).any (usesBank (i%(t.length+1))) with
      | false => simp [hname] at active
      | true =>
        obtain ⟨a,ha⟩ := (register_name_iff c name _).mp hname
        have key : mergePosition t J.val (name a.val) = i := by rw [ha]; exact unpack t i
        rw [← key,pos_mod,fieldMatches J a,(register_name_iff c name _).mpr ⟨a,rfl⟩] at active
        change ((Bool.true.toNat*(pred J a).toNat).testBit 0) = true at active
        have holds : pred J a = true := by
          cases h : pred J a <;> simp [h] at active ⊢
        exact ⟨⟨J,⟨a,holds⟩⟩,key⟩
    · rintro ⟨⟨J,a,ha⟩,rfl⟩
      change mergePosition t J.val (name a.val) < v.length ∧ _
      refine ⟨address J a,?_⟩
      rw [bitmap _ (address J a),pos_mod,fieldMatches J a,ha,
        (register_name_iff c name _).mpr ⟨a,rfl⟩]
      decide
  change countOuter.eval v 0 = _
  rw [countOuter_eval,hits,keys,Finset.card_image_of_injective _ faithful,Finset.card_univ]

/-- Guarding the retirement bit by pair membership excludes idle names. -/
def retiredPairField (r : Ret) : Query := andQuery inPairQuery (retiredFieldQuery r)

def retiredAt (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) (a : c.Register) : Bool :=
  if h : inPair c J.val a.val = true then retActive c J.val r ⟨a,h⟩ else false

theorem inPairQuery_encoded (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (J : Fin (nPairs c)) (a : c.Register) :
    let t := mergeTape cuts (encodedBanks c name)
    inPairQuery.eval t (mergePosition t J.val (name a.val)) = (inPair c J.val a.val).toNat := by
  have h := (pairFieldQueries_eval cuts (encodedBanks c name) J.val (name a.val)
    (encodedPairIndex_fits c name cuts J) (encodedName_fits c name cuts a)).1
  simpa only [rawInPair,table _ a,rawUse_encoded c name inj,Merge.inPair] using h

@[no_expose] def retiredWidthQuery : Query :=
  .addLengths (countRawPairField (retiredPairField .w0Z))
    (.addLengths (countRawPairField (retiredPairField .w1X))
      (.addLengths (countRawPairField (retiredPairField .w1Z))
        (countRawPairField (retiredPairField .w2X))))

private def retiredChart (c : ActiveChain) :
    RetT c ≃ Σ r : Ret, Σ J : Fin (nPairs c), {a : c.Register // retiredAt c J r a = true} where
  toFun x := ⟨x.2.val.1,x.1,⟨x.2.val.2.val,by
    simp only [retiredAt,dite_eq_left x.2.val.2.property]; exact x.2.property⟩⟩
  invFun x := by
    have inside : inPair c x.2.1.val x.2.2.val.val = true := by
      by_contra h
      simpa only [retiredAt,dite_eq_right h,Bool.false_eq_true] using x.2.2.property
    exact ⟨x.2.1,⟨(x.1,⟨x.2.2.val,inside⟩),by
      simpa only [retiredAt,dite_eq_left inside] using x.2.2.property⟩⟩
  left_inv := by rintro ⟨j,⟨r,⟨a,ha⟩⟩,hr⟩; rfl
  right_inv := by rintro ⟨r,j,⟨a,hr⟩⟩; rfl

private theorem sum_retired (f : Ret → ℕ) :
    (∑ r : Ret, f r) = f .w0Z+(f .w1X+(f .w1Z+f .w2X)) := by
  change (∑ r ∈ ({.w0Z,.w1X,.w1Z,.w2X} : Finset Ret), f r) = _
  simp [Finset.sum_insert]

theorem retiredWidthQuery_eval (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) :
    retiredWidthQuery.eval (mergeTape cuts (encodedBanks c name)) 0 = Fintype.card (RetT c) := by
  let t := mergeTape cuts (encodedBanks c name)
  have localWidth (r : Ret) : (countRawPairField (retiredPairField r)).eval t 0 =
      Fintype.card (Σ J : Fin (nPairs c), {a : c.Register // retiredAt c J r a = true}) := by
    apply countRawPairField_eval c name inj cuts _ (fun J a => retiredAt c J r a)
    dsimp only
    intro J a
    have guard := inPairQuery_encoded c name inj cuts table J a
    by_cases inside : inPair c J.val a.val = true
    · have value := retiredFieldQuery_encoded c name inj cuts table J ⟨a,inside⟩ r
      have ready := andQuery_eval guard value
      rw [inside,Bool.true_and] at ready
      rw [retiredAt,dite_eq_left inside]
      exact ready
    · have zero : inPair c J.val a.val = false := Bool.eq_false_iff.mpr inside
      simp [retiredPairField, andQuery,Query.eval,Arith.eval,guard,zero,retiredAt]
  change (countRawPairField (retiredPairField .w0Z)).eval t 0 +
      ((countRawPairField (retiredPairField .w1X)).eval t 0 +
        ((countRawPairField (retiredPairField .w1Z)).eval t 0 +
          (countRawPairField (retiredPairField .w2X)).eval t 0)) = _
  rw [localWidth,localWidth,localWidth,localWidth,Fintype.card_congr (retiredChart c)]
  let fiber := fun r => Σ J : Fin (nPairs c), {a : c.Register // retiredAt c J r a = true}
  have size := @Fintype.card_sigma Ret fiber inferInstance (fun _ => inferInstance)
  change _ = Fintype.card (Sigma fiber)
  rw [size]
  exact (sum_retired (fun r => Fintype.card (fiber r))).symm

end DepthReduction.Uniform.TerminalMergeRecords

namespace DepthReduction.Uniform.TerminalOrdinaryElimination

set_option maxHeartbeats 350000

open Circuit CircuitCode TerminalMergeRecords TerminalNamedCut TerminalNameFlatten
  Manuscript SerializedSeedNames

/-- Read the first merge's retirement allocation directly from the
original serialized ordinary program. -/
def ordinaryRetiredWidthQuery : Query := queryThrough retiredWidthQuery ordinaryEliminatedRaw

theorem ordinaryRetiredWidthQuery_eval {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    ordinaryRetiredWidthQuery.eval (Input.ofList (encode p).bits) 0 =
      Fintype.card (Merge.RetT (Elim.elimChain (orderedRelayChain p))) := by
  let c := Elim.elimChain (orderedRelayChain p)
  let name : c.Name → ℕ := eliminatedName wireName
  let raw := ordinaryEliminatedRaw.output (Input.ofList (encode p).bits)
  have tap : raw = mergeTape (emittedEliminatedCuts p) (encodedBanks c name) :=
    ordinaryEliminatedRaw_output p ordinary
  have ij : Function.Injective name :=
    eliminatedName_injective (c := orderedRelayChain p) (wireName (n := n)) wireName_injective
  have cuts : CutTable c name (emittedEliminatedCuts p) := emittedEliminatedCuts_valid p ordinary
  change retiredWidthQuery.eval raw 0 = Fintype.card (Merge.RetT c)
  rw [tap]
  exact retiredWidthQuery_eval c name ij _ cuts

theorem ordinaryRetiredWidthQuery_workspace :
    ∃ C, ∀ n, ordinaryRetiredWidthQuery.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,ordinaryRetiredWidthQuery.workspaceBits_le⟩

end DepthReduction.Uniform.TerminalOrdinaryElimination

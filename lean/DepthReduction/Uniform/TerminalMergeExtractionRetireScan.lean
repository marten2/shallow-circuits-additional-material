module

public import DepthReduction.Uniform.TerminalMergeExtractionRetireLayout
public import DepthReduction.Uniform.TerminalMergeIndexedPairScan
public import DepthReduction.Uniform.TerminalMergeExteriorResolve

/-! # Emit retirement coordinates used by extraction interactions -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition TerminalInput TerminalMergeRecords
  TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  ShorProductCoefficientStream ShorProductExtensionPacking

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

@[no_expose] def extractionRetireCode (r : Ret) (pair wire : Query) : Query :=
  pairQuery (smallQuery 3) (pairQuery pair (pairQuery (smallQuery (retTag r)) wire))

theorem extractionRetireCode_eval (r : Ret) (pair wire : Query)
    (t : Input) (i : ℕ) {c : ActiveChain} (old : c.Register → ℕ)
    (J : Fin (nPairs c)) (a : ActiveY c J) (valid : retActive c J.val r a = true)
    (pa : pair.eval t i = J.val) (wa : wire.eval t i = old a.val) :
    (extractionRetireCode r pair wire).eval t i =
      factorPositionCode old (.inr (retRes J r a valid)) := by
  rw [extractionRetireCode,pairQuery_eval,pairQuery_eval,pairQuery_eval,smallQuery_eval,smallQuery_eval,pa,wa]
  rfl

theorem extractRetirement_fixed {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c))
    (J : Fin (nPairs c)) (r : Ret) (a : ActiveY c J) (valid : retActive c J.val r a = true) :
    resourceRelabel h (retRes J r a valid) = retRes J r a valid := by
  apply Sum.inr_injective (α := c.Register)
  rw [← receiverRelabel_fresh]
  rfl

private theorem retirementBank_mem {c : ActiveChain} (rows : List (Poly (Pos c)))
    (old : c.Register → ℕ) (inj : Function.Injective old)
    (J : Fin (nPairs c)) (r : Ret) (a : ActiveY c J) (valid : retActive c J.val r a = true) :
    factorPositionCode old (.inr (retRes J r a valid)) ∈
      flatNames (encodedBanks (factorChildChain rows) (factorPositionCode old)) ↔
      retRes J r a valid ∈ retireRoster rows := by
  let code := factorPositionCode old (.inr (retRes J r a valid))
  have tag : hasMergeTag true 0 code = true := by
    change hasMergeTag true 0 (Nat.pair 3 (retName old ⟨J,⟨(r,a),valid⟩⟩)) = true
    simp [hasMergeTag]
  have seen : code ∈ flatNames (encodedBanks (factorChildChain rows) (factorPositionCode old)) ↔
      code ∈ ((flatNames (encodedBanks (factorChildChain rows) (factorPositionCode old))).filter
        (hasMergeTag true 0)).dedup := by simp only [List.mem_dedup,List.mem_filter,tag,and_true]
  rw [seen,retireRoster_codes rows old inj]
  exact List.mem_map_of_injective ((factorPositionCode_injective old inj).comp Sum.inr_injective)

private def extractRetireLowerField (k : ℕ) (banks : Transducer) (target : Query) (r : Ret) : Query :=
  let d := rawPairSlots.outputDegree
  let scan := packedOffset k d
  let key := extractionRetireCode r (.reindex pairIndexValue scan) (.reindex pairNameValue scan)
  let valid := (.reindex (retiredPairField r) scan : Query)
  andQuery valid (andQuery (notQuery (mergeNameOccursQuery (k+d) banks key))
    (lessQuery key (.reindex target (packedRequest k d))))

/-- Four scans of the raw pair rectangle count precisely the unused retire
descriptors preceding an addressed retirement coordinate. -/
@[no_expose] def extractionRetireRankQuery (k : ℕ) (banks : Transducer) (target : Query) : Query :=
  let f := fun r => indexedRawPairCount k (extractRetireLowerField k banks target r)
  .arithAt .add (f .w0Z) (.arithAt .add (f .w1X) (.arithAt .add (f .w1Z) (f .w2X)))

private def extractRetireLower {c : ActiveChain} (old : c.Register → ℕ) (key : ℕ)
    (r : Ret) (J : Fin (nPairs c)) (a : c.Register) : Bool :=
  if hi : inPair c J.val a.val = true then
    if hv : retActive c J.val r ⟨a,hi⟩ = true then
      decide ((Sum.inr (retRes J r ⟨a,hi⟩ hv) : Pos c) ∉ (mergeChain c).wires ∧
        factorPositionCode old (.inr (retRes J r ⟨a,hi⟩ hv)) < key)
    else false
  else false

private theorem extractRetireLowerField_eval (k : ℕ) (banks : Transducer) (target : Query) (r : Ret)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts)
    {bs : List (Poly (Merge.Sym c))} (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks c name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : c.Register => name a.val))))
    (request : ℕ) (room : request < ((mergeTape cuts (encodedBanks c name)).length+2)^k)
    (J : Fin (nPairs c)) (a : c.Register) :
    let t := mergeTape cuts (encodedBanks c name)
    (extractRetireLowerField k banks target r).eval t
      (addressOf t rawPairSlots.outputDegree request (mergePosition t J.val (name a.val))) =
      (extractRetireLower (fun a : c.Register => name a.val) (target.eval t request) r J a).toNat := by
  classical
  let t := mergeTape cuts (encodedBanks c name)
  let old := fun a : c.Register => name a.val
  let named := encodedBanks (factorChildChain rows) (factorPositionCode old)
  let d := rawPairSlots.outputDegree
  let raw := mergePosition t J.val (name a.val)
  let pos := addressOf t d request raw
  let scan := packedOffset k d
  let pair := (.reindex pairIndexValue scan : Query)
  let wire := (.reindex pairNameValue scan : Query)
  let key := extractionRetireCode r pair wire
  have jw := encodedPairIndex_fits c name cuts J
  have aw : name a.val < t.length+1 := encodedName_fits c name cuts a
  have fit : raw < rawPairSlots.eval t 0 := by
    rw [rawPairSlots_eval c name cuts]
    change J.val*(t.length+1)+name a.val < _
    calc
      _ < (J.val+1)*(t.length+1) := by rw [Nat.add_mul,Nat.one_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ J.isLt
  have budget := fit.trans (rawPairSlots.eval_lt t 0)
  have both := packedSplit_eval k d t request raw room budget
  have posRoom : pos < (t.length+2)^(k+d) := by
    dsimp only [pos]
    rw [addressOf,Nat.pow_add]
    calc
      _ < (request+1)*(t.length+2)^d := by
        rw [Nat.add_mul,Nat.one_mul]
        exact Nat.add_lt_add_left budget _
      _ ≤ _ := Nat.mul_le_mul_right _ room
  have pv : pair.eval t pos = J.val := by
    change pairIndexValue.eval t (scan.eval t pos) = _
    rw [both.2]
    exact (pairKey_eval t J.val (name a.val) jw aw).1
  have wv : wire.eval t pos = name a.val := by
    change pairNameValue.eval t (scan.eval t pos) = _
    rw [both.2]
    exact (pairKey_eval t J.val (name a.val) jw aw).2
  have inPairValue := inPairQuery_encoded c name inj cuts table J a
  have validValue : ((.reindex (retiredPairField r) scan : Query)).eval t pos =
      (retiredAt c J r a).toNat := by
    change (retiredPairField r).eval t (scan.eval t pos) = _
    rw [both.2]
    by_cases inside : inPair c J.val a.val = true
    · have value := retiredFieldQuery_encoded c name inj cuts table J ⟨a,inside⟩ r
      change inPairQuery.eval t raw = _ at inPairValue
      change (retiredFieldQuery r).eval t raw = _ at value
      rw [retiredPairField,andQuery_eval inPairValue value,retiredAt,dite_eq_left inside,inside,Bool.true_and]
    · have off := Bool.eq_false_iff.mpr inside
      change inPairQuery.eval t raw = _ at inPairValue
      rw [retiredAt,dite_eq_right inside]
      simp only [retiredPairField,andQuery,Query.eval,Arith.eval,inPairValue,off,Bool.toNat_false,
        Nat.zero_mul]
  change (andQuery (.reindex (retiredPairField r) scan)
    (andQuery (notQuery (mergeNameOccursQuery (k+d) banks key))
      (lessQuery key (.reindex target (packedRequest k d))))).eval t pos = _
  by_cases inside : inPair c J.val a.val = true
  · rw [extractRetireLower,dite_eq_left inside]
    by_cases valid : retActive c J.val r ⟨a,inside⟩ = true
    · rw [dite_eq_left valid]
      let z := retRes J r ⟨a,inside⟩ valid
      have index : key.eval t pos = factorPositionCode old (.inr z) :=
        extractionRetireCode_eval r pair wire t pos old J ⟨a,inside⟩ valid pv wv
      have decoded := mergeNameOccursQuery_eval (k+d) banks key t named bankExact pos posRoom
      rw [index] at decoded
      have bankIff := retirementBank_mem rows old (inj.comp Subtype.val_injective) J r ⟨a,inside⟩ valid
      have fixed := extractRetirement_fixed h J r ⟨a,inside⟩ valid
      have seen := retireRoster_mem_of_transport h rows order z
      change resourceRelabel h (retRes J r ⟨a,inside⟩ valid) ∈ _ ↔ _ at seen
      rw [fixed] at seen
      have decoded' : (mergeNameOccursQuery (k+d) banks key).eval t pos =
          (decide ((Sum.inr z : Pos c) ∈ (mergeChain c).wires)).toNat :=
        decoded.trans (congrArg Bool.toNat (decide_eq_decide.mpr (bankIff.trans seen)))
      have absent : (notQuery (mergeNameOccursQuery (k+d) banks key)).eval t pos =
          (decide ((Sum.inr z : Pos c) ∉ (mergeChain c).wires)).toNat := by
        rw [notQuery_eval decoded']
        by_cases present : (Sum.inr z : Pos c) ∈ (mergeChain c).wires <;> simp [present]
      have smaller : (lessQuery key (.reindex target (packedRequest k d))).eval t pos =
          (decide (factorPositionCode old (.inr z) < target.eval t request)).toNat := by
        rw [lessQuery_eval,index]
        change (decide (_ < target.eval t ((packedRequest k d).eval t pos))).toNat = _
        rw [both.1]
      have go : retiredAt c J r a = true := by simp only [retiredAt,dite_eq_left inside,valid]
      rw [andQuery_eval validValue (andQuery_eval absent smaller),go,Bool.true_and]
      rw [← Bool.decide_and]
    · rw [dite_eq_right valid]
      have zero : ((.reindex (retiredPairField r) scan : Query)).eval t pos = 0 := by
        rw [validValue,retiredAt,dite_eq_left inside,Bool.eq_false_iff.mpr valid]
        rfl
      change ((.reindex (retiredPairField r) scan : Query)).eval t pos * _ = 0
      rw [zero,Nat.zero_mul]
  · rw [extractRetireLower,dite_eq_right inside]
    have zero : ((.reindex (retiredPairField r) scan : Query)).eval t pos = 0 := by
      rw [validValue,retiredAt,dite_eq_right inside]
      rfl
    change ((.reindex (retiredPairField r) scan : Query)).eval t pos * _ = 0
    rw [zero,Nat.zero_mul]


private theorem lowerRetirement_iff {c : ActiveChain} (old : c.Register → ℕ) (key : ℕ)
    (r : Ret) (J : Fin (nPairs c)) (a : c.Register) :
    extractRetireLower old key r J a = true ↔
      ∃ (inside : inPair c J.val a.val = true) (valid : retActive c J.val r ⟨a,inside⟩ = true),
        (Sum.inr (retRes J r ⟨a,inside⟩ valid) : Pos c) ∉ (mergeChain c).wires ∧
        factorPositionCode old (.inr (retRes J r ⟨a,inside⟩ valid)) < key := by
  by_cases inside : inPair c J.val a.val = true
  · rw [extractRetireLower,dite_eq_left inside]
    by_cases valid : retActive c J.val r ⟨a,inside⟩ = true
    · rw [dite_eq_left valid,decide_eq_true_eq]
      exact ⟨fun h => ⟨inside,valid,h⟩, fun ⟨_,_,h⟩ => h⟩
    · simp [valid]
  · simp [extractRetireLower,inside]

private def retireScanCard {c : ActiveChain} (old : c.Register → ℕ) (key : ℕ) :
    (Σ r : Ret, Σ J : Fin (nPairs c), {a : c.Register // extractRetireLower old key r J a = true}) ≃
      {q : InactiveExtractRetire c // extractRetireKey old q < key} := by
  classical
  let source := Σ r : Ret, Σ J : Fin (nPairs c), {a : c.Register // extractRetireLower old key r J a = true}
  let dest := {q : InactiveExtractRetire c // extractRetireKey old q < key}
  let witness (x : source) := (lowerRetirement_iff old key x.1 x.2.1 x.2.2.val).mp x.2.2.property
  let f (x : source) : dest :=
    let inside := (witness x).choose
    let valid := (witness x).choose_spec.choose
    let z := retRes x.2.1 x.1 ⟨x.2.2.val,inside⟩ valid
    ⟨⟨z,rfl,(witness x).choose_spec.choose_spec.1⟩,(witness x).choose_spec.choose_spec.2⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨r,J,⟨a,ha⟩⟩ ⟨r',J',⟨a',ha'⟩⟩ same
    have eq := congrArg (fun q : dest => q.val.val) same
    simp only [f,retRes] at eq
    have eq' := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj eq))
    have hj : J = J' := congrArg Sigma.fst eq'
    subst J'
    have v : r = r' := congrArg (fun (t : RetT c) => t.2.val.1) eq'
    subst r'
    have w : a = a' := congrArg (fun (t : RetT c) => t.2.val.2.val) eq'
    subst a'
    rfl
  · rintro ⟨⟨w,retire,off⟩,lower⟩
    rcases w with r | k | ⟨J,⟨⟨r,a⟩,valid⟩⟩ | b
    all_goals try contradiction
    let value : extractRetireLower old key r J a.val = true :=
      (lowerRetirement_iff old key r J a.val).mpr ⟨a.property,valid,off,lower⟩
    exact ⟨⟨r,J,⟨a.val,value⟩⟩,rfl⟩

private theorem sumRetireKind (f : Ret → ℕ) :
    (∑ r : Ret, f r) = f .w0Z+(f .w1X+(f .w1Z+f .w2X)) := by
  change (∑ r ∈ ({.w0Z,.w1X,.w1Z,.w2X} : Finset Ret), f r) = _
  simp [Finset.sum_insert]

theorem extractionRetireRankQuery_eval (k : ℕ) (banks : Transducer) (target : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts)
    {bs : List (Poly (Merge.Sym c))} (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks c name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : c.Register => name a.val))))
    (request : ℕ) (room : request < ((mergeTape cuts (encodedBanks c name)).length+2)^k) :
    let t := mergeTape cuts (encodedBanks c name)
    let old := fun a : c.Register => name a.val
    (extractionRetireRankQuery k banks target).eval t request =
      (Finset.univ.filter fun q : InactiveExtractRetire c => extractRetireKey old q < target.eval t request).card := by
  let t := mergeTape cuts (encodedBanks c name)
  let old := fun a : c.Register => name a.val
  let key := target.eval t request
  let fiber := fun r => Σ J : Fin (nPairs c), {a : c.Register // extractRetireLower old key r J a = true}
  have localCount (r : Ret) :
      (indexedRawPairCount k (extractRetireLowerField k banks target r)).eval t request =
      Fintype.card (fiber r) :=
    indexedRawPairCount_eval k _ c name inj cuts request room _ (fun J a =>
      extractRetireLowerField_eval k banks target r c name inj cuts table h rows order bankExact request room J a)
  change _ = (Finset.univ.filter (fun q : InactiveExtractRetire c => extractRetireKey old q < key)).card
  let f := fun r => indexedRawPairCount k (extractRetireLowerField k banks target r)
  change (f .w0Z).eval t request + ((f .w1X).eval t request +
    ((f .w1Z).eval t request + (f .w2X).eval t request)) = _
  dsimp only [f]
  rw [localCount,localCount,localCount,localCount,← sumRetireKind (fun r => Fintype.card (fiber r))]
  calc
    _ = Fintype.card (Sigma fiber) := (@Fintype.card_sigma Ret fiber inferInstance (fun _ => inferInstance)).symm
    _ = Fintype.card {q : InactiveExtractRetire c // extractRetireKey old q < key} :=
      Fintype.card_congr (retireScanCard old key)
    _ = _ := Fintype.card_subtype _


private def extractionAllocOrigin (q : Query) : Query := .reindex q (smallQuery 0)

/-- Use the child live-coordinate rank when present and the actual sorted
unused retirement coordinate otherwise. Only the original source and its
already emitted child bank are read. -/
@[no_expose] def extractionRetirePositionQuery (k : ℕ) (banks : Transducer)
    (oldWidth target : Query) : Query :=
  chooseQuery (mergeNameOccursQuery k banks target)
    (mergeFactorDescriptorPositionQuery k banks oldWidth target)
    (.arithAt .add (.arithAt .add (extractionAllocOrigin oldWidth)
      (extractionAllocOrigin (mergeTagCount true 0 banks))) (extractionRetireRankQuery k banks target))

theorem extractionRetirePositionQuery_eval (k : ℕ) (banks : Transducer) (oldWidth target : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : s.chain.Register => name a.val))))
    (oldWidthExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (request : ℕ) (room : request < ((mergeTape cuts (encodedBanks s.chain name)).length+2)^k)
    (J : Fin (nPairs s.chain)) (r : Ret) (a : ActiveY s.chain J)
    (valid : retActive s.chain J.val r a = true)
    (code : target.eval (mergeTape cuts (encodedBanks s.chain name)) request =
      factorPositionCode (fun a : s.chain.Register => name a.val) (.inr (retRes J r a valid))) :
    (extractionRetirePositionQuery k banks oldWidth target).eval
      (mergeTape cuts (encodedBanks s.chain name)) request =
      (extractionAmbient s h rows order (fun a : s.chain.Register => name a.val)
        (inj.comp Subtype.val_injective) (.inr (retRes J r a valid))).val := by
  classical
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let old := fun a : s.chain.Register => name a.val
  let oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let w := retRes J r a valid
  let test := mergeNameOccursQuery k banks target
  have guard : test.eval t request = (decide (w ∈ retireRoster rows)).toNat := by
    rw [mergeNameOccursQuery_eval k banks target t _ bankExact request room,code,
      decide_eq_decide.mpr (retirementBank_mem rows old oldInj J r a valid)]
  unfold extractionRetirePositionQuery
  rw [chooseQuery_eval _ _ _ _ _ (by rw [guard]; exact Bool.toNat_le _),guard]
  have noRelabel : resourceRelabel h w = w := extractRetirement_fixed h J r a valid
  by_cases live : w ∈ retireRoster rows
  · have used : resourceRelabel h w ∈ retireRoster rows := noRelabel ▸ live
    rw [decide_eq_true live,Bool.toNat_true,ite_eq_left rfl,
      mergeFactorDescriptorPositionQuery_retire_eval k s h rows old oldInj banks oldWidth target t request room
        bankExact oldWidthExact w used (by rw [noRelabel]; exact code)]
    exact congrArg Fin.val (extractionAmbient_active s h rows order old oldInj w used).symm
  · rw [decide_eq_false live,Bool.toNat_false,ite_eq_right (by decide : (0 : ℕ) ≠ 1)]
    have unused : (Sum.inr w : Pos c) ∉ (mergeChain c).wires := fun yes =>
      live (noRelabel ▸ (retireRoster_mem_of_transport h rows order w).mpr yes)
    let q : InactiveExtractRetire c := ⟨w,rfl,unused⟩
    have low := extractionRetireNumbering_rank rows (prepHeadNumbering h rows order old oldInj)
      (prepRetireInterval_cover h rows order old oldInj) old oldInj q
    have active : (mergeTagCount true 0 banks).eval t 0 = (retireRoster rows).length := by
      rw [mergeTagCount_eval _ _ banks t _ bankExact,retireRoster_codes rows old oldInj,List.length_map]
    have atZero (value : Query) : (extractionAllocOrigin value).eval t request = value.eval t 0 := by
      change value.eval t ((smallQuery 0).eval t request) = _
      rw [smallQuery_eval]
    change (extractionAllocOrigin oldWidth).eval t request +
      (extractionAllocOrigin (mergeTagCount true 0 banks)).eval t request +
      (extractionRetireRankQuery k banks target).eval t request =
      (activeNames c).length + Fintype.card s.spectators.Wire +
        (extractionFreshNumbering h rows order old oldInj w).val
    rw [atZero,atZero,oldWidthExact,active,
      extractionRetireRankQuery_eval k banks target c name inj cuts table h rows order bankExact request room,code]
    change _ = _ + (extractionRetireNumbering rows (prepHeadNumbering h rows order old oldInj)
      (prepRetireInterval_cover h rows order old oldInj) old oldInj q.val).val
    rw [low,Nat.add_assoc]
    rfl

end

end DepthReduction.Uniform.TerminalMergeReceiver

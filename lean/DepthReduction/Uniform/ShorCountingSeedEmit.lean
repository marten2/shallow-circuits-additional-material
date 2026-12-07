module

public import DepthReduction.Uniform.ShorCountingSeed
public import DepthReduction.Uniform.ShorParityEmit
public import DepthReduction.Uniform.ShorCRTBankQuery
public import DepthReduction.Uniform.TerminalSeedSerializeBank
public import DepthReduction.Uniform.TerminalSerializedChainQueries

/-! # Logarithmic-workspace serialization of the counting seed -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountingSeed

open Circuit CircuitCode SerializedScan ShorProductCandidateTape ShorProductCoefficientStream

/-- Only the number of data bits and the maximum probe width are read.
The last unary field is an unused zero. -/
def seedTape (u K : ℕ) : Input := ShorParityEmit.dimensions u K 0

private def model : Code 3 := .seq (unary 0 1) (unary 0 2)

private def dataCount : Query := .counter ⟨2,1,.seq model (.set 0 (.reg 1))⟩

private def bitWidth : Query := .counter ⟨2,1,.seq model (.set 0 (.reg 2))⟩

private theorem tapeLength (u K : ℕ) : (seedTape u K).length = u+K+3 := by
  simp [seedTape,ShorParityEmit.dimensions,Input.ofList,putNat]
  omega

private theorem readShape (u K p : ℕ) :
    dataCount.eval (seedTape u K) p = u ∧ bitWidth.eval (seedTape u K) p = K := by
  let t := seedTape u K
  let cap := (t.length+2)^2
  have big : t.length+2 < cap := by dsimp [cap]; rw [pow_two]; nlinarith
  let h : 0 < cap := by omega
  let z : Fin 3 → Fin cap := fun _ => ⟨0,h⟩
  let a := (unary 0 1).run h t p z
  let b := (unary 0 2).run h t p a
  obtain ⟨a0,a1,_⟩ := unary_correct t p (by omega) z 0 1 (by decide) []
    (putNat K ++ putNat 0) u (by simp [t,seedTape,ShorParityEmit.dimensions,List.append_assoc]) (by omega) rfl
  obtain ⟨_,b2,bf⟩ := unary_correct t p (by omega) a 0 2 (by decide) (putNat u)
    (putNat 0) K (by simp [t,seedTape,ShorParityEmit.dimensions,List.append_assoc]) (by omega)
      (by simpa only [List.length_nil,Nat.zero_add] using a0)
  change (b 1).val = u ∧ (b 2).val = K
  exact ⟨(congrArg Fin.val (bf 1 (by decide) (by decide))).trans a1,b2⟩

private def k : ℕ → Query := smallConstant

private def bankSide : Query := .arithAt .mul (.arithAt .add dataCount (k 1)) bitWidth

private def bankWidth : Query := .arithAt .mul bankSide bankSide

private theorem bankSide_eval (u K i : ℕ) : bankSide.eval (seedTape u K) i = side u K := by
  let t := seedTape u K
  change (dataCount.eval t i+(k 1).eval t i)*bitWidth.eval t i = _
  rw [(readShape u K i).1,(readShape u K i).2,
    show (k 1).eval t i = 1 from smallConstant_eval _ _ _ (by decide)]
  rfl

private theorem bankWidth_eval (u K i : ℕ) : bankWidth.eval (seedTape u K) i = width u K := by
  change bankSide.eval (seedTape u K) i * bankSide.eval (seedTape u K) i = _
  rw [bankSide_eval]
  rfl

private def position : Query := .counter ⟨0,5,.set 0 .position⟩

private def wire : Query := .arithAt .div position (k 2)
private def slot : Query := .arithAt .mod position (k 2)
private def within : Query := .arithAt .mod wire bankSide
private def row : Query := .arithAt .div within bitWidth
private def digit : Query := .arithAt .mod within bitWidth
private def probe : Query := .arithAt .mod (.arithAt .div wire bankSide) bitWidth
private def isPivot : Query := .arithAt .less row (k 1)
private def low : Query := .arithAt .less digit probe
private def high : Query := .arithAt .less probe digit

private def isHad (tick : Fin 3) : Query :=
  .arithAt .add
    (.arithAt .mul (.arithAt .sub (k 1) isPivot) (.arithAt .sub (k 1) high))
    (.arithAt .mul (.arithAt .mul isPivot (k (decide (tick.val = 0)).toNat))
      (.arithAt .sub (k 1) (.arithAt .add low high)))

private def field (tick : Fin 3) : Query :=
  .arithAt .add (.arithAt .mul slot wire)
    (.arithAt .mul (.arithAt .sub (k 1) slot) (.arithAt .sub (k 1) (isHad tick)))

private theorem chooseHad_numbered (u K : ℕ) (i : Fin (width u K)) (t : Fin 3) :
    chooseHad t ((chart u K).symm i) =
      if i.val%(side u K)/K = 0 then decide (t.val = 0) &&
        decide (i.val%(side u K)%K = i.val/(side u K)%K)
      else decide (i.val%(side u K)%K ≤ i.val/(side u K)%K) := by
  let a := (chart u K).symm i
  have d : a.2.2.val = i.val%(side u K)%K := rfl
  have r : a.2.1.val = i.val%(side u K)/K := rfl
  have k : a.1.2.val = i.val/(side u K)%K := rfl
  unfold chooseHad
  change (if a.2.1 = 0 then decide (t.val = 0) && decide (a.2.2 = a.1.2)
    else decide (a.2.2 ≤ a.1.2)) = _
  simp only [← Fin.val_inj,Fin.val_zero,Fin.le_def,d,r,k]

private theorem position_eval (u K i : ℕ) (fit : i < 2*width u K) :
    position.eval (seedTape u K) i = i := by
  let t := seedTape u K
  have l := tapeLength u K
  change t.length = _ at l
  have b : 2 ≤ t.length+2 := by omega
  have fitSide : side u K ≤ (t.length+2)^2 := by
    rw [side,pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have wd : width u K ≤ (t.length+2)^4 := by
    rw [width,show (t.length+2)^4 = (t.length+2)^2*(t.length+2)^2 by ring]
    exact Nat.mul_le_mul fitSide fitSide
  have cap : 2*width u K ≤ (t.length+2)^6 := by
    calc
      _ ≤ (t.length+2)*(t.length+2)^4 := Nat.mul_le_mul b wd
      _ = (t.length+2)^5 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  exact Nat.mod_eq_of_lt (fit.trans_le cap)

private theorem field_eval (u K : ℕ) (t : Fin 3) (i : ℕ) (fit : i < 2*width u K) :
    let q : Fin (width u K) := ⟨i/2,by omega⟩
    (field t).eval (seedTape u K) i =
      if i%2=0 then (if chooseHad t ((chart u K).symm q) then 0 else 1) else q.val := by
  let input := seedTape u K
  let q : Fin (width u K) := ⟨i/2,by omega⟩
  have w : wire.eval input i = q.val := by
    change position.eval input i/(k 2).eval input i = _
    rw [position_eval _ _ _ fit,show (k 2).eval input i = 2 from smallConstant_eval _ _ _ (by decide)]
  have off : slot.eval input i = i%2 := by
    change position.eval input i%(k 2).eval input i = _
    rw [position_eval _ _ _ fit,show (k 2).eval input i = 2 from smallConstant_eval _ _ _ (by decide)]
  have col : within.eval input i = q.val%(side u K) := by
    change wire.eval input i%bankSide.eval input i = _
    rw [w,bankSide_eval]
  have r : row.eval input i = q.val%(side u K)/K := by
    change within.eval input i/bitWidth.eval input i = _
    rw [col,(readShape u K i).2]
  have d : digit.eval input i = q.val%(side u K)%K := by
    change within.eval input i%bitWidth.eval input i = _
    rw [col,(readShape u K i).2]
  have p : probe.eval input i = q.val/(side u K)%K := by
    change wire.eval input i/bankSide.eval input i%bitWidth.eval input i = _
    rw [w,bankSide_eval,(readShape u K i).2]
  let digitNum := q.val%(side u K)%K
  let probeNum := q.val/(side u K)%K
  let rowNum := q.val%(side u K)/K
  have rowTag : isPivot.eval input i = if rowNum=0 then 1 else 0 := by
    change (if row.eval input i < (k 1).eval input i then 1 else 0) = _
    rw [r,show (k 1).eval input i = 1 from smallConstant_eval _ _ _ (by decide)]
    simp [rowNum]
  have lt : low.eval input i = if digitNum < probeNum then 1 else 0 := by
    change (if digit.eval input i < probe.eval input i then 1 else 0) = _
    rw [d,p]
  have gt : high.eval input i = if probeNum < digitNum then 1 else 0 := by
    change (if probe.eval input i < digit.eval input i then 1 else 0) = _
    rw [d,p]
  have had : (isHad t).eval input i = (chooseHad t ((chart u K).symm q)).toNat := by
    change ((k 1).eval input i-isPivot.eval input i)*((k 1).eval input i-high.eval input i)+
      (isPivot.eval input i*(k (decide (t.val=0)).toNat).eval input i)*
        ((k 1).eval input i-(low.eval input i+high.eval input i)) = _
    have dec : (decide (t.val=0)).toNat < 32 := by
      cases decide (t.val=0) <;> decide
    rw [show (k 1).eval input i = 1 from smallConstant_eval _ _ _ (by decide),
      show (k (decide (t.val=0)).toNat).eval input i = (decide (t.val=0)).toNat from
        smallConstant_eval _ _ _ dec,rowTag,lt,gt,chooseHad_numbered]
    change _ = (if rowNum=0 then decide (t.val=0) && decide (digitNum=probeNum)
      else decide (digitNum≤probeNum)).toNat
    by_cases rz : rowNum=0
    · rcases lt_trichotomy digitNum probeNum with q | q | q
      · simp [rz,q,show ¬probeNum<digitNum by omega,show digitNum≠probeNum by omega]
      · simp [rz,q]
      · simp [rz,q,show ¬digitNum<probeNum by omega,show digitNum≠probeNum by omega]
    · by_cases hi : probeNum < digitNum
      · simp [rz,hi,show ¬ digitNum≤probeNum by omega]
      · simp [rz,hi,show digitNum≤probeNum by omega]
  change slot.eval input i*wire.eval input i + ((k 1).eval input i-slot.eval input i)*
    ((k 1).eval input i-(isHad t).eval input i) =
      if i%2=0 then (if chooseHad t ((chart u K).symm q) then 0 else 1) else q.val
  rw [off,w,had,show (k 1).eval input i = 1 from smallConstant_eval _ _ _ (by decide)]
  rcases Nat.mod_two_eq_zero_or_one i with z | o
  · cases chooseHad t ((chart u K).symm q) <;> simp [z]
  · simp [o]

private def unaryField (q : Query) : Transducer := unaryBank (k 1) q

private theorem unaryField_output (t : Input) (q : Query) :
    (unaryField q).output t = Input.ofList (putNat (q.eval t 0)) := by
  rw [unaryField,unaryBank_output,show (k 1).eval t 0 = 1 from smallConstant_eval _ _ _ (by decide)]
  simp [show List.range 1 = [0] by decide]

private def body (tick : Fin 3) : Transducer := unaryBank (.arithAt .mul (k 2) bankWidth) (field tick)

private theorem two_fields {α : Type} (n : ℕ) (F : ℕ → List α) :
    (List.range (2*n)).flatMap F = (List.range n).flatMap (fun i => F (2*i) ++ F (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    conv_rhs => rw [List.range_succ (n := n),List.flatMap_append]
    rw [Nat.mul_succ,List.range_add,List.flatMap_append,ih,show List.range 2 = [0,1] by decide]
    simp

private theorem body_output (u K : ℕ) (tick : Fin 3) :
    (body tick).output (seedTape u K) =
      Input.ofList (((clock u K tick).gates.map GateCode.encode).flatMap putGate) := by
  let t := seedTape u K
  let n := width u K
  have c : (.arithAt .mul (k 2) bankWidth : Query).eval t 0 = 2*n := by
    change (k 2).eval t 0*bankWidth.eval t 0 = _
    rw [show (k 2).eval t 0 = 2 from smallConstant_eval _ _ _ (by decide),bankWidth_eval]
  rw [body,unaryBank_output,c,two_fields]
  congr 1
  have vals : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem (by simp)
    intro i _ _
    simp [List.getElem_range]
  rw [← vals,List.flatMap_map]
  change (List.finRange n).flatMap _ =
    (((List.finRange n).map (gate u K tick)).map GateCode.encode).flatMap putGate
  rw [List.flatMap_map,List.flatMap_map]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i _
  have h0 := field_eval u K tick (2*i.val) (by have := i.isLt; omega)
  have h1 := field_eval u K tick (2*i.val+1) (by have := i.isLt; omega)
  have first : (field tick).eval t (2*i.val) =
      if chooseHad tick ((chart u K).symm i) then 0 else 1 := by
    simpa only [show (2*i.val)/2 = i.val by omega,show (2*i.val)%2 = 0 by omega,ite_true] using h0
  have second : (field tick).eval t (2*i.val+1) = i.val := by
    simpa only [show (2*i.val+1)/2 = i.val by omega,show (2*i.val+1)%2 ≠ 0 by omega,ite_false] using h1
  change putNat ((field tick).eval t (2*i.val)) ++ putNat ((field tick).eval t (2*i.val+1)) = _
  rw [first,second]
  cases h : chooseHad tick ((chart u K).symm i) <;> simp [gate,h,GateCode.encode,putGate]

private def emitClock (tick : Fin 3) : Transducer := (unaryField bankWidth).append (body tick)

/-- A fixed transducer emitting all three native seed clocks, with
one H or S record per physical wire per clock. -/
@[no_expose] def emitSeed : Transducer :=
  (unaryField bankWidth).append
    ((unaryField (k 3)).append ((emitClock 0).append ((emitClock 1).append (emitClock 2))))

theorem emitSeed_output (u K : ℕ) :
    emitSeed.output (seedTape u K) = Input.ofList (encode (program u K)).bits := by
  simp only [emitSeed,emitClock,Transducer.append_output,unaryField_output,body_output,bankWidth_eval,
    show (k 3).eval (seedTape u K) 0 = 3 from smallConstant_eval _ _ _ (by decide),
    Input.append_ofList,program,encode,CircuitCode.bits,putList,List.map_cons,List.map_nil,
    List.length_cons,List.length_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  simp [clock]

theorem emitSeed_roundtrip (u K : ℕ) :
    read ((emitSeed.output (seedTape u K)).toList) = some ⟨width u K,program u K⟩ := by
  rw [emitSeed_output,Input.toList_ofList,read_encode_bits]

theorem emitSeed_workspace : ∃ C, ∀ n, emitSeed.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitSeed.workspaceBits_le⟩

private def tapeSize : Query := .counter ⟨0,1,.set 0 .length⟩

private theorem tapeSize_eval (t : Input) (i : ℕ) : tapeSize.eval t i = t.length := by
  change t.length%(t.length+2)^2 = t.length
  exact Nat.mod_eq_of_lt (by nlinarith)

private def floorLog : Query := .reindex ShorCRTBankQuery.maximalExponentQuery (k 2)

@[no_expose] def probeWidthQuery : Query :=
  .arithAt .add (.arithAt .less (k 0) tapeSize)
    (.arithAt .mul (.arithAt .less (k 1) tapeSize) floorLog)

private theorem clog_succ_of_pos (u : ℕ) (h : 0 < u) :
    Nat.clog 2 (u+1) = u.log2+1 := by
  have upper : Nat.clog 2 (u+1) ≤ u.log2+1 :=
    Nat.clog_le_of_le_pow Nat.lt_log2_self
  have lower : u.log2 < Nat.clog 2 (u+1) :=
    (Nat.lt_clog_iff_pow_lt (by decide)).mpr ((Nat.log2_self_le (by omega)).trans_lt (Nat.lt_add_one u))
  omega

theorem probeWidthQuery_eval (t : Input) (i : ℕ) :
    probeWidthQuery.eval t i = Nat.clog 2 (t.length+1) := by
  change (if (k 0).eval t i < tapeSize.eval t i then 1 else 0) +
    (if (k 1).eval t i < tapeSize.eval t i then 1 else 0)*floorLog.eval t i = _
  rw [tapeSize_eval,show (k 0).eval t i = 0 from smallConstant_eval _ _ _ (by decide),
    show (k 1).eval t i = 1 from smallConstant_eval _ _ _ (by decide)]
  by_cases big : 1 < t.length
  · have d : floorLog.eval t i = t.length.log2 := by
      change ShorCRTBankQuery.maximalExponentQuery.eval t ((k 2).eval t i) = _
      rw [show (k 2).eval t i = 2 from smallConstant_eval _ _ _ (by decide),
        ShorCRTBankQuery.maximalExponentQuery_eval t 2 le_rfl (by omega),Nat.log2_eq_log_two]
    rw [clog_succ_of_pos t.length (by omega),d,ite_eq_left big,
      ite_eq_left (show 0 < t.length by omega)]
    omega
  · rcases show t.length=0 ∨ t.length=1 by omega with size | size <;> simp [size,show Nat.clog 2 2 = 1 by decide]

private def canonicalDimensions : Transducer :=
  (unaryField tapeSize).append ((unaryField probeWidthQuery).append (unaryField (k 0)))

private theorem canonicalDimensions_output (t : Input) :
    canonicalDimensions.output t = seedTape t.length (Nat.clog 2 (t.length+1)) := by
  simp [canonicalDimensions,Transducer.append_output,unaryField_output,tapeSize_eval,probeWidthQuery_eval,
    show (k 0).eval t 0 = 0 from smallConstant_eval _ _ _ (by decide),seedTape,ShorParityEmit.dimensions,
    Input.append_ofList,List.append_assoc]

/-- The seed generator derives the probe width from the number of input
positions. Neither a width field nor a compiled subprogram is supplied. -/
@[no_expose] def emitCountingSeed : Transducer := emitSeed.comp canonicalDimensions

theorem emitCountingSeed_roundtrip (t : Input) :
    let u := t.length
    let K := Nat.clog 2 (u+1)
    read ((emitCountingSeed.output t).toList) = some ⟨width u K,program u K⟩ := by
  rw [emitCountingSeed,Transducer.comp_output,canonicalDimensions_output,emitSeed_roundtrip]

theorem emitCountingSeed_workspace : ∃ C, ∀ n,
    emitCountingSeed.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitCountingSeed.workspaceBits_le⟩

/-- The emitted seed bank has the advertised native depth and width,
with each signed seed and its zero padding in the numbered chart. -/
theorem emitCountingSeed_prepares (t : Input) :
    let u := t.length
    let K := Nat.clog 2 (u+1)
    let p := program u K
    read ((emitCountingSeed.output t).toList) = some ⟨width u K,p⟩ ∧
      depth p = 3 ∧ width u K ≤ (u+1)^4 ∧
      relabel (chart u K).symm (run p (NativeBank.basis (fun _ => false))) =
        fun x => ∏ site : Terms u K, paddedSeed u K site.2 (fun d => x (site,d)) := by
  exact ⟨emitCountingSeed_roundtrip t,program_depth _ _,counting_seed_width _,program_prepares _ _⟩

/-- Expand the family input directly from three dimension queries. No
seed program or scratch description is read from the source. -/
private def memberDimensions (data probes : Query) : Transducer :=
  (TerminalSerializedChain.unaryStream data).append
    ((TerminalSerializedChain.unaryStream probes).append (TerminalSerializedChain.unaryStream (k 0)))

private theorem memberDimensions_output (data probes : Query) (t : Input) :
    (memberDimensions data probes).output t = seedTape (data.eval t 0) (probes.eval t 0) := by
  simp [memberDimensions,Transducer.append_output,TerminalSerializedChain.unaryStream_output,seedTape,
    ShorParityEmit.dimensions,Input.append_ofList,List.append_assoc,
    show (k 0).eval t 0 = 0 from smallConstant_eval _ _ _ (by decide)]

private def repeatedWidthQuery (copies data probes : Query) : Query :=
  .arithAt .mul (.reindex copies (k 0)) (.pullback bankWidth
    (memberDimensions data probes).lengthQuery (memberDimensions data probes).bitQuery)

private def repeatedCount (copies data probes : Query) : Query :=
  .arithAt .mul (k 2) (repeatedWidthQuery copies data probes)

private def repeatedField (copies data probes : Query) (tick : Fin 3) : Query :=
  let one := memberDimensions data probes
  let localCount := Query.pullback (.arithAt .mul (k 2) bankWidth) one.lengthQuery one.bitQuery
  let positionAt := TerminalSeedSerialize.positionQuery (repeatedCount copies data probes).outputDegree
  let localPosition := Query.arithAt .mod positionAt localCount
  let localField := Query.reindex (.pullback (field tick) one.lengthQuery one.bitQuery) localPosition
  let odd := Query.arithAt .mod positionAt (k 2)
  .arithAt .add (.arithAt .mul odd (.arithAt .div positionAt (k 2)))
    (.arithAt .mul (.arithAt .sub (k 1) odd) localField)

private theorem repeatedWidth_eval (copies data probes : Query) (t : Input) (i : ℕ) :
    (repeatedWidthQuery copies data probes).eval t i =
      copies.eval t 0 * width (data.eval t 0) (probes.eval t 0) := by
  let member := memberDimensions data probes
  change copies.eval t ((k 0).eval t i) * bankWidth.eval (member.output t) i = _
  rw [show (k 0).eval t i = 0 from smallConstant_eval _ _ _ (by decide), memberDimensions_output,
    bankWidth_eval]

private theorem repeatedCount_eval (copies data probes : Query) (t : Input) (i : ℕ) :
    (repeatedCount copies data probes).eval t i =
      2*(copies.eval t 0 * width (data.eval t 0) (probes.eval t 0)) := by
  change (k 2).eval t i * (repeatedWidthQuery copies data probes).eval t i = _
  rw [show (k 2).eval t i = 2 from smallConstant_eval _ _ _ (by decide), repeatedWidth_eval]

private theorem repeatedField_eval (copies data probes : Query) (t : Input) (tick : Fin 3)
    (i : ℕ) (fits : i < 2*(copies.eval t 0 * width (data.eval t 0) (probes.eval t 0))) :
    let a := copies.eval t 0
    let u := data.eval t 0
    let K := probes.eval t 0
    let w : Fin (a*width u K) := ⟨i/2,by dsimp only [a,u,K]; omega⟩
    (repeatedField copies data probes tick).eval t i =
      if i%2 = 0 then (if chooseHad tick ((repeatedChart a u K).symm w).2 then 0 else 1) else w.val := by
  intro a u K w
  let m := width u K
  have pos : 0 < m := by
    by_contra! h
    change i < 2*(a*m) at fits
    rw [show m = 0 by omega,Nat.mul_zero,Nat.mul_zero] at fits
    omega
  let one := memberDimensions data probes
  let probe := one.output t
  have tape : probe = seedTape u K := memberDimensions_output data probes t
  let q := repeatedCount copies data probes
  have index : i < (t.length+2)^q.outputDegree := fits.trans_le
    ((repeatedCount_eval copies data probes t i).symm ▸ (q.eval_lt t i).le)
  have reduce : (i%(2*m))/2 = (i/2)%m := by
    simpa only [Nat.mul_comm m 2] using Nat.mod_mul_left_div_self i 2 m
  have mod : i%(2*m)%2 = i%2 := Nat.mod_mod_of_dvd _ ⟨m,by omega⟩
  have fitsLocal : i%(2*m) < 2*m := Nat.mod_lt _ (by omega)
  have localEval :
      (field tick).eval probe (i%(2*m)) =
        if i%2=0 then (if chooseHad tick ((repeatedChart a u K).symm w).2 then 0 else 1) else (i/2)%m := by
    rw [tape,field_eval u K tick _ fitsLocal,mod,repeatedChart_local]
    have same : (⟨(i % (2*m))/2,by omega⟩ : Fin m) = ⟨w.val%m,Nat.mod_lt _ pos⟩ := Fin.ext reduce
    rw [same]
  change (((TerminalSeedSerialize.positionQuery q.outputDegree).eval t i) % (k 2).eval t i) *
      (((TerminalSeedSerialize.positionQuery q.outputDegree).eval t i)/(k 2).eval t i) +
    ((k 1).eval t i - (((TerminalSeedSerialize.positionQuery q.outputDegree).eval t i) % (k 2).eval t i)) *
      (field tick).eval probe (((TerminalSeedSerialize.positionQuery q.outputDegree).eval t i) %
        ((k 2).eval probe i * bankWidth.eval probe i)) = _
  rw [TerminalSeedSerialize.positionQuery_eval _ _ _ index,
    show (k 2).eval t i = 2 from smallConstant_eval _ _ _ (by decide),
    show (k 1).eval t i = 1 from smallConstant_eval _ _ _ (by decide),
    show (k 2).eval probe i = 2 from smallConstant_eval _ _ _ (by decide),
    show bankWidth.eval probe i = m by rw [tape,bankWidth_eval],localEval]
  rcases Nat.mod_two_eq_zero_or_one i with even | odd
  · simp [even]
  · simp [odd,w]

private def repeatedStride (copies data probes : Query) : Query :=
  .arithAt .add (repeatedWidthQuery copies data probes) (k 2)

private theorem repeatedStride_eval (copies data probes : Query) (t : Input) :
    (repeatedStride copies data probes).eval t 0 =
      copies.eval t 0 * width (data.eval t 0) (probes.eval t 0) + 2 := by
  change (repeatedWidthQuery copies data probes).eval t 0 + (k 2).eval t 0 = _
  rw [repeatedWidth_eval,show (k 2).eval t 0 = 2 from smallConstant_eval _ _ _ (by decide)]

private def repeatedRow (copies data probes : Query) (tick : Fin 3) : Transducer :=
  (TerminalSerializedChain.unaryStream (repeatedWidthQuery copies data probes)).append
    (unaryBankWithStride (repeatedCount copies data probes) (repeatedField copies data probes tick)
      (repeatedStride copies data probes))

private theorem repeatedRow_output (copies data probes : Query) (t : Input) (tick : Fin 3) :
    let a := copies.eval t 0
    let u := data.eval t 0
    let K := probes.eval t 0
    (repeatedRow copies data probes tick).output t =
      Input.ofList (putList putGate ((repeatedClock a u K tick).gates.map GateCode.encode)) := by
  intro a u K
  let n := a*width u K
  have stride : 0 < (repeatedStride copies data probes).eval t 0 := by
    rw [repeatedStride_eval]
    omega
  have bounded (i : ℕ) (fits : i < (repeatedCount copies data probes).eval t 0) :
      (repeatedField copies data probes tick).eval t i < (repeatedStride copies data probes).eval t 0 := by
    rw [repeatedCount_eval] at fits
    rw [repeatedField_eval copies data probes t tick i fits,repeatedStride_eval]
    split <;> first | split <;> omega | omega
  rw [repeatedRow,Transducer.append_output,TerminalSerializedChain.unaryStream_output,
    unaryBankWithStride_output _ _ _ _ stride bounded,repeatedWidth_eval,repeatedCount_eval,two_fields,
    Input.append_ofList]
  simp only [putList,repeatedClock,List.length_map,List.length_finRange]
  congr 2
  have vals : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem (by simp)
    intro i _ _
    simp
  rw [← vals,List.flatMap_map,List.flatMap_map,List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  rw [repeatedGate_code]
  have first := repeatedField_eval copies data probes t tick (2*i.val) (by have hi := i.isLt; change i.val < copies.eval t 0 * width (data.eval t 0) (probes.eval t 0) at hi; omega)
  have second := repeatedField_eval copies data probes t tick (2*i.val+1) (by have hi := i.isLt; change i.val < copies.eval t 0 * width (data.eval t 0) (probes.eval t 0) at hi; omega)
  have h0 : (repeatedField copies data probes tick).eval t (2*i.val) =
      if chooseHad tick ((repeatedChart a u K).symm i).2 then 0 else 1 := by
    simpa only [show (2*i.val)/2 = i.val by omega,show (2*i.val)%2 = 0 by omega,ite_true] using first
  have h1 : (repeatedField copies data probes tick).eval t (2*i.val+1) = i.val := by
    simpa only [show (2*i.val+1)/2 = i.val by omega,show (2*i.val+1)%2 ≠ 0 by omega,ite_false] using second
  rw [h0,h1]
  split <;> rfl

/-- Generate all three child-seed rows at their growing total width. -/
@[no_expose] def emitRepeatedSeed (copies data probes : Query) : Transducer :=
  (TerminalSerializedChain.unaryStream (repeatedWidthQuery copies data probes)).append
    ((TerminalSerializedChain.unaryStream (k 3)).append ((repeatedRow copies data probes 0).append
      ((repeatedRow copies data probes 1).append (repeatedRow copies data probes 2))))

theorem emitRepeatedSeed_output (copies data probes : Query) (t : Input) :
    (emitRepeatedSeed copies data probes).output t = Input.ofList
      (encode (repeatedProgram (copies.eval t 0) (data.eval t 0) (probes.eval t 0))).bits := by
  simp only [emitRepeatedSeed,Transducer.append_output,TerminalSerializedChain.unaryStream_output,repeatedWidth_eval,
    repeatedRow_output,show (k 3).eval t 0 = 3 from smallConstant_eval _ _ _ (by decide),
    Input.append_ofList,repeatedProgram,encode,CircuitCode.bits,putList,List.map_cons,List.map_nil,
    List.length_cons,List.length_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]

end DepthReduction.Uniform.ShorCountingSeed

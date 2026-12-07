module

public import DepthReduction.Uniform.ShorManySumFields
public import DepthReduction.Uniform.ShorCountingSeedEmit

/-! # Logspace emission of the numbered many-word sum -/

@[expose] public section

namespace DepthReduction.Uniform.ShorManySum

open Circuit CircuitCode TerminalSeedSerialize
open ShorCleanAdder (Atom template clocksPerSite clocksPerSite_pos seek seek_eval)
open ShorProductCoefficientStream ShorProductExtensionPacking ShorWideCorrectionTape ShorUniform

private def N := smallQuery
private def add := Query.arithAt .add
private def sub := Query.arithAt .sub
private def mul := Query.arithAt .mul
private def div := Query.arithAt .div
private def mod := Query.arithAt .mod
private def fixed (q : Query) : Query := .reindex q (N 0)
private def branchLT (x y yes no : Query) : Query := chooseQuery (lessQuery x y) yes no

private theorem fixed_eval (q : Query) (t : Input) (i : ℕ) :
    (fixed q).eval t i = q.eval t 0 := by
  simp [fixed,N,Query.eval]

private theorem branchLT_eval (x y yes no : Query) (t : Input) (i : ℕ) :
    (branchLT x y yes no).eval t i = if x.eval t i < y.eval t i then yes.eval t i else no.eval t i := by
  have b : (lessQuery x y).eval t i ≤ 1 := by rw [lessQuery_eval]; exact Bool.toNat_le _
  rw [branchLT,chooseQuery_eval _ _ _ _ _ b,lessQuery_eval]
  split <;> simp_all

private def rectangleWidth (r n : Query) := mul r n
private def prefixBase (r n : Query) := add (rectangleWidth r n) n
private def carryBase (r n : Query) := add (prefixBase r n) (mul (add r (N 1)) n)
private def frame (r n : Query) := add (carryBase r n) (add n (N 1))
private def stride (r n : Query) := add (frame r n) (N 8)

private def atom (r n j b : Query) : Atom → Query
  | .tag v => N v.val
  | .left => add (mul j n) b
  | .right => add (add (prefixBase r n) (mul j n)) b
  | .out => add (add (prefixBase r n) (mul (add j (N 1)) n)) b
  | .lo => add (carryBase r n) b
  | .hi => add (carryBase r n) (add b (N 1))

private theorem atom_eval (r n j b : Query) (x : Atom) (t : Input) (i : ℕ)
    (inside : b.eval t i < n.eval t i) :
    (atom r n j b x).eval t i =
      x.addressed (siteAddress (r.eval t i) (n.eval t i) (j.eval t i)) (n.eval t i) (b.eval t i) := by
  have a₁ : ¬ n.eval t i + b.eval t i < n.eval t i := by omega
  have a₂ : n.eval t i + b.eval t i < n.eval t i + n.eval t i := by omega
  have b₁ : ¬ n.eval t i + n.eval t i + b.eval t i < n.eval t i := by omega
  have b₂ : ¬ n.eval t i + n.eval t i + b.eval t i < n.eval t i + n.eval t i := by omega
  have b₃ : n.eval t i + n.eval t i + b.eval t i < n.eval t i + n.eval t i + n.eval t i := by omega
  have c₁ (x : ℕ) : ¬ n.eval t i + n.eval t i + n.eval t i + x < n.eval t i := by omega
  have c₂ (x : ℕ) : ¬ n.eval t i + n.eval t i + n.eval t i + x < n.eval t i + n.eval t i := by omega
  cases x <;>
    simp [atom,carryBase,prefixBase,rectangleWidth,add,mul,N,Query.eval,Arith.eval,Atom.addressed,Atom.val,
      siteAddress,inside,prefixOffset,carryOffset,a₁,a₂,b₁,b₂,b₃,c₁,c₂]

private def block (n : Query) := mul n (N 441)
private def phaseCount (copy : Bool) (n : Query) := mul n (N (clocksPerSite copy*7))
private def bit (copy reverse : Bool) (n k : Query) :=
  let b := div (div k (N 7)) (N (clocksPerSite copy))
  if reverse then sub (sub n (N 1)) b else b
private def row (copy : Bool) (k : Query) := mod (div k (N 7)) (N (clocksPerSite copy))
private def slot (k : Query) := mod k (N 7)
private def phaseLive (copy : Bool) (k : Query) :=
  lessQuery (slot k) (seek (row copy k) ((template copy).map (fun xs => N xs.length)))
private def phaseValue (copy reverse : Bool) (r n j k : Query) :=
  seek (row copy k) ((template copy).map fun xs => seek (slot k) (xs.map (atom r n j (bit copy reverse n k))))

private theorem phaseLive_eval (copy : Bool) (k : Query) (t : Input) (i : ℕ) :
    (phaseLive copy k).eval t i = (phaseField copy (k.eval t i)).isSome.toNat := by
  rw [phaseLive,lessQuery_eval,seek_eval]
  simp only [slot,row,mod,div,N,Query.eval,Arith.eval,smallQuery_eval,List.getElem?_map,Option.map_map,
    Function.comp_def,phaseField]
  cases h : (template copy)[k.eval t i / 7 % clocksPerSite copy]? with
  | none => simp
  | some xs => by_cases good : k.eval t i % 7 < xs.length <;> simp [good]

private theorem phaseValue_eval (copy reverse : Bool) (r n j k : Query) (t : Input) (i : ℕ)
    (bound : k.eval t i < phaseSize copy (n.eval t i)) :
    (phaseValue copy reverse r n j k).eval t i =
      (phaseItem copy reverse (r.eval t i) (n.eval t i) (j.eval t i) (k.eval t i)).getD 0 := by
  have pos : k.eval t i / 7 / clocksPerSite copy < n.eval t i := by
    apply (Nat.div_lt_iff_lt_mul (clocksPerSite_pos copy)).mpr
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 7)).mpr
    simpa [phaseSize,Nat.mul_assoc] using bound
  have bi : (bit copy reverse n k).eval t i = phaseAt copy reverse (n.eval t i) (k.eval t i) := by
    cases reverse <;> simp [bit,phaseAt,div,sub,N,Query.eval,Arith.eval]
  have fit : (bit copy reverse n k).eval t i < n.eval t i := by
    rw [bi]
    cases reverse
    · exact pos
    · change n.eval t i - 1 - k.eval t i / 7 / clocksPerSite copy < n.eval t i
      exact (Nat.sub_le _ _).trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt pos) (by decide))
  rw [phaseValue,seek_eval]
  simp only [row,slot,mod,div,N,Query.eval,Arith.eval,smallQuery_eval,List.getElem?_map,Option.map_map,
    Function.comp_def,phaseItem,phaseField]
  cases h : (template copy)[k.eval t i / 7 % clocksPerSite copy]? with
  | none => simp
  | some xs =>
    simp only [Option.map_some,Option.getD_some]
    rw [seek_eval]
    simp [Query.eval,Arith.eval,atom_eval _ _ _ _ _ _ _ fit,bi,Function.comp_def]

private def phaseList (n k : Query) (f : Bool → Bool → Query → Query) : Query :=
  let p := phaseCount false n
  let q := add p (phaseCount true n)
  branchLT k p (f false false k)
    (branchLT k q (f true false (sub k p)) (f false true (sub k q)))

private def armCount (r n : Query) := mul r (block n)
private def armOffset (r n : Query) := packedOffset 0 (armCount r n).outputDegree
private def armSite (reverse : Bool) (r n : Query) :=
  let j := div (armOffset r n) (block n)
  if reverse then sub (sub r (N 1)) j else j
private def within (r n : Query) := mod (armOffset r n) (block n)
private def armLive (r n : Query) :=
  phaseList n (within r n) (fun copy _ k => phaseLive copy k)
private def armValue (reverse : Bool) (r n : Query) :=
  phaseList n (within r n) (fun copy back k => phaseValue copy back r n (armSite reverse r n) k)

private theorem armCount_eval (r n : Query) (t : Input) (i : ℕ) :
    (armCount r n).eval t i = r.eval t i * fieldBlock (n.eval t i) := by
  simp [armCount,block,mul,N,fieldBlock,Query.eval,Arith.eval]

private theorem armSelect (reverse : Bool) (r n : Query) (t : Input) (i : ℕ)
    (rr : ∀ a, r.eval t a = r.eval t 0) (nn : ∀ a, n.eval t a = n.eval t 0)
    (bound : i < (armCount r n).eval t 0) :
    let a := addressOf t (armCount r n).outputDegree 0 i
    let x := armField reverse (r.eval t 0) (n.eval t 0) i
    (armLive r n).eval t a = x.isSome.toNat ∧ (armValue reverse r n).eval t a = x.getD 0 := by
  let a := addressOf t (armCount r n).outputDegree 0 i
  have offset : (armOffset r n).eval t a = i :=
    (packedSplit_eval 0 (armCount r n).outputDegree t 0 i (by simp)
      (bound.trans ((armCount r n).eval_lt _ _))).2
  have inside : (within r n).eval t a = i % fieldBlock (n.eval t 0) := by
    simp [within,mod,block,mul,N,Query.eval,Arith.eval,offset,nn,fieldBlock]
  have sr : (armSite reverse r n).eval t a = siteAt reverse (r.eval t 0) (n.eval t 0) i := by
    cases reverse <;> simp [armSite,div,sub,block,mul,N,Query.eval,Arith.eval,offset,rr,nn,fieldBlock,siteAt]
  have low : 0 < fieldBlock (n.eval t 0) := by
    rw [armCount_eval] at bound
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at bound
  have localBound : i % fieldBlock (n.eval t 0) < fieldBlock (n.eval t 0) :=
    Nat.mod_lt _ low
  let k := i % fieldBlock (n.eval t 0)
  have size := phaseSize_total (n.eval t 0)
  have pc (copy : Bool) : (phaseCount copy n).eval t a = phaseSize copy (n.eval t 0) := by
    simp [phaseCount,mul,N,Query.eval,Arith.eval,nn,phaseSize]
  have ab : (add (phaseCount false n) (phaseCount true n)).eval t a =
      phaseSize false (n.eval t 0) + phaseSize true (n.eval t 0) := by
    change (phaseCount false n).eval t a + (phaseCount true n).eval t a = _
    rw [pc,pc]
  change ((armLive r n).eval t a = _) ∧ ((armValue reverse r n).eval t a = _)
  unfold armLive armValue phaseList
  have test₁ : (within r n).eval t a < (phaseCount false n).eval t a ↔
      k < phaseSize false (n.eval t 0) := by rw [inside,pc]
  have test₂ : (within r n).eval t a < (add (phaseCount false n) (phaseCount true n)).eval t a ↔
      k < phaseSize false (n.eval t 0) + phaseSize true (n.eval t 0) := by rw [inside,ab]
  simp only [branchLT_eval,test₁,test₂]
  change (if k < _ then _ else _) = (stageField _ _ _ k).isSome.toNat ∧
    (if k < _ then _ else _) = (stageField _ _ _ k).getD 0
  have subtract (b : Query) : (sub (within r n) b).eval t a = k - b.eval t a := by
    simp [sub,Query.eval,Arith.eval,inside,k]
  by_cases first : k < phaseSize false (n.eval t 0)
  · simp [stageField,first,phaseLive_eval,phaseValue_eval,inside,nn,rr,sr,k,phaseItem]
  · by_cases second : k < phaseSize false (n.eval t 0) + phaseSize true (n.eval t 0)
    · have h : (sub (within r n) (phaseCount false n)).eval t a < phaseSize true (n.eval t a) := by
        rw [subtract,pc,nn a]
        omega
      simp only [ite_eq_right first,ite_eq_left second,stageField]
      simp [phaseLive_eval,phaseValue_eval _ _ _ _ _ _ _ _ h,subtract,nn,rr,sr,pc,phaseItem]
    · have h : (sub (within r n) (add (phaseCount false n) (phaseCount true n))).eval t a <
          phaseSize false (n.eval t a) := by
        rw [subtract,ab,nn a]
        change k < _ at localBound
        omega
      simp only [ite_eq_right first,ite_eq_right second,stageField]
      simp [phaseLive_eval,phaseValue_eval _ _ _ _ _ _ _ _ h,subtract,nn,rr,sr,ab,phaseItem]

private theorem phaseItem_bound (copy reverse : Bool) {r n j k : ℕ}
    (jlt : j < r) (klt : k < phaseSize copy n) {v : ℕ}
    (value : phaseItem copy reverse r n j k = some v) : v < width r n + 8 := by
  have b : k / 7 / clocksPerSite copy < n := by
    apply (Nat.div_lt_iff_lt_mul (clocksPerSite_pos copy)).mpr
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 7)).mpr
    simpa [phaseSize,Nat.mul_assoc] using klt
  have bitBound : phaseAt copy reverse n k < n := by
    cases reverse
    · exact b
    · change n - 1 - k/7/clocksPerSite copy < n
      exact (Nat.sub_le _ _).trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt b) (by decide))
  unfold phaseItem at value
  cases h : phaseField copy k with
  | none => simp [h] at value
  | some x =>
    simp only [h,Option.map_some,Option.some.injEq] at value
    rw [← value]
    have port (a : Atom) (xlt : Atom.val n (phaseAt copy reverse n k) a < ShorCleanAdder.flatWidth n) :
        siteAddress r n j (Atom.val n (phaseAt copy reverse n k) a) < width r n + 8 := by
      rw [siteAddress_eq ⟨j,jlt⟩ ⟨_,xlt⟩]
      exact (Fin.isLt (flatPorts ⟨j,jlt⟩ ⟨_,xlt⟩)).trans (by omega)
    cases x with
    | tag x =>
      have := x.isLt
      simp only [Atom.addressed]
      omega
    | left => exact port .left (by simp [Atom.val,ShorCleanAdder.flatWidth]; omega)
    | right => exact port .right (by simp [Atom.val,ShorCleanAdder.flatWidth]; omega)
    | out => exact port .out (by simp [Atom.val,ShorCleanAdder.flatWidth]; omega)
    | lo => exact port .lo (by simp [Atom.val,ShorCleanAdder.flatWidth]; omega)
    | hi => exact port .hi (by simp [Atom.val,ShorCleanAdder.flatWidth]; omega)

private theorem armField_bound (reverse : Bool) {r n i v : ℕ}
    (bound : i < r*fieldBlock n) (value : armField reverse r n i = some v) :
    v < width r n+8 := by
  have step : 0 < fieldBlock n := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at bound
  have jl : i / fieldBlock n < r := (Nat.div_lt_iff_lt_mul step).mpr bound
  have jlt : siteAt reverse r n i < r := by
    cases reverse
    · exact jl
    · change r-1-i/fieldBlock n < r
      exact (Nat.sub_le _ _).trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt jl) (by decide))
  have kl := Nat.mod_lt i step
  have kl' : i % fieldBlock n < phaseSize false n + phaseSize true n + phaseSize false n :=
    kl.trans_eq (phaseSize_total n).symm
  unfold armField stageField at value
  split at value
  · exact phaseItem_bound _ _ jlt (by assumption) value
  · split at value
    · exact phaseItem_bound _ _ jlt (by omega) value
    · exact phaseItem_bound _ _ jlt (by omega) value

private theorem stride_eval (r n : Query) (t : Input) (i : ℕ) :
    (stride r n).eval t i = width (r.eval t i) (n.eval t i)+8 := by
  simp [stride,frame,carryBase,prefixBase,rectangleWidth,add,mul,N,Query.eval,Arith.eval,width,Nat.add_assoc]

private theorem atZero (m : Transducer) (t : Input) : indexedOutput 0 m t 0 = m.output t := by
  simp only [indexedOutput,Transducer.output,Query.requestAddress,Nat.zero_mod,Nat.zero_mul,Nat.zero_add]

private def emitArm (reverse : Bool) (r n : Query) : Transducer :=
  maskedUnaryBank 0 (armCount r n) (stride r n) (armLive r n) (armValue reverse r n)

private theorem emitArm_output (reverse : Bool) (r n : Query) (t : Input)
    (rr : ∀ a, r.eval t a = r.eval t 0) (nn : ∀ a, n.eval t a = n.eval t 0) :
    (emitArm reverse r n).output t = Input.ofList
      (((if reverse then (List.range (r.eval t 0)).reverse else List.range (r.eval t 0)).flatMap
        (siteClocks (r.eval t 0) (n.eval t 0))).flatMap (putList putGate)) := by
  have small : ∀ i < (armCount r n).eval t 0,
      0 < (armLive r n).eval t (addressOf t (armCount r n).outputDegree 0 i) →
      (armValue reverse r n).eval t (addressOf t (armCount r n).outputDegree 0 i) < (stride r n).eval t 0 := by
    intro i hi live
    have q := armSelect reverse r n t i rr nn hi
    rw [q.1] at live
    rw [q.2,stride_eval]
    cases h : armField reverse (r.eval t 0) (n.eval t 0) i with
    | none => simp [h] at live
    | some v => exact armField_bound reverse (by rwa [armCount_eval] at hi) h
  rw [emitArm,← atZero,maskedUnaryBank_output _ _ _ _ _ _ _ (by simp)
    (by rw [stride_eval]; omega) small,← arm_bits,← armCount_eval]
  apply congrArg Input.ofList
  apply List.flatMap_congr
  intro i hi
  have q := armSelect reverse r n t i rr nn (List.mem_range.mp hi)
  rw [q.1,q.2]
  cases armField reverse (r.eval t 0) (n.eval t 0) i <;> simp

private def gatherCount (n : Query) := add (N 1) (mul n (N 4))
private def gatherValue (r n : Query) :=
  let p := packedOffset 0 (gatherCount n).outputDegree
  let q := sub p (N 1)
  let bit := div q (N 4)
  let tick := mod q (N 4)
  branchLT p (N 1) n
    (branchLT tick (N 1) (N 4)
      (branchLT tick (N 2) (add (add (prefixBase r n) (rectangleWidth r n)) bit)
        (branchLT tick (N 3) (N 1) (add (rectangleWidth r n) bit))))

private theorem gatherCount_eval (n : Query) (t : Input) (i : ℕ) :
    (gatherCount n).eval t i = 1+n.eval t i*4 := by
  simp [gatherCount,add,mul,N,Query.eval,Arith.eval]

private theorem gatherValue_eval (r n : Query) (t : Input) (i : ℕ)
    (rr : ∀ a, r.eval t a = r.eval t 0) (nn : ∀ a, n.eval t a = n.eval t 0)
    (h : i < (gatherCount n).eval t 0) :
    (gatherValue r n).eval t (addressOf t (gatherCount n).outputDegree 0 i) =
      gatherField (r.eval t 0) (n.eval t 0) i := by
  let a := addressOf t (gatherCount n).outputDegree 0 i
  have offset : (packedOffset 0 (gatherCount n).outputDegree).eval t a = i :=
    (packedSplit_eval 0 (gatherCount n).outputDegree t 0 i (by simp)
      (h.trans ((gatherCount n).eval_lt _ _))).2
  change (gatherValue r n).eval t a = _
  unfold gatherValue
  simp only [branchLT_eval,add,mul,sub,div,mod,N,Query.eval,Arith.eval,smallQuery_eval,
    prefixBase,rectangleWidth,rr,nn,offset,gatherField,prefixOffset]
  by_cases z : i=0
  · simp [z]
  · simp only [ite_eq_right z,ite_eq_right (show ¬ i<1 by omega)]
    generalize he : (i-1)%4 = k
    have hk : k < 4 := by omega
    interval_cases k <;> rfl

private theorem gather_bound {r n i : ℕ} (h : i < 1+n*4) : gatherField r n i < width r n+8 := by
  rw [gatherField]
  split <;> simp [width] at *
  · omega
  · have bit : (i-1)/4 < n := by omega
    unfold prefixOffset
    split <;> nlinarith [Nat.zero_le (r*n)]

private def emitGather (r n : Query) : Transducer :=
  maskedUnaryBank 0 (gatherCount n) (stride r n) (N 1) (gatherValue r n)

private theorem emitGather_output (r n : Query) (t : Input)
    (rr : ∀ a, r.eval t a = r.eval t 0) (nn : ∀ a, n.eval t a = n.eval t 0) :
    (emitGather r n).output t =
      Input.ofList ((gatherClocks (r.eval t 0) (n.eval t 0)).flatMap (putList putGate)) := by
  have small : ∀ i < (gatherCount n).eval t 0,
      0 < (N 1).eval t (addressOf t (gatherCount n).outputDegree 0 i) →
      (gatherValue r n).eval t (addressOf t (gatherCount n).outputDegree 0 i) < (stride r n).eval t 0 := by
    intro i hi _
    rw [gatherValue_eval _ _ _ _ rr nn hi,stride_eval]
    apply gather_bound
    rwa [gatherCount_eval] at hi
  rw [emitGather,← atZero,maskedUnaryBank_output _ _ _ _ _ _ _ (by simp)
    (by rw [stride_eval]; omega) small,← gather_bits,← gatherCount_eval]
  apply congrArg Input.ofList
  apply List.flatMap_congr
  intro i hi
  rw [gatherValue_eval _ _ _ _ rr nn (List.mem_range.mp hi)]
  simp [N]

private def clockCount (r n : Query) := add (mul (N 126) (rectangleWidth r n)) (N 1)

private theorem length_of_mapM {α β} {l : List α} {l' : List β} {f : α → Option β}
    (h : l.mapM f = some l') : l.length = l'.length := by
  induction l generalizing l' with
  | nil => simp at h; subst l'; rfl
  | cons x xs ih =>
    cases hx : f x <;> cases hs : xs.mapM f <;>
      simp [List.mapM_cons,hx,hs] at h
    simp [← h,ih hs]

/-- Emits exact native serial addition gates, including their mapped source and
target wires. The two queries select only dimensions from the read-only input. -/
@[no_expose] def emit (rows wordWidth : Query) : Transducer :=
  let r := fixed rows
  let n := fixed wordWidth
  (emitUnary (frame r n)).append ((emitUnary (clockCount r n)).append
    ((emitArm false r n).append ((emitGather r n).append (emitArm true r n))))

theorem emit_output (r n : Query) (t : Input) :
    (emit r n).output t = Input.ofList (code (r.eval t 0) (n.eval t 0)).bits := by
  have hw : (frame (fixed r) (fixed n)).eval t 0 = width (r.eval t 0) (n.eval t 0) := by
    simp [frame,carryBase,prefixBase,rectangleWidth,add,mul,N,Query.eval,Arith.eval,fixed_eval,width,Nat.add_assoc]
  have hc : (clockCount (fixed r) (fixed n)).eval t 0 = 126*(r.eval t 0)*(n.eval t 0)+1 := by
    simp [clockCount,rectangleWidth,add,mul,N,Query.eval,Arith.eval,fixed_eval,Nat.mul_assoc]
  have dep : (code (r.eval t 0) (n.eval t 0)).clocks.length = 126*(r.eval t 0)*(n.eval t 0)+1 := by
    have l := length_of_mapM (code_decode (r.eval t 0) (n.eval t 0))
    rw [l]
    change (flatProgram (r.eval t 0) (n.eval t 0)).length = _
    rw [flatProgram,List.length_map]
    exact program_depth (r.eval t 0) (n.eval t 0)
  rw [emit]
  simp only [Transducer.append_output,emitUnary_output,hw,hc,
    emitArm_output _ _ _ _ (fun a => (fixed_eval r t a).trans (fixed_eval r t 0).symm)
      (fun a => (fixed_eval n t a).trans (fixed_eval n t 0).symm),
    emitGather_output _ _ _ (fun a => (fixed_eval r t a).trans (fixed_eval r t 0).symm)
      (fun a => (fixed_eval n t a).trans (fixed_eval n t 0).symm),fixed_eval,
    Bool.false_eq_true,ite_true,ite_false,Input.append_ofList]
  apply congrArg Input.ofList
  rw [bits,putList,dep]
  simp only [code,List.flatMap_append,List.append_assoc]

theorem emit_read (r n : Query) (t : Input) :
    read ((emit r n).output t).toList = some ⟨width (r.eval t 0) (n.eval t 0),flatProgram (r.eval t 0) (n.eval t 0)⟩ := by
  rw [emit_output,Input.toList_ofList,read_bits]
  rw [code_decode]
  rfl

theorem emit_workspace (r n : Query) : ∃ C, ∀ m, (emit r n).workspaceBits m ≤ C*Nat.clog 2 (m+2) :=
  ⟨_,(emit r n).workspaceBits_le⟩

open Exact.ShorModExp (oddBankSize oddBankSize_bound)

abbrev sourceArms (src : Source) := oddBankSize src.crtBound
abbrev sourceLog (src : Source) := Nat.clog 2 (sourceArms src+1)
abbrev roundedWordWidth (src : Source) := 2*sourceLog src+3
abbrev subtotalWordWidth (src : Source) := src.residueWidth+sourceLog src

private def countLog : Query :=
  .pullback ShorCountingSeed.probeWidthQuery sourceCRTCount (blankLength sourceCRTCount).bitQuery

private theorem countLog_eval (src : Source) : countLog.eval src.tape 0 = sourceLog src := by
  change ShorCountingSeed.probeWidthQuery.eval ((blankLength sourceCRTCount).output src.tape) 0 = _
  rw [ShorCountingSeed.probeWidthQuery_eval]
  change Nat.clog 2 (sourceCRTCount.eval src.tape 0 + 1) = _
  rw [sourceCRTCount_eval]

@[no_expose] def roundedWidthQuery : Query := add (mul (N 2) countLog) (N 3)
@[no_expose] def subtotalRowsQuery : Query := add sourceCRTCount (N 1)
@[no_expose] def subtotalWidthQuery : Query := add sourceCorrectionWidth countLog

theorem roundedWidthQuery_eval (src : Source) :
    roundedWidthQuery.eval src.tape 0 = roundedWordWidth src := by
  simp [roundedWidthQuery,add,mul,N,Query.eval,Arith.eval,countLog_eval,roundedWordWidth]

theorem subtotalRowsQuery_eval (src : Source) :
    subtotalRowsQuery.eval src.tape 0 = sourceArms src+1 := by
  simp [subtotalRowsQuery,add,N,Query.eval,Arith.eval,sourceCRTCount_eval]

theorem subtotalWidthQuery_eval (src : Source) :
    subtotalWidthQuery.eval src.tape 0 = subtotalWordWidth src := by
  simp [subtotalWidthQuery,add,Query.eval,Arith.eval,sourceCorrectionWidth_eval,countLog_eval,subtotalWordWidth]

/-- Emit the initial sum of the CRT rounding words. -/
@[no_expose] def emitRounded : Transducer := emit sourceCRTCount roundedWidthQuery

/-- Emit the wide subtotal adding one correction row to the modular arms. -/
@[no_expose] def emitSubtotal : Transducer := emit subtotalRowsQuery subtotalWidthQuery

theorem emitRounded_output (src : Source) :
    emitRounded.output src.tape = Input.ofList (code (sourceArms src) (roundedWordWidth src)).bits := by
  rw [emitRounded,emit_output,sourceCRTCount_eval,roundedWidthQuery_eval]

theorem emitSubtotal_output (src : Source) :
    emitSubtotal.output src.tape = Input.ofList (code (sourceArms src+1) (subtotalWordWidth src)).bits := by
  rw [emitSubtotal,emit_output,subtotalRowsQuery_eval,subtotalWidthQuery_eval]

theorem emitRounded_read (src : Source) :
    read (emitRounded.output src.tape).toList =
      some ⟨width (sourceArms src) (roundedWordWidth src),
        flatProgram (sourceArms src) (roundedWordWidth src)⟩ := by
  rw [emitRounded,emit_read,sourceCRTCount_eval,roundedWidthQuery_eval]

theorem emitSubtotal_read (src : Source) :
    read (emitSubtotal.output src.tape).toList =
      some ⟨width (sourceArms src+1) (subtotalWordWidth src),
        flatProgram (sourceArms src+1) (subtotalWordWidth src)⟩ := by
  rw [emitSubtotal,emit_read,subtotalRowsQuery_eval,subtotalWidthQuery_eval]

theorem emitRounded_workspace : ∃ C, ∀ m, emitRounded.workspaceBits m ≤ C*Nat.clog 2 (m+2) :=
  ⟨_,emitRounded.workspaceBits_le⟩

theorem emitSubtotal_workspace : ∃ C, ∀ m, emitSubtotal.workspaceBits m ≤ C*Nat.clog 2 (m+2) :=
  ⟨_,emitSubtotal.workspaceBits_le⟩

theorem sourceManySum_bounds (src : Source) :
    let L := src.tape.length
    let B := (2*L+5)^2+1
    let D := 126*(L+1)*(2*L+5)+1
    width (sourceArms src) (roundedWordWidth src) ≤ B ∧
    width (sourceArms src+1) (subtotalWordWidth src) ≤ B ∧
    depth (flatProgram (sourceArms src) (roundedWordWidth src)) ≤ D ∧
    depth (flatProgram (sourceArms src+1) (subtotalWordWidth src)) ≤ D := by
  have t := src.tape_length
  have scale : src.crtBound + 1 ≤ src.tape.length := by unfold Source.crtBound; omega
  have r : sourceArms src ≤ src.tape.length := (oddBankSize_bound _).trans scale
  have c : sourceLog src ≤ src.tape.length+1 := by
    exact (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := sourceArms src+1)).le).trans (by omega)
  have w : roundedWordWidth src ≤ 2*src.tape.length+5 := by dsimp [roundedWordWidth]; omega
  have u : subtotalWordWidth src ≤ 2*src.tape.length+5 := by dsimp [subtotalWordWidth]; omega
  have frameBound (n k : ℕ) (hn : n ≤ src.tape.length+1) (hk : k ≤ 2*src.tape.length+5) :
      width n k ≤ (2*src.tape.length+5)^2+1 := by
    rw [show width n k = (2*n+3)*k+1 by unfold width; ring,Nat.pow_two]
    exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) hk) _
  have depthBound (n k : ℕ) (hn : n ≤ src.tape.length+1) (hk : k ≤ 2*src.tape.length+5) :
      depth (flatProgram n k) ≤ 126*(src.tape.length+1)*(2*src.tape.length+5)+1 := by
    change (flatProgram n k).length ≤ _
    rw [flatProgram,List.length_map,← show depth (program n k) = (program n k).length from rfl,program_depth]
    exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 126 hn) hk) _
  exact ⟨frameBound _ _ (by omega) w,frameBound _ _ (by omega) u,
    depthBound _ _ (by omega) w,depthBound _ _ (by omega) u⟩

end DepthReduction.Uniform.ShorManySum

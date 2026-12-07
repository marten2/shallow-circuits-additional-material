module

public import DepthReduction.Uniform.TerminalOriginTape
public import DepthReduction.Uniform.CounterEmission

/-! # Serialize the terminal scatter fanout row

The input is the serialized origins of the private wires. For each
logical control, a first scan counts its targets and a second emits
their addresses in order. The row includes an empty fanout when a
control has no private wires.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalScatterEmit

open CircuitCode SerializedScan CounterEmission TerminalSource
open Function

def emitNumber (value : Expr 12) : Code 12 := .seq (.set 10 value) emitUnary

def emitRegister (r : Fin 12) : Code 12 := emitNumber (.reg r)

def sourceKey : Expr 12 := .arith .add (.reg 1) (.const 1)

def whenMatches (c : Code 12) : Code 12 :=
  .branch (.arith .less (.reg 6) sourceKey) .skip
    (.branch (.arith .less sourceKey (.reg 6)) .skip c)

/-- Register 4 is the next private wire, 9 counts matches, and 5 and 7
are the output cursor and bit latch. -/
def recordStep (write : Bool) : Code 12 :=
  .seq (unary 0 6) (.seq (whenMatches
    (.seq (bump 9) (if write then emitRegister 4 else .skip))) (bump 4))

def targetPayload (write : Bool) (control base : ℕ) (records : List ℕ) : List Bool :=
  if write then (targetsFrom control base records).flatMap putNat else []

theorem targetPayload_cons (write : Bool) (c b a : ℕ) (rs : List ℕ) :
    targetPayload write c b (a :: rs) =
      (if a = c+1 ∧ write then putNat b else []) ++ targetPayload write c (b+1) rs := by
  cases write <;> by_cases h : a = c+1 <;> simp [targetPayload,targetsFrom,h]

theorem targetCount_cons (c b a : ℕ) (rs : List ℕ) :
    (targetsFrom c b (a :: rs)).length =
      (if a = c+1 then 1 else 0) + (targetsFrom c (b+1) rs).length := by
  by_cases h : a = c+1 <;> simp [targetsFrom,h,Nat.add_comm]

theorem targetsFrom_count_le (control base : ℕ) (records : List ℕ) :
    (targetsFrom control base records).length ≤ records.length := by
  induction records generalizing base with
  | nil => rfl
  | cons a rs ih =>
    have tail := ih (base+1)
    rw [targetCount_cons]
    simp only [List.length_cons]
    split <;> omega

theorem targetsFrom_bound (control base : ℕ) (records : List ℕ) (q : ℕ)
    (h : q ∈ targetsFrom control base records) :
    q < base + records.length := by
  induction records generalizing base with
  | nil => simp [targetsFrom] at h
  | cons a rs ih =>
    by_cases h₁ : a = control+1
    · simp only [targetsFrom,h₁,ite_true,List.mem_cons] at h
      obtain rfl | tail := h
      · simp
      · have h₂ := ih (base+1) tail
        simp only [List.length_cons]
        omega
    · simp only [targetsFrom,h₁,ite_false] at h
      have h₂ := ih (base+1) h
      simp only [List.length_cons]
      omega

theorem bump_eq {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (s : Fin 12 → Fin cap) (i : Fin 12) (room : (s i).val+1 < cap) :
    (bump i).run (by omega : 0 < cap) input pos s =
      Function.update s i ⟨(s i).val+1,room⟩ := by
  simp [bump,Code.run,Expr.eval,Arith.eval,Nat.mod_eq_of_lt hcap,Nat.mod_eq_of_lt room]

theorem emitNumber_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (posFit : pos < cap) (s : Fin 12 → Fin cap) (value : Expr 12) (x : ℕ)
    (val : (value.eval (by omega : 0 < cap) input pos s).val = x)
    (out : List Bool) (captured : Captured out pos s)
    (room : out.length+(putNat x).length < cap) :
    let t := (emitNumber value).run (by omega : 0 < cap) input pos s
    Captured (out++putNat x) pos t ∧ ∀ k, k ≠ 5 → k ≠ 7 → k ≠ 10 → t k = s k := by
  let u := Function.update s 10 (value.eval (by omega : 0 < cap) input pos s)
  have inv : Captured out pos u := by simpa [u,Captured,Function.update_of_ne] using captured
  have f : (u 10).val = x := by simpa [u] using val
  obtain ⟨ok,frame⟩ := emitUnary_correct input pos hcap posFit u out inv (by rwa [f])
  exact ⟨by rwa [f] at ok,fun k h5 h7 h10 => (frame k h5 h7).trans (Function.update_of_ne h10 ..)⟩

theorem emitRegister_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (posFit : pos < cap) (s : Fin 12 → Fin cap) (r : Fin 12)
    (out : List Bool) (captured : Captured out pos s)
    (room : out.length+(putNat (s r).val).length < cap) :
    let t := (emitRegister r).run (by omega : 0 < cap) input pos s
    Captured (out++putNat (s r).val) pos t ∧ ∀ k, k ≠ 5 → k ≠ 7 → k ≠ 10 → t k = s k :=
  emitNumber_correct input pos hcap posFit s (.reg r) (s r).val rfl out captured room

theorem whenMatches_run {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (s : Fin 12 → Fin cap) (c : Code 12) (control label : ℕ)
    (src : (s 1).val = control) (field : (s 6).val = label) (room : control+1 < cap) :
    (whenMatches c).run (by omega : 0 < cap) input pos s =
      if label = control+1 then c.run (by omega : 0 < cap) input pos s else s := by
  have key : (sourceKey.eval (by omega : 0 < cap) input pos s).val = control+1 := by
    simp [sourceKey,Expr.eval,Arith.eval,src,Nat.mod_eq_of_lt hcap,Nat.mod_eq_of_lt room]
  have less₁ : ((Expr.arith .less (.reg 6) sourceKey).eval
      (by omega : 0 < cap) input pos s).val = if label < control+1 then 1 else 0 := by
    change (Arith.eval .less (s 6).val _)%cap = _
    rw [field,key]
    simp only [Arith.eval]
    split <;> simp [Nat.mod_eq_of_lt hcap]
  have less₂ : ((Expr.arith .less sourceKey (.reg 6)).eval
      (by omega : 0 < cap) input pos s).val = if control+1 < label then 1 else 0 := by
    change (Arith.eval .less _ (s 6).val)%cap = _
    rw [field,key]
    simp only [Arith.eval]
    split <;> simp [Nat.mod_eq_of_lt hcap]
  simp only [whenMatches,Code.run,less₁,less₂]
  rcases lt_trichotomy label (control+1) with lt | eq | gt
  · simp [lt,ne_of_lt lt]
  · simp [eq]
  · simp [gt,ne_of_gt gt,not_lt_of_gt gt]

/-- One record updates its input cursor, output prefix and the private address.
Registers 1, 2, 3 and 8 survive the scan. -/
theorem recordStep_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (fit : input.length < cap) (posFit : pos < cap) (write : Bool) (s : Fin 12 → Fin cap)
    (label control base : ℕ) (pre tail out : List Bool)
    (tape : input = Input.ofList (pre++putNat label++tail))
    (cur : (s 0).val = pre.length) (src : (s 1).val = control) (addr : (s 4).val = base)
    (cfit : control+1 < cap) (bfit : base+1 < cap) (nfit : (s 9).val+1 < cap)
    (captured : Captured out pos s)
    (room : out.length+(if label = control+1 ∧ write then putNat base else []).length < cap) :
    let t := (recordStep write).run (by omega : 0 < cap) input pos s
    (t 0).val = pre.length+(putNat label).length ∧ (t 4).val = base+1 ∧
    (t 9).val = (s 9).val+(if label = control+1 then 1 else 0) ∧
    Captured (out++(if label = control+1 ∧ write then putNat base else [])) pos t ∧
    (∀ k, k ∈ ({1,2,3,8} : Finset (Fin 12)) → t k = s k) := by
  let hp : 0 < cap := by omega
  let u := (unary 0 6).run hp input pos s
  obtain ⟨uc,ul,uf⟩ := unary_correct input pos hcap s 0 6 (by decide) pre tail label tape fit cur
  have src' : (u 1).val = control := by rw [show u 1 = s 1 from uf 1 (by decide) (by decide),src]
  have ub : (u 4).val = base := by rw [show u 4 = s 4 from uf 4 (by decide) (by decide),addr]
  have un : (u 9).val = (s 9).val := congrArg Fin.val (uf 9 (by decide) (by decide))
  have capU : Captured out pos u := ⟨by rw [show u 5 = s 5 from uf 5 (by decide) (by decide),captured.1],
    fun h => (congrArg Fin.val (uf 7 (by decide) (by decide))).trans (captured.2 h)⟩
  let chosen := if label = control+1 then
    (Code.seq (bump 9) (if write then emitRegister 4 else .skip)).run hp input pos u else u
  have step : (recordStep write).run hp input pos s = (bump 4).run hp input pos chosen := by
    change (bump 4).run hp input pos ((whenMatches _).run hp input pos u) = _
    rw [whenMatches_run input pos hcap u _ control label src' ul cfit]
  have chosenProps : (chosen 0).val = pre.length+(putNat label).length ∧
      (chosen 4).val = base ∧
      (chosen 9).val = (s 9).val+(if label = control+1 then 1 else 0) ∧
      Captured (out++(if label = control+1 ∧ write then putNat base else [])) pos chosen ∧
      (∀ k, k ∈ ({1,2,3,8} : Finset (Fin 12)) → chosen k = u k) := by
    by_cases hit : label = control+1
    · let v := (bump 9).run hp input pos u
      have vframe (k : Fin 12) (ne : k ≠ 9) : v k = u k := by
        change ((bump 9).run hp input pos u) k = u k
        rw [bump_eq input pos hcap u 9 (by rwa [un])]
        exact Function.update_of_ne ne ..
      have vn : (v 9).val = (s 9).val+1 := by
        change ((bump 9).run hp input pos u 9).val = _
        rw [bump_eq input pos hcap u 9 (by rwa [un])]
        simpa only [Function.update_self] using congrArg (·+1) un
      have capV : Captured out pos v :=
        ⟨by rw [vframe 5 (by decide),capU.1],fun h =>
          (congrArg Fin.val (vframe 7 (by decide))).trans (capU.2 h)⟩
      have vb : (v 4).val = base := by rwa [vframe 4 (by decide)]
      cases write
      · have eq : chosen = v := by simp only [chosen,hit,ite_true,Bool.false_eq_true,ite_false,Code.run,v]
        rw [eq]
        refine ⟨?_,vb,by simpa only [hit,ite_true] using vn,?_,?_⟩
        · exact (congrArg Fin.val (vframe 0 (by decide))).trans uc
        · simpa using capV
        · intro k hk
          have ne : k ≠ 9 := fun e => (by decide : (9 : Fin 12) ∉ ({1,2,3,8} : Finset (Fin 12))) (e ▸ hk)
          exact vframe k ne
      · have room' : out.length+(putNat (v 4).val).length < cap := by simpa [hit,vb] using room
        obtain ⟨emit,fr⟩ := emitRegister_correct input pos hcap posFit v 4 out capV room'
        have eq : chosen = (emitRegister 4).run hp input pos v := by simp only [chosen,hit,ite_true,Code.run,v]
        rw [eq]
        refine ⟨?_,?_,?_,?_,?_⟩
        · rw [fr 0 (by decide) (by decide) (by decide),vframe 0 (by decide)]; exact uc
        · rwa [fr 4 (by decide) (by decide) (by decide)]
        · simpa only [hit,ite_true,fr 9 (by decide) (by decide) (by decide)] using vn
        · simpa [hit,vb] using emit
        · intro k hk
          have excl (a : Fin 12) (outside : a ∉ ({1,2,3,8} : Finset (Fin 12))) : k ≠ a :=
            fun eq => outside (eq ▸ hk)
          exact (fr k (excl 5 (by decide)) (excl 7 (by decide)) (excl 10 (by decide))).trans
            (vframe k (excl 9 (by decide)))
    · have cu : (u 0).val = pre.length+(putNat label).length := uc
      simp [chosen,hit,cu,ub,un,capU]
  obtain ⟨cc,cb,cn,capC,cf⟩ := chosenProps
  rw [step,bump_eq input pos hcap chosen 4 (by rwa [cb])]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa [Function.update_of_ne (show (0 : Fin 12) ≠ 4 by decide)] using cc
  · simp [cb]
  · simpa [Function.update_of_ne (show (9 : Fin 12) ≠ 4 by decide)] using cn
  · simpa [Captured,Function.update_of_ne (show (5 : Fin 12) ≠ 4 by decide),
      Function.update_of_ne (show (7 : Fin 12) ≠ 4 by decide)] using capC
  · intro k hk
    have ex (a : Fin 12) (outside : a ∉ ({1,2,3,8} : Finset (Fin 12))) : k ≠ a :=
      fun eq => outside (eq ▸ hk)
    exact (Function.update_of_ne (ex 4 (by decide)) ..).trans
      ((cf k hk).trans (uf k (ex 0 (by decide)) (ex 6 (by decide))))

theorem recordSteps_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (fit : input.length < cap) (posFit : pos < cap) (write : Bool) (s : Fin 12 → Fin cap)
    (records : List ℕ) (control base : ℕ) (pre tail out : List Bool)
    (tape : input = Input.ofList (pre ++ records.flatMap putNat ++ tail))
    (cur : (s 0).val = pre.length) (src : (s 1).val = control) (addr : (s 4).val = base)
    (cfit : control+1 < cap) (bfit : base+records.length < cap)
    (nfit : (s 9).val+records.length < cap) (captured : Captured out pos s)
    (room : out.length+(targetPayload write control base records).length < cap) :
    let t := ((recordStep write).run (by omega : 0 < cap) input pos)^[records.length] s
    (t 0).val = pre.length+(records.flatMap putNat).length ∧ (t 4).val = base+records.length ∧
    (t 9).val = (s 9).val+(targetsFrom control base records).length ∧
    Captured (out++targetPayload write control base records) pos t ∧
    (∀ k, k ∈ ({1,2,3,8} : Finset (Fin 12)) → t k = s k) := by
  induction records generalizing s base pre out with
  | nil =>
    exact ⟨by simpa using cur,by simpa using addr, rfl,by simpa [targetPayload,targetsFrom] using captured,
      fun _ _ => rfl⟩
  | cons a rs ih =>
    let hp : 0 < cap := by omega
    let chunk := if a = control+1 ∧ write then putNat base else []
    let t := (recordStep write).run hp input pos s
    have tape₁ : input = Input.ofList (pre ++ putNat a ++ (rs.flatMap putNat ++ tail)) :=
      by simpa only [List.flatMap_cons,List.append_assoc] using tape
    have tape₂ : input = Input.ofList ((pre ++ putNat a) ++ rs.flatMap putNat ++ tail) :=
      by simpa only [List.flatMap_cons,List.append_assoc] using tape
    have splitRoom : out.length+chunk.length+(targetPayload write control (base+1) rs).length < cap := by
      simpa only [targetPayload_cons,List.length_append,Nat.add_assoc,chunk] using room
    simp only [List.length_cons] at bfit nfit
    obtain ⟨tc,tb,tn,capT,tf⟩ := recordStep_correct input pos hcap fit posFit write s
      a control base pre (rs.flatMap putNat ++ tail) out tape₁ cur src addr
      cfit (by omega) (by omega) captured (by omega : out.length+chunk.length<cap)
    have sT : (t 1).val = control := (congrArg Fin.val (tf 1 (by decide))).trans src
    have nT : (t 9).val+rs.length < cap := by
      have ct : (t 9).val = (s 9).val+(if a = control+1 then 1 else 0) := tn
      rw [ct]
      split <;> omega
    obtain ⟨vc,vb,vn,capV,vf⟩ := ih t (base+1) (pre++putNat a) (out++chunk)
      tape₂ (by simpa only [List.length_append] using tc) sT tb (by omega) nT capT
      (by simpa only [List.length_append] using splitRoom)
    simp only [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, List.length_append]
    refine ⟨?_,?_,?_,?_,fun k hk => (vf k hk).trans (tf k hk)⟩
    · simpa only [List.length_append,Nat.add_assoc] using vc
    · simpa only [Nat.add_assoc,Nat.add_comm 1 rs.length] using vb
    · rw [vn,tn,targetCount_cons,Nat.add_assoc]
    · simpa only [targetPayload_cons,List.append_assoc,chunk] using capV

/-- Rewind to the saved origin-record offset and clear the match count
before scanning for the current control. -/
def scanRecords (write : Bool) : Code 12 :=
  .seq (.set 0 (.reg 8)) (.seq (.set 4 (.reg 2)) (.seq (.set 9 (.const 0))
    (.repeat (.reg 3) (recordStep write))))

theorem scanRecords_correct {cap : ℕ} (n control : ℕ) (records : List ℕ)
    (pos : ℕ) (hcap : 1 < cap) (s : Fin 12 → Fin cap) (write : Bool)
    (fits : (originTape n records).length < cap) (posFit : pos < cap)
    (src : (s 1).val = control) (width : (s 2).val = n) (len : (s 3).val = records.length)
    (start : (s 8).val = (putNat n ++ putNat records.length).length)
    (cfit : control+1 < cap) (out : List Bool) (capture : Captured out pos s)
    (room : out.length + (targetPayload write control n records).length < cap) :
    let t := (scanRecords write).run (by omega : 0 < cap) (originTape n records) pos s
    (t 9).val = (targetsFrom control n records).length ∧
    Captured (out++targetPayload write control n records) pos t ∧
    (∀ k, k ∈ ({1,2,3,8} : Finset (Fin 12)) → t k = s k) := by
  let hp : 0 < cap := by omega
  let u : Fin 12 → Fin cap := fun k =>
    if k = 0 then s 8 else if k = 4 then s 2 else if k = 9 then ⟨0,hp⟩ else s k
  have holds (k : Fin 12) (h0 : k ≠ 0) (h4 : k ≠ 4) (h9 : k ≠ 9) : u k = s k := by
    simp [u,h0,h4,h9]
  have nfit : n+records.length < cap := (Nat.le_add_right ..).trans_lt
    ((originTape_length n records).trans_lt fits)
  have tape : originTape n records =
      Input.ofList ((putNat n ++ putNat records.length) ++ records.flatMap putNat ++ []) := by
    simp [originTape,putList,List.append_assoc]
  obtain ⟨_,_,count,inv,frame⟩ := recordSteps_correct (originTape n records) pos hcap fits
    posFit write u records control n (putNat n ++ putNat records.length) [] out tape
    (by simpa [u] using start) (by rwa [holds 1 (by decide) (by decide) (by decide)])
    (by simpa [u] using width) cfit nfit (by simp [u]; omega)
    (by simpa [Captured,u] using capture) room
  have init :
      Function.update (Function.update (Function.update s 0 (s 8)) 4 (s 2)) 9 ⟨0,hp⟩ = u := by
    ext k : 1
    by_cases h0 : k = 0 <;> by_cases h4 : k = 4 <;> by_cases h9 : k = 9 <;>
      simp_all [u]
  have run : (scanRecords write).run hp (originTape n records) pos s =
      ((recordStep write).run hp (originTape n records) pos)^[records.length] u := by
    simp only [scanRecords,Code.run,Expr.eval,Function.update_of_ne (by decide : (2 : Fin 12) ≠ 0),
      Nat.zero_mod,show (⟨0,Nat.zero_lt_of_lt hcap⟩ : Fin cap) = ⟨0,hp⟩ from rfl,init]
    rw [holds 3 (by decide) (by decide) (by decide),len]
  rw [run]
  refine ⟨by simpa [u] using count,inv,fun k hk => (frame k hk).trans ?_⟩
  have ex (a : Fin 12) (outside : a ∉ ({1,2,3,8} : Finset (Fin 12))) : k ≠ a :=
    fun eq => outside (eq ▸ hk)
  exact holds k (ex 0 (by decide)) (ex 4 (by decide)) (ex 9 (by decide))

def scatterGate (n : ℕ) (records : List ℕ) (control : ℕ) : GateCode :=
  .fanout control (targetsFrom control n records)

def scatterRows (n : ℕ) (records : List ℕ) : List GateCode :=
  (List.range n).map (scatterGate n records)

/-- Emit a native fanout row entry. Its opcode and control are followed
by the target count and every matched private address. -/
def emitFanout : Code 12 :=
  .seq (emitNumber (.const 4)) (.seq (emitRegister 1) (.seq (scanRecords false)
    (.seq (emitRegister 9) (scanRecords true))))

theorem emitFanout_correct {cap : ℕ} (n control : ℕ) (records : List ℕ)
    (pos : ℕ) (hcap : 4 < cap) (s : Fin 12 → Fin cap)
    (fits : (originTape n records).length < cap) (posFit : pos < cap)
    (src : (s 1).val = control) (width : (s 2).val = n) (len : (s 3).val = records.length)
    (start : (s 8).val = (putNat n ++ putNat records.length).length)
    (cfit : control+1 < cap) (out : List Bool) (capture : Captured out pos s)
    (room : out.length + (putGate (scatterGate n records control)).length < cap) :
    let t := emitFanout.run (by omega : 0 < cap) (originTape n records) pos s
    Captured (out++putGate (scatterGate n records control)) pos t ∧
    (∀ k, k ∈ ({1,2,3,8} : Finset (Fin 12)) → t k = s k) := by
  let hp : 0 < cap := by omega
  let input := originTape n records
  let targets := targetsFrom control n records
  let tag := out++putNat 4
  let head := tag++putNat control
  let pref := head++putNat targets.length
  change out.length+(putNat 4 ++ putNat control ++ putList putNat targets).length < cap at room
  simp only [List.length_append,putList] at room
  let a := (emitNumber (.const 4)).run hp input pos s
  let b := (emitRegister 1).run hp input pos a
  let c := (scanRecords false).run hp input pos b
  let d := (emitRegister 9).run hp input pos c
  obtain ⟨capA,fA⟩ := emitNumber_correct input pos (by omega : 1 < cap) posFit s
    (.const 4) 4 (Nat.mod_eq_of_lt hcap) out capture (by omega)
  have ctrlA : (a 1).val = control := (congrArg Fin.val (fA 1 (by decide) (by decide) (by decide))).trans src
  obtain ⟨capB,fB⟩ := emitRegister_correct input pos (by omega : 1 < cap) posFit a 1 tag capA
    (by rw [ctrlA]; dsimp only [tag]; simp only [List.length_append]; omega)
  have captureB : Captured head pos b := by simpa only [ctrlA] using capB
  have fPre (k : Fin 12) (hk : k ∈ ({1,2,3,8} : Finset (Fin 12))) : b k = s k := by
    have ex (r : Fin 12) (hr : r ∉ ({1,2,3,8} : Finset (Fin 12))) : k ≠ r :=
      fun e => hr (e ▸ hk)
    exact (fB k (ex 5 (by decide)) (ex 7 (by decide)) (ex 10 (by decide))).trans
      (fA k (ex 5 (by decide)) (ex 7 (by decide)) (ex 10 (by decide)))
  obtain ⟨ct,capC,fC⟩ := scanRecords_correct n control records pos (by omega : 1 < cap) b false
    fits posFit (by rwa [fPre 1 (by decide)]) (by rwa [fPre 2 (by decide)])
    (by rwa [fPre 3 (by decide)]) (by rwa [fPre 8 (by decide)]) cfit head captureB
    (by dsimp [head,tag,targetPayload]; simp only [List.length_append]; omega)
  have captureC : Captured head pos c := by simpa only [targetPayload,Bool.false_eq_true,ite_false,List.append_nil] using capC
  have cnt : (c 9).val = targets.length := ct
  obtain ⟨capD,fD⟩ := emitRegister_correct input pos (by omega : 1 < cap) posFit c 9 head captureC
    (by rw [cnt]; dsimp only [head,tag]; simp only [List.length_append]; omega)
  have captureD : Captured pref pos d := by simpa only [cnt] using capD
  have fMid (k : Fin 12) (hk : k ∈ ({1,2,3,8} : Finset (Fin 12))) : d k = s k := by
    have ex (r : Fin 12) (hr : r ∉ ({1,2,3,8} : Finset (Fin 12))) : k ≠ r :=
      fun e => hr (e ▸ hk)
    exact (fD k (ex 5 (by decide)) (ex 7 (by decide)) (ex 10 (by decide))).trans
      ((fC k hk).trans (fPre k hk))
  obtain ⟨_,capE,fE⟩ := scanRecords_correct n control records pos (by omega : 1 < cap) d true
    fits posFit (by rwa [fMid 1 (by decide)]) (by rwa [fMid 2 (by decide)])
    (by rwa [fMid 3 (by decide)]) (by rwa [fMid 8 (by decide)]) cfit pref captureD
    (by change pref.length+(targets.flatMap putNat).length < cap
        dsimp only [pref,head,tag]
        simp only [List.length_append]
        omega)
  change Captured (out++putGate (scatterGate n records control)) pos
      ((scanRecords true).run hp input pos d) ∧ _
  refine ⟨?_,fun k hk => (fE k hk).trans (fMid k hk)⟩
  simpa only [scatterGate,putGate,putList,targetPayload,ite_true,pref,head,tag,targets,List.append_assoc] using capE

def emitNextFanout : Code 12 := .seq emitFanout (bump 1)

def gatePayload (n : ℕ) (records : List ℕ) (control count : ℕ) : List Bool :=
  (List.range' control count).flatMap (putGate ∘ scatterGate n records)

theorem gatePayload_cons (n : ℕ) (records : List ℕ) (control count : ℕ) :
    gatePayload n records control (count+1) =
      putGate (scatterGate n records control) ++ gatePayload n records (control+1) count := rfl

theorem emitFanouts_correct {cap : ℕ} (n control count : ℕ) (records : List ℕ)
    (pos : ℕ) (hcap : 4 < cap) (s : Fin 12 → Fin cap)
    (fits : (originTape n records).length < cap) (posFit : pos < cap)
    (src : (s 1).val = control) (width : (s 2).val = n) (len : (s 3).val = records.length)
    (start : (s 8).val = (putNat n ++ putNat records.length).length)
    (cfit : control+count < cap) (out : List Bool) (capture : Captured out pos s)
    (room : out.length + (gatePayload n records control count).length < cap) :
    let t := (emitNextFanout.run (by omega : 0 < cap) (originTape n records) pos)^[count] s
    Captured (out++gatePayload n records control count) pos t ∧ (t 1).val = control+count ∧
    t 2 = s 2 ∧ t 3 = s 3 ∧ t 8 = s 8 := by
  induction count generalizing control s out with
  | zero => simpa [gatePayload] using (show Captured out pos s ∧ (s 1).val = control ∧
      s 2 = s 2 ∧ s 3 = s 3 ∧ s 8 = s 8 from ⟨capture,src,rfl,rfl,rfl⟩)
  | succ k ih =>
    let hp : 0 < cap := by omega
    let input := originTape n records
    let g := putGate (scatterGate n records control)
    let u := emitFanout.run hp input pos s
    let v := emitNextFanout.run hp input pos s
    rw [gatePayload_cons,List.length_append] at room
    obtain ⟨capU,f⟩ := emitFanout_correct n control records pos hcap s fits posFit src width len
      start (by omega) out capture (by omega)
    have curU : (u 1).val = control := (congrArg Fin.val (f 1 (by decide))).trans src
    have run : v = Function.update u 1 ⟨control+1,by omega⟩ := by
      change (bump 1).run hp input pos u = _
      rw [bump_eq input pos (by omega) u 1 (by rw [curU]; omega)]
      simp only [curU]
    have frame (j : Fin 12) (ne : j ≠ 1) (hj : j ∈ ({1,2,3,8} : Finset (Fin 12))) :
        v j = s j := by
      rw [run,Function.update_of_ne ne]
      exact f j hj
    have capV : Captured (out++g) pos v := by
      rw [run]
      simpa only [Captured,Function.update_of_ne (by decide : (5 : Fin 12) ≠ 1),
        Function.update_of_ne (by decide : (7 : Fin 12) ≠ 1)] using capU
    obtain ⟨capW,ctl,w₂,w₃,w₈⟩ := ih (control+1) v (by rw [run,Function.update_self])
      (by rwa [frame 2 (by decide) (by decide)]) (by rwa [frame 3 (by decide) (by decide)])
      (by rwa [frame 8 (by decide) (by decide)]) (by omega) (out++g) capV
      (by simpa only [List.length_append,g,Nat.add_assoc] using room)
    simp only [Function.iterate_succ_apply,gatePayload_cons]
    refine ⟨?_,?_,w₂.trans (frame 2 (by decide) (by decide)),
      w₃.trans (frame 3 (by decide) (by decide)),w₈.trans (frame 8 (by decide) (by decide))⟩
    · simpa only [List.append_assoc,g] using capW
    · simpa only [Nat.add_assoc,Nat.add_comm 1 k] using ctl

theorem scatterRows_payload (n : ℕ) (records : List ℕ) :
    (scatterRows n records).flatMap putGate = gatePayload n records 0 n := by
  simp only [scatterRows,gatePayload,List.range_eq_range',List.flatMap_map,Function.comp_def]

theorem scatterRows_length (n : ℕ) (records : List ℕ) : (scatterRows n records).length = n := by
  simp [scatterRows]

theorem targetPayload_length_bound (n control : ℕ) (records : List ℕ) :
    ((targetsFrom control n records).flatMap putNat).length ≤ records.length*(n+records.length) := by
  have bound (ts : List ℕ) (b : ℕ) (h : ∀ t ∈ ts, t < b) :
      (ts.flatMap putNat).length ≤ ts.length*b := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have ht := h t (by simp)
      have tail := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
      simp only [List.flatMap_cons,List.length_append,putNat,List.length_replicate,List.length_cons,
        List.length_nil,Nat.add_mul,Nat.one_mul] at *
      omega
  exact (bound _ _ (fun t mem => targetsFrom_bound _ _ _ _ mem)).trans
    (Nat.mul_le_mul_right _ (targetsFrom_count_le _ _ _))

theorem gatePayload_length_bound (n : ℕ) (records : List ℕ) (control count : ℕ)
    (fits : control+count ≤ n) :
    (gatePayload n records control count).length ≤ count*((originTape n records).length+2)^2 := by
  induction count generalizing control with
  | zero => simp [gatePayload]
  | succ k ih =>
    let size := (originTape n records).length
    have hsize : n+records.length+2 ≤ size := originTape_length n records
    have gs : (putGate (scatterGate n records control)).length ≤ (size+2)^2 := by
      have hcount := targetsFrom_count_le control n records
      have hpay := targetPayload_length_bound n control records
      have hmul : records.length*(n+records.length) ≤ size*size :=
        Nat.mul_le_mul (by omega) (by omega)
      change (putNat 4 ++ putNat control ++ putList putNat (targetsFrom control n records)).length ≤ _
      simp only [List.length_append,putNat,List.length_replicate,List.length_cons,List.length_nil,putList]
      nlinarith
    have tail := ih (control+1) (by omega)
    rw [gatePayload_cons,List.length_append,Nat.succ_mul]
    exact (Nat.add_le_add gs tail).trans_eq (Nat.add_comm ..)

/-- Read the origin header, retaining the record offset for each control's
scan. The zero-based control loop starts at zero. -/
def readScatterHeader : Code 12 := .seq (unary 0 2) (.seq (unary 0 3) (.set 8 (.reg 0)))

def serializeRow : Code 12 :=
  .seq readScatterHeader (.seq (emitRegister 2) (.repeat (.reg 2) emitNextFanout))

def rowSerializer : Transducer where
  lengthQuery := .counter ⟨11,3,.seq serializeRow (.set 0 (.reg 5))⟩
  bitQuery := .counter ⟨11,3,.seq serializeRow (.set 0 (.reg 7))⟩

theorem serializeRow_correct {cap : ℕ} (n : ℕ) (records : List ℕ) (pos : ℕ)
    (hcap : 4 < cap) (fits : (originTape n records).length < cap) (posFit : pos < cap)
    (room : (putList putGate (scatterRows n records)).length < cap) :
    let init : Fin 12 → Fin cap := fun _ => ⟨0,by omega⟩
    let t := serializeRow.run (by omega : 0 < cap) (originTape n records) pos init
    Captured (putList putGate (scatterRows n records)) pos t := by
  let hp : 0 < cap := by omega
  let input := originTape n records
  let init : Fin 12 → Fin cap := fun _ => ⟨0,hp⟩
  let u := (unary 0 2).run hp input pos init
  let v := (unary 0 3).run hp input pos u
  let a := readScatterHeader.run hp input pos init
  let b := (emitRegister 2).run hp input pos a
  have tape : input = Input.ofList ([] ++ putNat n ++ putList putNat records) := by
    simp [input,originTape]
  obtain ⟨uc,un,uf⟩ := unary_correct input pos (by omega : 1 < cap) init 0 2 (by decide)
    [] (putList putNat records) n tape fits rfl
  have tape₂ : input = Input.ofList (putNat n ++ putNat records.length ++ records.flatMap putNat) := by
    simp [input,originTape,putList,List.append_assoc]
  obtain ⟨vc,vl,vf⟩ := unary_correct input pos (by omega : 1 < cap) u 0 3 (by decide)
    (putNat n) (records.flatMap putNat) records.length tape₂ fits (by simpa using uc)
  have updateA : a = Function.update v 8 (v 0) := rfl
  have ctrl : (a 1).val = 0 := by
    rw [updateA,Function.update_of_ne (by decide : (1 : Fin 12) ≠ 8)]
    exact congrArg Fin.val ((vf 1 (by decide) (by decide)).trans (uf 1 (by decide) (by decide)))
  have nA : (a 2).val = n := by
    rw [updateA,Function.update_of_ne (by decide : (2 : Fin 12) ≠ 8)]
    exact (congrArg Fin.val (vf 2 (by decide) (by decide))).trans un
  have len : (a 3).val = records.length := by
    rw [updateA,Function.update_of_ne (by decide : (3 : Fin 12) ≠ 8)]
    exact vl
  have stored : (a 8).val = (putNat n ++ putNat records.length).length := by
    rw [updateA,Function.update_self,List.length_append]
    exact vc
  have capA : Captured [] pos a := by
    refine ⟨?_,fun h => (Nat.not_lt_zero _ h).elim⟩
    rw [updateA,Function.update_of_ne (by decide : (5 : Fin 12) ≠ 8)]
    exact congrArg Fin.val ((vf 5 (by decide) (by decide)).trans (uf 5 (by decide) (by decide)))
  rw [putList,scatterRows_length,scatterRows_payload,List.length_append] at room
  obtain ⟨capB,fB⟩ := emitRegister_correct input pos (by omega : 1 < cap) posFit a 2 [] capA
    (by simpa only [List.length_nil,Nat.zero_add,nA] using
      (show (putNat n).length < cap by omega))
  have capB' : Captured (putNat n) pos b := by simpa only [List.nil_append,nA] using capB
  have bN : (b 2).val = n := (congrArg Fin.val (fB 2 (by decide) (by decide) (by decide))).trans nA
  have b1 : (b 1).val = 0 := (congrArg Fin.val (fB 1 (by decide) (by decide) (by decide))).trans ctrl
  have b3 : (b 3).val = records.length := (congrArg Fin.val (fB 3 (by decide) (by decide) (by decide))).trans len
  have b8 : (b 8).val = (putNat n ++ putNat records.length).length :=
    (congrArg Fin.val (fB 8 (by decide) (by decide) (by decide))).trans stored
  have hc : n < cap := (Nat.le_trans (by omega : n ≤ n+records.length+2)
    (originTape_length n records)).trans_lt fits
  have result := (emitFanouts_correct n 0 n records pos hcap b fits posFit b1 bN b3 b8
    (by simpa only [Nat.zero_add] using hc) (putNat n) capB' room).1
  change Captured (putList putGate (scatterRows n records)) pos
    ((emitNextFanout.run hp input pos)^[(b 2).val] b)
  rw [bN,putList,scatterRows_length,scatterRows_payload]
  exact result

theorem rowSerializer_output (n : ℕ) (records : List ℕ) :
    rowSerializer.output (originTape n records) = Input.ofList (putList putGate (scatterRows n records)) := by
  let input := originTape n records
  let out := Input.ofList (putList putGate (scatterRows n records))
  let cap := (input.length+2)^4
  have hcap : 4 < cap := by
    have h : 2^4 ≤ cap := Nat.pow_le_pow_left (by omega) _
    omega
  have fits : input.length < cap := by
    have h : input.length+2 ≤ cap := by
      simpa [cap] using Nat.pow_le_pow_right (by omega : 0 < input.length+2) (by decide : 1 ≤ (4:ℕ))
    omega
  have bound := gatePayload_length_bound n records 0 n (by simp)
  have nSize : n ≤ input.length := (Nat.le_add_right _ _).trans
    ((Nat.le_add_right _ _).trans (originTape_length n records))
  have hmul := Nat.mul_le_mul_right ((input.length+2)^2) nSize
  have big : input.length+1+input.length*(input.length+2)^2 < cap := by
    dsimp only [cap]
    nlinarith
  have total : out.length < cap := by
    change (putList putGate (scatterRows n records)).length < cap
    rw [putList,scatterRows_length,scatterRows_payload]
    simp only [List.length_append,putNat,List.length_replicate,List.length_cons,List.length_nil]
    change (gatePayload n records 0 n).length ≤ n*(input.length+2)^2 at bound
    omega
  let hp : 0 < cap := by omega
  let state : Fin 12 → Fin cap := fun _ => ⟨0,hp⟩
  have len : (rowSerializer.output input).length = out.length := by
    let t := serializeRow.run hp input 0 state
    have v := (serializeRow_correct n records 0 hcap fits (by omega) total).1
    change (Function.update t 0 (t 5) 0).val = _
    rw [Function.update_self]
    exact v
  apply Input.eq_of_read len
  intro pos
  by_cases within : pos < out.length
  · have v := (serializeRow_correct n records pos hcap fits (within.trans total) total).2 within
    have index : pos < (rowSerializer.output input).length := by rwa [len]
    simp only [Input.read,dite_eq_left index]
    change (rowSerializer.bitQuery.eval input pos).testBit 0 = out.read pos
    let t := serializeRow.run hp input pos state
    change (Function.update t 0 (t 7) 0).val.testBit 0 = _
    rw [Function.update_self]
    have bit : (t 7).val = (out.read pos).toNat := v
    rw [bit]
    cases out.read pos <;> rfl
  · have index : ¬ pos < (rowSerializer.output input).length := by rwa [len]
    simp only [Input.read,dite_eq_right index,dite_eq_right within]

/-- Generate the scatter gate row directly from the raw monomial bank.
The read-only origin tape is virtual, with each required bit generated on demand. -/
def bankRowSerializer : Transducer := rowSerializer.comp TerminalOriginTape.Serialization.originSerializer

theorem bankRowSerializer_output (n : ℕ) (bank : List (List ℕ))
    (arity : ∀ t ∈ bank, (t : List ℕ).length ≤ 12)
    (wellFormed : ∀ t ∈ bank, ∀ a ∈ (t : List ℕ), a < n) :
    bankRowSerializer.output (TerminalOriginTape.rawTape n bank) =
      Input.ofList (putList putGate (scatterRows n (TerminalOriginTape.Serialization.labels bank))) := by
  rw [bankRowSerializer,Transducer.comp_output,TerminalOriginTape.Serialization.originSerializer_run n bank arity wellFormed,
    rowSerializer_output]

end DepthReduction.Uniform.TerminalScatterEmit

module

public import DepthReduction.Uniform.CounterEmission
public import DepthReduction.Uniform.TerminalSource
public import DepthReduction.Exact.WeightProbe

/-! # Emitting the private occurrences of a Shor weight

A supplied weight gives the length of an initial segment in a numbered
private block. The emitter generates the fanout targets in that segment;
its input contains no native gate tags or target list.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorWeightedCopy

open Circuit CircuitCode CounterEmission SerializedScan
open DepthReduction.Exact

/-- The source, first private wire, and number of active occurrences. -/
def record (source base weight : ℕ) : List Bool :=
  putNat source ++ putNat base ++ putNat weight

/-- The phase-exact native fanout into the active occurrence slots. -/
def gateCode (source base weight : ℕ) : GateCode :=
  .fanout source ((List.range' base weight))

private def emitField (e : Expr 12) : Code 12 :=
  .seq (.set 10 e) emitUnary

private theorem emitField_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (hc : 1 < cap) (hp : pos < cap) (s : Fin 12 → Fin cap)
    (e : Expr 12) (v : ℕ) (front : List Bool)
    (ev : (e.eval (by omega : 0 < cap) input pos s).val = v)
    (captured : Captured front pos s) (room : front.length + (putNat v).length < cap) :
    let t := (emitField e).run (by omega : 0 < cap) input pos s
    Captured (front ++ putNat v) pos t ∧ ∀ k, k ≠ 5 → k ≠ 7 → k ≠ 10 → t k = s k := by
  let u := Function.update s 10 (e.eval (by omega : 0 < cap) input pos s)
  have hU : Captured front pos u := by
    simpa [Captured, u, Function.update_of_ne (show (5 : Fin 12) ≠ 10 by decide),
      Function.update_of_ne (show (7 : Fin 12) ≠ 10 by decide)] using captured
  have vu : (u 10).val = v := by simpa [u] using ev
  obtain ⟨out, keep⟩ := emitUnary_correct input pos hc hp u front hU (by simpa only [vu] using room)
  refine ⟨by simpa only [emitField, Code.run, vu] using out, fun k k5 k7 k10 => ?_⟩
  exact (keep k k5 k7).trans (Function.update_of_ne k10 ..)

/-- Advance through one private wire and emit its generated unary ID. -/
private def emitTarget : Code 12 := .seq (emitField (.reg 2)) (bump 2)

private theorem emitTargets_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (hc : 1 < cap) (hp : pos < cap) (s : Fin 12 → Fin cap)
    (base count : ℕ) (front : List Bool) (captured : Captured front pos s)
    (baseAt : (s 2).val = base) (stepsFit : base+count < cap)
    (room : front.length + ((List.range' base count).flatMap putNat).length < cap) :
    let t := (emitTarget.run (by omega : 0 < cap) input pos)^[count] s
    Captured (front ++ (List.range' base count).flatMap putNat) pos t ∧ t 0 = s 0 := by
  induction count generalizing s base front with
  | zero => simpa using And.intro captured (rfl : s 0 = s 0)
  | succ count ih =>
    rw [List.range'_succ, List.flatMap_cons, ← List.append_assoc]
    rw [Function.iterate_succ_apply]
    let u := (emitField (.reg 2)).run (by omega : 0 < cap) input pos s
    have ustep : Captured (front ++ putNat base) pos u ∧ u 2 = s 2 ∧ u 0 = s 0 :=
      let h := emitField_correct input pos hc hp s (.reg 2) base front baseAt captured
        (by simp only [List.range'_succ, List.flatMap_cons, List.length_append] at room; omega)
      ⟨h.1, h.2 _ (by decide) (by decide) (by decide),
        h.2 _ (by decide) (by decide) (by decide)⟩
    have ub : (u 2).val = base := by rw [ustep.2.1, baseAt]
    have bfit : base+1 < cap := by omega
    let v := emitTarget.run (by omega : 0 < cap) input pos s
    have vdef : v = Function.update u 2 (⟨base+1, bfit⟩ : Fin cap) := by
      change (bump (2 : Fin 12)).run _ input pos u = _
      simp [bump, Code.run, Expr.eval, Arith.eval, ub, Nat.mod_eq_of_lt hc,
        Nat.mod_eq_of_lt bfit]
    have vc : Captured (front ++ putNat base) pos v := by
      rw [vdef]
      simpa [Captured, Function.update_of_ne (show (5 : Fin 12) ≠ 2 by decide),
        Function.update_of_ne (show (7 : Fin 12) ≠ 2 by decide)] using ustep.1
    obtain ⟨vt, frame⟩ := ih v (base+1) (front ++ putNat base) vc (by simp [vdef]) (by omega)
      (by simp only [List.range'_succ, List.flatMap_cons, List.length_append] at room ⊢; omega)
    refine ⟨vt, frame.trans ?_⟩
    rw [vdef, Function.update_of_ne (by decide : (0 : Fin 12) ≠ 2)]
    exact ustep.2.2

/-- Parse the three data fields into registers 1, 2 and 3. -/
private def parseRecord : Code 12 :=
  .seq (unary 0 1) (.seq (unary 0 2) (unary 0 3))

private theorem parseAt_correct {cap : ℕ} (input : Input) (source base weight pos : ℕ)
    (hc : 1 < cap) (hfit : input.length < cap)
    (s : Fin 12 → Fin cap) (before after : List Bool)
    (tape : input = Input.ofList (before ++ record source base weight ++ after))
    (start : (s 0).val = before.length) :
    let t := parseRecord.run (by omega : 0 < cap) input pos s
    (t 0).val = before.length+(record source base weight).length ∧
    (t 1).val = source ∧ (t 2).val = base ∧ (t 3).val = weight ∧
     ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → t k = s k := by
  dsimp only
  let a := (unary (0 : Fin 12) 1).run (by omega : 0 < cap) input pos s
  let b := (unary (0 : Fin 12) 2).run (by omega : 0 < cap) input pos a
  let c := (unary (0 : Fin 12) 3).run (by omega : 0 < cap) input pos b
  have ha := unary_correct input pos hc s 0 1 (by decide) before (putNat base ++ putNat weight ++ after)
      source (by simpa only [record, List.append_assoc] using tape) hfit start
  change (a 0).val = _ ∧ (a 1).val = _ ∧ _ at ha
  have hb := unary_correct input pos hc a 0 2 (by decide) (before ++ putNat source) (putNat weight ++ after)
      base (by simpa only [record, List.append_assoc] using tape) hfit
      (by simpa only [List.length_append] using ha.1)
  change (b 0).val = _ ∧ (b 2).val = _ ∧ _ at hb
  have hd := unary_correct input pos hc b 0 3 (by decide) (before ++ putNat source ++ putNat base) after
      weight (by simpa only [record, List.append_assoc] using tape) hfit
      (by simpa only [List.length_append, Nat.add_assoc] using hb.1)
  change (c 0).val = _ ∧ (c 3).val = _ ∧ _ at hd
  change (c 0).val = _ ∧ (c 1).val = _ ∧ (c 2).val = _ ∧ (c 3).val = _ ∧ _
  exact ⟨by simpa only [record, List.length_append, Nat.add_assoc] using hd.1,
    (congrArg Fin.val ((hd.2.2 1 (by decide) (by decide)).trans
      (hb.2.2 1 (by decide) (by decide)))).trans ha.2.1,
    (congrArg Fin.val (hd.2.2 2 (by decide) (by decide))).trans hb.2.1, hd.2.1,
    fun k k0 k1 k2 k3 => (hd.2.2 k k0 k3).trans ((hb.2.2 k k0 k2).trans (ha.2.2 k k0 k1))⟩

private def emitGate : Code 12 :=
  .seq (emitField (.const 4)) (.seq (emitField (.reg 1))
    (.seq (emitField (.reg 3)) (.repeat (.reg 3) emitTarget)))

private theorem emitGate_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (hc : 4 < cap) (hp : pos < cap) (s : Fin 12 → Fin cap)
    (source base weight : ℕ) (front : List Bool) (captured : Captured front pos s)
    (src : (s 1).val = source) (baseAt : (s 2).val = base) (cnt : (s 3).val = weight)
    (stepsFit : base+weight < cap)
    (room : front.length + (putGate (gateCode source base weight)).length < cap) :
    Captured (front ++ putGate (gateCode source base weight)) pos
      (emitGate.run (by omega : 0 < cap) input pos s) ∧
      emitGate.run (by omega : 0 < cap) input pos s 0 = s 0 := by
  simp only [gateCode, putGate, putList, List.length_range'] at room ⊢
  simp only [List.length_append] at room
  let a := (emitField (.const 4)).run (by omega : 0 < cap) input pos s
  let b := (emitField (.reg 1)).run (by omega : 0 < cap) input pos a
  let c := (emitField (.reg 3)).run (by omega : 0 < cap) input pos b
  have ha := emitField_correct input pos (by omega) hp s (.const 4) 4 front
    (by simp [Expr.eval, Nat.mod_eq_of_lt hc]) captured (by omega)
  change Captured _ _ a ∧ _ at ha
  have aSrc : (a 1).val = source :=
    (congrArg Fin.val (ha.2 1 (by decide) (by decide) (by decide))).trans src
  have hb := emitField_correct input pos (by omega) hp a (.reg 1) source (front ++ putNat 4)
    aSrc ha.1 (by simp only [List.length_append]; omega)
  change Captured _ _ b ∧ _ at hb
  have bCnt : (b 3).val = weight := (congrArg Fin.val
    ((hb.2 3 (by decide) (by decide) (by decide)).trans
      (ha.2 3 (by decide) (by decide) (by decide)))).trans cnt
  have hd := emitField_correct input pos (by omega) hp b (.reg 3) weight
    (front ++ putNat 4 ++ putNat source) bCnt hb.1 (by simp only [List.length_append]; omega)
  change Captured _ _ c ∧ _ at hd
  have cCnt : (c 3).val = weight :=
    (congrArg Fin.val (hd.2 3 (by decide) (by decide) (by decide))).trans bCnt
  have cBase : (c 2).val = base := (congrArg Fin.val
    ((hd.2 2 (by decide) (by decide) (by decide)).trans
      ((hb.2 2 (by decide) (by decide) (by decide)).trans
        (ha.2 2 (by decide) (by decide) (by decide))))).trans baseAt
  change Captured _ pos ((emitTarget.run (by omega : 0 < cap) input pos)^[(c 3).val] c) ∧
    ((emitTarget.run (by omega : 0 < cap) input pos)^[(c 3).val] c) 0 = _
  rw [cCnt]
  rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
  obtain ⟨result, frame⟩ :=
    emitTargets_correct input pos (by omega) hp c base weight _ hd.1 cBase stepsFit
      (by simp only [List.length_append]; omega)
  exact ⟨result, frame.trans ((hd.2 0 (by decide) (by decide) (by decide)).trans
    ((hb.2 0 (by decide) (by decide) (by decide)).trans
      (ha.2 0 (by decide) (by decide) (by decide))))⟩

private theorem rangeBitLength_le (base count : ℕ) :
    ((List.range' base count).flatMap putNat).length ≤ count*(base+count+1) := by
  induction count generalizing base with
  | zero => simp
  | succ count ih =>
    rw [List.range'_succ, List.flatMap_cons, List.length_append, Nat.succ_mul]
    have bound := ih (base+1)
    have equal : base+1+count+1 = base+(count+1)+1 := by omega
    rw [equal] at bound
    simp only [putNat, List.length_append, List.length_replicate, List.length_singleton]
    omega

private def query (out : Fin 12) : Query :=
  .counter ⟨11, 1, .seq parseRecord (.seq emitGate (.set 0 (.reg out)))⟩

/-- Exact unary output of a native fanout record. The requested bit is
computed anew from the supplied source, block placement and weight. -/
@[no_expose] def emitRecord : Transducer := ⟨query 5, query 7⟩

private theorem query_values (source base weight pos : ℕ)
    (hp : pos < ((record source base weight).length+2)^2) :
    let input := Input.ofList (record source base weight)
    let bits := putGate (gateCode source base weight)
    (query 5).eval input pos = bits.length ∧
      (pos < bits.length → (query 7).eval input pos = ((Input.ofList bits).read pos).toNat) := by
  dsimp only
  let input := Input.ofList (record source base weight)
  let bits := putGate (gateCode source base weight)
  let L := (record source base weight).length
  let cap := (L+2)^2
  have len : L = source+base+weight+3 := by
    simp [L, record, putNat]
    omega
  have fit : L < cap := by dsimp [cap]; nlinarith
  have hc : 4 < cap := by dsimp [cap]; nlinarith
  have stepsFit : base+weight < cap := by omega
  have tail : ((List.range' base weight).flatMap putNat).length ≤ L*L :=
    (rangeBitLength_le _ _).trans (Nat.mul_le_mul (by omega) (by omega))
  have room : bits.length < cap := by
    simp only [bits, gateCode, putGate, putList, List.length_range', List.length_append,
      putNat, List.length_replicate, List.length_singleton] at *
    change _ < (L+2)^2
    nlinarith
  let s : Fin 12 → Fin cap := fun _ => ⟨0, by omega⟩
  let t := parseRecord.run (by omega : 0 < cap) input pos s
  let u := emitGate.run (by omega : 0 < cap) input pos t
  have ht : (t 1).val = source ∧ (t 2).val = base ∧ (t 3).val = weight ∧ t 5 = s 5 :=
    by
      obtain ⟨_, a, b, c, frame⟩ := parseAt_correct input source base weight pos
        (by omega) fit s [] [] (by simp [input]) rfl
      exact ⟨a, b, c, frame 5 (by decide) (by decide) (by decide) (by decide)⟩
  have init : Captured [] pos t := ⟨congrArg Fin.val ht.2.2.2, by simp⟩
  have result : Captured bits pos u := by
    simpa only [List.length_nil, Nat.zero_add, List.nil_append] using
      (emitGate_correct input pos hc hp t source base weight [] init ht.1 ht.2.1 ht.2.2.1
        stepsFit (by simpa only [List.length_nil, Nat.zero_add] using room)).1
  change (Function.update u 0 (u 5) 0).val = _ ∧
    (pos < bits.length → (Function.update u 0 (u 7) 0).val = _)
  simpa only [Function.update_self] using And.intro result.1 result.2

/-- No list of target wire IDs is supplied or retained on work tape. -/
theorem emitRecord_compute (source base weight : ℕ) :
    emitRecord.compute (record source base weight) = putGate (gateCode source base weight) := by
  let input := Input.ofList (record source base weight)
  let bits := putGate (gateCode source base weight)
  have hzero : 0 < ((record source base weight).length+2)^2 := by positivity
  have len : (emitRecord.output input).length = bits.length :=
    (query_values source base weight 0 hzero).1
  have cap : bits.length < ((record source base weight).length+2)^2 := by
    rw [← len]
    exact emitRecord.output_length_lt input
  have tape : emitRecord.output input = Input.ofList bits := by
    apply Input.eq_of_read len
    intro pos
    by_cases h : pos < bits.length
    · have hpos : pos < (emitRecord.output input).length := by rwa [len]
      rw [Input.read, dite_eq_left hpos]
      change ((query 7).eval input pos).testBit 0 = (Input.ofList bits).read pos
      rw [(query_values source base weight pos (h.trans cap)).2 h]
      cases (Input.ofList bits).read pos <;> rfl
    · rw [Input.read, dite_eq_right (by rwa [len]), Input.read]
      simp only [dite_eq_right (show ¬ pos < (Input.ofList bits).length from h)]
  simpa only [Transducer.compute, Input.toList_ofList] using congrArg Input.toList tape

theorem emitRecord_workspace :
    ∃ C, ∀ size, emitRecord.workspaceBits size ≤ C*Nat.clog 2 (size+2) :=
  ⟨_, emitRecord.workspaceBits_le⟩

private theorem decodeTargets {width : ℕ} (xs : List ℕ) (h : ∀ i ∈ xs, i < width) :
    xs.mapM (GateCode.decodeWire width) = some (xs.attach.map (fun j => (⟨j.val, h _ j.property⟩ : Fin width))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hh : ∀ i ∈ xs, i < width := fun i hi => h i (List.mem_cons_of_mem _ hi)
    simp [List.attach_cons, GateCode.decodeWire, hx, ih hh, List.map_map,
      Function.comp_def]

/-- The active private interval in ambient numbered wires. -/
def targetSet (width base weight : ℕ) : Finset (Fin width) :=
  Finset.univ.filter fun j => base ≤ j.val ∧ j.val < base+weight

/-- The gate bits decode to the native interval fanout, including the
zero-weight case. -/
theorem gateCode_decode {width : ℕ} (source : Fin width) (base weight : ℕ)
    (separate : source.val < base) (fits : base+weight ≤ width) :
    GateCode.decode width (gateCode source.val base weight) =
      some (.fanout source (targetSet width base weight)
        (by simp [targetSet, Nat.not_le_of_gt separate])) := by
  let xs := List.range' base weight
  have h : ∀ i ∈ xs, i < width := fun _ hi => ((List.mem_range'_1.mp hi).2).trans_le fits
  let ts := xs.attach.map (fun j => (⟨j.val, h _ j.property⟩ : Fin width))
  have eq : ts.toFinset = targetSet width base weight := by
    ext j
    simp only [ts, targetSet, List.mem_toFinset, List.mem_map, List.mem_attach, true_and,
      Finset.mem_filter, Finset.mem_univ]
    exact ⟨fun ⟨i, hi⟩ => by rw [← hi]; exact List.mem_range'_1.mp i.property,
      fun hj => ⟨⟨j.val, List.mem_range'_1.mpr hj⟩, rfl⟩⟩
  have hs : source ∉ targetSet width base weight := by simp [targetSet, Nat.not_le_of_gt separate]
  change (do
    let a ← GateCode.decodeWire width source.val
    let ws ← xs.mapM (GateCode.decodeWire width)
    if h : a ∉ ws.toFinset then some (Gate.fanout a ws.toFinset h) else none) = _
  have all : xs.mapM (GateCode.decodeWire width) = some ts := decodeTargets xs h
  rw [GateCode.decodeWire_val, all]
  change (if h : source ∉ ts.toFinset then some (Gate.fanout source ts.toFinset h) else none) = _
  simp only [eq, dite_eq_left hs]

/-- The emitted gate acts with no phase on an arbitrary ambient ket.
The source toggles exactly its active weighted occurrences. -/
theorem gateCode_action {width : ℕ} (source : Fin width) (base weight : ℕ)
    (separate : source.val < base) (fits : base+weight ≤ width) (ψ : Ket (Fin width)) :
    ∃ g, GateCode.decode width (gateCode source.val base weight) = some g ∧
      ∀ x, g.act ψ x = ψ (fun j =>
        if base ≤ j.val ∧ j.val < base+weight then xor (x j) (x source) else x j) := by
  refine ⟨_, gateCode_decode source base weight separate fits, ?_⟩
  intro x
  change ψ (flipTargets source (targetSet width base weight) x) = _
  apply congrArg ψ
  funext j
  simp [flipTargets, targetSet]

/-- The serialized record can be parsed and then validated by the
standard native gate decoder. -/
theorem emitRecord_roundtrip {width : ℕ} (source : Fin width) (base weight : ℕ)
    (separate : source.val < base) (fits : base+weight ≤ width) :
    ∃ g, getGate (emitRecord.compute (record source.val base weight)) =
        some (gateCode source.val base weight, []) ∧
      GateCode.decode width (gateCode source.val base weight) = some g ∧
      ∀ (ψ : Ket (Fin width)) x, g.act ψ x = ψ (fun j =>
        if base ≤ j.val ∧ j.val < base+weight then xor (x j) (x source) else x j) := by
  obtain ⟨g, decode, action⟩ := gateCode_action source base weight separate fits (fun _ => 0)
  refine ⟨g, ?_, decode, fun ψ x => ?_⟩
  · rw [emitRecord_compute]
    simpa only [List.append_nil] using getGate_putGate (gateCode source.val base weight) []
  · obtain ⟨g', decode', act⟩ := gateCode_action source base weight separate fits ψ
    rw [decode] at decode'
    exact (Option.some.inj decode').symm ▸ act x

/-- A private block for each logical input. Within a block the first
`weights i` occurrences carry the corresponding input bit. -/
def rowOrigin {n block : ℕ} (weights : Fin n → ℕ) (k : Fin (n*block)) : Option (Fin n) :=
  let p := (finProdFinEquiv : Fin n × Fin block ≃ Fin (n*block)).symm k
  if p.2.val < weights p.1 then some p.1 else none

/-- The interval formula matches the physical scatter targets
under the canonical numbering of the concatenated wire banks. -/
theorem rowTargets {n block : ℕ} (weights : Fin n → ℕ) (bound : ∀ i, weights i ≤ block)
    (a : Fin n) :
    (Scatter.targets (rowOrigin (block := block) weights) a).map
        (finSumFinEquiv : Fin n ⊕ Fin (n*block) ≃ Fin (n+n*block)).toEmbedding =
      targetSet (n+n*block) (n+a.val*block) (weights a) := by
  ext j
  obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective j
  cases v with
  | inl i =>
    have h : ¬ n+a.val*block ≤ i.val := by have := i.isLt; omega
    simp [Scatter.targets, targetSet, h]
  | inr k =>
    let v := (finProdFinEquiv : Fin n × Fin block ≃ Fin (n*block)).symm k
    have kval : k.val = block*v.1.val+v.2.val := by
      rw [← (finProdFinEquiv : Fin n × Fin block ≃ Fin (n*block)).apply_symm_apply k]
      change v.2.val+block*v.1.val = _
      omega
    have hk : (finSumFinEquiv (Sum.inr k) : Fin (n+n*block)).val = n+k.val := rfl
    change finSumFinEquiv (Sum.inr k) ∈ _ ↔ finSumFinEquiv (Sum.inr k) ∈ _
    have filter : Sum.inr k ∈ Scatter.targets (rowOrigin (block := block) weights) a ↔
        rowOrigin (block := block) weights k = some a := by simp [Scatter.targets]
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, filter]
    simp only [targetSet, Finset.mem_filter, Finset.mem_univ, true_and, hk, rowOrigin]
    change (if v.2.val < weights v.1 then some v.1 else none) = some a ↔
      n+a.val*block ≤ n+k.val ∧ n+k.val < n+a.val*block+weights a
    have vp := v.2.isLt
    constructor
    · intro h
      split at h
      · have eq := Option.some.inj h
        have valEq : k.val = a.val*block+v.2.val := by
          calc
            k.val = block*v.1.val+v.2.val := kval
            _ = _ := by rw [eq, Nat.mul_comm block]
        have small : v.2.val < weights a := by rwa [← eq]
        exact ⟨by omega, by omega⟩
      · contradiction
    · rintro ⟨lo, hi⟩
      have hb : weights a ≤ block := bound a
      have neq : v.1.val = a.val := by
        rcases lt_trichotomy v.1.val a.val with lt | eq | gt
        · have gap := Nat.mul_le_mul_left block (show v.1.val+1 ≤ a.val by omega)
          rw [Nat.mul_add, mul_one] at gap
          rw [Nat.mul_comm a.val block] at lo
          omega
        · exact eq
        · have gap := Nat.mul_le_mul_left block (show a.val+1 ≤ v.1.val by omega)
          rw [Nat.mul_add, mul_one] at gap
          rw [Nat.mul_comm a.val block] at hi
          omega
      have eq : v.1 = a := Fin.ext neq
      have valEq : k.val = a.val*block+v.2.val := by
        calc
          k.val = block*v.1.val+v.2.val := kval
          _ = _ := by rw [eq, Nat.mul_comm block]
      have small : v.2.val < weights a := by omega
      simp [eq, small]

/-- Every emitted weight record is one gate of the parallel
weighted-scatter layer used to form a bank of threshold occurrences. -/
theorem rowGate_decode {n block : ℕ} (weights : Fin n → ℕ) (bound : ∀ i, weights i ≤ block)
    (a : Fin n) :
    GateCode.decode (n+n*block) (gateCode a.val (n+a.val*block) (weights a)) =
      some ((Scatter.gate (rowOrigin (block := block) weights) a).rename
        (finSumFinEquiv : Fin n ⊕ Fin (n*block) ≃ Fin (n+n*block)).toEmbedding) := by
  let c : Fin (n+n*block) := finSumFinEquiv (.inl a)
  have ca : c.val = a.val := rfl
  have sa : c.val < n+a.val*block := by rw [ca]; exact a.isLt.trans_le (Nat.le_add_right ..)
  have room : n+a.val*block+weights a ≤ n+n*block := by
    have w := (Nat.mul_le_mul_right block (Nat.succ_le_of_lt a.isLt))
    have b := bound a
    rw [Nat.succ_mul] at w
    omega
  have dec := gateCode_decode c (n+a.val*block) (weights a) sa room
  rw [ca] at dec
  rw [dec]
  simp only [Scatter.gate, Gate.rename]
  generalize_proofs
  exact congrArg some (by
    congr 1
    exact (rowTargets weights bound a).symm)

/-- The active private bits on a clean load have the exact weighted
popcount required by the modular residue and reconstruction arms. -/
theorem rowOrigin_weight {n block : ℕ} (weights : Fin n → ℕ) (bound : ∀ i, weights i ≤ block)
    (x : Fin n → Bool) :
    WeightProbe.weight (fun k => ((rowOrigin (block := block) weights k).map x).getD false) =
      ∑ i, weights i * (x i).toNat := by
  let f (p : Fin n × Fin block) : ℕ :=
    if p.2.val < weights p.1 then (x p.1).toNat else 0
  have item (k : Fin (n*block)) :
      (((rowOrigin (block := block) weights k).map x).getD false).toNat =
        f (finProdFinEquiv.symm k) := by
    dsimp [rowOrigin, f]
    split <;> simp_all
  simp only [WeightProbe.weight, item]
  rw [finProdFinEquiv.symm.sum_comp f, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [f]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    Nat.cast_id, Fin.card_filter_val_lt, min_eq_right (bound i)]

/-- Specification of a supplied source index, private-block base and
weight. The gate type and every target address are generated. -/
structure WeightRecord where
  source : ℕ
  base : ℕ
  weight : ℕ

def WeightRecord.bits (r : WeightRecord) : List Bool := record r.source r.base r.weight

def WeightRecord.gate (r : WeightRecord) : GateCode := gateCode r.source r.base r.weight

/-- Input width and a list of weights with their source/block placements. -/
def layerRecord (width : ℕ) (rs : List WeightRecord) : List Bool :=
  putNat width ++ putList WeightRecord.bits rs

def layerCode (width : ℕ) (rs : List WeightRecord) : CircuitCode :=
  ⟨width, [rs.map WeightRecord.gate]⟩

private def emitItem : Code 12 := .seq parseRecord emitGate

private theorem emitItems_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (hc : 4 < cap) (hp : pos < cap) (fit : input.length < cap)
    (s : Fin 12 → Fin cap) (rs : List WeightRecord) (before after front : List Bool)
    (tape : input = Input.ofList (before ++ rs.flatMap WeightRecord.bits ++ after))
    (cursor : (s 0).val = before.length) (captured : Captured front pos s)
    (room : front.length + (rs.flatMap (putGate ∘ WeightRecord.gate)).length < cap) :
    let t := (emitItem.run (by omega : 0 < cap) input pos)^[rs.length] s
    Captured (front ++ rs.flatMap (putGate ∘ WeightRecord.gate)) pos t := by
  induction rs generalizing s before front with
  | nil => simpa using captured
  | cons r rs ih =>
    let t := parseRecord.run (by omega : 0 < cap) input pos s
    let u := emitItem.run (by omega : 0 < cap) input pos s
    have tape1 : input = Input.ofList
        (before ++ r.bits ++ (rs.flatMap WeightRecord.bits ++ after)) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    have tstep : (t 0).val = before.length+r.bits.length ∧
        (t 1).val = r.source ∧ (t 2).val = r.base ∧ (t 3).val = r.weight ∧
        ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → t k = s k :=
      parseAt_correct input r.source r.base r.weight pos (by omega) fit s before
        (rs.flatMap WeightRecord.bits ++ after) tape1 cursor
    have ct : Captured front pos t := by
      unfold Captured
      rw [tstep.2.2.2.2 5 (by decide) (by decide) (by decide) (by decide),
        tstep.2.2.2.2 7 (by decide) (by decide) (by decide) (by decide)]
      exact captured
    have rfit : r.base+r.weight < cap := by
      rw [tape1] at fit
      simp only [Input.ofList, List.length_append, WeightRecord.bits, record, putNat,
        List.length_replicate, List.length_singleton] at fit
      omega
    simp only [List.flatMap_cons, List.length_append, Function.comp_apply] at room
    have estep := emitGate_correct input pos hc hp t r.source r.base r.weight front ct
      tstep.2.1 tstep.2.2.1 tstep.2.2.2.1 rfit (by simpa only [WeightRecord.gate] using
        (show front.length+(putGate r.gate).length < cap by omega))
    have ucap : Captured (front ++ putGate r.gate) pos u := estep.1
    have ucur : (u 0).val = (before ++ r.bits).length := by
      change (emitGate.run _ input pos t 0).val = _
      simpa only [List.length_append] using (congrArg Fin.val estep.2).trans tstep.1
    rw [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, ← List.append_assoc]
    exact ih u (before ++ r.bits) (front ++ putGate r.gate)
      (by simpa only [List.flatMap_cons, List.append_assoc] using tape) ucur ucap
      (by simp only [List.length_append]; omega)

private def emitHeader : Code 12 :=
  .seq (unary 0 6) (.seq (unary 0 4) (.seq (emitField (.reg 6))
    (.seq (emitField (.const 1)) (emitField (.reg 4)))))

private theorem emitHeader_correct {cap : ℕ} (width : ℕ) (rs : List WeightRecord) (pos : ℕ)
    (hc : 4 < cap) (hp : pos < cap) (fit : (layerRecord width rs).length < cap)
    (room : width+rs.length+4 < cap) (s : Fin 12 → Fin cap)
    (start : (s 0).val = 0) (capture : Captured [] pos s) :
    let input := Input.ofList (layerRecord width rs)
    let u := emitHeader.run (by omega : 0 < cap) input pos s
    (u 0).val = (putNat width ++ putNat rs.length).length ∧
      (u 4).val = rs.length ∧
      Captured (putNat width ++ putNat 1 ++ putNat rs.length) pos u := by
  dsimp only
  let input := Input.ofList (layerRecord width rs)
  let a := (unary (0 : Fin 12) 6).run (by omega : 0 < cap) input pos s
  let b := (unary (0 : Fin 12) 4).run (by omega : 0 < cap) input pos a
  let c := (emitField (.reg 6)).run (by omega : 0 < cap) input pos b
  let d := (emitField (.const 1)).run (by omega : 0 < cap) input pos c
  let e := (emitField (.reg 4)).run (by omega : 0 < cap) input pos d
  have ha := unary_correct input pos (by omega) s 0 6 (by decide) []
    (putList WeightRecord.bits rs) width (by simp [input, layerRecord]) fit (by simpa using start)
  have hb := unary_correct input pos (by omega) a 0 4 (by decide) (putNat width)
    (rs.flatMap WeightRecord.bits) rs.length (by simp only [input, layerRecord, putList, List.append_assoc])
    fit (by simpa only [List.length_nil, Nat.zero_add] using ha.1)
  have bc : Captured [] pos b := by
    simp only [Captured, List.length_nil, Nat.not_lt_zero, false_implies, and_true] at capture ⊢
    exact (congrArg Fin.val
      ((hb.2.2 5 (by decide) (by decide)).trans (ha.2.2 5 (by decide) (by decide)))).trans capture
  have bw : (b 6).val = width :=
    (congrArg Fin.val (hb.2.2 6 (by decide) (by decide))).trans ha.2.1
  have hc' := emitField_correct input pos (by omega) hp b (.reg 6) width [] bw bc
    (by simp only [List.length_nil, List.length_append, List.length_replicate,
      List.length_singleton, putNat]; omega)
  have cd : Captured (putNat width) pos c := by simpa only [List.nil_append] using hc'.1
  have hd := emitField_correct input pos (by omega) hp c (.const 1) 1 (putNat width)
    (by simp [Expr.eval, Nat.mod_eq_of_lt (show 1 < cap by omega)]) cd
    (by simp only [List.length_append, List.length_replicate, List.length_singleton, putNat]; omega)
  have dn : (d 4).val = rs.length := (congrArg Fin.val
    ((hd.2 4 (by decide) (by decide) (by decide)).trans
      (hc'.2 4 (by decide) (by decide) (by decide)))).trans hb.2.1
  have he := emitField_correct input pos (by omega) hp d (.reg 4) rs.length
    (putNat width ++ putNat 1) dn hd.1
    (by simp only [List.length_append, List.length_replicate, List.length_singleton, putNat]; omega)
  change (e 0).val = _ ∧ (e 4).val = _ ∧ Captured _ _ e
  exact ⟨by simpa only [List.length_append] using (congrArg Fin.val
      ((he.2 0 (by decide) (by decide) (by decide)).trans
        ((hd.2 0 (by decide) (by decide) (by decide)).trans
          (hc'.2 0 (by decide) (by decide) (by decide))))).trans hb.1,
    (congrArg Fin.val (he.2 4 (by decide) (by decide) (by decide))).trans dn, he.1⟩

private theorem gateLen_lt (r : WeightRecord) : (putGate r.gate).length < (r.bits.length+2)^2 := by
  let L := r.bits.length
  have len : L = r.source+r.base+r.weight+3 := by
    simp [L, WeightRecord.bits, record, putNat]
    omega
  have tail : ((List.range' r.base r.weight).flatMap putNat).length ≤ L*L :=
    (rangeBitLength_le _ _).trans (Nat.mul_le_mul (by omega) (by omega))
  change (putGate r.gate).length < (L+2)^2
  simp only [WeightRecord.gate, gateCode, putGate, putList, List.length_range', List.length_append,
    putNat, List.length_replicate, List.length_singleton]
  nlinarith

private theorem bulkBounds (width : ℕ) (rs : List WeightRecord) :
    let L := (layerRecord width rs).length
    (layerCode width rs).bits.length < (L+2)^4 ∧ width+rs.length+4 < (L+2)^4 ∧
      L < (L+2)^4 ∧ 4 < (L+2)^4 := by
  let L := (layerRecord width rs).length
  let S := L+2
  have data : L = width+rs.length+2+(rs.flatMap WeightRecord.bits).length := by
    simp [L, layerRecord, putList, putNat]
    omega
  have two : 2 ≤ S := by omega
  have ss : 4 ≤ S := by dsimp [S]; omega
  have out : (layerCode width rs).bits.length =
      width+rs.length+4+(rs.flatMap (putGate ∘ WeightRecord.gate)).length := by
    simp [layerCode, CircuitCode.bits, putList, putNat, List.flatMap_map, Function.comp_apply]
    omega
  have itemFits (r : WeightRecord) (hr : r ∈ rs) : r.bits.length+2 ≤ S := by
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hr
    rw [hsplit] at data
    simp only [List.flatMap_append, List.flatMap_cons, List.length_append] at data
    dsimp [S]
    omega
  have sumBound (B : ℕ) (items : List WeightRecord)
      (each : ∀ r ∈ items, (putGate r.gate).length ≤ B) :
      (items.flatMap (putGate ∘ WeightRecord.gate)).length ≤ items.length*B := by
    induction items with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, Function.comp_apply, List.length_cons,
        Nat.succ_mul]
      rw [Nat.add_comm (as.length*B)]
      exact add_le_add (each a (List.mem_cons_self ..))
        (ih fun x hx => each x (List.mem_cons_of_mem a hx))
  have payload : (rs.flatMap (putGate ∘ WeightRecord.gate)).length ≤ rs.length*S^2 :=
    sumBound (S^2) rs fun r hr => (gateLen_lt r).le.trans (Nat.pow_le_pow_left (itemFits r hr) 2)
  have b : width+rs.length+4 ≤ 2*S := by dsimp [S]; omega
  have r : rs.length ≤ S := by dsimp [S]; omega
  have p : (rs.flatMap (putGate ∘ WeightRecord.gate)).length ≤ S^3 := by
    calc
      _ ≤ rs.length*S^2 := payload
      _ ≤ S*S^2 := Nat.mul_le_mul_right (S^2) r
      _ = S^3 := by ring
  have pow : 2*S+S^3 < S^4 := by
    have sl : S ≤ S^3 := by
      calc
        S = S^1 := (pow_one _).symm
        _ ≤ S^3 := Nat.pow_le_pow_right (by omega) (by decide)
    have scale := Nat.mul_le_mul_left (S^3) ss
    change S^3*4 ≤ S^4 at scale
    omega
  exact ⟨by change _ < S^4; omega, by change _ < S^4; omega,
    by change _ < S^4; dsimp [S] at b; omega, by change _ < S^4; omega⟩

private def layerQuery (out : Fin 12) : Query :=
  .counter ⟨11, 3, .seq emitHeader (.seq (.repeat (.reg 4) emitItem) (.set 0 (.reg out)))⟩

/-- Emit a single native clock from a list of weighted-copy records. -/
@[no_expose] def emitLayer : Transducer := ⟨layerQuery 5, layerQuery 7⟩

private theorem layerQuery_values (width : ℕ) (rs : List WeightRecord) (pos : ℕ)
    (hp : pos < ((layerRecord width rs).length+2)^4) :
    let input := Input.ofList (layerRecord width rs)
    let bits := (layerCode width rs).bits
    (layerQuery 5).eval input pos = bits.length ∧
      (pos < bits.length → (layerQuery 7).eval input pos = ((Input.ofList bits).read pos).toNat) := by
  dsimp only
  let input := Input.ofList (layerRecord width rs)
  let bits := (layerCode width rs).bits
  let cap := ((layerRecord width rs).length+2)^4
  obtain ⟨room, hroom, fit, hc⟩ := bulkBounds width rs
  change bits.length < cap at room
  change input.length < cap at fit
  let s : Fin 12 → Fin cap := fun _ => ⟨0, by omega⟩
  let h := emitHeader.run (by omega : 0 < cap) input pos s
  let front := putNat width ++ putNat 1 ++ putNat rs.length
  let before := putNat width ++ putNat rs.length
  have hstep : (h 0).val = before.length ∧ (h 4).val = rs.length ∧ Captured front pos h :=
    emitHeader_correct width rs pos hc hp fit hroom s rfl ⟨rfl, by simp⟩
  let u := (emitItem.run (by omega : 0 < cap) input pos)^[rs.length] h
  have concat : bits = front ++ rs.flatMap (putGate ∘ WeightRecord.gate) := by
    simp [bits, front, layerCode, CircuitCode.bits, putList, List.flatMap_map, Function.comp_def,
      List.append_assoc]
  have tape : input = Input.ofList (before ++ rs.flatMap WeightRecord.bits ++ []) := by
    simp [input, before, layerRecord, putList, List.append_assoc]
  have result : Captured bits pos u := by
    rw [concat]
    exact emitItems_correct input pos hc hp fit h rs before [] front tape hstep.1 hstep.2.2
      (by simpa only [concat, List.length_append] using room)
  let v := (emitItem.run (by omega : 0 < cap) input pos)^[(h 4).val] h
  have vu : v = u := by
    change (emitItem.run _ input pos)^[(h 4).val] h = u
    rw [hstep.2.1]
  change (Function.update v 0 (v 5) 0).val = _ ∧
    (pos < bits.length → (Function.update v 0 (v 7) 0).val = _)
  simpa only [Function.update_self, vu] using And.intro result.1 result.2

/-- The entire serialized clock is computed by a fixed-register program
from supplied weights and placements. -/
theorem emitLayer_compute (width : ℕ) (rs : List WeightRecord) :
    emitLayer.compute (layerRecord width rs) = (layerCode width rs).bits := by
  let input := Input.ofList (layerRecord width rs)
  let bits := (layerCode width rs).bits
  have cap : bits.length < ((layerRecord width rs).length+2)^4 := (bulkBounds width rs).1
  have len : (emitLayer.output input).length = bits.length :=
    (layerQuery_values width rs 0 (by positivity)).1
  have tape : emitLayer.output input = Input.ofList bits := by
    apply Input.eq_of_read len
    intro pos
    by_cases h : pos < bits.length
    · have hpos : pos < (emitLayer.output input).length := by rwa [len]
      rw [Input.read, dite_eq_left hpos]
      change ((layerQuery 7).eval input pos).testBit 0 = (Input.ofList bits).read pos
      rw [(layerQuery_values width rs pos (h.trans cap)).2 h]
      cases (Input.ofList bits).read pos <;> rfl
    · rw [Input.read, dite_eq_right (by rwa [len]), Input.read]
      simp only [dite_eq_right (show ¬ pos < (Input.ofList bits).length from h)]
  simpa only [Transducer.compute, Input.toList_ofList] using congrArg Input.toList tape

theorem emitLayer_workspace :
    ∃ C, ∀ size, emitLayer.workspaceBits size ≤ C*Nat.clog 2 (size+2) :=
  ⟨_, emitLayer.workspaceBits_le⟩

/-- The canonical contiguous placements for a weighted occurrence bank. -/
def rowRecords {n : ℕ} (block : ℕ) (weights : Fin n → ℕ) : List WeightRecord :=
  (List.finRange n).map fun a => ⟨a.val, n+a.val*block, weights a⟩

private theorem decodedRowGates {n block : ℕ} (weights : Fin n → ℕ)
    (bound : ∀ a, weights a ≤ block) (as : List (Fin n)) :
    (as.map (fun a => gateCode a.val (n+a.val*block) (weights a))).mapM
      (GateCode.decode (n+n*block)) =
      some (as.map (fun a => (Scatter.gate (rowOrigin (block := block) weights) a).rename
        (finSumFinEquiv : Fin n ⊕ Fin (n*block) ≃ Fin (n+n*block)).toEmbedding)) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [rowGate_decode weights bound a, ih]

/-- Parsing and validating the emitted bit stream yields the exact
load/unload clock of the weighted private bank. Its single layer has
one native fanout per source, including zero-weight sources. The
action holds for arbitrary joint data and private amplitudes. -/
theorem emitRow_roundtrip {n : ℕ} (block : ℕ) (weights : Fin n → ℕ)
    (bound : ∀ a, weights a ≤ block) :
    let input := layerRecord (n+n*block) (rowRecords block weights)
    let code := layerCode (n+n*block) (rowRecords block weights)
    let layout : Fin n ⊕ Fin (n*block) ≃ Fin (n+n*block) := finSumFinEquiv
    ∃ l : Layer (Fin (n+n*block)), parse (emitLayer.compute input) = some code ∧
      code.decode = some [l] ∧ l.gates.length = n ∧
      ∀ ψ : Ket (Fin n ⊕ Fin (n*block)),
        run [l] (relabel layout ψ) =
          relabel layout (run [Scatter.layer (rowOrigin (block := block) weights)] ψ) := by
  dsimp only
  let src := rowOrigin (block := block) weights
  let e : Fin n ⊕ Fin (n*block) ≃ Fin (n+n*block) := finSumFinEquiv
  let localLayer := TerminalSource.generatedLayer src
  let l := localLayer.rename e.toEmbedding
  refine ⟨l, by rw [emitLayer_compute, parse_bits], ?_, ?_, ?_⟩
  · have decode : ((rowRecords block weights).map WeightRecord.gate).mapM
        (GateCode.decode (n+n*block)) = some l.gates := by
      change ((rowRecords block weights).map WeightRecord.gate).mapM
        (GateCode.decode (n+n*block)) = some ((localLayer.gates).map (Gate.rename e.toEmbedding))
      simp only [rowRecords, List.map_map]
      change ((List.finRange n).map (fun a => gateCode a.val (n+a.val*block) (weights a))).mapM
        (GateCode.decode (n+n*block)) = _
      have ldef : localLayer.gates = (List.finRange n).map (Scatter.gate src) := by
        change (List.finRange n).map (TerminalSource.generatedGate src) = _
        exact List.map_congr_left fun a _ => TerminalSource.generatedGate_eq src a
      rw [ldef, List.map_map]
      exact decodedRowGates weights bound _
    have valid : decodeClock (n+n*block) ((rowRecords block weights).map WeightRecord.gate) =
        some l := by
      unfold decodeClock
      rw [decode]
      change (if h : l.gates.Pairwise (fun g h => Disjoint g.support h.support) then
        some (⟨l.gates, h⟩ : Layer (Fin (n+n*block))) else none) = some l
      rw [dite_eq_left l.disjoint]
    change [((rowRecords block weights).map WeightRecord.gate)].mapM (decodeClock (n+n*block)) = _
    simp [List.mapM_cons, valid]
  · change ((localLayer.gates).map (Gate.rename e.toEmbedding)).length = n
    change (((List.finRange n).map (TerminalSource.generatedGate src)).map
      (Gate.rename e.toEmbedding)).length = n
    simp
  · intro ψ
    have ren := rename_run e [localLayer] ψ
    calc
      run [l] (relabel e ψ) = relabel e (run [localLayer] ψ) := ren
      _ = _ := congrArg (relabel e) (TerminalSource.generatedLayer_action src ψ)

end DepthReduction.Uniform.ShorWeightedCopy

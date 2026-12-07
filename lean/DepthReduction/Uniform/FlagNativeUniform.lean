module

public import DepthReduction.Uniform.FlagNativeCircuit
public import DepthReduction.Uniform.FlagNativeCode
public import DepthReduction.PassComposition

/-! # Strict-logspace compiler emitting `flagNative p`

Constructs the strict `Logspace.Transducer` `flagNativeTransducer` that maps any
encoded native circuit `p : Program (Fin n)` (with arbitrary unbounded fanout
and any `n : ℕ`, including `n = 0`) to a validated serialization of
`flagNative p : Program (Fin (7 * n + 1))`.

Also re-exports `cliffordPartTransducer` (backed by `SerializedScan.cliffordTransducer`)
emitting `Paper.Restoration.cliffordPart p` in canonical serialized form, ready to
compose with `CliffordFixedUniform.compileFixedClifford`.
-/

@[expose] public section

namespace DepthReduction.Uniform.FlagNativeUniform

open Circuit CircuitCode SerializedScan
open TerminalMergeReceiver (decodedWidthSource)

/-! ## 15-register counter machine embedding and output-span helpers -/

def low12 : Fin 12 ↪ Fin 15 := Fin.castLEEmb (by decide)

private def Captured15 {cap : ℕ} (front : List Bool) (pos : ℕ) (s : Fin 15 → Fin cap) : Prop :=
  CounterEmission.Captured front pos (s ∘ low12)

def emitVal (e : Expr 15) : Code 15 :=
  .seq (.set 10 e) (CounterEmission.emitUnary.place low12)

def emitConst (v : ℕ) : Code 15 :=
  emitVal (.const v)

private theorem emitVal_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (hcap : 1 < cap) (hp : pos < cap) (s : Fin 15 → Fin cap)
    (e : Expr 15) (front : List Bool) (v : ℕ)
    (captured : Captured15 front pos s)
    (he : (e.eval (by omega : 0 < cap) input pos s).val = v)
    (room : front.length + (putNat v).length < cap) :
    let t := (emitVal e).run (by omega : 0 < cap) input pos s
    Captured15 (front ++ putNat v) pos t ∧ ∀ k : Fin 15, k ≠ 5 → k ≠ 7 → k ≠ 10 → t k = s k := by
  have hpos : 0 < cap := by omega
  let u := Function.update s 10 (e.eval hpos input pos s)
  have hu_cap : CounterEmission.Captured front pos (u ∘ low12) := by
    obtain ⟨h5, h7⟩ := captured
    exact ⟨by simpa [u, low12] using h5, by simpa [u, low12] using h7⟩
  have hu10 : ((u ∘ low12) 10).val = v := by
    simpa [u, low12] using he
  obtain ⟨agree, off⟩ := Code.run_place low12 hpos input pos u CounterEmission.emitUnary
  obtain ⟨ok, frame⟩ := CounterEmission.emitUnary_correct input pos hcap hp (u ∘ low12) front
    hu_cap (by simpa only [hu10] using room)
  simp only [emitVal, Code.run]
  change Captured15 (front ++ putNat v) pos
      ((CounterEmission.emitUnary.place low12).run hpos input pos u) ∧
    ∀ k : Fin 15, k ≠ 5 → k ≠ 7 → k ≠ 10 →
      (CounterEmission.emitUnary.place low12).run hpos input pos u k = s k
  refine ⟨?_, ?_⟩
  · unfold Captured15
    rw [agree]
    simpa only [hu10] using ok
  · intro k hk5 hk7 hk10
    by_cases hlt : k.val < 12
    · let j : Fin 12 := ⟨k.val, hlt⟩
      have hjeq : low12 j = k := Fin.ext rfl
      have hj5 : j ≠ 5 := fun h => hk5 (by rw [← hjeq, h]; rfl)
      have hj7 : j ≠ 7 := fun h => hk7 (by rw [← hjeq, h]; rfl)
      calc
        (CounterEmission.emitUnary.place low12).run hpos input pos u k
            = ((CounterEmission.emitUnary.place low12).run hpos input pos u ∘ low12) j := by
                simp [hjeq]
        _ = CounterEmission.emitUnary.run hpos input pos (u ∘ low12) j := congrFun agree j
        _ = (u ∘ low12) j := frame j hj5 hj7
        _ = u k := by simp [hjeq]
        _ = s k := Function.update_of_ne hk10 _ _
    · have hnot : k ∉ Set.range low12 := by
        rintro ⟨j, hj⟩; exact hlt ((congrArg Fin.val hj) ▸ j.isLt)
      exact (off k hnot).trans (Function.update_of_ne hk10 _ _)

private theorem emitConst_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (hcap : 1 < cap) (hp : pos < cap) (s : Fin 15 → Fin cap)
    (v : ℕ) (front : List Bool)
    (captured : Captured15 front pos s)
    (room : front.length + (putNat v).length < cap) :
    let t := (emitConst v).run (by omega : 0 < cap) input pos s
    Captured15 (front ++ putNat v) pos t ∧ ∀ k : Fin 15, k ≠ 5 → k ≠ 7 → k ≠ 10 → t k = s k := by
  have hv : v < cap := by simp [putNat] at room; omega
  exact emitVal_correct input pos hcap hp s (.const v) front v captured
    (Nat.mod_eq_of_lt hv) room

private theorem emit_seq_correct {cap : ℕ} (input : Input) (pos : ℕ) (hp : 0 < cap)
    (a b : Code 15) (s : Fin 15 → Fin cap) (front c1 c2 : List Bool)
    (ha : let u := a.run hp input pos s
      Captured15 (front ++ c1) pos u ∧ ∀ k : Fin 15, k ≠ 5 → k ≠ 7 → k ≠ 10 → u k = s k)
    (hb : ∀ u : Fin 15 → Fin cap, Captured15 (front ++ c1) pos u →
      (∀ k : Fin 15, k ≠ 5 → k ≠ 7 → k ≠ 10 → u k = s k) →
      let t := b.run hp input pos u
      Captured15 ((front ++ c1) ++ c2) pos t ∧ ∀ k : Fin 15, k ≠ 5 → k ≠ 7 → k ≠ 10 → t k = u k) :
    let t := (Code.seq a b).run hp input pos s
    Captured15 (front ++ (c1 ++ c2)) pos t ∧ ∀ k : Fin 15, k ≠ 5 → k ≠ 7 → k ≠ 10 → t k = s k := by
  obtain ⟨hu_cap, hu_fr⟩ := ha
  obtain ⟨ht_cap, ht_fr⟩ := hb (a.run hp input pos s) hu_cap hu_fr
  simp only [Code.run]
  exact ⟨by simpa only [List.append_assoc] using ht_cap,
    fun k h5 h7 h10 => (ht_fr k h5 h7 h10).trans (hu_fr k h5 h7 h10)⟩

/-! ## Gate-record emitters on `Code 15` (reading `q` in reg `2`, `n` in reg `12`) -/

def eData : Expr 15 := .reg 2
def eFlag : Expr 15 := .arith .add (.arith .add (.reg 12) (.const 1)) (.reg 2)
def eScratch : Expr 15 :=
  .arith .add (.arith .add (.arith .mul (.const 2) (.reg 12)) (.const 1)) (.reg 2)
def eAux (i : ℕ) : Expr 15 :=
  .arith .add
    (.arith .add (.arith .add (.arith .mul (.const 3) (.reg 12)) (.const 1))
      (.arith .mul (.const 4) (.reg 2)))
    (.const i)

def eH (w : Expr 15) : Code 15 := .seq (emitConst 0) (emitVal w)
def eS (w : Expr 15) : Code 15 := .seq (emitConst 1) (emitVal w)
def eT (w : Expr 15) : Code 15 := .seq (emitConst 2) (emitVal w)
def eFanout3 (c t0 t1 t2 : Expr 15) : Code 15 :=
  .seq (emitConst 4)
    (.seq (emitVal c)
      (.seq (emitConst 3)
        (.seq (emitVal t0)
          (.seq (emitVal t1) (emitVal t2)))))

private theorem eFlag_eval {cap : ℕ} (input : Input) (pos : ℕ)
    (s : Fin 15 → Fin cap) (n q : ℕ)
    (hn : (s 12).val = n) (hq : (s 2).val = q) (hqn : q < n) (hbig : 7 * n + 10 < cap) :
    (eFlag.eval (by omega : 0 < cap) input pos s).val = n + 1 + q := by
  simp only [eFlag, Expr.eval, Arith.eval, hn, hq,
    Nat.mod_eq_of_lt (show 1 < cap by omega),
    Nat.mod_eq_of_lt (show n + 1 < cap by omega),
    Nat.mod_eq_of_lt (show n + 1 + q < cap by omega)]

private theorem eScratch_eval {cap : ℕ} (input : Input) (pos : ℕ)
    (s : Fin 15 → Fin cap) (n q : ℕ)
    (hn : (s 12).val = n) (hq : (s 2).val = q) (hqn : q < n) (hbig : 7 * n + 10 < cap) :
    (eScratch.eval (by omega : 0 < cap) input pos s).val = 2 * n + 1 + q := by
  simp only [eScratch, Expr.eval, Arith.eval, hn, hq,
    Nat.mod_eq_of_lt (show 1 < cap by omega),
    Nat.mod_eq_of_lt (show 2 < cap by omega),
    Nat.mod_eq_of_lt (show 2 * n < cap by omega),
    Nat.mod_eq_of_lt (show 2 * n + 1 < cap by omega),
    Nat.mod_eq_of_lt (show 2 * n + 1 + q < cap by omega)]

private theorem eAux_eval {cap : ℕ} (input : Input) (pos : ℕ)
    (s : Fin 15 → Fin cap) (n q i : ℕ)
    (hn : (s 12).val = n) (hq : (s 2).val = q) (hqn : q < n) (hi : i ≤ 3)
    (hbig : 7 * n + 10 < cap) :
    ((eAux i).eval (by omega : 0 < cap) input pos s).val = 3 * n + 1 + 4 * q + i := by
  simp only [eAux, Expr.eval, Arith.eval, hn, hq,
    Nat.mod_eq_of_lt (show 1 < cap by omega),
    Nat.mod_eq_of_lt (show 3 < cap by omega),
    Nat.mod_eq_of_lt (show 4 < cap by omega),
    Nat.mod_eq_of_lt (show i < cap by omega),
    Nat.mod_eq_of_lt (show 3 * n < cap by omega),
    Nat.mod_eq_of_lt (show 3 * n + 1 < cap by omega),
    Nat.mod_eq_of_lt (show 4 * q < cap by omega),
    Nat.mod_eq_of_lt (show 3 * n + 1 + 4 * q < cap by omega),
    Nat.mod_eq_of_lt (show 3 * n + 1 + 4 * q + i < cap by omega)]

private theorem eH_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (hcap : 1 < cap) (hp : pos < cap) (s : Fin 15 → Fin cap)
    (w : Expr 15) (v : ℕ) (front : List Bool)
    (captured : Captured15 front pos s)
    (hw : ∀ u : Fin 15 → Fin cap, (∀ k : Fin 15, k ≠ 5 → k ≠ 7 → k ≠ 10 → u k = s k) →
      (w.eval (by omega : 0 < cap) input pos u).val = v)
    (room : front.length + (putGate (.H v)).length < cap) :
    let t := (eH w).run (by omega : 0 < cap) input pos s
    Captured15 (front ++ putGate (.H v)) pos t ∧ ∀ k : Fin 15, k ≠ 5 → k ≠ 7 → k ≠ 10 → t k = s k := by
  simp only [putGate, List.length_append] at room ⊢
  exact emit_seq_correct input pos (by omega) _ _ s front (putNat 0) (putNat v)
    (emitConst_correct input pos hcap hp s 0 front captured (by omega))
    (fun u hu hfr => emitVal_correct input pos hcap hp u w (front ++ putNat 0) v hu
      (hw u hfr) (by simp only [List.length_append]; omega))

private theorem eS_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (hcap : 1 < cap) (hp : pos < cap) (s : Fin 15 → Fin cap)
    (w : Expr 15) (v : ℕ) (front : List Bool)
    (captured : Captured15 front pos s)
    (hw : ∀ u : Fin 15 → Fin cap, (∀ k : Fin 15, k ≠ 5 → k ≠ 7 → k ≠ 10 → u k = s k) →
      (w.eval (by omega : 0 < cap) input pos u).val = v)
    (room : front.length + (putGate (.S v)).length < cap) :
    let t := (eS w).run (by omega : 0 < cap) input pos s
    Captured15 (front ++ putGate (.S v)) pos t ∧ ∀ k : Fin 15, k ≠ 5 → k ≠ 7 → k ≠ 10 → t k = s k := by
  simp only [putGate, List.length_append] at room ⊢
  exact emit_seq_correct input pos (by omega) _ _ s front (putNat 1) (putNat v)
    (emitConst_correct input pos hcap hp s 1 front captured (by omega))
    (fun u hu hfr => emitVal_correct input pos hcap hp u w (front ++ putNat 1) v hu
      (hw u hfr) (by simp only [List.length_append]; omega))

private theorem eT_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (hcap : 1 < cap) (hp : pos < cap) (s : Fin 15 → Fin cap)
    (w : Expr 15) (v : ℕ) (front : List Bool)
    (captured : Captured15 front pos s)
    (hw : ∀ u : Fin 15 → Fin cap, (∀ k : Fin 15, k ≠ 5 → k ≠ 7 → k ≠ 10 → u k = s k) →
      (w.eval (by omega : 0 < cap) input pos u).val = v)
    (room : front.length + (putGate (.T v)).length < cap) :
    let t := (eT w).run (by omega : 0 < cap) input pos s
    Captured15 (front ++ putGate (.T v)) pos t ∧ ∀ k : Fin 15, k ≠ 5 → k ≠ 7 → k ≠ 10 → t k = s k := by
  simp only [putGate, List.length_append] at room ⊢
  exact emit_seq_correct input pos (by omega) _ _ s front (putNat 2) (putNat v)
    (emitConst_correct input pos hcap hp s 2 front captured (by omega))
    (fun u hu hfr => emitVal_correct input pos hcap hp u w (front ++ putNat 2) v hu
      (hw u hfr) (by simp only [List.length_append]; omega))

private theorem eFanout3_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (hcap : 1 < cap) (hp : pos < cap) (s : Fin 15 → Fin cap)
    (c t0 t1 t2 : Expr 15) (vc vt0 vt1 vt2 : ℕ) (front : List Bool)
    (captured : Captured15 front pos s)
    (hc : ∀ u : Fin 15 → Fin cap, (∀ k : Fin 15, k ≠ 5 → k ≠ 7 → k ≠ 10 → u k = s k) →
      (c.eval (by omega : 0 < cap) input pos u).val = vc)
    (h0 : ∀ u : Fin 15 → Fin cap, (∀ k : Fin 15, k ≠ 5 → k ≠ 7 → k ≠ 10 → u k = s k) →
      (t0.eval (by omega : 0 < cap) input pos u).val = vt0)
    (ht1 : ∀ u : Fin 15 → Fin cap, (∀ k : Fin 15, k ≠ 5 → k ≠ 7 → k ≠ 10 → u k = s k) →
      (t1.eval (by omega : 0 < cap) input pos u).val = vt1)
    (ht2 : ∀ u : Fin 15 → Fin cap, (∀ k : Fin 15, k ≠ 5 → k ≠ 7 → k ≠ 10 → u k = s k) →
      (t2.eval (by omega : 0 < cap) input pos u).val = vt2)
    (room : front.length + (putGate (.fanout vc [vt0, vt1, vt2])).length < cap) :
    let t := (eFanout3 c t0 t1 t2).run (by omega : 0 < cap) input pos s
    Captured15 (front ++ putGate (.fanout vc [vt0, vt1, vt2])) pos t ∧
      ∀ k : Fin 15, k ≠ 5 → k ≠ 7 → k ≠ 10 → t k = s k := by
  have hpg : putGate (.fanout vc [vt0, vt1, vt2]) =
      putNat 4 ++ (putNat vc ++ (putNat 3 ++ (putNat vt0 ++ (putNat vt1 ++ putNat vt2)))) := by
    simp [putGate, putList, List.append_assoc]
  rw [hpg] at room ⊢
  simp only [List.length_append] at room
  refine emit_seq_correct input pos (by omega) _ _ s front (putNat 4) _
    (emitConst_correct input pos hcap hp s 4 front captured (by omega))
    (fun u1 hu1 hf1 => emit_seq_correct input pos (by omega) _ _ u1 _ (putNat vc) _
      (emitVal_correct input pos hcap hp u1 c _ vc hu1 (hc u1 hf1)
        (by simp only [List.length_append]; omega))
      (fun u2 hu2 hf2 => emit_seq_correct input pos (by omega) _ _ u2 _ (putNat 3) _
        (emitConst_correct input pos hcap hp u2 3 _ hu2
          (by simp only [List.length_append]; omega))
        (fun u3 hu3 hf3 => emit_seq_correct input pos (by omega) _ _ u3 _ (putNat vt0) _
          (emitVal_correct input pos hcap hp u3 t0 _ vt0 hu3
            (h0 u3 fun k a b d => (hf3 k a b d).trans ((hf2 k a b d).trans (hf1 k a b d)))
            (by simp only [List.length_append]; omega))
          (fun u4 hu4 hf4 => emit_seq_correct input pos (by omega) _ _ u4 _ (putNat vt1) (putNat vt2)
            (emitVal_correct input pos hcap hp u4 t1 _ vt1 hu4
              (ht1 u4 fun k a b d => (hf4 k a b d).trans ((hf3 k a b d).trans ((hf2 k a b d).trans (hf1 k a b d))))
              (by simp only [List.length_append]; omega))
            (fun u5 hu5 hf5 => emitVal_correct input pos hcap hp u5 t2 _ vt2 hu5
              (ht2 u5 fun k a b d => (hf5 k a b d).trans ((hf4 k a b d).trans
                ((hf3 k a b d).trans ((hf2 k a b d).trans (hf1 k a b d)))))
              (by simp only [List.length_append]; omega))))))

/-! ## Gate scanning, Clifford emission, and generic T-clock emission on `Code 15` -/

def scanGate15 : Code 15 := SerializedScan.scanGate.place low12
def countGate15 : Code 15 := SerializedScan.countGate.place low12
def isClifford15 : Expr 15 := SerializedScan.isClifford.place low12
def isT15 : Expr 15 := .arith .sub (.const 1) isClifford15
def emitCliffordGate15 : Code 15 := SerializedScan.emitCliffordGate.place low12

private theorem scanGate15_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 15 → Fin cap) (g : GateCode) (before after : List Bool)
    (tape : input = Input.ofList (before ++ putGate g ++ after))
    (fits : input.length < cap) (start : (s 0).val = before.length) :
    let t := scanGate15.run (by omega : 0 < cap) input pos s
    (t 0).val = before.length + (putGate g).length ∧
      (t 1).val = opcode g ∧ (t 2).val = primary g ∧
      ∀ j : Fin 15, 5 ≤ j.val → t j = s j := by
  have hpos : 0 < cap := by omega
  obtain ⟨agree, off⟩ := Code.run_place low12 hpos input pos s SerializedScan.scanGate
  obtain ⟨h0, h1, h2, hfr⟩ := SerializedScan.scanGate_correct input pos hcap (s ∘ low12) g before
    after tape fits start
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (congrArg Fin.val (congrFun agree 0)).trans h0
  · exact (congrArg Fin.val (congrFun agree 1)).trans h1
  · exact (congrArg Fin.val (congrFun agree 2)).trans h2
  · intro j hj
    by_cases hlt : j.val < 12
    · let i : Fin 12 := ⟨j.val, hlt⟩
      have hieq : low12 i = j := Fin.ext rfl
      calc
        scanGate15.run hpos input pos s j = (scanGate15.run hpos input pos s ∘ low12) i := by simp [hieq]
        _ = SerializedScan.scanGate.run hpos input pos (s ∘ low12) i := congrFun agree i
        _ = (s ∘ low12) i := hfr i hj
        _ = s j := by simp [hieq]
    · exact off j (fun ⟨i, hi⟩ => hlt ((congrArg Fin.val hi) ▸ i.isLt))

private theorem isClifford15_eval {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 15 → Fin cap) (g : GateCode) (tag : (s 1).val = opcode g) :
    (isClifford15.eval (by omega : 0 < cap) input pos s).val = g.tWire.isNone.toNat := by
  rw [isClifford15, Expr.eval_place]
  exact SerializedScan.isClifford_eval input pos hcap (s ∘ low12) g tag

private theorem isT15_eval {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 15 → Fin cap) (g : GateCode) (tag : (s 1).val = opcode g) :
    (isT15.eval (by omega : 0 < cap) input pos s).val = g.tWire.isSome.toNat := by
  have hcl := isClifford15_eval input pos hcap s g tag
  simp only [isT15, Expr.eval, Arith.eval, hcl, Nat.mod_eq_of_lt (show 1 < cap by omega)]
  cases g.tWire <;> simp [Nat.mod_eq_of_lt (show 1 < cap by omega)]

private theorem emitCliffordGate15_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 15 → Fin cap) (g : GateCode) (before after out : List Bool)
    (tape : input = Input.ofList (before ++ putGate g ++ after))
    (fits : input.length < cap) (start : (s 0).val = before.length)
    (posFit : pos < cap) (captured : Captured15 out pos s)
    (room : (out ++ if g.tWire.isNone then putGate g else []).length < cap) :
    let t := emitCliffordGate15.run (by omega : 0 < cap) input pos s
    (t 0).val = before.length + (putGate g).length ∧
      Captured15 (out ++ if g.tWire.isNone then putGate g else []) pos t ∧
      t 6 = s 6 ∧ ∀ j : Fin 15, 9 ≤ j.val → t j = s j := by
  have hpos : 0 < cap := by omega
  obtain ⟨agree, off⟩ := Code.run_place low12 hpos input pos s SerializedScan.emitCliffordGate
  let s12 := s ∘ low12
  let a := Function.update s12 8 (s12 0)
  let b := SerializedScan.scanGate.run hpos input pos a
  have ha0 : (a 0).val = before.length := start
  obtain ⟨bcur, btag, _, bfr⟩ := SerializedScan.scanGate_correct input pos hcap a g before after
    tape fits ha0
  have hflag := SerializedScan.isClifford_eval input pos hcap b g btag
  have hb8 : (b 8).val = before.length := (congrArg Fin.val (bfr 8 (by decide))).trans start
  have hb_cap : CounterEmission.Captured out pos b := by
    have r5 : b 5 = s12 5 := (bfr 5 (by decide)).trans (Function.update_of_ne (by decide) _ _)
    have r7 : b 7 = s12 7 := (bfr 7 (by decide)).trans (Function.update_of_ne (by decide) _ _)
    simpa only [Captured15, CounterEmission.Captured, r5, r7] using captured
  have hb6 : b 6 = s12 6 := (bfr 6 (by decide)).trans (Function.update_of_ne (by decide) _ _)
  have hbrest (j : Fin 12) (hj : 9 ≤ j.val) : b j = s12 j :=
    (bfr j (by omega)).trans (Function.update_of_ne (by intro e; subst j; contradiction) _ _)
  have h12 :
      let v := SerializedScan.emitCliffordGate.run hpos input pos s12
      (v 0).val = before.length + (putGate g).length ∧
        CounterEmission.Captured (out ++ if g.tWire.isNone then putGate g else []) pos v ∧
        v 6 = s12 6 ∧ ∀ j : Fin 12, 9 ≤ j.val → v j = s12 j := by
    simp only [SerializedScan.emitCliffordGate, Code.run, Expr.eval]
    change let v := if (SerializedScan.isClifford.eval hpos input pos b).val = 0 then b else
        CounterEmission.emitRaw.run hpos input pos b
      (v 0).val = _ ∧ CounterEmission.Captured _ pos v ∧ v 6 = s12 6 ∧ ∀ j : Fin 12, 9 ≤ j.val → v j = s12 j
    rw [hflag]
    cases hkeep : g.tWire.isNone
    · simp only [Bool.toNat_false, ite_true, Bool.false_eq_true, ite_false, List.append_nil]
      exact ⟨bcur, hb_cap, hb6, hbrest⟩
    · simp only [hkeep, Bool.toNat_true, Nat.one_ne_zero, ite_false, ite_true] at room ⊢
      obtain ⟨ok, rfr⟩ := CounterEmission.emitRaw_correct_on_append input pos (by omega : 1 < cap)
        posFit b out before (putGate g) after tape hb_cap hb8 bcur
        (by simpa only [List.length_append] using room)
      exact ⟨(congrArg Fin.val (rfr 0 (by decide) (by decide))).trans bcur,
        ok,
        (rfr 6 (by decide) (by decide)).trans hb6,
        fun j hj => (rfr j (by intro e; subst j; contradiction)
          (by intro e; subst j; contradiction)).trans (hbrest j hj)⟩
  obtain ⟨v0, vcap, v6, vrest⟩ := h12
  refine ⟨(congrArg Fin.val (congrFun agree 0)).trans v0, ?_,
    (congrFun agree 6).trans v6, ?_⟩
  · unfold Captured15 emitCliffordGate15
    rw [agree]
    exact vcap
  · intro j hj
    by_cases hlt : j.val < 12
    · let i : Fin 12 := ⟨j.val, hlt⟩
      have hieq : low12 i = j := Fin.ext rfl
      calc
        emitCliffordGate15.run hpos input pos s j
            = (emitCliffordGate15.run hpos input pos s ∘ low12) i := by simp [hieq]
        _ = SerializedScan.emitCliffordGate.run hpos input pos s12 i := congrFun agree i
        _ = s12 i := vrest i hj
        _ = s j := by simp [s12, hieq]
    · exact off j (fun ⟨i, hi⟩ => hlt ((congrArg Fin.val hi) ▸ i.isLt))

private theorem emitCliffordGates15_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 15 → Fin cap) (gs : List GateCode) (before after out : List Bool)
    (tape : input = Input.ofList (before ++ gs.flatMap putGate ++ after))
    (fits : input.length < cap) (start : (s 0).val = before.length)
    (posFit : pos < cap) (captured : Captured15 out pos s)
    (room : (out ++ ((gs.filter fun g => g.tWire.isNone).flatMap putGate)).length < cap) :
    let t := (emitCliffordGate15.run (by omega : 0 < cap) input pos)^[gs.length] s
    (t 0).val = before.length + (gs.flatMap putGate).length ∧
      Captured15 (out ++ ((gs.filter fun g => g.tWire.isNone).flatMap putGate)) pos t ∧
      t 6 = s 6 ∧ ∀ j : Fin 15, 9 ≤ j.val → t j = s j := by
  induction gs generalizing s before out with
  | nil => exact ⟨by simpa using start, by simpa using captured, rfl, fun _ _ => rfl⟩
  | cons g gs ih =>
    let u := emitCliffordGate15.run (by omega : 0 < cap) input pos s
    let recBits := if g.tWire.isNone then putGate g else []
    have hfields : ((g :: gs).filter fun a => a.tWire.isNone).flatMap putGate =
        recBits ++ ((gs.filter fun a => a.tWire.isNone).flatMap putGate) := by
      cases hkeep : g.tWire.isNone <;> simp [recBits, hkeep]
    have room' : ((out ++ recBits) ++ ((gs.filter fun a => a.tWire.isNone).flatMap putGate)).length < cap := by
      simpa only [hfields, List.append_assoc] using room
    have gtape : input = Input.ofList (before ++ putGate g ++ (gs.flatMap putGate ++ after)) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    obtain ⟨p1, n1, f6_1, fr1⟩ := emitCliffordGate15_correct input pos hcap s g before _ out
      gtape fits start posFit captured (by
        change (out ++ recBits).length < cap
        simp only [List.length_append] at room' ⊢
        omega)
    have rtape : input = Input.ofList ((before ++ putGate g) ++ gs.flatMap putGate ++ after) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    obtain ⟨p2, n2, f6_2, fr2⟩ := ih u (before ++ putGate g) (out ++ recBits) rtape
      (by simpa only [List.length_append] using p1) n1 room'
    simp only [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, List.length_append, hfields]
    exact ⟨by simpa only [List.length_append, Nat.add_assoc] using p2,
      by simpa only [List.append_assoc] using n2,
      f6_2.trans f6_1,
      fun j hj => (fr2 j hj).trans (fr1 j hj)⟩

def emitTGate (body : Code 15) : Code 15 :=
  .seq scanGate15 (.branch isT15 body .skip)

def emitTClock (countExpr : Expr 15) (body : Code 15) : Code 15 :=
  .seq (emitVal countExpr)
    (.seq (.set 0 (.reg 9))
      (.repeat (.reg 6) (emitTGate body)))

private theorem emitTGate_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 15 → Fin cap) (g : GateCode) (before after out : List Bool)
    (n : ℕ) (emitOne : ℕ → List GateCode) (body : Code 15)
    (tape : input = Input.ofList (before ++ putGate g ++ after))
    (fits : input.length < cap) (start : (s 0).val = before.length)
    (hn : (s 12).val = n)
    (htbound : ∀ q, g.tWire = some q → q < n)
    (captured : Captured15 out pos s)
    (hbody : ∀ (u : Fin 15 → Fin cap) (q : ℕ),
      (u 12).val = n → (u 2).val = q → q < n →
      Captured15 out pos u →
      out.length + ((emitOne q).flatMap putGate).length < cap →
      let t := body.run (by omega : 0 < cap) input pos u
      Captured15 (out ++ (emitOne q).flatMap putGate) pos t ∧
        ∀ k : Fin 15, k ≠ 5 → k ≠ 7 → k ≠ 10 → t k = u k)
    (room : (out ++ ((([g].filterMap GateCode.tWire).flatMap emitOne).flatMap putGate)).length < cap) :
    let t := (emitTGate body).run (by omega : 0 < cap) input pos s
    (t 0).val = before.length + (putGate g).length ∧
      Captured15 (out ++ ((([g].filterMap GateCode.tWire).flatMap emitOne).flatMap putGate)) pos t ∧
      t 6 = s 6 ∧ t 9 = s 9 ∧ t 11 = s 11 ∧ t 12 = s 12 ∧ t 13 = s 13 := by
  have hpos : 0 < cap := by omega
  let u := scanGate15.run hpos input pos s
  obtain ⟨u0, u1, u2, ufr⟩ := scanGate15_correct input pos hcap s g before after tape fits start
  have hu_cap : Captured15 out pos u := by
    obtain ⟨h5, h7⟩ := captured
    have r5 : u 5 = s 5 := ufr 5 (by decide)
    have r7 : u 7 = s 7 := ufr 7 (by decide)
    exact ⟨by simpa [low12, r5] using h5, by simpa [low12, r7] using h7⟩
  have hu12 : (u 12).val = n := (congrArg Fin.val (ufr 12 (by decide))).trans hn
  have hflag := isT15_eval input pos hcap u g u1
  simp only [emitTGate, Code.run]
  change let t := if (isT15.eval hpos input pos u).val = 0 then u else body.run hpos input pos u
    (t 0).val = _ ∧ Captured15 _ pos t ∧
      t 6 = s 6 ∧ t 9 = s 9 ∧ t 11 = s 11 ∧ t 12 = s 12 ∧ t 13 = s 13
  rw [hflag]
  cases htw : g.tWire with
  | none =>
    simp only [Option.isSome_none, Bool.toNat_false, ite_true, List.filterMap_cons,
      htw, List.filterMap_nil, List.flatMap_nil, List.append_nil]
    exact ⟨u0, hu_cap, ufr 6 (by decide), ufr 9 (by decide), ufr 11 (by decide),
      ufr 12 (by decide), ufr 13 (by decide)⟩
  | some q =>
    have hq_prim : primary g = q := by
      cases g <;> simp [GateCode.tWire] at htw
      subst htw; rfl
    have hqn : q < n := htbound q htw
    have hchunk : (([g].filterMap GateCode.tWire).flatMap emitOne).flatMap putGate =
        (emitOne q).flatMap putGate := by
      simp [htw]
    rw [hchunk] at room ⊢
    simp only [Option.isSome_some, Bool.toNat_true, Nat.one_ne_zero, ite_false]
    obtain ⟨bcap, bfr⟩ := hbody u q hu12 (u2.trans hq_prim) hqn hu_cap
      (by simpa only [List.length_append] using room)
    refine ⟨(congrArg Fin.val (bfr 0 (by decide) (by decide) (by decide))).trans u0,
      bcap,
      (bfr 6 (by decide) (by decide) (by decide)).trans (ufr 6 (by decide)),
      (bfr 9 (by decide) (by decide) (by decide)).trans (ufr 9 (by decide)),
      (bfr 11 (by decide) (by decide) (by decide)).trans (ufr 11 (by decide)),
      (bfr 12 (by decide) (by decide) (by decide)).trans (ufr 12 (by decide)),
      (bfr 13 (by decide) (by decide) (by decide)).trans (ufr 13 (by decide))⟩

private theorem emitTGates_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 15 → Fin cap) (gs : List GateCode) (before after out : List Bool)
    (n : ℕ) (emitOne : ℕ → List GateCode) (body : Code 15)
    (tape : input = Input.ofList (before ++ gs.flatMap putGate ++ after))
    (fits : input.length < cap) (start : (s 0).val = before.length)
    (hn : (s 12).val = n)
    (htbound : ∀ q ∈ gs.filterMap GateCode.tWire, q < n)
    (captured : Captured15 out pos s)
    (hbody : ∀ (u : Fin 15 → Fin cap) (cur : List Bool) (q : ℕ),
      (u 12).val = n → (u 2).val = q → q < n →
      Captured15 cur pos u →
      cur.length + ((emitOne q).flatMap putGate).length < cap →
      let t := body.run (by omega : 0 < cap) input pos u
      Captured15 (cur ++ (emitOne q).flatMap putGate) pos t ∧
        ∀ k : Fin 15, k ≠ 5 → k ≠ 7 → k ≠ 10 → t k = u k)
    (room : (out ++ (((gs.filterMap GateCode.tWire).flatMap emitOne).flatMap putGate)).length < cap) :
    let t := ((emitTGate body).run (by omega : 0 < cap) input pos)^[gs.length] s
    (t 0).val = before.length + (gs.flatMap putGate).length ∧
      Captured15 (out ++ (((gs.filterMap GateCode.tWire).flatMap emitOne).flatMap putGate)) pos t ∧
      t 6 = s 6 ∧ t 9 = s 9 ∧ t 11 = s 11 ∧ t 12 = s 12 ∧ t 13 = s 13 := by
  induction gs generalizing s before out with
  | nil => exact ⟨by simpa using start, by simpa using captured, rfl, rfl, rfl, rfl, rfl⟩
  | cons g gs ih =>
    let u := (emitTGate body).run (by omega : 0 < cap) input pos s
    let headChunk := (([g].filterMap GateCode.tWire).flatMap emitOne).flatMap putGate
    let tailChunk := ((gs.filterMap GateCode.tWire).flatMap emitOne).flatMap putGate
    have hsplit : (((g :: gs).filterMap GateCode.tWire).flatMap emitOne).flatMap putGate =
        headChunk ++ tailChunk := by
      cases htw : g.tWire <;> simp [headChunk, tailChunk, htw]
    have room' : ((out ++ headChunk) ++ tailChunk).length < cap := by
      simpa only [hsplit, List.append_assoc] using room
    have gtape : input = Input.ofList (before ++ putGate g ++ (gs.flatMap putGate ++ after)) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    have hgb : ∀ q, g.tWire = some q → q < n := fun q hq =>
      htbound q (List.mem_filterMap.mpr ⟨g, List.mem_cons_self, hq⟩)
    have hgsb : ∀ q ∈ gs.filterMap GateCode.tWire, q < n := fun q hq => by
      obtain ⟨a, ha, hta⟩ := List.mem_filterMap.mp hq
      exact htbound q (List.mem_filterMap.mpr ⟨a, List.mem_cons_of_mem _ ha, hta⟩)
    obtain ⟨u0, ucap, u6, u9, u11, u12, u13⟩ := emitTGate_correct input pos hcap s g before _ out
      n emitOne body gtape fits start hn hgb captured
      (fun w q hw12 hw2 hqn hwcap hwroom => hbody w out q hw12 hw2 hqn hwcap hwroom)
      (by
        change (out ++ headChunk).length < cap
        simp only [List.length_append] at room' ⊢
        omega)
    change u 12 = s 12 at u12
    have rtape : input = Input.ofList ((before ++ putGate g) ++ gs.flatMap putGate ++ after) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    obtain ⟨p2, n2, f6, f9, f11, f12, f13⟩ := ih u (before ++ putGate g) (out ++ headChunk) rtape
      (by simpa only [List.length_append] using u0)
      (by rw [u12]; exact hn) hgsb ucap hbody room'
    simp only [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, List.length_append, hsplit]
    exact ⟨by simpa only [List.length_append, Nat.add_assoc] using p2,
      by simpa only [List.append_assoc] using n2,
      f6.trans u6, f9.trans u9, f11.trans u11, f12.trans u12, f13.trans u13⟩

private theorem emitTClock_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (posFit : pos < cap) (s : Fin 15 → Fin cap) (gs : List GateCode)
    (rowStartBits after out : List Bool) (n k : ℕ)
    (countExpr : Expr 15) (emitOne : ℕ → List GateCode) (body : Code 15)
    (tape : input = Input.ofList (rowStartBits ++ gs.flatMap putGate ++ after))
    (fits : input.length < cap)
    (h6 : (s 6).val = gs.length) (h9 : (s 9).val = rowStartBits.length)
    (h12 : (s 12).val = n)
    (htbound : ∀ q ∈ gs.filterMap GateCode.tWire, q < n)
    (hlen : ∀ q, (emitOne q).length = k)
    (hcount : (countExpr.eval (by omega : 0 < cap) input pos s).val =
      k * (gs.filterMap GateCode.tWire).length)
    (captured : Captured15 out pos s)
    (hbody : ∀ (u : Fin 15 → Fin cap) (cur : List Bool) (q : ℕ),
      (u 12).val = n → (u 2).val = q → q < n →
      Captured15 cur pos u →
      cur.length + ((emitOne q).flatMap putGate).length < cap →
      let t := body.run (by omega : 0 < cap) input pos u
      Captured15 (cur ++ (emitOne q).flatMap putGate) pos t ∧
        ∀ j : Fin 15, j ≠ 5 → j ≠ 7 → j ≠ 10 → t j = u j)
    (room : (out ++ putList putGate ((gs.filterMap GateCode.tWire).flatMap emitOne)).length < cap) :
    let t := (emitTClock countExpr body).run (by omega : 0 < cap) input pos s
    (t 0).val = rowStartBits.length + (gs.flatMap putGate).length ∧
      Captured15 (out ++ putList putGate ((gs.filterMap GateCode.tWire).flatMap emitOne)) pos t ∧
      t 6 = s 6 ∧ t 9 = s 9 ∧ t 11 = s 11 ∧ t 12 = s 12 ∧ t 13 = s 13 := by
  have hpos : 0 < cap := by omega
  have hflatLen : ((gs.filterMap GateCode.tWire).flatMap emitOne).length =
      k * (gs.filterMap GateCode.tWire).length := by
    have hrec : ∀ ts : List ℕ, (ts.flatMap emitOne).length = k * ts.length := by
      intro ts
      induction ts with
      | nil => simp
      | cons q ts ih =>
        simp only [List.flatMap_cons, List.length_append, hlen q, ih, List.length_cons]
        ring
    exact hrec _
  have hput : putList putGate ((gs.filterMap GateCode.tWire).flatMap emitOne) =
      putNat (k * (gs.filterMap GateCode.tWire).length) ++
        (((gs.filterMap GateCode.tWire).flatMap emitOne).flatMap putGate) := by
    simp only [putList, hflatLen]
  rw [hput] at room ⊢
  let u := (emitVal countExpr).run hpos input pos s
  obtain ⟨ucap, ufr⟩ := emitVal_correct input pos (by omega) posFit s countExpr out
    (k * (gs.filterMap GateCode.tWire).length) captured hcount
    (by simp only [List.length_append] at room ⊢; omega)
  let w := Function.update u 0 (u 9)
  have hw0 : (w 0).val = rowStartBits.length := by
    simp only [w, Function.update_self]
    exact (congrArg Fin.val (ufr 9 (by decide) (by decide) (by decide))).trans h9
  have hw6 : (w 6).val = gs.length := by
    have : w 6 = s 6 := (Function.update_of_ne (by decide) _ _).trans (ufr 6 (by decide) (by decide) (by decide))
    rw [this]; exact h6
  have hw12 : (w 12).val = n := by
    have : w 12 = s 12 := (Function.update_of_ne (by decide) _ _).trans (ufr 12 (by decide) (by decide) (by decide))
    rw [this]; exact h12
  have hw_cap : Captured15 (out ++ putNat (k * (gs.filterMap GateCode.tWire).length)) pos w := by
    obtain ⟨h5, h7⟩ := ucap
    exact ⟨by simpa [w, low12] using h5, by simpa [w, low12] using h7⟩
  obtain ⟨t0, tcap, t6, t9, t11, t12, t13⟩ := emitTGates_correct input pos hcap w gs rowStartBits
    after (out ++ putNat (k * (gs.filterMap GateCode.tWire).length)) n emitOne body tape fits
    hw0 hw12 htbound hw_cap hbody (by simpa only [List.append_assoc] using room)
  simp only [emitTClock, Code.run, Expr.eval]
  change let t := ((emitTGate body).run hpos input pos)^[(w 6).val] w
    (t 0).val = _ ∧ Captured15 _ pos t ∧
      t 6 = s 6 ∧ t 9 = s 9 ∧ t 11 = s 11 ∧ t 12 = s 12 ∧ t 13 = s 13
  rw [hw6]
  refine ⟨t0, by simpa only [List.append_assoc] using tcap,
    t6.trans ((Function.update_of_ne (by decide) _ _).trans (ufr 6 (by decide) (by decide) (by decide))),
    t9.trans ((Function.update_of_ne (by decide) _ _).trans (ufr 9 (by decide) (by decide) (by decide))),
    t11.trans ((Function.update_of_ne (by decide) _ _).trans (ufr 11 (by decide) (by decide) (by decide))),
    t12.trans ((Function.update_of_ne (by decide) _ _).trans (ufr 12 (by decide) (by decide) (by decide))),
    t13.trans ((Function.update_of_ne (by decide) _ _).trans (ufr 13 (by decide) (by decide) (by decide)))⟩

/-! ## Concrete 25 Toffoli/T clocks and full layer emitter -/

def tAll7Body : Code 15 :=
  .seq (eT eFlag)
    (.seq (eT eData)
      (.seq (eT eScratch)
        (.seq (eT (eAux 0))
          (.seq (eT (eAux 1))
            (.seq (eT (eAux 2)) (eT (eAux 3)))))))

def sAux3Body : Code 15 :=
  .seq (eS (eAux 0)) (.seq (eS (eAux 1)) (eS (eAux 2)))

def clkH : Code 15 := emitTClock (.reg 11) (eH eScratch)
def clkF0 : Code 15 := emitTClock (.reg 11) (eFanout3 eFlag (eAux 0) (eAux 1) (eAux 3))
def clkF1 : Code 15 := emitTClock (.reg 11) (eFanout3 eData (eAux 0) (eAux 2) (eAux 3))
def clkF2 : Code 15 := emitTClock (.reg 11) (eFanout3 eScratch (eAux 1) (eAux 2) (eAux 3))
def clkT7 : Code 15 := emitTClock (.arith .mul (.const 7) (.reg 11)) tAll7Body
def clkS3 : Code 15 := emitTClock (.arith .mul (.const 3) (.reg 11)) sAux3Body
def clkTS : Code 15 := emitTClock (.reg 11) (eT eScratch)

def emitToffoli12 : Code 15 :=
  .seq clkH
    (.seq clkF0
      (.seq clkF1
        (.seq clkF2
          (.seq clkT7
            (.seq clkS3
              (.seq clkS3
                (.seq clkS3
                  (.seq clkF0
                    (.seq clkF1
                      (.seq clkF2 clkH))))))))))

def emitFlagRow : Code 15 :=
  .seq (unary 0 6)
    (.seq (.set 9 (.reg 0))
      (.seq (.set 10 (.const 0))
        (.seq (.repeat (.reg 6) countGate15)
          (.seq (.set 11 (.arith .sub (.reg 6) (.reg 10)))
            (.seq (emitVal (.reg 10))
              (.seq (.set 0 (.reg 9))
                (.seq (.repeat (.reg 6) emitCliffordGate15)
                  (.seq emitToffoli12
                    (.seq clkTS emitToffoli12)))))))))

def emitFanoutStep : Code 15 :=
  .seq (emitVal (.arith .add (.arith .add (.reg 12) (.const 1)) (.reg 14))) (bump 14)

def emitFanoutAllFlags : Code 15 :=
  .seq (emitConst 1)
    (.seq (emitConst 4)
      (.seq (emitVal (.reg 12))
        (.seq (emitVal (.reg 12))
          (.seq (.set 14 (.const 0))
            (.repeat (.reg 12) emitFanoutStep)))))

def emitFlagProgram : Code 15 :=
  .seq (unary 0 12)
    (.seq (unary 0 13)
      (.seq (emitVal (.arith .add (.arith .mul (.const 7) (.reg 12)) (.const 1)))
        (.seq (emitVal (.arith .add (.const 2) (.arith .mul (.const 26) (.reg 13))))
          (.seq emitFanoutAllFlags
            (.seq (.repeat (.reg 13) emitFlagRow) emitFanoutAllFlags)))))

/-! ## Correctness of the concrete clock emitters -/

private theorem map_eq_flatMap_singleton {α β : Type*} (f : α → β) (xs : List α) :
    xs.map f = xs.flatMap (fun a => [f a]) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]

private theorem tAll7Body_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (posFit : pos < cap) (s : Fin 15 → Fin cap) (n q : ℕ) (front : List Bool)
    (hn : (s 12).val = n) (hq : (s 2).val = q) (hqn : q < n) (hbig : 7 * n + 10 < cap)
    (captured : Captured15 front pos s)
    (room : front.length + (([GateCode.T (n + 1 + q), .T q, .T (2 * n + 1 + q),
      .T (3 * n + 1 + 4 * q), .T (3 * n + 1 + 4 * q + 1),
      .T (3 * n + 1 + 4 * q + 2), .T (3 * n + 1 + 4 * q + 3)]).flatMap putGate).length < cap) :
    let t := tAll7Body.run (by omega : 0 < cap) input pos s
    Captured15 (front ++ ([GateCode.T (n + 1 + q), .T q, .T (2 * n + 1 + q),
      .T (3 * n + 1 + 4 * q), .T (3 * n + 1 + 4 * q + 1),
      .T (3 * n + 1 + 4 * q + 2), .T (3 * n + 1 + 4 * q + 3)]).flatMap putGate) pos t ∧
      ∀ k : Fin 15, k ≠ 5 → k ≠ 7 → k ≠ 10 → t k = s k := by
  have h1 : 1 < cap := by omega
  have hflat : ([GateCode.T (n + 1 + q), .T q, .T (2 * n + 1 + q),
      .T (3 * n + 1 + 4 * q), .T (3 * n + 1 + 4 * q + 1),
      .T (3 * n + 1 + 4 * q + 2), .T (3 * n + 1 + 4 * q + 3)]).flatMap putGate =
      putGate (.T (n + 1 + q)) ++ (putGate (.T q) ++ (putGate (.T (2 * n + 1 + q)) ++
      (putGate (.T (3 * n + 1 + 4 * q)) ++ (putGate (.T (3 * n + 1 + 4 * q + 1)) ++
      (putGate (.T (3 * n + 1 + 4 * q + 2)) ++ putGate (.T (3 * n + 1 + 4 * q + 3))))))) := by
    simp
  rw [hflat] at room ⊢
  simp only [List.length_append] at room
  have hev (u : Fin 15 → Fin cap) (hfr : ∀ k : Fin 15, k ≠ 5 → k ≠ 7 → k ≠ 10 → u k = s k) :
      (u 12).val = n ∧ (u 2).val = q :=
    ⟨(congrArg Fin.val (hfr 12 (by decide) (by decide) (by decide))).trans hn,
     (congrArg Fin.val (hfr 2 (by decide) (by decide) (by decide))).trans hq⟩
  refine emit_seq_correct input pos (by omega) _ _ s front _ _
    (eT_correct input pos h1 posFit s eFlag (n + 1 + q) front captured
      (fun u hu => eFlag_eval input pos u n q (hev u hu).1 (hev u hu).2 hqn hbig) (by omega))
    (fun u1 hu1 hf1 => emit_seq_correct input pos (by omega) _ _ u1 _ _ _
      (eT_correct input pos h1 posFit u1 eData q _ hu1
        (fun u hu => (hev u (fun k a b c => (hu k a b c).trans (hf1 k a b c))).2)
        (by simp only [List.length_append]; omega))
      (fun u2 hu2 hf2 => emit_seq_correct input pos (by omega) _ _ u2 _ _ _
        (eT_correct input pos h1 posFit u2 eScratch (2 * n + 1 + q) _ hu2
          (fun u hu => by
            have h := hev u (fun k a b c => (hu k a b c).trans ((hf2 k a b c).trans (hf1 k a b c)))
            exact eScratch_eval input pos u n q h.1 h.2 hqn hbig)
          (by simp only [List.length_append]; omega))
        (fun u3 hu3 hf3 => emit_seq_correct input pos (by omega) _ _ u3 _ _ _
          (eT_correct input pos h1 posFit u3 (eAux 0) (3 * n + 1 + 4 * q) _ hu3
            (fun u hu => by
              have h := hev u (fun k a b c => (hu k a b c).trans ((hf3 k a b c).trans
                ((hf2 k a b c).trans (hf1 k a b c))))
              simpa using eAux_eval input pos u n q 0 h.1 h.2 hqn (by decide) hbig)
            (by simp only [List.length_append]; omega))
          (fun u4 hu4 hf4 => emit_seq_correct input pos (by omega) _ _ u4 _ _ _
            (eT_correct input pos h1 posFit u4 (eAux 1) (3 * n + 1 + 4 * q + 1) _ hu4
              (fun u hu => by
                have h := hev u (fun k a b c => (hu k a b c).trans ((hf4 k a b c).trans
                  ((hf3 k a b c).trans ((hf2 k a b c).trans (hf1 k a b c)))))
                exact eAux_eval input pos u n q 1 h.1 h.2 hqn (by decide) hbig)
              (by simp only [List.length_append]; omega))
            (fun u5 hu5 hf5 => emit_seq_correct input pos (by omega) _ _ u5 _ _ _
              (eT_correct input pos h1 posFit u5 (eAux 2) (3 * n + 1 + 4 * q + 2) _ hu5
                (fun u hu => by
                  have h := hev u (fun k a b c => (hu k a b c).trans ((hf5 k a b c).trans
                    ((hf4 k a b c).trans ((hf3 k a b c).trans
                      ((hf2 k a b c).trans (hf1 k a b c))))))
                  exact eAux_eval input pos u n q 2 h.1 h.2 hqn (by decide) hbig)
                (by simp only [List.length_append]; omega))
              (fun u6 hu6 hf6 =>
                eT_correct input pos h1 posFit u6 (eAux 3) (3 * n + 1 + 4 * q + 3) _ hu6
                  (fun u hu => by
                    have h := hev u (fun k a b c => (hu k a b c).trans ((hf6 k a b c).trans
                      ((hf5 k a b c).trans ((hf4 k a b c).trans ((hf3 k a b c).trans
                        ((hf2 k a b c).trans (hf1 k a b c)))))))
                    exact eAux_eval input pos u n q 3 h.1 h.2 hqn (by decide) hbig)
                  (by simp only [List.length_append]; omega)))))))

private theorem sAux3Body_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (posFit : pos < cap) (s : Fin 15 → Fin cap) (n q : ℕ) (front : List Bool)
    (hn : (s 12).val = n) (hq : (s 2).val = q) (hqn : q < n) (hbig : 7 * n + 10 < cap)
    (captured : Captured15 front pos s)
    (room : front.length + (([GateCode.S (3 * n + 1 + 4 * q), .S (3 * n + 1 + 4 * q + 1),
      .S (3 * n + 1 + 4 * q + 2)]).flatMap putGate).length < cap) :
    let t := sAux3Body.run (by omega : 0 < cap) input pos s
    Captured15 (front ++ ([GateCode.S (3 * n + 1 + 4 * q), .S (3 * n + 1 + 4 * q + 1),
      .S (3 * n + 1 + 4 * q + 2)]).flatMap putGate) pos t ∧
      ∀ k : Fin 15, k ≠ 5 → k ≠ 7 → k ≠ 10 → t k = s k := by
  have h1 : 1 < cap := by omega
  have hflat : ([GateCode.S (3 * n + 1 + 4 * q), .S (3 * n + 1 + 4 * q + 1),
      .S (3 * n + 1 + 4 * q + 2)]).flatMap putGate =
      putGate (.S (3 * n + 1 + 4 * q)) ++ (putGate (.S (3 * n + 1 + 4 * q + 1)) ++
      putGate (.S (3 * n + 1 + 4 * q + 2))) := by
    simp
  rw [hflat] at room ⊢
  simp only [List.length_append] at room
  have hev (u : Fin 15 → Fin cap) (hfr : ∀ k : Fin 15, k ≠ 5 → k ≠ 7 → k ≠ 10 → u k = s k) :
      (u 12).val = n ∧ (u 2).val = q :=
    ⟨(congrArg Fin.val (hfr 12 (by decide) (by decide) (by decide))).trans hn,
     (congrArg Fin.val (hfr 2 (by decide) (by decide) (by decide))).trans hq⟩
  refine emit_seq_correct input pos (by omega) _ _ s front _ _
    (eS_correct input pos h1 posFit s (eAux 0) (3 * n + 1 + 4 * q) front captured
      (fun u hu => by simpa using eAux_eval input pos u n q 0 (hev u hu).1 (hev u hu).2 hqn (by decide) hbig)
      (by omega))
    (fun u1 hu1 hf1 => emit_seq_correct input pos (by omega) _ _ u1 _ _ _
      (eS_correct input pos h1 posFit u1 (eAux 1) (3 * n + 1 + 4 * q + 1) _ hu1
        (fun u hu => by
          have h := hev u (fun k a b c => (hu k a b c).trans (hf1 k a b c))
          exact eAux_eval input pos u n q 1 h.1 h.2 hqn (by decide) hbig)
        (by simp only [List.length_append]; omega))
      (fun u2 hu2 hf2 =>
        eS_correct input pos h1 posFit u2 (eAux 2) (3 * n + 1 + 4 * q + 2) _ hu2
          (fun u hu => by
            have h := hev u (fun k a b c => (hu k a b c).trans ((hf2 k a b c).trans (hf1 k a b c)))
            exact eAux_eval input pos u n q 2 h.1 h.2 hqn (by decide) hbig)
          (by simp only [List.length_append]; omega)))

private theorem clkH_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (posFit : pos < cap) (s : Fin 15 → Fin cap) (gs : List GateCode)
    (rowStartBits after out : List Bool) (n : ℕ)
    (hbig : 7 * n + 10 < cap)
    (tape : input = Input.ofList (rowStartBits ++ gs.flatMap putGate ++ after))
    (fits : input.length < cap)
    (h6 : (s 6).val = gs.length) (h9 : (s 9).val = rowStartBits.length)
    (h11 : (s 11).val = (gs.filterMap GateCode.tWire).length) (h12 : (s 12).val = n)
    (htbound : ∀ q ∈ gs.filterMap GateCode.tWire, q < n)
    (captured : Captured15 out pos s)
    (room : (out ++ putList putGate (hScratchRow n (gs.filterMap GateCode.tWire))).length < cap) :
    let t := clkH.run (by omega : 0 < cap) input pos s
    (t 0).val = rowStartBits.length + (gs.flatMap putGate).length ∧
      Captured15 (out ++ putList putGate (hScratchRow n (gs.filterMap GateCode.tWire))) pos t ∧
      t 6 = s 6 ∧ t 9 = s 9 ∧ t 11 = s 11 ∧ t 12 = s 12 ∧ t 13 = s 13 := by
  have hrow : hScratchRow n (gs.filterMap GateCode.tWire) =
      (gs.filterMap GateCode.tWire).flatMap (fun q => [.H (2 * n + 1 + q)]) :=
    map_eq_flatMap_singleton _ _
  rw [hrow] at room ⊢
  exact emitTClock_correct input pos (by omega) posFit s gs rowStartBits after out n 1
    (.reg 11) (fun q => [.H (2 * n + 1 + q)]) (eH eScratch) tape fits h6 h9 h12 htbound
    (fun _ => rfl) (by simpa [Expr.eval] using h11) captured
    (fun u cur q hu12 hu2 hqn hucap huroom => by
      simpa using eH_correct input pos (by omega) posFit u eScratch (2 * n + 1 + q) cur hucap
        (fun w hw => eScratch_eval input pos w n q
          ((congrArg Fin.val (hw 12 (by decide) (by decide) (by decide))).trans hu12)
          ((congrArg Fin.val (hw 2 (by decide) (by decide) (by decide))).trans hu2) hqn hbig)
        (by simpa using huroom))
    room

private theorem clkTS_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (posFit : pos < cap) (s : Fin 15 → Fin cap) (gs : List GateCode)
    (rowStartBits after out : List Bool) (n : ℕ)
    (hbig : 7 * n + 10 < cap)
    (tape : input = Input.ofList (rowStartBits ++ gs.flatMap putGate ++ after))
    (fits : input.length < cap)
    (h6 : (s 6).val = gs.length) (h9 : (s 9).val = rowStartBits.length)
    (h11 : (s 11).val = (gs.filterMap GateCode.tWire).length) (h12 : (s 12).val = n)
    (htbound : ∀ q ∈ gs.filterMap GateCode.tWire, q < n)
    (captured : Captured15 out pos s)
    (room : (out ++ putList putGate (tScratchRow n (gs.filterMap GateCode.tWire))).length < cap) :
    let t := clkTS.run (by omega : 0 < cap) input pos s
    (t 0).val = rowStartBits.length + (gs.flatMap putGate).length ∧
      Captured15 (out ++ putList putGate (tScratchRow n (gs.filterMap GateCode.tWire))) pos t ∧
      t 6 = s 6 ∧ t 9 = s 9 ∧ t 11 = s 11 ∧ t 12 = s 12 ∧ t 13 = s 13 := by
  have hrow : tScratchRow n (gs.filterMap GateCode.tWire) =
      (gs.filterMap GateCode.tWire).flatMap (fun q => [.T (2 * n + 1 + q)]) :=
    map_eq_flatMap_singleton _ _
  rw [hrow] at room ⊢
  exact emitTClock_correct input pos (by omega) posFit s gs rowStartBits after out n 1
    (.reg 11) (fun q => [.T (2 * n + 1 + q)]) (eT eScratch) tape fits h6 h9 h12 htbound
    (fun _ => rfl) (by simpa [Expr.eval] using h11) captured
    (fun u cur q hu12 hu2 hqn hucap huroom => by
      simpa using eT_correct input pos (by omega) posFit u eScratch (2 * n + 1 + q) cur hucap
        (fun w hw => eScratch_eval input pos w n q
          ((congrArg Fin.val (hw 12 (by decide) (by decide) (by decide))).trans hu12)
          ((congrArg Fin.val (hw 2 (by decide) (by decide) (by decide))).trans hu2) hqn hbig)
        (by simpa using huroom))
    room

private theorem clkF0_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (posFit : pos < cap) (s : Fin 15 → Fin cap) (gs : List GateCode)
    (rowStartBits after out : List Bool) (n : ℕ)
    (hbig : 7 * n + 10 < cap)
    (tape : input = Input.ofList (rowStartBits ++ gs.flatMap putGate ++ after))
    (fits : input.length < cap)
    (h6 : (s 6).val = gs.length) (h9 : (s 9).val = rowStartBits.length)
    (h11 : (s 11).val = (gs.filterMap GateCode.tWire).length) (h12 : (s 12).val = n)
    (htbound : ∀ q ∈ gs.filterMap GateCode.tWire, q < n)
    (captured : Captured15 out pos s)
    (room : (out ++ putList putGate (encFanout0Row n (gs.filterMap GateCode.tWire))).length < cap) :
    let t := clkF0.run (by omega : 0 < cap) input pos s
    (t 0).val = rowStartBits.length + (gs.flatMap putGate).length ∧
      Captured15 (out ++ putList putGate (encFanout0Row n (gs.filterMap GateCode.tWire))) pos t ∧
      t 6 = s 6 ∧ t 9 = s 9 ∧ t 11 = s 11 ∧ t 12 = s 12 ∧ t 13 = s 13 := by
  let f := fun q => [GateCode.fanout (n + 1 + q)
    [3 * n + 1 + 4 * q, 3 * n + 1 + 4 * q + 1, 3 * n + 1 + 4 * q + 3]]
  have hrow : encFanout0Row n (gs.filterMap GateCode.tWire) = (gs.filterMap GateCode.tWire).flatMap f :=
    map_eq_flatMap_singleton _ _
  rw [hrow] at room ⊢
  exact emitTClock_correct input pos (by omega) posFit s gs rowStartBits after out n 1
    (.reg 11) f (eFanout3 eFlag (eAux 0) (eAux 1) (eAux 3)) tape fits h6 h9 h12 htbound
    (fun _ => rfl) (by simpa [Expr.eval] using h11) captured
    (fun u cur q hu12 hu2 hqn hucap huroom => by
      have hev (w : Fin 15 → Fin cap) (hw : ∀ k : Fin 15, k ≠ 5 → k ≠ 7 → k ≠ 10 → w k = u k) :
          (w 12).val = n ∧ (w 2).val = q :=
        ⟨(congrArg Fin.val (hw 12 (by decide) (by decide) (by decide))).trans hu12,
         (congrArg Fin.val (hw 2 (by decide) (by decide) (by decide))).trans hu2⟩
      simpa [f] using eFanout3_correct input pos (by omega) posFit u
        eFlag (eAux 0) (eAux 1) (eAux 3) (n + 1 + q)
        (3 * n + 1 + 4 * q) (3 * n + 1 + 4 * q + 1) (3 * n + 1 + 4 * q + 3) cur hucap
        (fun w hw => eFlag_eval input pos w n q (hev w hw).1 (hev w hw).2 hqn hbig)
        (fun w hw => by simpa using eAux_eval input pos w n q 0 (hev w hw).1 (hev w hw).2 hqn (by decide) hbig)
        (fun w hw => eAux_eval input pos w n q 1 (hev w hw).1 (hev w hw).2 hqn (by decide) hbig)
        (fun w hw => eAux_eval input pos w n q 3 (hev w hw).1 (hev w hw).2 hqn (by decide) hbig)
        (by simpa [f] using huroom))
    room

private theorem clkF1_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (posFit : pos < cap) (s : Fin 15 → Fin cap) (gs : List GateCode)
    (rowStartBits after out : List Bool) (n : ℕ)
    (hbig : 7 * n + 10 < cap)
    (tape : input = Input.ofList (rowStartBits ++ gs.flatMap putGate ++ after))
    (fits : input.length < cap)
    (h6 : (s 6).val = gs.length) (h9 : (s 9).val = rowStartBits.length)
    (h11 : (s 11).val = (gs.filterMap GateCode.tWire).length) (h12 : (s 12).val = n)
    (htbound : ∀ q ∈ gs.filterMap GateCode.tWire, q < n)
    (captured : Captured15 out pos s)
    (room : (out ++ putList putGate (encFanout1Row n (gs.filterMap GateCode.tWire))).length < cap) :
    let t := clkF1.run (by omega : 0 < cap) input pos s
    (t 0).val = rowStartBits.length + (gs.flatMap putGate).length ∧
      Captured15 (out ++ putList putGate (encFanout1Row n (gs.filterMap GateCode.tWire))) pos t ∧
      t 6 = s 6 ∧ t 9 = s 9 ∧ t 11 = s 11 ∧ t 12 = s 12 ∧ t 13 = s 13 := by
  let f := fun q => [GateCode.fanout q
    [3 * n + 1 + 4 * q, 3 * n + 1 + 4 * q + 2, 3 * n + 1 + 4 * q + 3]]
  have hrow : encFanout1Row n (gs.filterMap GateCode.tWire) = (gs.filterMap GateCode.tWire).flatMap f :=
    map_eq_flatMap_singleton _ _
  rw [hrow] at room ⊢
  exact emitTClock_correct input pos (by omega) posFit s gs rowStartBits after out n 1
    (.reg 11) f (eFanout3 eData (eAux 0) (eAux 2) (eAux 3)) tape fits h6 h9 h12 htbound
    (fun _ => rfl) (by simpa [Expr.eval] using h11) captured
    (fun u cur q hu12 hu2 hqn hucap huroom => by
      have hev (w : Fin 15 → Fin cap) (hw : ∀ k : Fin 15, k ≠ 5 → k ≠ 7 → k ≠ 10 → w k = u k) :
          (w 12).val = n ∧ (w 2).val = q :=
        ⟨(congrArg Fin.val (hw 12 (by decide) (by decide) (by decide))).trans hu12,
         (congrArg Fin.val (hw 2 (by decide) (by decide) (by decide))).trans hu2⟩
      simpa [f] using eFanout3_correct input pos (by omega) posFit u
        eData (eAux 0) (eAux 2) (eAux 3) q
        (3 * n + 1 + 4 * q) (3 * n + 1 + 4 * q + 2) (3 * n + 1 + 4 * q + 3) cur hucap
        (fun w hw => (hev w hw).2)
        (fun w hw => by simpa using eAux_eval input pos w n q 0 (hev w hw).1 (hev w hw).2 hqn (by decide) hbig)
        (fun w hw => eAux_eval input pos w n q 2 (hev w hw).1 (hev w hw).2 hqn (by decide) hbig)
        (fun w hw => eAux_eval input pos w n q 3 (hev w hw).1 (hev w hw).2 hqn (by decide) hbig)
        (by simpa [f] using huroom))
    room

private theorem clkF2_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (posFit : pos < cap) (s : Fin 15 → Fin cap) (gs : List GateCode)
    (rowStartBits after out : List Bool) (n : ℕ)
    (hbig : 7 * n + 10 < cap)
    (tape : input = Input.ofList (rowStartBits ++ gs.flatMap putGate ++ after))
    (fits : input.length < cap)
    (h6 : (s 6).val = gs.length) (h9 : (s 9).val = rowStartBits.length)
    (h11 : (s 11).val = (gs.filterMap GateCode.tWire).length) (h12 : (s 12).val = n)
    (htbound : ∀ q ∈ gs.filterMap GateCode.tWire, q < n)
    (captured : Captured15 out pos s)
    (room : (out ++ putList putGate (encFanout2Row n (gs.filterMap GateCode.tWire))).length < cap) :
    let t := clkF2.run (by omega : 0 < cap) input pos s
    (t 0).val = rowStartBits.length + (gs.flatMap putGate).length ∧
      Captured15 (out ++ putList putGate (encFanout2Row n (gs.filterMap GateCode.tWire))) pos t ∧
      t 6 = s 6 ∧ t 9 = s 9 ∧ t 11 = s 11 ∧ t 12 = s 12 ∧ t 13 = s 13 := by
  let f := fun q => [GateCode.fanout (2 * n + 1 + q)
    [3 * n + 1 + 4 * q + 1, 3 * n + 1 + 4 * q + 2, 3 * n + 1 + 4 * q + 3]]
  have hrow : encFanout2Row n (gs.filterMap GateCode.tWire) = (gs.filterMap GateCode.tWire).flatMap f :=
    map_eq_flatMap_singleton _ _
  rw [hrow] at room ⊢
  exact emitTClock_correct input pos (by omega) posFit s gs rowStartBits after out n 1
    (.reg 11) f (eFanout3 eScratch (eAux 1) (eAux 2) (eAux 3)) tape fits h6 h9 h12 htbound
    (fun _ => rfl) (by simpa [Expr.eval] using h11) captured
    (fun u cur q hu12 hu2 hqn hucap huroom => by
      have hev (w : Fin 15 → Fin cap) (hw : ∀ k : Fin 15, k ≠ 5 → k ≠ 7 → k ≠ 10 → w k = u k) :
          (w 12).val = n ∧ (w 2).val = q :=
        ⟨(congrArg Fin.val (hw 12 (by decide) (by decide) (by decide))).trans hu12,
         (congrArg Fin.val (hw 2 (by decide) (by decide) (by decide))).trans hu2⟩
      simpa [f] using eFanout3_correct input pos (by omega) posFit u
        eScratch (eAux 1) (eAux 2) (eAux 3) (2 * n + 1 + q)
        (3 * n + 1 + 4 * q + 1) (3 * n + 1 + 4 * q + 2) (3 * n + 1 + 4 * q + 3) cur hucap
        (fun w hw => eScratch_eval input pos w n q (hev w hw).1 (hev w hw).2 hqn hbig)
        (fun w hw => eAux_eval input pos w n q 1 (hev w hw).1 (hev w hw).2 hqn (by decide) hbig)
        (fun w hw => eAux_eval input pos w n q 2 (hev w hw).1 (hev w hw).2 hqn (by decide) hbig)
        (fun w hw => eAux_eval input pos w n q 3 (hev w hw).1 (hev w hw).2 hqn (by decide) hbig)
        (by simpa [f] using huroom))
    room

private theorem clkT7_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (posFit : pos < cap) (s : Fin 15 → Fin cap) (gs : List GateCode)
    (rowStartBits after out : List Bool) (n : ℕ)
    (hbig : 7 * n + 10 < cap)
    (h7t : 7 * (gs.filterMap GateCode.tWire).length < cap)
    (tape : input = Input.ofList (rowStartBits ++ gs.flatMap putGate ++ after))
    (fits : input.length < cap)
    (h6 : (s 6).val = gs.length) (h9 : (s 9).val = rowStartBits.length)
    (h11 : (s 11).val = (gs.filterMap GateCode.tWire).length) (h12 : (s 12).val = n)
    (htbound : ∀ q ∈ gs.filterMap GateCode.tWire, q < n)
    (captured : Captured15 out pos s)
    (room : (out ++ putList putGate (tAll7Row n (gs.filterMap GateCode.tWire))).length < cap) :
    let t := clkT7.run (by omega : 0 < cap) input pos s
    (t 0).val = rowStartBits.length + (gs.flatMap putGate).length ∧
      Captured15 (out ++ putList putGate (tAll7Row n (gs.filterMap GateCode.tWire))) pos t ∧
      t 6 = s 6 ∧ t 9 = s 9 ∧ t 11 = s 11 ∧ t 12 = s 12 ∧ t 13 = s 13 := by
  exact emitTClock_correct input pos (by omega) posFit s gs rowStartBits after out n 7
    (.arith .mul (.const 7) (.reg 11))
    (fun q => [.T (n + 1 + q), .T q, .T (2 * n + 1 + q),
      .T (3 * n + 1 + 4 * q), .T (3 * n + 1 + 4 * q + 1),
      .T (3 * n + 1 + 4 * q + 2), .T (3 * n + 1 + 4 * q + 3)])
    tAll7Body tape fits h6 h9 h12 htbound
    (fun _ => rfl)
    (by
      simp only [Expr.eval, Arith.eval, h11, Nat.mod_eq_of_lt (show 7 < cap by omega),
        Nat.mod_eq_of_lt h7t])
    captured
    (fun u cur q hu12 hu2 hqn hucap huroom =>
      tAll7Body_correct input pos posFit u n q cur hu12 hu2 hqn hbig hucap huroom)
    room

private theorem clkS3_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (posFit : pos < cap) (s : Fin 15 → Fin cap) (gs : List GateCode)
    (rowStartBits after out : List Bool) (n : ℕ)
    (hbig : 7 * n + 10 < cap)
    (h3t : 3 * (gs.filterMap GateCode.tWire).length < cap)
    (tape : input = Input.ofList (rowStartBits ++ gs.flatMap putGate ++ after))
    (fits : input.length < cap)
    (h6 : (s 6).val = gs.length) (h9 : (s 9).val = rowStartBits.length)
    (h11 : (s 11).val = (gs.filterMap GateCode.tWire).length) (h12 : (s 12).val = n)
    (htbound : ∀ q ∈ gs.filterMap GateCode.tWire, q < n)
    (captured : Captured15 out pos s)
    (room : (out ++ putList putGate (sAux3Row n (gs.filterMap GateCode.tWire))).length < cap) :
    let t := clkS3.run (by omega : 0 < cap) input pos s
    (t 0).val = rowStartBits.length + (gs.flatMap putGate).length ∧
      Captured15 (out ++ putList putGate (sAux3Row n (gs.filterMap GateCode.tWire))) pos t ∧
      t 6 = s 6 ∧ t 9 = s 9 ∧ t 11 = s 11 ∧ t 12 = s 12 ∧ t 13 = s 13 := by
  exact emitTClock_correct input pos (by omega) posFit s gs rowStartBits after out n 3
    (.arith .mul (.const 3) (.reg 11))
    (fun q => [.S (3 * n + 1 + 4 * q), .S (3 * n + 1 + 4 * q + 1), .S (3 * n + 1 + 4 * q + 2)])
    sAux3Body tape fits h6 h9 h12 htbound
    (fun _ => rfl)
    (by
      simp only [Expr.eval, Arith.eval, h11, Nat.mod_eq_of_lt (show 3 < cap by omega),
        Nat.mod_eq_of_lt h3t])
    captured
    (fun u cur q hu12 hu2 hqn hucap huroom =>
      sAux3Body_correct input pos posFit u n q cur hu12 hu2 hqn hbig hucap huroom)
    room

/-- Sequencing helper for clocks preserving registers `6, 9, 11, 12, 13` and ending cursor `0`. -/
private theorem clock_seq_correct {cap : ℕ} (input : Input) (pos : ℕ) (hp : 0 < cap)
    (a b : Code 15) (s : Fin 15 → Fin cap) (endCur : ℕ) (front c1 c2 : List Bool)
    (ha : let u := a.run hp input pos s
      (u 0).val = endCur ∧ Captured15 (front ++ c1) pos u ∧
        u 6 = s 6 ∧ u 9 = s 9 ∧ u 11 = s 11 ∧ u 12 = s 12 ∧ u 13 = s 13)
    (hb : ∀ u : Fin 15 → Fin cap, Captured15 (front ++ c1) pos u →
      u 6 = s 6 → u 9 = s 9 → u 11 = s 11 → u 12 = s 12 → u 13 = s 13 →
      let t := b.run hp input pos u
      (t 0).val = endCur ∧ Captured15 ((front ++ c1) ++ c2) pos t ∧
        t 6 = u 6 ∧ t 9 = u 9 ∧ t 11 = u 11 ∧ t 12 = u 12 ∧ t 13 = u 13) :
    let t := (Code.seq a b).run hp input pos s
    (t 0).val = endCur ∧ Captured15 (front ++ (c1 ++ c2)) pos t ∧
      t 6 = s 6 ∧ t 9 = s 9 ∧ t 11 = s 11 ∧ t 12 = s 12 ∧ t 13 = s 13 := by
  obtain ⟨_, ucap, u6, u9, u11, u12, u13⟩ := ha
  obtain ⟨t0, tcap, t6, t9, t11, t12, t13⟩ := hb _ ucap u6 u9 u11 u12 u13
  simp only [Code.run]
  exact ⟨t0, by simpa only [List.append_assoc] using tcap,
    t6.trans u6, t9.trans u9, t11.trans u11, t12.trans u12, t13.trans u13⟩

private theorem emitToffoli12_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (posFit : pos < cap) (s : Fin 15 → Fin cap) (gs : List GateCode)
    (rowStartBits after out : List Bool) (n : ℕ)
    (hbig : 7 * n + 10 < cap)
    (h7t : 7 * (gs.filterMap GateCode.tWire).length < cap)
    (tape : input = Input.ofList (rowStartBits ++ gs.flatMap putGate ++ after))
    (fits : input.length < cap)
    (h6 : (s 6).val = gs.length) (h9 : (s 9).val = rowStartBits.length)
    (h11 : (s 11).val = (gs.filterMap GateCode.tWire).length) (h12 : (s 12).val = n)
    (htbound : ∀ q ∈ gs.filterMap GateCode.tWire, q < n)
    (captured : Captured15 out pos s)
    (room : (out ++ ((toffoliCodeRows n (gs.filterMap GateCode.tWire)).flatMap (putList putGate))).length < cap) :
    let t := emitToffoli12.run (by omega : 0 < cap) input pos s
    (t 0).val = rowStartBits.length + (gs.flatMap putGate).length ∧
      Captured15 (out ++ ((toffoliCodeRows n (gs.filterMap GateCode.tWire)).flatMap (putList putGate))) pos t ∧
      t 6 = s 6 ∧ t 9 = s 9 ∧ t 11 = s 11 ∧ t 12 = s 12 ∧ t 13 = s 13 := by
  have h3t : 3 * (gs.filterMap GateCode.tWire).length < cap := by omega
  have hsplit : (toffoliCodeRows n (gs.filterMap GateCode.tWire)).flatMap (putList putGate) =
      putList putGate (hScratchRow n (gs.filterMap GateCode.tWire)) ++
      (putList putGate (encFanout0Row n (gs.filterMap GateCode.tWire)) ++
      (putList putGate (encFanout1Row n (gs.filterMap GateCode.tWire)) ++
      (putList putGate (encFanout2Row n (gs.filterMap GateCode.tWire)) ++
      (putList putGate (tAll7Row n (gs.filterMap GateCode.tWire)) ++
      (putList putGate (sAux3Row n (gs.filterMap GateCode.tWire)) ++
      (putList putGate (sAux3Row n (gs.filterMap GateCode.tWire)) ++
      (putList putGate (sAux3Row n (gs.filterMap GateCode.tWire)) ++
      (putList putGate (encFanout0Row n (gs.filterMap GateCode.tWire)) ++
      (putList putGate (encFanout1Row n (gs.filterMap GateCode.tWire)) ++
      (putList putGate (encFanout2Row n (gs.filterMap GateCode.tWire)) ++
       putList putGate (hScratchRow n (gs.filterMap GateCode.tWire)))))))))))) := by
    simp [toffoliCodeRows]
  rw [hsplit] at room ⊢
  simp only [List.length_append] at room
  refine clock_seq_correct input pos (by omega) _ _ s _ out _ _
    (clkH_correct input pos posFit s gs rowStartBits after out n hbig tape fits h6 h9 h11 h12 htbound
      captured (by simp only [List.length_append]; omega))
    (fun u1 hu1 u1_6 u1_9 u1_11 u1_12 _ => clock_seq_correct input pos (by omega) _ _ u1 _ _ _ _
      (clkF0_correct input pos posFit u1 gs rowStartBits after _ n hbig tape fits
        (u1_6 ▸ h6) (u1_9 ▸ h9) (u1_11 ▸ h11) (u1_12 ▸ h12) htbound hu1
        (by simp only [List.length_append]; omega))
      (fun u2 hu2 u2_6 u2_9 u2_11 u2_12 _ => clock_seq_correct input pos (by omega) _ _ u2 _ _ _ _
        (clkF1_correct input pos posFit u2 gs rowStartBits after _ n hbig tape fits
          (u2_6 ▸ u1_6 ▸ h6) (u2_9 ▸ u1_9 ▸ h9) (u2_11 ▸ u1_11 ▸ h11) (u2_12 ▸ u1_12 ▸ h12) htbound hu2
          (by simp only [List.length_append]; omega))
        (fun u3 hu3 u3_6 u3_9 u3_11 u3_12 _ => clock_seq_correct input pos (by omega) _ _ u3 _ _ _ _
          (clkF2_correct input pos posFit u3 gs rowStartBits after _ n hbig tape fits
            (u3_6 ▸ u2_6 ▸ u1_6 ▸ h6) (u3_9 ▸ u2_9 ▸ u1_9 ▸ h9)
            (u3_11 ▸ u2_11 ▸ u1_11 ▸ h11) (u3_12 ▸ u2_12 ▸ u1_12 ▸ h12) htbound hu3
            (by simp only [List.length_append]; omega))
          (fun u4 hu4 u4_6 u4_9 u4_11 u4_12 _ => clock_seq_correct input pos (by omega) _ _ u4 _ _ _ _
            (clkT7_correct input pos posFit u4 gs rowStartBits after _ n hbig h7t tape fits
              (u4_6 ▸ u3_6 ▸ u2_6 ▸ u1_6 ▸ h6) (u4_9 ▸ u3_9 ▸ u2_9 ▸ u1_9 ▸ h9)
              (u4_11 ▸ u3_11 ▸ u2_11 ▸ u1_11 ▸ h11) (u4_12 ▸ u3_12 ▸ u2_12 ▸ u1_12 ▸ h12) htbound hu4
              (by simp only [List.length_append]; omega))
            (fun u5 hu5 u5_6 u5_9 u5_11 u5_12 _ => clock_seq_correct input pos (by omega) _ _ u5 _ _ _ _
              (clkS3_correct input pos posFit u5 gs rowStartBits after _ n hbig h3t tape fits
                (u5_6 ▸ u4_6 ▸ u3_6 ▸ u2_6 ▸ u1_6 ▸ h6) (u5_9 ▸ u4_9 ▸ u3_9 ▸ u2_9 ▸ u1_9 ▸ h9)
                (u5_11 ▸ u4_11 ▸ u3_11 ▸ u2_11 ▸ u1_11 ▸ h11) (u5_12 ▸ u4_12 ▸ u3_12 ▸ u2_12 ▸ u1_12 ▸ h12)
                htbound hu5 (by simp only [List.length_append]; omega))
              (fun u6 hu6 u6_6 u6_9 u6_11 u6_12 _ => clock_seq_correct input pos (by omega) _ _ u6 _ _ _ _
                (clkS3_correct input pos posFit u6 gs rowStartBits after _ n hbig h3t tape fits
                  (u6_6 ▸ u5_6 ▸ u4_6 ▸ u3_6 ▸ u2_6 ▸ u1_6 ▸ h6)
                  (u6_9 ▸ u5_9 ▸ u4_9 ▸ u3_9 ▸ u2_9 ▸ u1_9 ▸ h9)
                  (u6_11 ▸ u5_11 ▸ u4_11 ▸ u3_11 ▸ u2_11 ▸ u1_11 ▸ h11)
                  (u6_12 ▸ u5_12 ▸ u4_12 ▸ u3_12 ▸ u2_12 ▸ u1_12 ▸ h12)
                  htbound hu6 (by simp only [List.length_append]; omega))
                (fun u7 hu7 u7_6 u7_9 u7_11 u7_12 _ => clock_seq_correct input pos (by omega) _ _ u7 _ _ _ _
                  (clkS3_correct input pos posFit u7 gs rowStartBits after _ n hbig h3t tape fits
                    (u7_6 ▸ u6_6 ▸ u5_6 ▸ u4_6 ▸ u3_6 ▸ u2_6 ▸ u1_6 ▸ h6)
                    (u7_9 ▸ u6_9 ▸ u5_9 ▸ u4_9 ▸ u3_9 ▸ u2_9 ▸ u1_9 ▸ h9)
                    (u7_11 ▸ u6_11 ▸ u5_11 ▸ u4_11 ▸ u3_11 ▸ u2_11 ▸ u1_11 ▸ h11)
                    (u7_12 ▸ u6_12 ▸ u5_12 ▸ u4_12 ▸ u3_12 ▸ u2_12 ▸ u1_12 ▸ h12)
                    htbound hu7 (by simp only [List.length_append]; omega))
                  (fun u8 hu8 u8_6 u8_9 u8_11 u8_12 _ => clock_seq_correct input pos (by omega) _ _ u8 _ _ _ _
                    (clkF0_correct input pos posFit u8 gs rowStartBits after _ n hbig tape fits
                      (u8_6 ▸ u7_6 ▸ u6_6 ▸ u5_6 ▸ u4_6 ▸ u3_6 ▸ u2_6 ▸ u1_6 ▸ h6)
                      (u8_9 ▸ u7_9 ▸ u6_9 ▸ u5_9 ▸ u4_9 ▸ u3_9 ▸ u2_9 ▸ u1_9 ▸ h9)
                      (u8_11 ▸ u7_11 ▸ u6_11 ▸ u5_11 ▸ u4_11 ▸ u3_11 ▸ u2_11 ▸ u1_11 ▸ h11)
                      (u8_12 ▸ u7_12 ▸ u6_12 ▸ u5_12 ▸ u4_12 ▸ u3_12 ▸ u2_12 ▸ u1_12 ▸ h12)
                      htbound hu8 (by simp only [List.length_append]; omega))
                    (fun u9 hu9 u9_6 u9_9 u9_11 u9_12 _ => clock_seq_correct input pos (by omega) _ _ u9 _ _ _ _
                      (clkF1_correct input pos posFit u9 gs rowStartBits after _ n hbig tape fits
                        (u9_6 ▸ u8_6 ▸ u7_6 ▸ u6_6 ▸ u5_6 ▸ u4_6 ▸ u3_6 ▸ u2_6 ▸ u1_6 ▸ h6)
                        (u9_9 ▸ u8_9 ▸ u7_9 ▸ u6_9 ▸ u5_9 ▸ u4_9 ▸ u3_9 ▸ u2_9 ▸ u1_9 ▸ h9)
                        (u9_11 ▸ u8_11 ▸ u7_11 ▸ u6_11 ▸ u5_11 ▸ u4_11 ▸ u3_11 ▸ u2_11 ▸ u1_11 ▸ h11)
                        (u9_12 ▸ u8_12 ▸ u7_12 ▸ u6_12 ▸ u5_12 ▸ u4_12 ▸ u3_12 ▸ u2_12 ▸ u1_12 ▸ h12)
                        htbound hu9 (by simp only [List.length_append]; omega))
                      (fun u10 hu10 u10_6 u10_9 u10_11 u10_12 _ => clock_seq_correct input pos (by omega) _ _ u10 _ _ _ _
                        (clkF2_correct input pos posFit u10 gs rowStartBits after _ n hbig tape fits
                          (u10_6 ▸ u9_6 ▸ u8_6 ▸ u7_6 ▸ u6_6 ▸ u5_6 ▸ u4_6 ▸ u3_6 ▸ u2_6 ▸ u1_6 ▸ h6)
                          (u10_9 ▸ u9_9 ▸ u8_9 ▸ u7_9 ▸ u6_9 ▸ u5_9 ▸ u4_9 ▸ u3_9 ▸ u2_9 ▸ u1_9 ▸ h9)
                          (u10_11 ▸ u9_11 ▸ u8_11 ▸ u7_11 ▸ u6_11 ▸ u5_11 ▸ u4_11 ▸ u3_11 ▸ u2_11 ▸ u1_11 ▸ h11)
                          (u10_12 ▸ u9_12 ▸ u8_12 ▸ u7_12 ▸ u6_12 ▸ u5_12 ▸ u4_12 ▸ u3_12 ▸ u2_12 ▸ u1_12 ▸ h12)
                          htbound hu10 (by simp only [List.length_append]; omega))
                        (fun u11 hu11 u11_6 u11_9 u11_11 u11_12 _ =>
                          clkH_correct input pos posFit u11 gs rowStartBits after _ n hbig tape fits
                            (u11_6 ▸ u10_6 ▸ u9_6 ▸ u8_6 ▸ u7_6 ▸ u6_6 ▸ u5_6 ▸ u4_6 ▸ u3_6 ▸ u2_6 ▸ u1_6 ▸ h6)
                            (u11_9 ▸ u10_9 ▸ u9_9 ▸ u8_9 ▸ u7_9 ▸ u6_9 ▸ u5_9 ▸ u4_9 ▸ u3_9 ▸ u2_9 ▸ u1_9 ▸ h9)
                            (u11_11 ▸ u10_11 ▸ u9_11 ▸ u8_11 ▸ u7_11 ▸ u6_11 ▸ u5_11 ▸ u4_11 ▸ u3_11 ▸ u2_11 ▸ u1_11 ▸ h11)
                            (u11_12 ▸ u10_12 ▸ u9_12 ▸ u8_12 ▸ u7_12 ▸ u6_12 ▸ u5_12 ▸ u4_12 ▸ u3_12 ▸ u2_12 ▸ u1_12 ▸ h12)
                            htbound hu11 (by simp only [List.length_append]; omega))))))))))))

private theorem emitFlagRow_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (posFit : pos < cap) (s : Fin 15 → Fin cap) (gs : List GateCode)
    (before after out : List Bool) (n : ℕ)
    (hbig : 7 * n + 10 < cap)
    (h7g : 7 * gs.length < cap)
    (tape : input = Input.ofList (before ++ putList putGate gs ++ after))
    (fits : input.length < cap) (start : (s 0).val = before.length)
    (hn : (s 12).val = n)
    (htbound : ∀ q ∈ gs.filterMap GateCode.tWire, q < n)
    (captured : Captured15 out pos s)
    (room : (out ++ ((flagRowCodes n gs).flatMap (putList putGate))).length < cap) :
    let t := emitFlagRow.run (by omega : 0 < cap) input pos s
    (t 0).val = before.length + (putList putGate gs).length ∧
      Captured15 (out ++ ((flagRowCodes n gs).flatMap (putList putGate))) pos t ∧
      t 12 = s 12 ∧ t 13 = s 13 := by
  have hpos : 0 < cap := by omega
  have hcap4 : 4 < cap := by omega
  let rowStartBits := before ++ putNat gs.length
  let a := (unary 0 6).run hpos input pos s
  let b := Function.update (Function.update a 9 (a 0)) 10 ⟨0, hpos⟩
  have hcountTape : input = Input.ofList (before ++ putNat gs.length ++ (gs.flatMap putGate ++ after)) := by
    simpa only [putList, List.append_assoc] using tape
  obtain ⟨ac, agc, afr⟩ := unary_correct input pos (by omega : 1 < cap) s 0 6 (by decide)
    before (gs.flatMap putGate ++ after) gs.length hcountTape fits start
  change (a 0).val = before.length + (putNat gs.length).length at ac
  change (a 6).val = gs.length at agc
  change ∀ k : Fin 15, k ≠ 0 → k ≠ 6 → a k = s k at afr
  have hready : input = Input.ofList (rowStartBits ++ gs.flatMap putGate ++ after) := by
    simpa only [rowStartBits, List.append_assoc] using hcountTape
  have hfrontLen : rowStartBits.length = before.length + (putNat gs.length).length := List.length_append
  have hb0 : (b 0).val = rowStartBits.length := ac.trans hfrontLen.symm
  have hb6 : (b 6).val = gs.length := agc
  have hcountFit : ((b ∘ low12) 10).val + gs.length < cap := by
    change 0 + gs.length < cap; omega
  let u := (countGate15.run hpos input pos)^[gs.length] b
  have hu_place : u ∘ low12 = (SerializedScan.countGate.run hpos input pos)^[gs.length] (b ∘ low12) ∧
      ∀ i : Fin 15, i ∉ Set.range low12 → u i = b i := by
    have hiter : ∀ k : ℕ,
        ((countGate15.run hpos input pos)^[k] b) ∘ low12 =
          (SerializedScan.countGate.run hpos input pos)^[k] (b ∘ low12) ∧
        ∀ i : Fin 15, i ∉ Set.range low12 → ((countGate15.run hpos input pos)^[k] b) i = b i := by
      intro k
      induction k with
      | zero => exact ⟨rfl, fun _ _ => rfl⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        obtain ⟨agree, off⟩ := Code.run_place low12 hpos input pos _ SerializedScan.countGate
        exact ⟨agree.trans (congrArg _ ih.1), fun i hi => (off i hi).trans (ih.2 i hi)⟩
    exact hiter gs.length
  obtain ⟨_, u10_12, ufr12⟩ := SerializedScan.countGates_correct input pos hcap4 (b ∘ low12) gs
    rowStartBits after hready fits hb0 hcountFit
  have hu10 : (u 10).val = (gs.filter fun g => g.tWire.isNone).length := by
    have h := congrArg Fin.val (congrFun hu_place.1 10)
    simpa [b, low12] using h.trans u10_12
  have hu_low (j : Fin 12) (hj : 5 ≤ j.val) (h10 : j ≠ 10) : u (low12 j) = b (low12 j) :=
    (congrFun hu_place.1 j).trans (ufr12 j hj h10)
  have hu5 : u 5 = s 5 := (hu_low 5 (by decide) (by decide)).trans (afr 5 (by decide) (by decide))
  have hu6 : u 6 = a 6 := hu_low 6 (by decide) (by decide)
  have hu7 : u 7 = s 7 := (hu_low 7 (by decide) (by decide)).trans (afr 7 (by decide) (by decide))
  have hu9 : u 9 = a 0 := hu_low 9 (by decide) (by decide)
  have hu12 : u 12 = s 12 :=
    (hu_place.2 12 (fun ⟨i, hi⟩ => by have := i.isLt; have := congrArg Fin.val hi; simp [low12] at this; omega)).trans
      (afr 12 (by decide) (by decide))
  have hu13 : u 13 = s 13 :=
    (hu_place.2 13 (fun ⟨i, hi⟩ => by have := i.isLt; have := congrArg Fin.val hi; simp [low12] at this; omega)).trans
      (afr 13 (by decide) (by decide))
  let v := Function.update u 11 ((Expr.arith .sub (.reg 6) (.reg 10)).eval hpos input pos u)
  have hv11 : (v 11).val = (gs.filterMap GateCode.tWire).length := by
    simp only [v, Function.update_self, Expr.eval, Arith.eval, hu6, agc, hu10]
    rw [Nat.mod_eq_of_lt (show gs.length - (gs.filter fun g => g.tWire.isNone).length < cap by omega)]
    exact (filterMap_tWire_eq_sub gs).symm
  have hv_cap : Captured15 out pos v := by
    obtain ⟨h5, h7⟩ := captured
    exact ⟨by simpa [v, low12, hu5] using h5, by simpa [v, low12, hu7] using h7⟩
  have hrowSplit : (flagRowCodes n gs).flatMap (putList putGate) =
      putList putGate (gs.filter fun g => g.tWire.isNone) ++
      ((toffoliCodeRows n (gs.filterMap GateCode.tWire)).flatMap (putList putGate) ++
      (putList putGate (tScratchRow n (gs.filterMap GateCode.tWire)) ++
       (toffoliCodeRows n (gs.filterMap GateCode.tWire)).flatMap (putList putGate))) := by
    simp [flagRowCodes, List.append_assoc]
  rw [hrowSplit] at room ⊢
  simp only [List.length_append] at room
  let w1 := (emitVal (.reg 10)).run hpos input pos v
  obtain ⟨w1_cap, w1_fr⟩ := emitVal_correct input pos (by omega) posFit v (.reg 10) out
    (gs.filter fun g => g.tWire.isNone).length hv_cap (by simp [v, Expr.eval, hu10])
    (by simp only [putList, List.length_append] at room ⊢; omega)
  change Captured15 (out ++ putNat (gs.filter fun g => g.tWire.isNone).length) pos w1 at w1_cap
  change ∀ k : Fin 15, k ≠ 5 → k ≠ 7 → k ≠ 10 → w1 k = v k at w1_fr
  let w2 := Function.update w1 0 (w1 9)
  have hw2_0 : (w2 0).val = rowStartBits.length := by
    simp only [w2, Function.update_self]
    have : w1 9 = a 0 := (w1_fr 9 (by decide) (by decide) (by decide)).trans hu9
    rw [this]; exact ac.trans hfrontLen.symm
  have hw2_6 : (w2 6).val = gs.length := by
    have : w2 6 = a 6 := (Function.update_of_ne (by decide) _ _).trans
      ((w1_fr 6 (by decide) (by decide) (by decide)).trans hu6)
    rw [this]; exact agc
  have hw2_9 : (w2 9).val = rowStartBits.length := by
    have : w2 9 = a 0 := (Function.update_of_ne (by decide) _ _).trans
      ((w1_fr 9 (by decide) (by decide) (by decide)).trans hu9)
    rw [this]; exact ac.trans hfrontLen.symm
  have hw2_11 : (w2 11).val = (gs.filterMap GateCode.tWire).length := by
    have : w2 11 = v 11 := (Function.update_of_ne (by decide) _ _).trans
      (w1_fr 11 (by decide) (by decide) (by decide))
    rw [this]; exact hv11
  have hw2_12 : w2 12 = s 12 := (Function.update_of_ne (by decide) _ _).trans
    ((w1_fr 12 (by decide) (by decide) (by decide)).trans hu12)
  have hw2_13 : w2 13 = s 13 := (Function.update_of_ne (by decide) _ _).trans
    ((w1_fr 13 (by decide) (by decide) (by decide)).trans hu13)
  have hw2_cap : Captured15 (out ++ putNat (gs.filter fun g => g.tWire.isNone).length) pos w2 := by
    obtain ⟨h5, h7⟩ := w1_cap
    exact ⟨by simpa [w2, low12] using h5, by simpa [w2, low12] using h7⟩
  let w3 := (emitCliffordGate15.run hpos input pos)^[gs.length] w2
  obtain ⟨_, w3_cap, w3_6, w3_fr⟩ := emitCliffordGates15_correct input pos hcap4 w2 gs rowStartBits
    after (out ++ putNat (gs.filter fun g => g.tWire.isNone).length) hready fits hw2_0 posFit hw2_cap
    (by simp only [putList, List.length_append] at room ⊢; omega)
  change w3 6 = w2 6 at w3_6
  change ∀ j : Fin 15, 9 ≤ j.val → w3 j = w2 j at w3_fr
  have hw3_cap' : Captured15 (out ++ putList putGate (gs.filter fun g => g.tWire.isNone)) pos w3 := by
    simpa only [putList, List.append_assoc] using w3_cap
  have h7t : 7 * (gs.filterMap GateCode.tWire).length < cap := by
    have hle : (gs.filterMap GateCode.tWire).length ≤ gs.length := by
      have := filterMap_tWire_eq_sub gs; omega
    omega
  have hw3_6' : (w3 6).val = gs.length := (congrArg Fin.val w3_6).trans hw2_6
  have hw3_9' : (w3 9).val = rowStartBits.length := (congrArg Fin.val (w3_fr 9 (by decide))).trans hw2_9
  have hw3_11' : (w3 11).val = (gs.filterMap GateCode.tWire).length :=
    (congrArg Fin.val (w3_fr 11 (by decide))).trans hw2_11
  have hw3_12' : (w3 12).val = n :=
    (congrArg Fin.val ((w3_fr 12 (by decide)).trans hw2_12)).trans hn
  obtain ⟨t0, tcap, _, _, _, t12, t13⟩ :=
    clock_seq_correct input pos hpos emitToffoli12 (.seq clkTS emitToffoli12) w3
      (rowStartBits.length + (gs.flatMap putGate).length)
      (out ++ putList putGate (gs.filter fun g => g.tWire.isNone))
      ((toffoliCodeRows n (gs.filterMap GateCode.tWire)).flatMap (putList putGate))
      (putList putGate (tScratchRow n (gs.filterMap GateCode.tWire)) ++
        (toffoliCodeRows n (gs.filterMap GateCode.tWire)).flatMap (putList putGate))
      (emitToffoli12_correct input pos posFit w3 gs rowStartBits after _
        n hbig h7t hready fits hw3_6' hw3_9' hw3_11' hw3_12' htbound hw3_cap'
        (by simp only [List.length_append]; omega))
      (fun x1 hx1 x1_6 x1_9 x1_11 x1_12 _ =>
        clock_seq_correct input pos hpos clkTS emitToffoli12 x1
          (rowStartBits.length + (gs.flatMap putGate).length) _ _ _
          (clkTS_correct input pos posFit x1 gs rowStartBits after _ n hbig hready fits
            (x1_6 ▸ hw3_6') (x1_9 ▸ hw3_9') (x1_11 ▸ hw3_11') (x1_12 ▸ hw3_12')
            htbound hx1 (by simp only [List.length_append]; omega))
          (fun x2 hx2 x2_6 x2_9 x2_11 x2_12 _ =>
            emitToffoli12_correct input pos posFit x2 gs rowStartBits after _ n hbig h7t hready fits
              (x2_6 ▸ x1_6 ▸ hw3_6') (x2_9 ▸ x1_9 ▸ hw3_9')
              (x2_11 ▸ x1_11 ▸ hw3_11') (x2_12 ▸ x1_12 ▸ hw3_12')
              htbound hx2 (by simp only [List.length_append]; omega)))
  have hrun : emitFlagRow.run hpos input pos s =
      (Code.seq emitToffoli12 (.seq clkTS emitToffoli12)).run hpos input pos w3 := by
    have h1 : (Code.seq (unary 0 6) (.seq (.set 9 (.reg 0)) (.set 10 (.const 0)))).run hpos input pos s = b := by
      simp [Code.run, Expr.eval, Nat.zero_mod, a, b]
    have h2 : (Code.repeat (.reg 6) countGate15).run hpos input pos b = u := by
      simp [Code.run, Expr.eval, hb6, u]
    have h3 : (Code.seq (.set 11 (.arith .sub (.reg 6) (.reg 10)))
        (.seq (emitVal (.reg 10)) (.set 0 (.reg 9)))).run hpos input pos u = w2 := rfl
    have h4 : (Code.repeat (.reg 6) emitCliffordGate15).run hpos input pos w2 = w3 := by
      simp [Code.run, Expr.eval, hw2_6, w3]
    change (Code.seq emitToffoli12 (.seq clkTS emitToffoli12)).run hpos input pos
      ((Code.repeat (.reg 6) emitCliffordGate15).run hpos input pos
        ((Code.seq (.set 11 (.arith .sub (.reg 6) (.reg 10)))
          (.seq (emitVal (.reg 10)) (.set 0 (.reg 9)))).run hpos input pos
          ((Code.repeat (.reg 6) countGate15).run hpos input pos
            ((Code.seq (unary 0 6) (.seq (.set 9 (.reg 0)) (.set 10 (.const 0)))).run hpos input pos s)))) = _
    rw [h1, h2, h3, h4]
  dsimp only
  rw [hrun]
  exact ⟨by simpa only [rowStartBits, putList, List.length_append, Nat.add_assoc] using t0,
    by simpa only [List.append_assoc] using tcap,
    t12.trans ((w3_fr 12 (by decide)).trans hw2_12),
    t13.trans ((w3_fr 13 (by decide)).trans hw2_13)⟩

private theorem emitFlagRows_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (posFit : pos < cap) (s : Fin 15 → Fin cap) (rows : List (List GateCode))
    (before after out : List Bool) (n : ℕ)
    (hbig : 7 * n + 10 < cap)
    (h7all : ∀ gs ∈ rows, 7 * gs.length < cap)
    (tape : input = Input.ofList (before ++ rows.flatMap (putList putGate) ++ after))
    (fits : input.length < cap) (start : (s 0).val = before.length)
    (hn : (s 12).val = n)
    (htbound : ∀ gs ∈ rows, ∀ q ∈ gs.filterMap GateCode.tWire, q < n)
    (captured : Captured15 out pos s)
    (room : (out ++ rows.flatMap (fun gs => (flagRowCodes n gs).flatMap (putList putGate))).length < cap) :
    let t := (emitFlagRow.run (by omega : 0 < cap) input pos)^[rows.length] s
    (t 0).val = before.length + (rows.flatMap (putList putGate)).length ∧
      Captured15 (out ++ rows.flatMap (fun gs => (flagRowCodes n gs).flatMap (putList putGate))) pos t ∧
      t 12 = s 12 ∧ t 13 = s 13 := by
  induction rows generalizing s before out with
  | nil => exact ⟨by simpa using start, by simpa using captured, rfl, rfl⟩
  | cons gs rows ih =>
    let body := putList putGate gs
    let emitted := (flagRowCodes n gs).flatMap (putList putGate)
    let u := emitFlagRow.run (by omega : 0 < cap) input pos s
    have hfirst : input = Input.ofList (before ++ body ++ (rows.flatMap (putList putGate) ++ after)) := by
      simpa only [body, List.flatMap_cons, List.append_assoc] using tape
    have hmore : input = Input.ofList ((before ++ body) ++ rows.flatMap (putList putGate) ++ after) := by
      simpa only [body, List.flatMap_cons, List.append_assoc] using tape
    have hroom' : ((out ++ emitted) ++
        rows.flatMap (fun gs => (flagRowCodes n gs).flatMap (putList putGate))).length < cap := by
      simpa only [emitted, List.flatMap_cons, List.append_assoc] using room
    obtain ⟨u0, ucap, u12, u13⟩ := emitFlagRow_correct input pos posFit s gs before _ out n hbig
      (h7all gs List.mem_cons_self) hfirst fits start hn (htbound gs List.mem_cons_self) captured
      (by
        change (out ++ emitted).length < cap
        simp only [List.length_append] at hroom' ⊢
        omega)
    change u 12 = s 12 at u12
    obtain ⟨t0, tcap, t12, t13⟩ := ih u (before ++ body) (out ++ emitted)
      (fun r hr => h7all r (List.mem_cons_of_mem _ hr)) hmore
      (by simpa only [body, List.length_append] using u0)
      (by rw [u12]; exact hn)
      (fun r hr => htbound r (List.mem_cons_of_mem _ hr)) ucap hroom'
    simp only [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, List.length_append]
    exact ⟨by simpa only [body, List.length_append, Nat.add_assoc] using t0,
      by simpa only [emitted, List.append_assoc] using tcap,
      t12.trans u12, t13.trans u13⟩

private theorem range_prefix_bytes_le (f : ℕ → ℕ) {k n : ℕ} (h : k ≤ n) :
    (((List.range k).map f).flatMap putNat).length ≤
      (((List.range n).map f).flatMap putNat).length := by
  have hr : List.range n = List.range k ++ (List.range (n - k)).map (k + ·) := by
    have := List.range_add (n := k) (m := n - k)
    rwa [Nat.add_sub_of_le h] at this
  rw [hr, List.map_append, List.flatMap_append, List.length_append]
  omega

private theorem emitFanoutAllFlags_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (posFit : pos < cap) (s : Fin 15 → Fin cap) (out : List Bool) (n : ℕ)
    (hbig : 7 * n + 10 < cap) (hn : (s 12).val = n)
    (captured : Captured15 out pos s)
    (room : (out ++ putList putGate (fanoutFlagsRow n)).length < cap) :
    let t := emitFanoutAllFlags.run (by omega : 0 < cap) input pos s
    Captured15 (out ++ putList putGate (fanoutFlagsRow n)) pos t ∧
      t 0 = s 0 ∧ t 12 = s 12 ∧ t 13 = s 13 := by
  have hpos : 0 < cap := by omega
  have h1 : 1 < cap := by omega
  have hbytes : putList putGate (fanoutFlagsRow n) =
      (putNat 1 ++ (putNat 4 ++ (putNat n ++ putNat n))) ++
        ((List.range n).map (fun q => n + 1 + q)).flatMap putNat := by
    simp [fanoutFlagsRow, putList, putGate, List.append_assoc]
  rw [hbytes] at room ⊢
  simp only [List.length_append] at room
  let preCode : Code 15 :=
    .seq (emitConst 1) (.seq (emitConst 4) (.seq (emitVal (.reg 12)) (emitVal (.reg 12))))
  have hpre :
      let u := preCode.run hpos input pos s
      Captured15 (out ++ (putNat 1 ++ (putNat 4 ++ (putNat n ++ putNat n)))) pos u ∧
        ∀ k : Fin 15, k ≠ 5 → k ≠ 7 → k ≠ 10 → u k = s k := by
    refine emit_seq_correct input pos hpos _ _ s out (putNat 1) _
      (emitConst_correct input pos h1 posFit s 1 out captured (by omega))
      (fun u1 hu1 hf1 => emit_seq_correct input pos hpos _ _ u1 _ (putNat 4) _
        (emitConst_correct input pos h1 posFit u1 4 _ hu1 (by simp only [List.length_append]; omega))
        (fun u2 hu2 hf2 => emit_seq_correct input pos hpos _ _ u2 _ (putNat n) (putNat n)
          (emitVal_correct input pos h1 posFit u2 (.reg 12) _ n hu2
            (by
              have : u2 12 = s 12 := (hf2 12 (by decide) (by decide) (by decide)).trans
                (hf1 12 (by decide) (by decide) (by decide))
              simp [Expr.eval, this, hn])
            (by simp only [List.length_append]; omega))
          (fun u3 hu3 hf3 =>
            emitVal_correct input pos h1 posFit u3 (.reg 12) _ n hu3
              (by
                have : u3 12 = s 12 := (hf3 12 (by decide) (by decide) (by decide)).trans
                  ((hf2 12 (by decide) (by decide) (by decide)).trans
                    (hf1 12 (by decide) (by decide) (by decide)))
                simp [Expr.eval, this, hn])
              (by simp only [List.length_append]; omega))))
  let u := preCode.run hpos input pos s
  obtain ⟨u_cap, u_fr⟩ := hpre
  change Captured15 (out ++ (putNat 1 ++ (putNat 4 ++ (putNat n ++ putNat n)))) pos u at u_cap
  change ∀ k : Fin 15, k ≠ 5 → k ≠ 7 → k ≠ 10 → u k = s k at u_fr
  let init := Function.update u 14 ⟨0, hpos⟩
  let base := out ++ (putNat 1 ++ (putNat 4 ++ (putNat n ++ putNat n)))
  have hinit_cap : Captured15 base pos init := by
    obtain ⟨h5, h7⟩ := u_cap
    have hlow5 : low12 5 = 5 := rfl
    have hlow7 : low12 7 = 7 := rfl
    refine ⟨?_, ?_⟩
    · change (Function.update u 14 ⟨0, hpos⟩ (low12 5)).val = base.length
      rw [hlow5, Function.update_of_ne (by decide)]
      exact h5
    · intro hlt
      change (Function.update u 14 ⟨0, hpos⟩ (low12 7)).val = ((Input.ofList base).read pos).toNat
      rw [hlow7, Function.update_of_ne (by decide)]
      exact h7 hlt
  have hinit12 : (init 12).val = n := by
    have : init 12 = s 12 := (Function.update_of_ne (by decide) _ _).trans
      (u_fr 12 (by decide) (by decide) (by decide))
    rw [this]; exact hn
  have hloop : ∀ k : ℕ, k ≤ n →
      let t := (emitFanoutStep.run hpos input pos)^[k] init
      (t 14).val = k ∧
        Captured15 (base ++ ((List.range k).map (fun q => n + 1 + q)).flatMap putNat) pos t ∧
        t 0 = init 0 ∧ t 12 = init 12 ∧ t 13 = init 13 := by
    intro k hk
    induction k with
    | zero => exact ⟨by simp [init], by simpa using hinit_cap, rfl, rfl, rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨ih14, ihcap, ih0, ih12, ih13⟩ := ih (by omega)
      let prev := (emitFanoutStep.run hpos input pos)^[k] init
      change (prev 14).val = k at ih14
      change prev 12 = init 12 at ih12
      have hpref_le :
          (((List.range (k + 1)).map (fun q => n + 1 + q)).flatMap putNat).length ≤
          (((List.range n).map (fun q => n + 1 + q)).flatMap putNat).length :=
        range_prefix_bytes_le (fun q => n + 1 + q) hk
      have hprev12 : (prev 12).val = n := (congrArg Fin.val ih12).trans hinit12
      have hval : ((Expr.arith .add (.arith .add (.reg 12) (.const 1)) (.reg 14)).eval
          hpos input pos prev).val = n + 1 + k := by
        simp only [Expr.eval, Arith.eval, hprev12, ih14,
          Nat.mod_eq_of_lt (show 1 < cap by omega),
          Nat.mod_eq_of_lt (show n + 1 < cap by omega),
          Nat.mod_eq_of_lt (show n + 1 + k < cap by omega)]
      have hstepRoom : (base ++ ((List.range k).map (fun q => n + 1 + q)).flatMap putNat).length +
          (putNat (n + 1 + k)).length < cap := by
        have hstep : (((List.range (k + 1)).map (fun q => n + 1 + q)).flatMap putNat).length =
            (((List.range k).map (fun q => n + 1 + q)).flatMap putNat).length +
              (putNat (n + 1 + k)).length := by
          simp [List.range_succ]
        simp only [base, List.length_append] at *
        omega
      let mid := (emitVal (.arith .add (.arith .add (.reg 12) (.const 1)) (.reg 14))).run
        hpos input pos prev
      obtain ⟨mcap, mfr⟩ := emitVal_correct input pos h1 posFit prev _ _ (n + 1 + k) ihcap hval hstepRoom
      have hmid14 : (mid 14).val = k :=
        (congrArg Fin.val (mfr 14 (by decide) (by decide) (by decide))).trans ih14
      have hbump : (bump (14 : Fin 15)).run hpos input pos mid =
          Function.update mid 14 ⟨k + 1, by omega⟩ := by
        simp [bump, Code.run, Expr.eval, Arith.eval, hmid14,
          Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (show k + 1 < cap by omega)]
      simp only [emitFanoutStep, Code.run]
      change let t := (bump (14 : Fin 15)).run hpos input pos mid
        (t 14).val = k + 1 ∧ Captured15 _ pos t ∧ t 0 = init 0 ∧ t 12 = init 12 ∧ t 13 = init 13
      rw [hbump]
      refine ⟨by simp, ?_,
        (Function.update_of_ne (by decide) _ _).trans ((mfr 0 (by decide) (by decide) (by decide)).trans ih0),
        (Function.update_of_ne (by decide) _ _).trans ((mfr 12 (by decide) (by decide) (by decide)).trans ih12),
        (Function.update_of_ne (by decide) _ _).trans ((mfr 13 (by decide) (by decide) (by decide)).trans ih13)⟩
      obtain ⟨h5, h7⟩ := mcap
      have hcat : base ++ ((List.range (k + 1)).map (fun q => n + 1 + q)).flatMap putNat =
          (base ++ ((List.range k).map (fun q => n + 1 + q)).flatMap putNat) ++ putNat (n + 1 + k) := by
        simp [List.range_succ, List.append_assoc]
      rw [hcat]
      exact ⟨by simpa [low12] using h5, by simpa [low12] using h7⟩
  obtain ⟨_, lcap, l0, l12, l13⟩ := hloop n (le_refl n)
  simp only [emitFanoutAllFlags, Code.run, Expr.eval, Nat.zero_mod]
  change let t := (emitFanoutStep.run hpos input pos)^[(init 12).val] init
    Captured15 _ pos t ∧ t 0 = s 0 ∧ t 12 = s 12 ∧ t 13 = s 13
  rw [hinit12]
  refine ⟨by simpa only [base, List.append_assoc] using lcap,
    l0.trans ((Function.update_of_ne (by decide) _ _).trans (u_fr 0 (by decide) (by decide) (by decide))),
    l12.trans ((Function.update_of_ne (by decide) _ _).trans (u_fr 12 (by decide) (by decide) (by decide))),
    l13.trans ((Function.update_of_ne (by decide) _ _).trans (u_fr 13 (by decide) (by decide) (by decide)))⟩

/-! ## Top-level `emitFlagProgram` correctness and `flagNativeTransducer` -/

private theorem emitFlagProgram_correct (c : CircuitCode)
    (hT : ∀ gs ∈ c.clocks, ∀ q ∈ gs.filterMap GateCode.tWire, q < c.width)
    (pos : ℕ) (posFit : pos < ((Input.ofList c.bits).length + 2) ^ 7) :
    let input := Input.ofList c.bits
    let cap := (input.length + 2) ^ 7
    let hp : 0 < cap := by positivity
    let s : Fin 15 → Fin cap := fun _ => ⟨0, hp⟩
    Captured15 (flagNativeCode c).bits pos (emitFlagProgram.run hp input pos s) := by
  let input := Input.ofList c.bits
  let cap := (input.length + 2) ^ 7
  have hposFit : pos < cap := posFit
  have hp : 0 < cap := by positivity
  have hL_ge2 : 2 ≤ c.bits.length := by
    simp only [CircuitCode.bits, putList, putNat, List.length_append, List.length_replicate,
      List.length_singleton]
    omega
  have hn_le : c.width ≤ c.bits.length := by
    simp only [CircuitCode.bits, putNat, List.length_append, List.length_replicate,
      List.length_singleton]
    omega
  have hD_le : c.clocks.length ≤ c.bits.length := by
    simp only [CircuitCode.bits, putList, putNat, List.length_append, List.length_replicate,
      List.length_singleton]
    omega
  have hcap_ge : 1024 * (c.bits.length + 2) ^ 2 ≤ cap := by
    change 1024 * (c.bits.length + 2) ^ 2 ≤ (c.bits.length + 2) ^ 7
    have h5 : 1024 ≤ (c.bits.length + 2) ^ 5 := by
      have : (4 : ℕ) ^ 5 ≤ (c.bits.length + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
      omega
    have h7 : (c.bits.length + 2) ^ 7 = (c.bits.length + 2) ^ 5 * (c.bits.length + 2) ^ 2 := by
      rw [← pow_add]
    rw [h7]
    exact Nat.mul_le_mul_right _ h5
  have h1 : 1 < cap := by nlinarith
  have hfits : input.length < cap := by
    change c.bits.length < cap
    nlinarith
  have hbig : 7 * c.width + 10 < cap := by nlinarith
  have htotal : (flagNativeCode c).bits.length < cap :=
    flagNativeCode_bits_length_lt c hT
  have h7all : ∀ gs ∈ c.clocks, 7 * gs.length < cap := by
    intro gs hgs
    have hle : gs.length ≤ c.bits.length := by
      have hmem : ∀ rows : List (List GateCode), gs ∈ rows →
          gs.length ≤ (rows.flatMap (putList putGate)).length := by
        intro rows hr
        induction rows with
        | nil => cases hr
        | cons r rs ih =>
          simp only [List.flatMap_cons, List.length_append]
          rcases List.mem_cons.mp hr with rfl | hr
          · simp only [putList, putNat, List.length_append, List.length_replicate,
              List.length_singleton]
            omega
          · exact (ih hr).trans (Nat.le_add_left ..)
      have h1' := hmem c.clocks hgs
      simp only [CircuitCode.bits, putList, List.length_append]
      omega
    nlinarith
  let s : Fin 15 → Fin cap := fun _ => ⟨0, hp⟩
  let a := (unary 0 12).run hp input pos s
  let b := (unary 0 13).run hp input pos a
  let front := putNat c.width ++ putNat c.clocks.length
  let rows := c.clocks.flatMap (putList putGate)
  have htape : input = Input.ofList (front ++ rows) := by
    simp [input, CircuitCode.bits, putList, front, rows, List.append_assoc]
  obtain ⟨a0, a12, afr⟩ := unary_correct input pos h1 s 0 12 (by decide) []
    (putList (putList putGate) c.clocks) c.width (by simp [input, CircuitCode.bits]) hfits rfl
  obtain ⟨b0, b13, bfr⟩ := unary_correct input pos h1 a 0 13 (by decide) (putNat c.width) rows
    c.clocks.length htape hfits (by simpa using a0)
  have hb0 : (b 0).val = front.length := by simpa [front] using b0
  have hb12 : (b 12).val = c.width := (congrArg Fin.val (bfr 12 (by decide) (by decide))).trans a12
  have hb_cap : Captured15 [] pos b := by
    refine ⟨?_, fun no => (Nat.not_lt_zero _ no).elim⟩
    exact congrArg Fin.val ((bfr 5 (by decide) (by decide)).trans (afr 5 (by decide) (by decide)))
  have hbitsEq := flagNativeCode_bits c
  rw [hbitsEq] at htotal ⊢
  simp only [List.length_append] at htotal
  let w1 := (emitVal (.arith .add (.arith .mul (.const 7) (.reg 12)) (.const 1))).run hp input pos b
  have hw1_eval :
      ((Expr.arith .add (.arith .mul (.const 7) (.reg 12)) (.const 1)).eval hp input pos b).val =
        7 * c.width + 1 := by
    simp only [Expr.eval, Arith.eval, hb12,
      Nat.mod_eq_of_lt (show 7 < cap by omega),
      Nat.mod_eq_of_lt (show 1 < cap by omega),
      Nat.mod_eq_of_lt (show 7 * c.width < cap by omega),
      Nat.mod_eq_of_lt (show 7 * c.width + 1 < cap by omega)]
  obtain ⟨w1_cap, w1_fr⟩ := emitVal_correct input pos h1 hposFit b _ [] (7 * c.width + 1)
    hb_cap hw1_eval (by simp; omega)
  let w2 := (emitVal (.arith .add (.const 2) (.arith .mul (.const 26) (.reg 13)))).run hp input pos w1
  have hw1_13 : (w1 13).val = c.clocks.length :=
    (congrArg Fin.val (w1_fr 13 (by decide) (by decide) (by decide))).trans b13
  have hw2_eval :
      ((Expr.arith .add (.const 2) (.arith .mul (.const 26) (.reg 13))).eval hp input pos w1).val =
        2 + 26 * c.clocks.length := by
    simp only [Expr.eval, Arith.eval, hw1_13,
      Nat.mod_eq_of_lt (show 2 < cap by omega),
      Nat.mod_eq_of_lt (show 26 < cap by nlinarith),
      Nat.mod_eq_of_lt (show 26 * c.clocks.length < cap by nlinarith),
      Nat.mod_eq_of_lt (show 2 + 26 * c.clocks.length < cap by nlinarith)]
  obtain ⟨w2_cap, w2_fr⟩ := emitVal_correct input pos h1 hposFit w1 _ (putNat (7 * c.width + 1))
    (2 + 26 * c.clocks.length) (by simpa using w1_cap) hw2_eval (by omega)
  have hw2_0 : (w2 0).val = front.length :=
    (congrArg Fin.val ((w2_fr 0 (by decide) (by decide) (by decide)).trans
      (w1_fr 0 (by decide) (by decide) (by decide)))).trans hb0
  have hw2_12 : (w2 12).val = c.width :=
    (congrArg Fin.val ((w2_fr 12 (by decide) (by decide) (by decide)).trans
      (w1_fr 12 (by decide) (by decide) (by decide)))).trans hb12
  have hw2_13 : (w2 13).val = c.clocks.length :=
    (congrArg Fin.val (w2_fr 13 (by decide) (by decide) (by decide))).trans hw1_13
  let w3 := emitFanoutAllFlags.run hp input pos w2
  obtain ⟨w3_cap, w3_0, w3_12, w3_13⟩ := emitFanoutAllFlags_correct input pos hposFit w2
    (putNat (7 * c.width + 1) ++ putNat (2 + 26 * c.clocks.length)) c.width hbig hw2_12 w2_cap
    (by simp only [List.length_append]; omega)
  let w4 := (emitFlagRow.run hp input pos)^[c.clocks.length] w3
  obtain ⟨_, w4_cap, w4_12, _⟩ := emitFlagRows_correct input pos hposFit w3 c.clocks front []
    (putNat (7 * c.width + 1) ++ putNat (2 + 26 * c.clocks.length) ++
      putList putGate (fanoutFlagsRow c.width)) c.width hbig h7all
    (by simpa only [List.append_nil] using htape) hfits
    ((congrArg Fin.val w3_0).trans hw2_0)
    ((congrArg Fin.val w3_12).trans hw2_12) hT w3_cap
    (by simp only [List.length_append]; omega)
  obtain ⟨w5_cap, _, _, _⟩ := emitFanoutAllFlags_correct input pos hposFit w4
    (putNat (7 * c.width + 1) ++ putNat (2 + 26 * c.clocks.length) ++
      putList putGate (fanoutFlagsRow c.width) ++
      c.clocks.flatMap (fun gs => (flagRowCodes c.width gs).flatMap (putList putGate)))
    c.width hbig ((congrArg Fin.val w4_12).trans ((congrArg Fin.val w3_12).trans hw2_12)) w4_cap
    (by simp only [List.length_append]; omega)
  simp only [emitFlagProgram, Code.run, Expr.eval]
  have hw3_13_val : (w3 13).val = c.clocks.length := (congrArg Fin.val w3_13).trans hw2_13
  change Captured15 _ pos
    (emitFanoutAllFlags.run hp input pos ((emitFlagRow.run hp input pos)^[(w3 13).val] w3))
  rw [hw3_13_val]
  exact w5_cap

/-- Length query for `flagNativeTransducer`. -/
def flagNativeLength : Query :=
  .counter ⟨14, 6, .seq emitFlagProgram (.set 0 (.reg 5))⟩

/-- Bit query for `flagNativeTransducer`. -/
def flagNativeBit : Query :=
  .counter ⟨14, 6, .seq emitFlagProgram (.set 0 (.reg 7))⟩

/-- Strict-logspace transducer emitting `flagNative p` on `7 * n + 1` wires. -/
def flagNativeTransducer : Transducer :=
  ⟨flagNativeLength, flagNativeBit⟩

theorem flagNativeTransducer_output_code (c : CircuitCode)
    (hT : ∀ gs ∈ c.clocks, ∀ q ∈ gs.filterMap GateCode.tWire, q < c.width) :
    flagNativeTransducer.output (Input.ofList c.bits) = Input.ofList (flagNativeCode c).bits := by
  have hlen : (flagNativeTransducer.output (Input.ofList c.bits)).length =
      (Input.ofList (flagNativeCode c).bits).length := by
    have h := (emitFlagProgram_correct c hT 0 (by positivity)).1
    exact h
  apply Input.eq_of_read hlen
  intro i
  by_cases hi : i < (flagNativeCode c).bits.length
  · have hi' : i < (flagNativeTransducer.output (Input.ofList c.bits)).length := by rw [hlen]; exact hi
    rw [Input.read, dite_eq_left hi']
    change (flagNativeBit.eval (Input.ofList c.bits) i).testBit 0 =
      (Input.ofList (flagNativeCode c).bits).read i
    have hbit : flagNativeBit.eval (Input.ofList c.bits) i =
        ((Input.ofList (flagNativeCode c).bits).read i).toNat :=
      (emitFlagProgram_correct c hT i (hi.trans (flagNativeCode_bits_length_lt c hT))).2 hi
    rw [hbit]
    cases (Input.ofList (flagNativeCode c).bits).read i <;> rfl
  · have hi' : ¬ i < (flagNativeTransducer.output (Input.ofList c.bits)).length := by rw [hlen]; exact hi
    rw [Input.read, dite_eq_right hi']
    simp [Input.read, Input.ofList, hi]

/-- Validation on any accepted native circuit encoding (not only canonical encodings). -/
theorem flagNativeTransducer_read_accepted {bs : List Bool} {src : NumberedProgram}
    (ok : CircuitCode.read bs = some src) :
    CircuitCode.read (flagNativeTransducer.output (Input.ofList bs)).toList =
      some ⟨7 * src.1 + 1, flagNative src.2⟩ := by
  cases hp : CircuitCode.parse bs with
  | none => simp [CircuitCode.read, hp] at ok
  | some c =>
    cases hd : c.decode with
    | none => simp [CircuitCode.read, hp, hd] at ok
    | some p =>
      have heq : (⟨c.width, p⟩ : NumberedProgram) = src := by
        simpa [CircuitCode.read, hp, hd] using ok
      subst src
      rw [CircuitCode.parse_consumes hp,
        flagNativeTransducer_output_code c (tWire_lt_width_of_decode hd),
        Input.toList_ofList, CircuitCode.read_bits, decode_flagNativeCode hd]
      rfl

/-- Main validation theorem: on any encoded `p : Program (Fin n)`,
`flagNativeTransducer` outputs a validated serialization of `flagNative p`. -/
theorem flagNativeTransducer_read {n : ℕ} (p : Program (Fin n)) :
    CircuitCode.read (flagNativeTransducer.output (Input.ofList (CircuitCode.encode p).bits)).toList =
      some ⟨7 * n + 1, flagNative p⟩ :=
  flagNativeTransducer_read_accepted (CircuitCode.read_encode_bits p)

/-- Strict logarithmic workspace bound for `flagNativeTransducer`. -/
theorem flagNativeTransducer_workspace :
    ∃ C, ∀ m, flagNativeTransducer.workspaceBits m ≤ C * Nat.clog 2 (m + 2) :=
  ⟨_, flagNativeTransducer.workspaceBits_le⟩

/-- Polynomial physical width bound directly from the transducer output length degree. -/
theorem flagNativeTransducer_width {t : Input} {w : ℕ} (q : Program (Fin w))
    (h : CircuitCode.read (flagNativeTransducer.output t).toList = some ⟨w, q⟩) :
    w < (t.length + 2) ^ flagNativeTransducer.lengthQuery.outputDegree := by
  obtain ⟨clocks, hbytes, _⟩ := decodedWidthSource flagNativeTransducer t q h
  have hlen : (flagNativeTransducer.output t).length = (⟨w, clocks⟩ : CircuitCode).bits.length :=
    congrArg Input.length hbytes
  have hw_lt : w < (⟨w, clocks⟩ : CircuitCode).bits.length := by
    simp only [CircuitCode.bits, putNat, putList, List.length_append, List.length_replicate,
      List.length_singleton]
    omega
  exact hw_lt.trans (hlen ▸ flagNativeTransducer.lengthQuery.eval_lt t 0)

/-- `flagNativeTransducer` certifies `LogspaceCompiles` for `flagNative`. -/
theorem flagNative_logspaceCompiles :
    LogspaceCompiles (fun p q => q = ⟨7 * p.1 + 1, flagNative p.2⟩) :=
  ⟨flagNativeTransducer, fun _ src ok =>
    ⟨⟨7 * src.1 + 1, flagNative src.2⟩, flagNativeTransducer_read_accepted ok, rfl⟩⟩

/-! ## Helper: `cliffordPartTransducer` for piping into `compileFixedClifford` -/

/-- Strict-logspace transducer mapping `encode p` to `encode (Paper.Restoration.cliffordPart p)`. -/
def cliffordPartTransducer : Transducer :=
  SerializedScan.cliffordTransducer

theorem cliffordPart_length {n : ℕ} (p : Program (Fin n)) :
    (Paper.Restoration.cliffordPart p).length = p.length := by
  simp [Paper.Restoration.cliffordPart]

theorem cliffordPart_isClifford {n : ℕ} (p : Program (Fin n)) :
    Paper.Composition.CliffordProgram (Paper.Restoration.cliffordPart p) := by
  intro l hl g hg
  obtain ⟨l₀, _, rfl⟩ := List.mem_map.mp hl
  have hkeep : FlagEncoding.keep (fun _ => false) g = true :=
    (List.mem_filter.mp hg).2
  cases g <;> simp [FlagEncoding.keep, FlagEncoding.tWire] at hkeep ⊢

theorem cliffordPartTransducer_output {n : ℕ} (p : Program (Fin n)) :
    cliffordPartTransducer.output (Input.ofList (CircuitCode.encode p).bits) =
      Input.ofList (CircuitCode.encode (Paper.Restoration.cliffordPart p)).bits := by
  have hsem : (Manuscript.ofOrdinary p).stages.flatMap Manuscript.Stage.clifford =
      Paper.Restoration.cliffordPart p := by
    rw [Manuscript.ofOrdinary, List.flatMap_map, Paper.Restoration.cliffordPart]
    induction p with
    | nil => rfl
    | cons l ps ih =>
      have h := congrArg (fun rows => FlagEncoding.selected (fun _ => false) l :: rows) ih
      simpa [Manuscript.ordinaryStage] using h
  have hcomp := SerializedScan.clifford_compute_ordinarySource p
  rw [hsem] at hcomp
  exact (Input.ofList_toList _).symm.trans (congrArg Input.ofList hcomp)

theorem cliffordPartTransducer_read {n : ℕ} (p : Program (Fin n)) :
    CircuitCode.read (cliffordPartTransducer.output (Input.ofList (CircuitCode.encode p).bits)).toList =
      some ⟨n, Paper.Restoration.cliffordPart p⟩ := by
  rw [cliffordPartTransducer_output p, Input.toList_ofList, CircuitCode.read_encode_bits]

theorem cliffordPartTransducer_workspace :
    ∃ C, ∀ m, cliffordPartTransducer.workspaceBits m ≤ C * Nat.clog 2 (m + 2) :=
  ⟨_, cliffordPartTransducer.workspaceBits_le⟩

end DepthReduction.Uniform.FlagNativeUniform

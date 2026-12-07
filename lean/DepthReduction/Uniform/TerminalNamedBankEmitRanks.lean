module

public import DepthReduction.Uniform.TerminalNameRank
public import DepthReduction.Uniform.CounterEmission
public import DepthReduction.Uniform.TerminalOriginTape

/-! # A bounded stream of ranked occurrences

A virtual call to the checked rank code uses its own registers and
reads the ordinal from the emission loop. Thus the complete flat
replacement tape can be regenerated bit by bit without retaining it. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalNamedBankEmit

open CircuitCode SerializedScan CounterEmission TerminalNameRank TerminalOriginTape

def rankNames (names : List ℕ) : List ℕ := names.map (names.dedup.idxOf)

def emitReg : Fin 12 ↪ Fin 24 :=
  ⟨Fin.castLE (by decide), fun _ _ h => Fin.ext (congrArg (fun j : Fin 24 => j.val) h)⟩

def rankReg : Fin 12 ↪ Fin 24 :=
  ⟨Fin.natAdd 12, fun _ _ h => Fin.ext (by
    have e := congrArg (fun j : Fin 24 => j.val) h
    simpa using e)⟩

private theorem registers_disjoint (i j : Fin 12) : rankReg i ≠ emitReg j := by
  intro h
  have e := congrArg (fun h : Fin 24 => h.val) h
  change 12+i.val = j.val at e
  have h' := j.isLt
  omega

/-- Register 11 of the emission block is the current raw ordinal. -/
def readRank : Code 24 :=
  .seq (.set (rankReg 1) (.const 0))
    (.seq (redirectCode rankReg (emitReg 11) rankCode) (.set (emitReg 10) (.reg (rankReg 0))))

def emitRank : Code 24 :=
  .seq readRank (.seq (liftCode emitReg emitUnary) (bump (emitReg 11)))

private theorem readRank_run {cap : ℕ} (names : List ℕ) (i : Fin names.length)
    (pos : ℕ) (hc : 1 < cap) (fits : (nameTape names).length < cap)
    (len : names.length < cap) (s : Fin 24 → Fin cap) (idx : (s (emitReg 11)).val = i.val) :
    let u := readRank.run (by omega : 0 < cap) (nameTape names) pos s
    (u (emitReg 10)).val = names.dedup.idxOf (names.get i) ∧
      ∀ k, k ≠ 10 → u (emitReg k) = s (emitReg k) := by
  let hp : 0 < cap := by omega
  let input := nameTape names
  let t := Function.update s (rankReg 1) ⟨0,hp⟩
  let v := (redirectCode rankReg (emitReg 11) rankCode).run hp input pos t
  have tidx : (t (emitReg 11)).val = i.val := by
    rw [show t (emitReg 11) = s (emitReg 11) from Function.update_of_ne
      (registers_disjoint 1 11).symm .., idx]
  obtain ⟨same, frame⟩ := redirectCode_run rankReg (emitReg 11) (fun j => registers_disjoint j 11)
    rankCode hp input pos t
  have valEq := congrArg Fin.val (congrFun same 0)
  change (v (rankReg 0)).val =
    ((rankCode.run hp input (t (emitReg 11)).val (t ∘ rankReg)) 0).val at valEq
  have val : (v (rankReg 0)).val = names.dedup.idxOf (names.get i) := by
    rw [valEq, tidx]
    exact rankCode_run names i hc (t ∘ rankReg) fits len (by simp [t, Function.comp_apply])
  change (Function.update v (emitReg 10) (v (rankReg 0)) (emitReg 10)).val = _ ∧
    ∀ k, k ≠ 10 → Function.update v (emitReg 10) (v (rankReg 0)) (emitReg k) = s (emitReg k)
  refine ⟨by rwa [Function.update_self], ?_⟩
  intro k hk
  exact (Function.update_of_ne (emitReg.injective.ne hk) ..).trans
    ((frame _ (fun i => registers_disjoint i k)).trans (Function.update_of_ne (registers_disjoint 1 k).symm ..))

private theorem advance_emit_index {cap : ℕ} (input : Input) (pos : ℕ) (hc : 1 < cap)
    (s : Fin 24 → Fin cap) (room : (s (emitReg 11)).val + 1 < cap) :
    (bump (emitReg 11)).run (by omega : 0 < cap) input pos s =
      Function.update s (emitReg 11) ⟨(s (emitReg 11)).val+1, room⟩ := by
  simp [bump, Code.run, Expr.eval, Arith.eval, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt room]

private theorem emitRank_run {cap : ℕ} (names : List ℕ) (i : Fin names.length)
    (pos : ℕ) (hc : 1 < cap) (fits : (nameTape names).length < cap)
    (len : names.length < cap) (posFit : pos < cap) (s : Fin 24 → Fin cap)
    (idx : (s (emitReg 11)).val = i.val) (out : List Bool)
    (captured : Captured out pos (s ∘ emitReg))
    (room : out.length + (putNat (names.dedup.idxOf (names.get i))).length < cap) :
    let t := emitRank.run (by omega : 0 < cap) (nameTape names) pos s
    Captured (out ++ putNat (names.dedup.idxOf (names.get i))) pos (t ∘ emitReg) ∧
      (t (emitReg 11)).val = i.val+1 := by
  let hp : 0 < cap := by omega
  let input := nameTape names
  let u := readRank.run hp input pos s
  let v := (liftCode emitReg emitUnary).run hp input pos u
  obtain ⟨uval, uf⟩ := readRank_run names i pos hc fits len s idx
  have ucap : Captured out pos (u ∘ emitReg) := by
    obtain ⟨hl, hb⟩ := captured
    change (u (emitReg 5)).val = out.length ∧ _
    refine ⟨?_, ?_⟩
    · rw [show u (emitReg 5) = s (emitReg 5) from uf _ (by decide)]
      exact hl
    · intro h
      change (u (emitReg 7)).val = _
      rw [show u (emitReg 7) = s (emitReg 7) from uf _ (by decide)]
      exact hb h
  have uidx : (u (emitReg 11)).val = i.val := by
    rw [show u (emitReg 11) = s (emitReg 11) from uf _ (by decide), idx]
  have room' : out.length + (putNat ((u ∘ emitReg) 10).val).length < cap := by
    change out.length + (putNat (u (emitReg 10)).val).length < cap
    rwa [show (u (emitReg 10)).val = _ from uval]
  obtain ⟨capOut, frame⟩ := emitUnary_correct input pos hc posFit (u ∘ emitReg) out ucap room'
  have lift : v ∘ emitReg = emitUnary.run hp input pos (u ∘ emitReg) :=
    liftCode_run emitReg emitUnary hp input pos u
  have vcap : Captured (out ++ putNat (names.dedup.idxOf (names.get i))) pos (v ∘ emitReg) := by
    rw [lift]
    change Captured (out ++ putNat (u (emitReg 10)).val) pos _ at capOut
    rwa [show (u (emitReg 10)).val = _ from uval] at capOut
  have vidx : (v (emitReg 11)).val = i.val := by
    have h := congrFun lift 11
    change v (emitReg 11) = _ at h
    rw [h, frame 11 (by decide) (by decide)]
    exact uidx
  have next : (v (emitReg 11)).val + 1 < cap := by
    rw [vidx]
    exact (Nat.succ_le_of_lt i.isLt).trans_lt len
  change let t := (bump (emitReg 11)).run hp input pos v
    Captured _ pos (t ∘ emitReg) ∧ (t (emitReg 11)).val = _
  rw [advance_emit_index input pos hc v next]
  constructor
  · obtain ⟨vl, vb⟩ := vcap
    refine ⟨?_, fun h => ?_⟩
    · change (Function.update v (emitReg 11) _ (emitReg 5)).val = _
      rw [Function.update_of_ne (emitReg.injective.ne (by decide : (5 : Fin 12) ≠ 11))]
      exact vl
    · change (Function.update v (emitReg 11) _ (emitReg 7)).val = _
      rw [Function.update_of_ne (emitReg.injective.ne (by decide : (7 : Fin 12) ≠ 11))]
      exact vb h
  · rw [Function.update_self]
    exact congrArg (· + 1) vidx

private theorem emitRanks_run {cap : ℕ} (names : List ℕ) (pos : ℕ) (hc : 1 < cap)
    (fits : (nameTape names).length < cap) (len : names.length < cap) (posFit : pos < cap)
    (s : Fin 24 → Fin cap) (pre rows : List ℕ) (shape : names = pre ++ rows) (out : List Bool)
    (idx : (s (emitReg 11)).val = pre.length) (captured : Captured out pos (s ∘ emitReg))
    (room : out.length + (rows.flatMap (putNat ∘ names.dedup.idxOf)).length < cap) :
    let t := (emitRank.run (by omega : 0 < cap) (nameTape names) pos)^[rows.length] s
    Captured (out ++ rows.flatMap (putNat ∘ names.dedup.idxOf)) pos (t ∘ emitReg) := by
  induction rows generalizing pre s out with
  | nil => simpa only [List.length_nil, Function.iterate_zero_apply, List.flatMap_nil, List.append_nil] using captured
  | cons a rows ih =>
    let u := emitRank.run (by omega : 0 < cap) (nameTape names) pos s
    have hi : pre.length < names.length := by rw [shape]; simp
    let i : Fin names.length := ⟨pre.length, hi⟩
    have entry : names.get i = a := by
      change names[pre.length]'hi = a
      have h := List.getElem_of_eq shape hi
      rw [h, List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
    simp only [List.flatMap_cons, List.length_append] at room
    have stepRoom : out.length + (putNat (names.dedup.idxOf (names.get i))).length < cap := by
      rw [entry]
      change out.length + ((putNat ∘ names.dedup.idxOf) a).length < cap
      omega
    obtain ⟨uc, ui⟩ := emitRank_run names i pos hc fits len posFit s idx out captured stepRoom
    change Captured (out ++ putNat (names.dedup.idxOf (names.get i))) pos (u ∘ emitReg) at uc
    rw [entry] at uc
    have eq : names = (pre ++ [a]) ++ rows := by simpa only [List.append_assoc, List.singleton_append] using shape
    have tail := ih u (pre ++ [a]) eq (out ++ putNat (names.dedup.idxOf a))
      (by simpa only [i, List.length_append, List.length_singleton] using ui) uc
      (by
        simp only [List.length_append]
        change out.length + ((putNat (names.dedup.idxOf a)).length +
          (rows.flatMap (putNat ∘ names.dedup.idxOf)).length) < cap at room
        omega)
    simp only [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons]
    change Captured _ pos (((emitRank.run (by omega : 0 < cap) (nameTape names) pos)^[rows.length] u) ∘ emitReg)
    simpa only [List.append_assoc, Function.comp_apply] using tail

/-- Emit the original number of fields, followed by the rank of each. -/
def rankTapeCode : Code 24 :=
  .seq (unary (emitReg 0) (emitReg 1))
    (.seq (.set (emitReg 10) (.reg (emitReg 1)))
      (.seq (liftCode emitReg emitUnary) (.repeat (.reg (emitReg 1)) emitRank)))

def rankTapeSerializer : Transducer where
  lengthQuery := .counter ⟨23, 2, .seq rankTapeCode (.set 0 (.reg (emitReg 5)))⟩
  bitQuery := .counter ⟨23, 2, .seq rankTapeCode (.set 0 (.reg (emitReg 7)))⟩

private theorem rankTapeCode_run {cap : ℕ} (names : List ℕ) (pos : ℕ)
    (hc : 1 < cap) (fits : (nameTape names).length < cap) (len : names.length < cap)
    (posFit : pos < cap) (room : (nameTape (rankNames names)).length < cap) :
    let hp : 0 < cap := by omega
    let s : Fin 24 → Fin cap := fun _ => ⟨0,hp⟩
    Captured (putList putNat (rankNames names)) pos
      ((rankTapeCode.run hp (nameTape names) pos s) ∘ emitReg) := by
  let hp : 0 < cap := by omega
  let input := nameTape names
  let s : Fin 24 → Fin cap := fun _ => ⟨0,hp⟩
  let hdr := putNat names.length
  let f := putNat ∘ names.dedup.idxOf
  have tape : input = Input.ofList ([] ++ putNat names.length ++ names.flatMap putNat) := rfl
  let u := (unary (emitReg 0) (emitReg 1)).run hp input pos s
  obtain ⟨_, un, uf⟩ := unary_correct input pos hc s (emitReg 0) (emitReg 1)
    (emitReg.injective.ne (by decide : (0 : Fin 12) ≠ 1)) [] (names.flatMap putNat) names.length tape fits rfl
  let v := Function.update u (emitReg 10) (u (emitReg 1))
  have vcap : Captured [] pos (v ∘ emitReg) := by
    have h₅ : v (emitReg 5) = s (emitReg 5) :=
      (Function.update_of_ne (emitReg.injective.ne (by decide : (5 : Fin 12) ≠ 10)) ..).trans
        (uf _ (emitReg.injective.ne (by decide : (5 : Fin 12) ≠ 0)) (emitReg.injective.ne (by decide : (5 : Fin 12) ≠ 1)))
    simp [Captured, Function.comp_apply, h₅, s]
  have vh : (v (emitReg 10)).val = names.length := by
    rw [show v (emitReg 10) = u (emitReg 1) from Function.update_self ..]
    exact un
  have vi : (v (emitReg 11)).val = 0 := by
    rw [show v (emitReg 11) = u (emitReg 11) from Function.update_of_ne
      (emitReg.injective.ne (by decide : (11 : Fin 12) ≠ 10)) ..,
      show u (emitReg 11) = s (emitReg 11) from uf _
        (emitReg.injective.ne (by decide : (11 : Fin 12) ≠ 0))
        (emitReg.injective.ne (by decide : (11 : Fin 12) ≠ 1))]
  have vn : (v (emitReg 1)).val = names.length := by
    rw [show v (emitReg 1) = u (emitReg 1) from Function.update_of_ne
      (emitReg.injective.ne (by decide : (1 : Fin 12) ≠ 10)) ..]
    exact un
  have hlen : hdr.length + (names.flatMap f).length < cap := by
    simpa only [nameTape, putList, Input.ofList, List.length_append, rankNames, List.length_map,
      List.flatMap_map, Function.comp_def, hdr, f] using room
  have headerRoom : ([] : List Bool).length + (putNat ((v ∘ emitReg) 10).val).length < cap := by
    simp only [List.length_nil, Nat.zero_add, Function.comp_apply, vh]
    change hdr.length < cap
    omega
  let w := (liftCode emitReg emitUnary).run hp input pos v
  obtain ⟨capOut, frame⟩ := emitUnary_correct input pos hc posFit (v ∘ emitReg) [] vcap headerRoom
  have lift : w ∘ emitReg = emitUnary.run hp input pos (v ∘ emitReg) :=
    liftCode_run emitReg emitUnary hp input pos v
  have wcap : Captured hdr pos (w ∘ emitReg) := by
    rw [lift]
    change Captured ([] ++ putNat (v (emitReg 10)).val) pos _ at capOut
    rwa [vh, List.nil_append] at capOut
  have wi : (w (emitReg 11)).val = 0 := by
    have h := congrFun lift 11
    change w (emitReg 11) = _ at h
    rw [h, frame 11 (by decide) (by decide)]
    exact vi
  have wn : (w (emitReg 1)).val = names.length := by
    have h := congrFun lift 1
    change w (emitReg 1) = _ at h
    rw [h, frame 1 (by decide) (by decide)]
    exact vn
  have emitted := emitRanks_run names pos hc fits len posFit w [] names rfl hdr wi wcap hlen
  change Captured (putList putNat (rankNames names)) pos
    ((((emitRank.run hp input pos)^[(w (emitReg 1)).val] w)) ∘ emitReg)
  rw [wn]
  simpa only [putList, rankNames, List.length_map, List.flatMap_map, Function.comp_def, hdr] using emitted

private theorem rankTape_length_bound (names : List ℕ) :
    (nameTape (rankNames names)).length ≤ (names.length+1)^2 := by
  have le (a : ℕ) : names.dedup.idxOf a ≤ names.length :=
    List.idxOf_le_length.trans (List.dedup_sublist names).length_le
  have payload (rows : List ℕ) :
      (rows.flatMap (putNat ∘ names.dedup.idxOf)).length ≤ rows.length * (names.length+1) := by
    induction rows with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, Function.comp_apply, List.length_append, List.length_cons, putNat,
        List.length_replicate, List.length_nil, Nat.add_mul, Nat.one_mul]
      have ha := le a
      omega
  have h := payload names
  change (putList putNat (rankNames names)).length ≤ _
  simp only [putList, List.length_append, rankNames, List.length_map, List.flatMap_map]
  have header : (putNat names.length).length = names.length+1 := by simp [putNat]
  rw [header, pow_two, Nat.add_mul, Nat.one_mul]
  change names.length+1 + (names.flatMap (putNat ∘ names.dedup.idxOf)).length ≤ _
  omega

/-- The replacement stream is computed by the fixed rank code and no
intermediate table must be supplied on the input. -/
theorem rankTapeSerializer_run (names : List ℕ) :
    rankTapeSerializer.output (nameTape names) = nameTape (rankNames names) := by
  let input := nameTape names
  let out := nameTape (rankNames names)
  let cap := (input.length+2)^3
  have big : (input.length+2)^2 ≤ cap := Nat.pow_le_pow_right (by omega) (by decide)
  have linear : input.length+2 ≤ cap := Nat.le_self_pow (by decide : 3 ≠ 0) _
  have hc : 1 < cap := by omega
  have hp : 0 < cap := by omega
  have fits : (nameTape names).length < cap := by change input.length < cap; omega
  have lien : names.length ≤ input.length := by simp [input, nameTape, Input.ofList, putList, putNat]
  have room : out.length < cap := (rankTape_length_bound names).trans_lt
    ((Nat.pow_lt_pow_left (by omega : names.length+1 < input.length+2) (by decide : 2 ≠ 0)).trans_le big)
  let s : Fin 24 → Fin cap := fun _ => ⟨0,hp⟩
  have run (p : ℕ) (h : p < cap) :
      Captured (putList putNat (rankNames names)) p ((rankTapeCode.run hp input p s) ∘ emitReg) :=
    rankTapeCode_run names p hc fits (by omega) h room
  have len : (rankTapeSerializer.output input).length = out.length := by
    let v := rankTapeCode.run hp input 0 s
    change (Function.update v 0 (v (emitReg 5)) 0).val = _
    rw [Function.update_self]
    exact (run 0 hp).1
  apply Input.eq_of_read len
  intro p
  by_cases here : p < out.length
  · have hv : p < (rankTapeSerializer.output input).length := by rwa [len]
    have bit := (run p (here.trans room)).2 here
    let v := rankTapeCode.run hp input p s
    simp only [Input.read, dite_eq_left hv]
    change (Function.update v 0 (v (emitReg 7)) 0).val.testBit 0 = out.read p
    rw [Function.update_self]
    change (v (emitReg 7)).val = (out.read p).toNat at bit
    rw [bit]
    cases out.read p <;> rfl
  · have hv : ¬ p < (rankTapeSerializer.output input).length := by rwa [len]
    simp only [Input.read, dite_eq_right hv, dite_eq_right here]

theorem rankTapeSerializer_workspace :
    ∃ C : ℕ, ∀ size, rankTapeSerializer.workspaceBits size ≤ C * Nat.clog 2 (size+2) :=
  ⟨_, rankTapeSerializer.workspaceBits_le⟩

end DepthReduction.Uniform.TerminalNamedBankEmit

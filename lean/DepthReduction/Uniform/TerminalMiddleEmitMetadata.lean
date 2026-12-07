module

public import DepthReduction.Uniform.TerminalMiddleEmitClocks

/-! # Raw-bank metadata for the native middle

The scan adds bounded local widths and takes the maximum local depth.
The two unary input headers provide the logical width and term count.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMiddleEmit

open CircuitCode CounterEmission SerializedScan TerminalOrigins TerminalMiddle
  TerminalMiddleBank TerminalOriginTape

theorem middleBankCode_width (bank : List (List ℕ)) :
    (middleBankCode bank).width = wireOffset bank := by
  induction bank with
  | nil => rfl
  | cons term bank ih =>
    simp only [middleBankCode_cons, parallelCode, wireOffset_cons, ← ih]
    rfl

private theorem middleDepth_cons (t : List ℕ) (ts : List (List ℕ)) :
    (middleBankCode (t::ts)).clocks.length =
      max (monomialCode t).clocks.length (middleBankCode ts).clocks.length := by
  simp [middleBankCode_cons, parallelCode, parallelRows_length]

def localMetadata : Code 12 :=
  codeAt (.reg 1) (List.ofFn fun d : Fin 13 =>
    let code := monomialCode (List.replicate d.val ())
    .seq (.set 6 (.arith .add (.reg 6) (.const code.width)))
      (.branch (.arith .less (.reg 9) (.const code.clocks.length))
        (.set 9 (.const code.clocks.length)) .skip))

private theorem localMetadata_run {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 49 < cap)
    (s : Fin 12 → Fin cap) (term : List ℕ) (degree : term.length ≤ 12)
    (arity : (s 1).val = term.length) (room : (s 6).val + blockWidth term < cap) :
    localMetadata.run (by omega : 0 < cap) input pos s =
      Function.update (Function.update s 6 ⟨(s 6).val + blockWidth term, room⟩) 9
        ⟨max (s 9).val (monomialCode term).clocks.length,
          max_lt_iff.mpr ⟨(s 9).isLt, ((monomialCode_bounds term degree).2.1).trans_lt hcap⟩⟩ := by
  unfold localMetadata
  rw [codeAt_ofFn_run input pos (by omega) s 1 _ ⟨term.length, by omega⟩ arity]
  let d := (monomialCode term).clocks.length
  have same := monomialCode_arity term
  have width : (monomialCode term).width = blockWidth term := rfl
  have wFit : blockWidth term < cap := by omega
  have dFit : d < cap := ((monomialCode_bounds term degree).2.1).trans_lt hcap
  simp only [← same, Code.run, Expr.eval, Arith.eval, width, Nat.mod_eq_of_lt wFit,
    Nat.mod_eq_of_lt room, Function.update_of_ne (by decide : (9 : Fin 12) ≠ 6)]
  change (monomialCode term).clocks.length < cap at dFit
  simp only [Nat.mod_eq_of_lt dFit]
  change (if (if (s 9).val < d then 1 else 0) % cap = 0 then _ else _) = _
  by_cases le : (s 9).val < d
  · simp [le, Nat.mod_eq_of_lt (by omega : 1 < cap)]
    congr 1
    exact Fin.ext (Nat.max_eq_right le.le).symm
  · simp [le]
    exact Fin.ext (Nat.max_eq_left (Nat.le_of_not_gt le)).symm

def scanMetadataStep : Code 12 := .seq (natFields 0 1 11) localMetadata

private theorem scanMetadataStep_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 49 < cap)
    (s : Fin 12 → Fin cap) (term : List ℕ) (degree : term.length ≤ 12) (pre post : List Bool)
    (tape : input = Input.ofList (pre ++ putTerm term ++ post))
    (fit : input.length < cap) (cursor : (s 0).val = pre.length)
    (room : (s 6).val + blockWidth term < cap) :
    let t := scanMetadataStep.run (by omega : 0 < cap) input pos s
    (t 0).val = pre.length + (putTerm term).length ∧
      (t 6).val = (s 6).val + blockWidth term ∧
      (t 9).val = max (s 9).val (monomialCode term).clocks.length ∧
      ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 6 → k ≠ 9 → k ≠ 11 → t k = s k := by
  let u := (natFields (0 : Fin 12) 1 11).run (by omega : 0 < cap) input pos s
  obtain ⟨uCursor, arity, frame⟩ := natFields_correct input pos (by omega) s 0 1 11
    (by decide) (by decide) (by decide) pre post term tape fit cursor
  have w : u 6 = s 6 := frame 6 (by decide) (by decide) (by decide)
  have d : u 9 = s 9 := frame 9 (by decide) (by decide) (by decide)
  have run : scanMetadataStep.run (by omega : 0 < cap) input pos s =
      localMetadata.run (by omega : 0 < cap) input pos u := rfl
  simp only [run, localMetadata_run input pos hcap u term degree arity (by simpa only [w] using room)]
  exact ⟨by simpa [u, putTerm, Function.update_of_ne (by decide : (0 : Fin 12) ≠ 6),
      Function.update_of_ne (by decide : (0 : Fin 12) ≠ 9)] using uCursor,
    by simp [w],
    by simp [d],
    fun k h₀ h₁ h₆ h₉ h₁₁ => (Function.update_of_ne h₉ ..).trans
      ((Function.update_of_ne h₆ ..).trans (frame k h₀ h₁ h₁₁))⟩

def scanMetadata : Code 12 := .repeat (.reg 3) scanMetadataStep

private theorem scanMetadata_iterate {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 49 < cap)
    (s : Fin 12 → Fin cap) (bank : List (List ℕ))
    (degree : ∀ term ∈ bank, term.length ≤ 12) (pre post : List Bool)
    (tape : input = Input.ofList (pre ++ bank.flatMap putTerm ++ post))
    (fit : input.length < cap) (cursor : (s 0).val = pre.length)
    (room : (s 6).val + wireOffset bank < cap) :
    let t := (scanMetadataStep.run (by omega : 0 < cap) input pos)^[bank.length] s
    (t 0).val = pre.length + (bank.flatMap putTerm).length ∧
      (t 6).val = (s 6).val + wireOffset bank ∧
      (t 9).val = max (s 9).val (middleBankCode bank).clocks.length ∧
      ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 6 → k ≠ 9 → k ≠ 11 → t k = s k := by
  induction bank generalizing s pre with
  | nil => change _ ∧ _ ∧ (s 9).val = max (s 9).val 0 ∧ _; simp [cursor, wireOffset]
  | cons term bank ih =>
    let u := scanMetadataStep.run (by omega : 0 < cap) input pos s
    rw [wireOffset_cons] at room
    have head : input = Input.ofList (pre ++ putTerm term ++ (bank.flatMap putTerm ++ post)) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    obtain ⟨uCursor, uWidth, uDepth, uFrame⟩ := scanMetadataStep_correct input pos hcap s term
      (degree term (by simp)) pre (bank.flatMap putTerm ++ post) head fit cursor (by omega)
    have uWidth' : (u 6).val = (s 6).val + blockWidth term := uWidth
    have uDepth' : (u 9).val = max (s 9).val (monomialCode term).clocks.length := uDepth
    have tail : input = Input.ofList ((pre ++ putTerm term) ++ bank.flatMap putTerm ++ post) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    obtain ⟨vCursor, vWidth, vDepth, vFrame⟩ := ih u (fun t mem => degree t (by simp [mem]))
      (pre ++ putTerm term) tail (by simpa only [List.length_append] using uCursor)
      (by rw [uWidth']; omega)
    simp only [List.length_cons, Function.iterate_succ_apply]
    exact ⟨by simpa [List.flatMap_cons, Nat.add_assoc] using vCursor,
      by simpa [uWidth', Nat.add_assoc] using vWidth,
      by simpa [uDepth', middleDepth_cons, max_assoc] using vDepth,
      fun k h₀ h₁ h₆ h₉ h₁₁ => (vFrame k h₀ h₁ h₆ h₉ h₁₁).trans (uFrame k h₀ h₁ h₆ h₉ h₁₁)⟩

theorem scanMetadata_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 49 < cap)
    (s : Fin 12 → Fin cap) (bank : List (List ℕ))
    (degree : ∀ term ∈ bank, term.length ≤ 12) (count : (s 3).val = bank.length)
    (pre post : List Bool) (tape : input = Input.ofList (pre ++ bank.flatMap putTerm ++ post))
    (fit : input.length < cap) (cursor : (s 0).val = pre.length)
    (room : (s 6).val + wireOffset bank < cap) :
    let t := scanMetadata.run (by omega : 0 < cap) input pos s
    (t 0).val = pre.length + (bank.flatMap putTerm).length ∧
      (t 6).val = (s 6).val + wireOffset bank ∧
      (t 9).val = max (s 9).val (middleBankCode bank).clocks.length ∧
      ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 6 → k ≠ 9 → k ≠ 11 → t k = s k := by
  simpa only [scanMetadata, Code.run, Expr.eval, count] using scanMetadata_iterate
    input pos hcap s bank degree pre post tape fit cursor room

/-- Logical width in register 4, term count in 3, and term cursor in 8.
Registers 6 and 1 return the exact private width and depth. -/
def readBankMetadata : Code 12 :=
  .seq (.set 0 (.const 0))
    (.seq (unary 0 4) (.seq (unary 0 3) (.seq (.set 8 (.reg 0))
      (.seq (.set 6 (.const 0)) (.seq (.set 9 (.const 0)) (.seq scanMetadata (.set 1 (.reg 9))))))))

theorem readBankMetadata_correct {cap : ℕ} (n : ℕ) (bank : List (List ℕ)) (pos : ℕ)
    (hcap : 49 < cap) (s : Fin 12 → Fin cap) (degree : ∀ term ∈ bank, term.length ≤ 12)
    (fit : (rawTape n bank).length < cap) (room : wireOffset bank < cap) :
    let t := readBankMetadata.run (by omega : 0 < cap) (rawTape n bank) pos s
    (t 4).val = n ∧ (t 3).val = bank.length ∧
      (t 8).val = (putNat n ++ putNat bank.length).length ∧
      (t 6).val = wireOffset bank ∧ (t 1).val = (middleBankCode bank).clocks.length ∧
      t 2 = s 2 ∧ t 5 = s 5 ∧ t 7 = s 7 := by
  let ok : 0 < cap := by omega
  let input := rawTape n bank
  let a := Function.update s 0 ⟨0, ok⟩
  let b := (unary (0 : Fin 12) 4).run ok input pos a
  let c := (unary (0 : Fin 12) 3).run ok input pos b
  let u := Function.update (Function.update (Function.update c 8 (c 0)) 6 ⟨0, ok⟩) 9 ⟨0, ok⟩
  let v := scanMetadata.run ok input pos u
  have head : input = Input.ofList ([] ++ putNat n ++ putList putTerm bank) := rfl
  obtain ⟨bCursor, bn, bFrame⟩ := unary_correct input pos (by omega) a 0 4 (by decide)
    [] (putList putTerm bank) n head fit (by simp [a])
  have tail : input = Input.ofList (putNat n ++ putNat bank.length ++ bank.flatMap putTerm) := by
    simp [input, rawTape, putList, List.append_assoc]
  obtain ⟨cCursor, cc, cFrame⟩ := unary_correct input pos (by omega) b 0 3 (by decide)
    (putNat n) (bank.flatMap putTerm) bank.length tail fit (by simpa only [List.length_nil, Nat.zero_add] using bCursor)
  have uKeep (k : Fin 12) (h₆ : k ≠ 6) (h₈ : k ≠ 8) (h₉ : k ≠ 9) : u k = c k :=
    (Function.update_of_ne h₉ ..).trans ((Function.update_of_ne h₆ ..).trans (Function.update_of_ne h₈ ..))
  have u₀ : (u 0).val = (putNat n ++ putNat bank.length).length := by
    simpa only [uKeep 0 (by decide) (by decide) (by decide), List.length_append] using cCursor
  have u₃ : (u 3).val = bank.length := by
    simpa only [uKeep 3 (by decide) (by decide) (by decide)] using cc
  have u₄ : (u 4).val = n := by
    rw [uKeep 4 (by decide) (by decide) (by decide), show c 4 = b 4 from cFrame 4 (by decide) (by decide)]
    exact bn
  have u₆ : (u 6).val = 0 := by simp [u]
  have u₈ : (u 8).val = (putNat n ++ putNat bank.length).length := by
    simpa [u, Function.update_of_ne (by decide : (8 : Fin 12) ≠ 6),
      Function.update_of_ne (by decide : (8 : Fin 12) ≠ 9)] using cCursor
  have u₉ : (u 9).val = 0 := by simp [u]
  have uFrame (k : Fin 12) (h₀ : k ≠ 0) (h₃ : k ≠ 3) (h₄ : k ≠ 4) (h₆ : k ≠ 6)
      (h₈ : k ≠ 8) (h₉ : k ≠ 9) : u k = s k :=
    (uKeep k h₆ h₈ h₉).trans ((cFrame k h₀ h₃).trans
      ((bFrame k h₀ h₄).trans (Function.update_of_ne h₀ ..)))
  obtain ⟨_, vWidth, vDepth, vFrame⟩ := scanMetadata_correct input pos hcap u bank degree u₃
    (putNat n ++ putNat bank.length) [] (by simpa using tail) fit u₀ (by simpa only [u₆, Nat.zero_add])
  have run : readBankMetadata.run ok (rawTape n bank) pos s = Function.update v 1 (v 9) := by
    simp [readBankMetadata, Code.run, Expr.eval, input, a, b, c, u, v]
  simp only [run]
  have keep (k : Fin 12) (h₀ : k ≠ 0) (h₁ : k ≠ 1) (h₆ : k ≠ 6) (h₉ : k ≠ 9) (h₁₁ : k ≠ 11) :
      Function.update v 1 (v 9) k = u k := (Function.update_of_ne h₁ ..).trans (vFrame k h₀ h₁ h₆ h₉ h₁₁)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [keep 4 (by decide) (by decide) (by decide) (by decide) (by decide)]
  · rwa [keep 3 (by decide) (by decide) (by decide) (by decide) (by decide)]
  · rwa [keep 8 (by decide) (by decide) (by decide) (by decide) (by decide)]
  · simpa only [Function.update_of_ne (by decide : (6 : Fin 12) ≠ 1), u₆, Nat.zero_add] using vWidth
  · simpa only [Function.update_self, u₉, Nat.zero_max] using vDepth
  · exact (keep 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (uFrame 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact (keep 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (uFrame 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact (keep 7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (uFrame 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

end DepthReduction.Uniform.TerminalMiddleEmit

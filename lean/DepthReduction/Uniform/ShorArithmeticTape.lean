module

public import DepthReduction.Uniform.ShorModulusTape

/-! # Source-driven input tape for the Shor CRT arithmetic

Every candidate from zero to the bank bound has one fixed-width
factor row. Odd-prime rows hold their maximal prime power. All
other rows hold the multiplicative identity. The source modulus
follows the factor matrix.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorArithmeticTape

open CircuitCode ShorCRTBankQuery ShorCRTBankRank ShorPowerTape ShorUniform
open DepthReduction.Exact.ShorModExp DepthReduction.Exact.CatalyticQFT

/-- Run a fixed expression at a position computed from the actual position. -/
def redirectExpr (key : Expr r) : Expr r → Expr r
  | .position => key
  | .bit e => .bit (redirectExpr key e)
  | .arith op a b => .arith op (redirectExpr key a) (redirectExpr key b)
  | e => e

private theorem redirectExpr_eval (key e : Expr r) {cap : ℕ} (h : 0 < cap)
    (t : Input) (outer inner : ℕ) (s : Fin r → Fin cap)
    (hk : (key.eval h t outer s).val = inner % cap) :
    (redirectExpr key e).eval h t outer s = e.eval h t inner s := by
  induction e with
  | position => exact Fin.ext hk
  | bit e ih => simp only [redirectExpr, Expr.eval, ih]
  | arith op a b ia ib => simp only [redirectExpr, Expr.eval, ia, ib]
  | const | reg | length => rfl

def redirectCode (key : Expr r) : Code r → Code r
  | .skip => .skip
  | .set i e => .set i (redirectExpr key e)
  | .seq a b => .seq (redirectCode key a) (redirectCode key b)
  | .branch e a b => .branch (redirectExpr key e) (redirectCode key a) (redirectCode key b)
  | .repeat e b => .repeat (redirectExpr key e) (redirectCode key b)

theorem redirectCode_run (key : Expr r) (c : Code r) {cap : ℕ} (h : 0 < cap)
    (t : Input) (outer inner : ℕ) (s : Fin r → Fin cap)
    (hk : ∀ u, (key.eval h t outer u).val = inner % cap) :
    (redirectCode key c).run h t outer s = c.run h t inner s := by
  induction c generalizing s with
  | skip => rfl
  | set i e => simp only [redirectCode, Code.run, redirectExpr_eval key e h t outer inner s (hk s)]
  | seq a b ia ib => simp only [redirectCode, Code.run, ia, ib]
  | branch e a b ia ib =>
    simp only [redirectCode, Code.run, redirectExpr_eval key e h t outer inner s (hk s), ia, ib]
  | «repeat» e b ih =>
    simp only [redirectCode, Code.run, redirectExpr_eval key e h t outer inner s (hk s)]
    rw [show (redirectCode key b).run h t outer = b.run h t inner from funext ih]

/-- The identity row occupies every candidate that is not in the bank. -/
def candidateFactor (K p : ℕ) : ℕ :=
  if p ∈ oddPrimes K then p^(p.log K) else 1

def candidateBits (K : ℕ) (i : Fin (K+1) × Fin (K+1)) : Bool :=
  (candidateFactor K i.1.val).testBit i.2.val

def candidateStride : Expr 2 := .arith .add .length (.const 1)

def candidateRow : Expr 2 := .arith .div .position candidateStride

def candidateColumn : Expr 2 := .arith .mod .position candidateStride

def oddPrimeCode : Code 2 :=
  .branch (.arith .sub .position (.const 2)) primeScan (.set 0 (.const 0))

def candidateRead : Code 2 :=
  .seq (redirectCode candidateRow oddPrimeCode)
    (.branch (.reg 0) (redirectCode candidateRow powerScan) (.set 0 (.const 1)))

def shiftOnce : Code 2 := .set 0 (.arith .div (.reg 0) (.const 2))

def candidateMatrix : Transducer :=
  ⟨.counter ⟨1, 1, .set 0 (.arith .mul candidateStride candidateStride)⟩,
   .counter ⟨1, 1, .seq candidateRead (.repeat candidateColumn shiftOnce)⟩⟩

private theorem powerScan_reset {cap : ℕ} (h : 0 < cap) (t : Input) (p : ℕ)
    (s u : Fin 2 → Fin cap) : powerScan.run h t p s = powerScan.run h t p u := by
  have reset (v : Fin 2 → Fin cap) : Code.run h t p
      ((.set 0 (.const 1) : Code 2).seq (.set 1 (.const 0))) v =
      (fun i => if i = 0 then ⟨1 % cap, Nat.mod_lt _ h⟩ else ⟨0, h⟩) := by
    funext i
    fin_cases i <;> simp [Code.run, Expr.eval, Function.update_of_ne]
  change (Code.run h t p (.repeat .length powerStep))
      (Code.run h t p ((.set 0 (.const 1) : Code 2).seq (.set 1 (.const 0))) s) =
      (Code.run h t p (.repeat .length powerStep))
      (Code.run h t p ((.set 0 (.const 1) : Code 2).seq (.set 1 (.const 0))) u)
  rw [reset s, reset u]

private theorem shiftOnce_iterate {cap : ℕ} (h : 0 < cap) (two : 2 < cap)
    (t : Input) (p k : ℕ) (s : Fin 2 → Fin cap) :
    (((shiftOnce.run h t p)^[k] s) 0).val = (s 0).val >>> k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    let a := (shiftOnce.run h t p)^[k] s
    change (Arith.div.eval (a 0).val (2%cap))%cap = (s 0).val >>> (k+1)
    rw [Nat.mod_eq_of_lt two, Arith.eval, Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt (a 0).isLt)]
    rw [show (a 0).val = _ from ih, Nat.shiftRight_succ]

private theorem candidateBit_eval (t : Input) (p j : Fin (t.length+1)) :
    (candidateMatrix.bitQuery.eval t (p.val*(t.length+1)+j.val)).testBit 0 =
      candidateBits t.length (p,j) := by
  let K := t.length
  let cap := (K+2)^2
  let key := p.val*(K+1)+j.val
  have hi : key < cap := calc
    key < (p.val+1)*(K+1) := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
    _ ≤ (K+1)*(K+1) := Nat.mul_le_mul_right _ p.isLt
    _ < cap := by dsimp [cap]; nlinarith
  have big : K+1 < cap := by dsimp [cap]; nlinarith
  have two : 2 < cap := by dsimp [cap]; nlinarith
  have hp : 0 < cap := by omega
  let z : Fin 2 → Fin cap := fun _ => ⟨0, hp⟩
  have indices (u : Fin 2 → Fin cap) :
      (candidateRow.eval hp t key u).val = p.val ∧ (candidateColumn.eval hp t key u).val = j.val := by
    have row : key/(K+1) = p.val := by
      dsimp [key]
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have col : key%(K+1) = j.val := by
      dsimp [key]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have pow : t.length < cap := by change K < cap; omega
    have stride : t.length+1 < cap := big
    simp only [candidateRow, candidateColumn, candidateStride, Expr.eval, Arith.eval,
      Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt pow, Nat.mod_eq_of_lt (show 1 < cap by omega),
      Nat.mod_eq_of_lt stride]
    change (key/(K+1))%cap = _ ∧ (key%(K+1))%cap = _
    rw [row, col, Nat.mod_eq_of_lt (p.isLt.trans big), Nat.mod_eq_of_lt (j.isLt.trans big)]
    exact ⟨rfl, rfl⟩
  have redirect (u : Fin 2 → Fin cap) :
      (candidateRow.eval hp t key u).val = p.val % cap :=
    (indices u).1.trans (Nat.mod_eq_of_lt (p.isLt.trans big)).symm
  let a := oddPrimeCode.run hp t p.val z
  have flag : (a 0).val = (decide (p.val.Prime ∧ p.val ≠ 2)).toNat :=
    oddPrimeQuery_eval t p.val (by have := p.isLt; omega)
  let b := candidateRead.run hp t key z
  have val : (b 0).val = candidateFactor K p.val := by
    have run : b = (.branch (.reg 0) (redirectCode candidateRow powerScan)
        (.set 0 (.const 1)) : Code 2).run hp t key a := by
      simp only [b, candidateRead, Code.run, redirectCode_run _ _ _ _ _ _ _ redirect, a]
    rw [run]
    change ((if (a 0).val = 0 then Function.update a 0
      (Expr.eval hp t key a (.const 1)) else (redirectCode candidateRow powerScan).run hp t key a) 0).val = _
    rw [flag, redirectCode_run _ _ _ _ _ _ _ redirect]
    have eq : p.val ∈ oddPrimes K ↔ p.val.Prime ∧ p.val ≠ 2 := by
      have hi : p.val ≤ K := by have := p.isLt; omega
      simp [oddPrimes, Finset.mem_erase, Nat.mem_primesLE, hi, and_comm]
    by_cases prime : p.val.Prime ∧ p.val ≠ 2
    · have pp : p.val ∈ oddPrimes K := eq.mpr prime
      have tf : decide (p.val.Prime ∧ p.val ≠ 2) = true := decide_eq_true prime
      simp only [tf, Bool.toNat_true,
        Nat.one_ne_zero, ite_false, candidateFactor, ite_eq_left pp]
      rw [powerScan_reset _ _ _ a z]
      exact maximalPowerQuery_eval t p.val prime.1.two_le (by have := p.isLt; omega)
    · have np : p.val ∉ oddPrimes K := fun h => prime (eq.mp h)
      simp only [show (decide (p.val.Prime ∧ p.val ≠ 2)).toNat = 0 by simp only [prime, decide_false, Bool.toNat_false],
        ite_true, candidateFactor, ite_eq_right np, Function.update_self, Expr.eval,
        Nat.mod_eq_of_lt (show 1 < cap by omega)]
  change (((shiftOnce.run hp t key)^[((candidateColumn.eval hp t key b).val)] b) 0).val.testBit 0 = _
  rw [(indices b).2, shiftOnce_iterate hp two, val]
  simp [candidateBits, K]

private theorem matrixLength_eval (t : Input) :
    candidateMatrix.lengthQuery.eval t 0 = (t.length+1)*(t.length+1) := by
  let c := (t.length+2)^2
  have sq : (t.length+1)*(t.length+1) < c := by dsimp [c]; nlinarith
  have small : t.length+1 < c := by dsimp [c]; nlinarith
  change ((((t.length%c)+(1%c))%c)*(((t.length%c)+(1%c))%c))%c = _
  simp [Nat.mod_eq_of_lt (show t.length < c by omega), Nat.mod_eq_of_lt (show 1 < c by omega),
    Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt sq]

private theorem matrix_output (t : Input) :
    candidateMatrix.output t = Input.ofList
      (List.ofFn (candidateBits t.length ∘ finProdFinEquiv.symm)) := by
  let w := t.length+1
  let bits := List.ofFn (candidateBits t.length ∘ (finProdFinEquiv : (Fin w × Fin w) ≃ Fin (w*w)).symm)
  have len : (candidateMatrix.output t).length = w*w := matrixLength_eval t
  have bitsLen : (Input.ofList bits).length = w*w := List.length_ofFn
  apply Input.eq_of_read (len.trans bitsLen.symm)
  intro i
  by_cases hi : i < w*w
  · let k : Fin (w*w) := ⟨i, hi⟩
    let coord := (finProdFinEquiv : (Fin w × Fin w) ≃ Fin (w*w)).symm k
    let p := coord.1
    let j := coord.2
    have back : finProdFinEquiv (p,j) = k := by
      exact finProdFinEquiv.apply_symm_apply k
    have key : p.val*w+j.val = i := by
      have key := congrArg Fin.val back
      change j.val+w*p.val = i at key
      rwa [Nat.mul_comm, Nat.add_comm] at key
    have hl : i < (candidateMatrix.output t).length := by rwa [len]
    have hr : i < (Input.ofList bits).length := by rwa [bitsLen]
    rw [Input.read, dite_eq_left hl, Input.read, dite_eq_left hr]
    have hs : i < (List.ofFn (candidateBits t.length ∘
        (finProdFinEquiv : (Fin w × Fin w) ≃ Fin (w*w)).symm)).length := hr
    change (candidateMatrix.bitQuery.eval t i).testBit 0 =
      (List.ofFn (candidateBits t.length ∘
        (finProdFinEquiv : (Fin w × Fin w) ≃ Fin (w*w)).symm))[i]'hs
    rw [← show (candidateMatrix.bitQuery.eval t (p.val*w+j.val)).testBit 0 =
      (candidateMatrix.bitQuery.eval t i).testBit 0 by rw [key], candidateBit_eval]
    change candidateBits t.length coord = _
    rw [List.getElem_ofFn]
    rfl
  · have hl : ¬ i < (candidateMatrix.output t).length := by rwa [len]
    have hr : ¬ i < (Input.ofList bits).length := by rwa [bitsLen]
    rw [Input.read, dite_eq_right hl, Input.read, dite_eq_right hr]


/-- Encode the source length plus a fixed offset in unary. -/
def unaryLengthOutput (offset : ℕ) : Transducer :=
  let d : Expr 1 := .arith .add .length (.const offset)
  ⟨.counter ⟨0, 1, .set 0 (.arith .add d (.const 1))⟩,
   .counter ⟨0, 1, .set 0 (.arith .less .position d)⟩⟩

theorem unaryLengthOutput_correct (offset : ℕ) (ho : offset ≤ 1) (t : Input) :
    (unaryLengthOutput offset).output t = Input.ofList (putNat (t.length+offset)) := by
  let n := t.length+offset
  let c := (t.length+2)^2
  have big : t.length+2 < c := by dsimp [c]; nlinarith
  have tl : t.length < c := by omega
  have oc : offset < c := by omega
  have nc : t.length+offset < c := by omega
  have no : t.length+offset+1 < c := by omega
  have one : 1 < c := by omega
  have cLen : (unaryLengthOutput offset |>.output t).length = n+1 := by
    change ((((t.length%c)+(offset%c))%c)+(1%c))%c = _
    rw [Nat.mod_eq_of_lt tl, Nat.mod_eq_of_lt oc, Nat.mod_eq_of_lt nc,
      Nat.mod_eq_of_lt one, Nat.mod_eq_of_lt no]
  have tLen : (Input.ofList (putNat n)).length = n+1 := by simp [Input.ofList, putNat]
  apply Input.eq_of_read (cLen.trans tLen.symm)
  intro i
  by_cases hi : i < n+1
  · have hl : i < ((unaryLengthOutput offset).output t).length := by rwa [cLen]
    have hr : i < (Input.ofList (putNat n)).length := by rwa [tLen]
    rw [Input.read, dite_eq_left hl, Input.read, dite_eq_left hr]
    have hr' : i < (List.replicate n true ++ [false]).length := hr
    change (((Arith.less.eval (i%c) (((t.length%c)+(offset%c))%c))%c).testBit 0) =
      (List.replicate n true ++ [false])[i]'hr'
    rw [Nat.mod_eq_of_lt (show i < c by omega), Nat.mod_eq_of_lt tl,
      Nat.mod_eq_of_lt oc, Nat.mod_eq_of_lt nc, Arith.eval]
    change ((if i < n then 1 else 0)%c).testBit 0 = _
    by_cases h : i < n
    · have inside : i < (List.replicate n true).length := by simpa using h
      rw [ite_eq_left h, Nat.mod_eq_of_lt one, List.getElem_append_left inside, List.getElem_replicate]
      rfl
    · have ie : i = n := by omega
      subst i
      rw [ite_eq_right (Nat.lt_irrefl _), Nat.zero_mod,
        List.getElem_append_right (show (List.replicate n true).length ≤ n by simp)]
      simp
  · have hl : ¬i < ((unaryLengthOutput offset).output t).length := by rwa [cLen]
    have hr : ¬i < (Input.ofList (putNat n)).length := by rwa [tLen]
    rw [Input.read, dite_eq_right hl, Input.read, dite_eq_right hr]

/-- The arithmetic bit interface receives the candidate factor matrix and the
original target modulus, preceded by the modulus word's unary width. -/
def candidateTape (src : Source) : Input :=
  factorTape (candidateBits src.crtBound) (putNat (src.residueWidth+1) ++ src.modulusBits)

def candidateBody : Transducer :=
  ((unaryLengthOutput 1).append (unaryLengthOutput 1)).append candidateMatrix

def modulusTrailer : Transducer :=
  ((unaryLengthOutput 0).comp modulusTransducer).append modulusTransducer

/-- Only the original source tape is read. The bank padding and membership
tests are generated by bounded counter code. -/
def candidateTapeTransducer : Transducer :=
  (candidateBody.comp sourceCRTPadding).append modulusTrailer

theorem candidateTapeTransducer_output (src : Source) :
    candidateTapeTransducer.output src.tape = candidateTape src := by
  rw [candidateTapeTransducer, Transducer.append_output, Transducer.comp_output,
    sourceCRTPadding_output, candidateBody, Transducer.append_output, Transducer.append_output,
    unaryLengthOutput_correct 1 (by decide), matrix_output, modulusTrailer,
    Transducer.append_output, Transducer.comp_output, unaryLengthOutput_correct 0 (by decide),
    modulusTransducer_output]
  have size : (Input.ofList src.modulusBits).length = src.residueWidth+1 := List.length_ofFn
  rw [size]
  simp only [Input.append_ofList, padding, Nat.add_zero, candidateTape, factorTape, List.append_assoc]
  rfl

theorem candidateTapeTransducer_workspace (n : ℕ) :
    candidateTapeTransducer.workspaceBits n ≤
      (candidateTapeTransducer.lengthQuery.workWords*candidateTapeTransducer.lengthQuery.workDegree +
        candidateTapeTransducer.bitQuery.workWords*candidateTapeTransducer.bitQuery.workDegree +
        candidateTapeTransducer.lengthQuery.outputDegree)*Nat.clog 2 (n+2) :=
  candidateTapeTransducer.workspaceBits_le n

theorem candidateFactor_word (K : ℕ) (p : Fin (K+1)) :
    (DepthReduction.Exact.DyadicCatalysis.wordValue (fun j => candidateBits K (p,j))).toNat =
      candidateFactor K p.val := by
  have bound : candidateFactor K p.val < 2^(K+1) := by
    by_cases h : p.val ∈ oddPrimes K
    · have pos : K ≠ 0 := by
        have ⟨a,b⟩ := Nat.mem_primesLE.mp (Finset.mem_erase.mp h).2
        have := b.two_le
        omega
      rw [candidateFactor, ite_eq_left h]
      exact (Nat.pow_log_le_self _ pos).trans_lt ((Nat.lt_succ_self K).trans Nat.lt_two_pow_self)
    · rw [candidateFactor, ite_eq_right h]
      calc
        1 < 2^1 := by decide
        _ ≤ 2^(K+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have bits : DepthReduction.Exact.DyadicCatalysis.wordValue (fun j => candidateBits K (p,j)) =
      BitVec.ofNat (K+1) (candidateFactor K p.val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let b : Fin (K+1) := ⟨j,hj⟩
    have ea := congrFun ((DepthReduction.Exact.DyadicCatalysis.wordEquiv (K+1)).apply_symm_apply
      (fun j => candidateBits K (p,j))) b
    change (DepthReduction.Exact.DyadicCatalysis.wordValue (fun j => candidateBits K (p,j))).getLsbD j = _ at ea
    rw [ea, BitVec.getLsbD_ofNat]
    simp [candidateBits, b, hj]
  rw [bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

private theorem candidateProduct_filter (K : ℕ) (d : ℕ → Prop) [DecidablePred d] :
    (∏ p : Fin (K+1), if d p.val then candidateFactor K p.val else 1) =
      ∏ p ∈ (oddPrimes K).filter d, p^(p.log K) := by
  rw [Fin.prod_univ_eq_prod_range (fun p => if d p then candidateFactor K p else 1) (K+1)]
  have s : (Finset.range (K+1)).filter (fun p => p ∈ oddPrimes K ∧ d p) = (oddPrimes K).filter d := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le
      (Nat.mem_primesLE.mp (Finset.mem_erase.mp h.1).2).1, h⟩⟩
  rw [← s, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro p _
  by_cases h : p ∈ oddPrimes K <;> by_cases hd : d p <;> simp [candidateFactor, h, hd]

/-- The candidate padding rows contribute no factors to the checked product. -/
theorem candidateFullProduct (K : ℕ) :
    (∏ p : Fin (K+1), candidateFactor K p.val) =
      ∏ i : Fin (oddBankSize K), oddBankModulus K i := by
  simpa only [ite_true, Finset.filter_true_of_mem (fun _ _ => trivial)] using
    (candidateProduct_filter K (fun _ => True)).trans
      (by
        rw [Finset.filter_true_of_mem (fun _ _ => trivial)]
        rw [Finset.prod_subtype (oddPrimes K) (fun _ => Iff.rfl)]
        exact Fintype.prod_equiv (Fintype.equivFin (OddBankPrime K)) _ _
          (by intro p; simp [oddBankModulus, oddBankExponent, oddBankPrime]))

/-- Omitting the candidate indexed by the original prime yields the
checked cofactor. No sort-order convention is required by the caller. -/
theorem candidateOmittedProduct (K : ℕ) (i : Fin (oddBankSize K)) :
    (∏ p : Fin (K+1), if p.val = oddBankPrime K i then 1 else candidateFactor K p.val) =
      maskCRTWeight (oddBankModulus K) i := by
  let b := ((Fintype.equivFin (OddBankPrime K)).symm i)
  have pr := (Nat.mem_primesLE.mp (Finset.mem_erase.mp b.property).2)
  let p : Fin (K+1) := ⟨b.val, Nat.lt_succ_of_le pr.1⟩
  let f (j : Fin (K+1)) := candidateFactor K j.val
  let q := oddBankModulus K
  have matchFactor : f p = q i := by
    have member : b.val ∈ oddPrimes K := b.property
    change (if b.val ∈ oddPrimes K then b.val^(b.val.log K) else 1) = _
    rw [ite_eq_left member]
    rfl
  have omitted : (∏ j : Fin (K+1), if j.val = oddBankPrime K i then 1 else f j) =
      ∏ j ∈ Finset.univ.erase p, f j := by
    have erase : Finset.univ.erase p = Finset.univ.filter (fun j => j.val ≠ p.val) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      rw [ne_eq, ne_eq, Fin.ext_iff]
    rw [erase, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro j _
    change (if j.val = p.val then 1 else f j) = _
    by_cases h : j.val = p.val <;> simp [h]
  change (∏ j : Fin (K+1), if j.val = oddBankPrime K i then 1 else f j) =
    ∏ j ∈ Finset.univ.erase i, q j
  rw [omitted]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < q i from Nat.pow_pos pr.2.pos)
  rw [← matchFactor, Finset.prod_erase_mul _ _ (Finset.mem_univ p), matchFactor,
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  exact candidateFullProduct K

end DepthReduction.Uniform.ShorArithmeticTape

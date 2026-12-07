module

public import DepthReduction.Uniform.ShorWideSource

/-! # Source-driven correction lookup tape

The odd bank count determines the row count by bounded doubling.
The tape consists of the exact three unary fields and the
row-major matrix used by the existing correction lookup query.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorWideCorrectionTape

open CircuitCode SerializedScan
open ShorUniform ShorArithmeticTape ShorWideArithmetic ShorWideBatch ShorTableOutput
open DepthReduction.Exact.ShorModExp

def rowDoubling : Code 1 :=
  .branch (.arith .less (.reg 0) (.arith .add .length (.const 1)))
    (.set 0 (.arith .mul (.reg 0) (.const 2))) .skip

def rowCountPower : Query :=
  .counter ⟨0, 2, .seq (.set 0 (.const 1)) (.seq (.repeat .length rowDoubling)
    (.set 0 (.arith .mul (.reg 0) (.const 2))))⟩

private theorem twoClog_bound (s : ℕ) : 2^(Nat.clog 2 (s+1)) ≤ 2*(s+1) := by
  by_cases zero : s = 0
  · simp [zero]
  · have gt : 1 < s+1 := by omega
    have positive := Nat.clog_pos (by decide : 1 < (2 : ℕ)) gt
    have lt := Nat.pow_pred_clog_lt_self 2 gt
    change 2^(Nat.clog 2 (s+1)-1) < s+1 at lt
    rw [show Nat.clog 2 (s+1) = Nat.clog 2 (s+1)-1+1 by omega, pow_succ]
    omega

theorem rowCountPower_eval (t : Input) :
    rowCountPower.eval t 0 = 2^(Nat.clog 2 (t.length+1)+1) := by
  let s := t.length
  let cap := (s+2)^3
  let log := Nat.clog 2 (s+1)
  have logBound : log ≤ s := (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_two_pow_self (n := s))
  have powAtLeast : s+1 ≤ 2^log := Nat.le_pow_clog (by decide) _
  have powBound : 2^log ≤ 2*(s+1) := twoClog_bound s
  have big : 4*(s+1) < cap := by
    dsimp [cap]
    nlinarith [Nat.zero_le s, Nat.zero_le (s^2), Nat.zero_le (s^3)]
  have one : 1 < cap := by omega
  have two : 2 < cap := by omega
  have hp : 0 < cap := by omega
  let init : Fin 1 → Fin cap := fun _ => ⟨1,one⟩
  let tick := rowDoubling.run hp t 0
  have invariant (j : ℕ) : ((tick^[j] init) 0).val = 2^(min j log) := by
    induction j with
    | zero => simp [init]
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      let u := tick^[j] init
      have bound : 2^(min j log) ≤ 2*(s+1) :=
        (Nat.pow_le_pow_right (by decide) (min_le_right ..)).trans powBound
      have test : ((.arith .less (.reg 0) (.arith .add .length (.const 1)) : Expr 1).eval
          hp t 0 u).val = if 2^(min j log) < s+1 then 1 else 0 := by
        change (Arith.less.eval (u 0).val (((t.length%cap)+(1%cap))%cap))%cap = _
        have len : t.length < cap := by change s < cap; omega
        have lim : t.length+1 < cap := by change s+1 < cap; omega
        rw [Nat.mod_eq_of_lt len, Nat.mod_eq_of_lt one, Nat.mod_eq_of_lt lim,
          show (u 0).val = _ from ih, Arith.eval]
        change (if 2^(min j log) < s+1 then 1 else 0)%cap = _
        split <;> simp [Nat.mod_eq_of_lt one]
      change (rowDoubling.run hp t 0 u 0).val = _
      simp only [rowDoubling, Code.run, test]
      by_cases forward : j < log
      · have lt : 2^j < s+1 := by
          apply Nat.lt_of_not_ge
          exact fun le => (not_le_of_gt forward) ((Nat.clog_le_iff_le_pow (by decide)).mpr le)
        have active : min j log = j := min_eq_left forward.le
        have next : min (j+1) log = j+1 := min_eq_left (by omega)
        have mul : 2^j*2 < cap := by
          have bb := (Nat.mul_le_mul_right 2 bound)
          rw [active] at bb
          omega
        simp only [active, next, ite_eq_left lt, Nat.one_ne_zero, ite_false,
          Function.update_self, Expr.eval, Arith.eval, Nat.mod_eq_of_lt two]
        rw [show (u 0).val = _ from ih, active, Nat.mod_eq_of_lt mul, pow_succ]
      · rw [min_eq_right (by omega : log ≤ j), min_eq_right (by omega : log ≤ j+1),
          ite_eq_right (not_lt_of_ge powAtLeast)]
        simpa only [ite_true, min_eq_right (by omega : log ≤ j)] using ih
  let initial := (.set 0 (.const 1) : Code 1).run hp t 0 (fun _ => ⟨0,hp⟩)
  have initialEq : initial = init := by
    funext x
    fin_cases x
    exact Fin.ext (by simp [initial, init, Code.run, Expr.eval, Nat.mod_eq_of_lt one])
  have steps : t.length % cap = s := by change s%cap = s; exact Nat.mod_eq_of_lt (by omega)
  let final := (tick^[t.length%cap] initial)
  change (((final 0).val*(2%cap))%cap) = 2^(log+1)
  have finalPower : (final 0).val = 2^log := by
    rw [show final = tick^[s] init by simp only [final, steps, initialEq],
      invariant, min_eq_right logBound]
  rw [finalPower, Nat.mod_eq_of_lt two, pow_succ, Nat.mod_eq_of_lt (by omega : 2^log*2 < cap)]

def blankLength (q : Query) : Transducer := ⟨q, .counter ⟨0,1,.skip⟩⟩

def sourceCorrectionRows : Query := .pullback rowCountPower sourceCRTCount (blankLength sourceCRTCount).bitQuery

theorem sourceCorrectionRows_eval (src : Source) :
    sourceCorrectionRows.eval src.tape 0 = 2^(Nat.clog 2 (oddBankSize src.crtBound+1)+1) := by
  change rowCountPower.eval ((blankLength sourceCRTCount).output src.tape) 0 = _
  rw [rowCountPower_eval]
  change 2^(Nat.clog 2 (sourceCRTCount.eval src.tape 0+1)+1) = _
  rw [sourceCRTCount_eval]

def widthMinusOne : Query := .counter ⟨0, 1, .set 0 (.arith .sub .length (.const 1))⟩

def sourceCorrectionWidth : Query :=
  .pullback widthMinusOne modulusTransducer.lengthQuery modulusTransducer.bitQuery

theorem sourceCorrectionWidth_eval (src : Source) :
    sourceCorrectionWidth.eval src.tape 0 = src.residueWidth := by
  let t := modulusTransducer.output src.tape
  let c := (t.length+2)^2
  have cap : t.length+1 < c := by dsimp [c]; nlinarith
  have h : t.length = src.residueWidth+1 := modulusLength_eval src
  change ((t.length%c)-(1%c))%c = _
  rw [Nat.mod_eq_of_lt (show t.length < c by omega), Nat.mod_eq_of_lt (show 1 < c by omega), h]
  simp [Nat.mod_eq_of_lt (show src.residueWidth < c by omega)]

def oneLength : Query := .counter ⟨0,1,.set 0 (.const 1)⟩

def emitUnary (q : Query) : Transducer := (unaryLengthOutput 0).comp (blankLength q)

theorem emitUnary_output (q : Query) (t : Input) :
    (emitUnary q).output t = Input.ofList (putNat (q.eval t 0)) := by
  rw [emitUnary, Transducer.comp_output, unaryLengthOutput_correct 0 (by decide)]
  rfl

def dimensions : Transducer :=
  (emitUnary sourceCorrectionRows).append (emitUnary sourceCorrectionWidth)

def matrixLength : Query :=
  .counter ⟨2,1,.seq (unary 0 1) (.seq (unary 0 2) (.set 0 (.arith .mul (.reg 1) (.reg 2))))⟩

private theorem matrixLength_eval (r n : ℕ) : let t := Input.ofList (putNat r ++ putNat n)
    matrixLength.eval t 0 = r*n := by
  let t := Input.ofList (putNat r ++ putNat n)
  let cap := (t.length+2)^2
  have fit : t.length < cap := by dsimp [cap]; nlinarith
  have hp : 0 < cap := by omega
  have big : 1 < cap := by dsimp [cap]; nlinarith
  let z : Fin 3 → Fin cap := fun _ => ⟨0,hp⟩
  let a := (unary 0 1).run hp t 0 z
  let b := (unary 0 2).run hp t 0 a
  obtain ⟨a0,a1,_⟩ := unary_correct t 0 big z 0 1 (by decide) [] (putNat n) r rfl fit rfl
  obtain ⟨_,b2,bf⟩ := unary_correct t 0 big a 0 2 (by decide) (putNat r) [] n
    (by simp [t]) fit (by simpa only [List.length_nil, Nat.zero_add] using a0)
  have b1 : (b 1).val = r := (congrArg Fin.val (bf 1 (by decide) (by decide))).trans a1
  change ((b 1).val*(b 2).val)%cap = r*n
  rw [b1, show (b 2).val = n from b2]
  apply Nat.mod_eq_of_lt
  dsimp [cap, t]
  simp only [Input.ofList, putNat, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]
  nlinarith [Nat.zero_le (r^2), Nat.zero_le (n^2)]

def sourceMatrixLength : Query := .pullback matrixLength dimensions.lengthQuery dimensions.bitQuery

theorem sourceMatrixLength_eval (src : Source) :
    sourceMatrixLength.eval src.tape 0 =
      2^(Nat.clog 2 (oddBankSize src.crtBound+1)+1)*src.residueWidth := by
  change matrixLength.eval (dimensions.output src.tape) 0 = _
  rw [dimensions, Transducer.append_output, emitUnary_output, emitUnary_output,
    sourceCorrectionRows_eval, sourceCorrectionWidth_eval, Input.append_ofList]
  exact matrixLength_eval _ _

def sourceMatrixBit (kernel : Query) : Query :=
  .pullback (correctionSelectorWith 1) (sourceWideBatch kernel).lengthQuery (sourceWideBatch kernel).bitQuery

def sourceCorrectionMatrix (kernel : Query) : Transducer := ⟨sourceMatrixLength, sourceMatrixBit kernel⟩

def sourceCorrectionTape (kernel : Query) : Transducer :=
  (((emitUnary sourceCorrectionRows).append (emitUnary oneLength)).append
    (emitUnary sourceCorrectionWidth)).append (sourceCorrectionMatrix kernel)


private theorem sourceMatrixBit_eval (kernel : ProductRemainderBits) (src : Source)
    (row : Fin (2^(Nat.clog 2 (oddBankSize src.crtBound+1)+1))) (j : Fin src.residueWidth) :
    ((sourceMatrixBit kernel.query).eval src.tape (row.val*src.residueWidth+j.val)).testBit 0 =
      sourceCorrectionTable kernel src (Nat.clog 2 (oddBankSize src.crtBound+1)+1) (row,j) := by
  have fit := row.isLt.le.trans (sourceCorrectionScales_fit src)
  have fit' : row.val ≤ (operandTape (sourceWords src) src.modulus).length := by
    rwa [operandTape_candidateTape]
  have col : j.castSucc.val < (src.residueWidth+1)-1 := by simp [j.isLt]
  have eval := correctionSelector_eval_with kernel.query (sourceWords src) src.modulus row.val
    j.castSucc 1 col fit'
  simp only [Nat.add_sub_cancel, Fin.val_castSucc] at eval
  change ((correctionSelectorWith 1).eval ((sourceWideBatch kernel.query).output src.tape)
    (row.val*src.residueWidth+j.val)).testBit 0 = _
  rw [sourceWideBatch_output, ← operandTape_candidateTape src]
  change ((correctionSelectorWith 1).eval ((wideBatch kernel.query).output
    (operandTape (sourceWords src) src.modulus)) (correctionPosition src.residueWidth row.val j.val)).testBit 0 = _
  rw [eval, operandTape_candidateTape src]
  unfold sourceCorrectionTable
  have query := sourceCorrectionSelector_eval kernel.query src (sourceWords src) src.modulus
    (operandTape_candidateTape src).symm row.val j.castSucc fit
  exact query.symm

private theorem sourceCorrectionMatrix_output (kernel : ProductRemainderBits) (src : Source) :
    let b := Nat.clog 2 (oddBankSize src.crtBound+1)+1
    (sourceCorrectionMatrix kernel.query).output src.tape =
      Input.ofList (List.ofFn (sourceCorrectionTable kernel src b ∘ finProdFinEquiv.symm)) := by
  let b := Nat.clog 2 (oddBankSize src.crtBound+1)+1
  let w := src.residueWidth
  let r := 2^b
  let bits := (sourceCorrectionTable kernel src b ∘
    (finProdFinEquiv : (Fin r × Fin w) ≃ Fin (r*w)).symm)
  let t := (sourceCorrectionMatrix kernel.query).output src.tape
  change t = Input.ofList (List.ofFn bits)
  have len : t.length = r*w := sourceMatrixLength_eval src
  have bitsLen : (Input.ofList (List.ofFn bits)).length = r*w := List.length_ofFn
  apply Input.eq_of_read (len.trans bitsLen.symm)
  intro i
  by_cases hi : i < r*w
  · let k : Fin (r*w) := ⟨i, hi⟩
    let xy := (finProdFinEquiv : (Fin r × Fin w) ≃ Fin (r*w)).symm k
    have key : xy.1.val*w+xy.2.val = i := by
      have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply k)
      change xy.2.val+w*xy.1.val = i at h
      rwa [Nat.mul_comm, Nat.add_comm] at h
    have hl : i < t.length := by rwa [len]
    have hr : i < (Input.ofList (List.ofFn bits)).length := by rwa [bitsLen]
    rw [Input.read, dite_eq_left hl, Input.read, dite_eq_left hr]
    have hs : i < (List.ofFn bits).length := hr
    change ((sourceMatrixBit kernel.query).eval src.tape i).testBit 0 = (List.ofFn bits)[i]'hs
    rw [List.getElem_ofFn]
    change _ = sourceCorrectionTable kernel src b xy
    have answer := sourceMatrixBit_eval kernel src xy.1 xy.2
    change ((sourceMatrixBit kernel.query).eval src.tape (xy.1.val*w+xy.2.val)).testBit 0 = _ at answer
    rwa [key] at answer
  · have hl : ¬i < t.length := by rwa [len]
    have hr : ¬i < (Input.ofList (List.ofFn bits)).length := by rwa [bitsLen]
    rw [Input.read, dite_eq_right hl, Input.read, dite_eq_right hr]

/-- A correction cell read directly from the headerless, source-derived
truth matrix. This is the row order used by the native selector. -/
theorem sourceCorrectionMatrix_cell (kernel : ProductRemainderBits) (src : Source)
    (pos : 0 < src.modulus.toNat) :
    let b := Nat.clog 2 (oddBankSize src.crtBound+1)+1
    ∀ (row : Fin (2^b)) (j : Fin src.residueWidth),
      ((sourceCorrectionMatrix kernel.query).output src.tape).read (row.val*src.residueWidth+j.val) =
        ShorCorrection.correctionTable b src.residueWidth (∏ i, oddBankModulus src.crtBound i)
          src.modulus.toNat (row,j) := by
  dsimp only
  intro row j
  let t := (sourceCorrectionMatrix kernel.query).output src.tape
  have fit : row.val*src.residueWidth+j.val < t.length := by
    change _ < sourceMatrixLength.eval src.tape 0
    rw [sourceMatrixLength_eval]
    calc
      _ < row.val*src.residueWidth+src.residueWidth := Nat.add_lt_add_left j.isLt _
      _ = (row.val+1)*src.residueWidth := (Nat.succ_mul _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ row.isLt
  change t.read _ = _
  rw [Input.read,dite_eq_left fit]
  exact (sourceMatrixBit_eval kernel src row j).trans
    (congrFun (sourceCorrectionTable_eq kernel src pos) (row,j))

/-- The emitted tape has the exact layout and bits consumed by the
existing correction-word lookup. -/
theorem sourceCorrectionTape_output (kernel : ProductRemainderBits) (src : Source)
    (pos : 0 < src.modulus.toNat) :
    let b := Nat.clog 2 (oddBankSize src.crtBound+1)+1
    (sourceCorrectionTape kernel.query).output src.tape =
      ShorCorrection.correctionTape b src.residueWidth (∏ i, oddBankModulus src.crtBound i)
        src.modulus.toNat := by
  dsimp only
  rw [sourceCorrectionTape, Transducer.append_output, Transducer.append_output,
    Transducer.append_output, emitUnary_output, emitUnary_output, emitUnary_output,
    sourceCorrectionRows_eval, sourceCorrectionWidth_eval, sourceCorrectionMatrix_output,
    sourceCorrectionTable_eq kernel src pos]
  have one : oneLength.eval src.tape 0 = 1 := by
    change 1%(src.tape.length+2)^2 = 1
    have lower : 2^2 ≤ (src.tape.length+2)^2 := Nat.pow_le_pow_left (by omega) 2
    exact Nat.mod_eq_of_lt (by omega)
  rw [one]
  simp only [Input.append_ofList, ShorCorrection.correctionTape, wordTape, ShorTables.armTape,
    List.append_nil, List.append_assoc]

theorem sourceCorrectionTape_workspace (kernel : Query) :
    ∃ C : ℕ, ∀ n, (sourceCorrectionTape kernel).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_, (sourceCorrectionTape kernel).workspaceBits_le⟩

def sourceCorrectionLookup (kernel : Query) : Query :=
  .pullback wordBitQuery (sourceCorrectionTape kernel).lengthQuery (sourceCorrectionTape kernel).bitQuery

theorem sourceCorrectionLookup_eval (kernel : ProductRemainderBits) (src : Source) (d : ℕ)
    (pos : 0 < src.modulus.toNat) :
    let b := Nat.clog 2 (oddBankSize src.crtBound+1)+1
    let product := ∏ i, oddBankModulus src.crtBound i
    let tape := ShorCorrection.correctionTape b src.residueWidth product src.modulus.toNat
    ∀ (x : Fin (b+d) → Bool) (j : Fin src.residueWidth),
      ((sourceCorrectionLookup kernel.query).eval src.tape
        (ShorTables.packedPosition tape (ShorCorrection.correctionCount b d x) j.val)).testBit 0 =
      ShorCorrection.correctionBit b d src.residueWidth product src.modulus.toNat x j := by
  dsimp only
  intro x j
  change (wordBitQuery.eval ((sourceCorrectionTape kernel.query).output src.tape) _).testBit 0 = _
  rw [sourceCorrectionTape_output kernel src pos]
  rfl

theorem sourceCorrectionLookup_workspace (kernel : Query) :
    ∃ C : ℕ, ∀ n, (sourceCorrectionLookup kernel).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_, (sourceCorrectionLookup kernel).workspaceBits_le⟩

open DepthReduction.Exact.CatalyticQFT DepthReduction.Exact.DyadicCatalysis

/-- Use the emitted correction in the checked weighted reconstruction
with the unsigned arm outputs left in the same positions. -/
noncomputable def sourceReconstructionFinish (kernel : Query) (src : Source) (d w : ℕ)
    (x : Fin (oddBankSize src.crtBound) ×
      (Fin (Nat.clog 2 (oddBankSize src.crtBound+1)+1+d) ⊕ Fin src.residueWidth) → Bool) :
    Fin w → Bool :=
  let s := oddBankSize src.crtBound
  let b := Nat.clog 2 (s+1)+1
  let rounded := manySumFunction s (b+d) (fun j => x (j.1,.inl j.2))
  let tape := (sourceCorrectionTape kernel).output src.tape
  let correction (j : Fin src.residueWidth) :=
    ((sourceCorrectionLookup kernel).eval src.tape
      (ShorTables.packedPosition tape (ShorCorrection.correctionCount b d rounded) j.val)).testBit 0
  let y := Sum.elim correction (fun j : ManyWords s src.residueWidth => x (j.1,.inr j.2))
  manySumFunction (s+1) w (fun j => ((extendCorrection s src.residueWidth w j).map y).getD false)

theorem sourceReconstructionFinish_eq (kernel : ProductRemainderBits) (src : Source) (d w : ℕ)
    (pos : 0 < src.modulus.toNat)
    (x : Fin (oddBankSize src.crtBound) ×
      (Fin (Nat.clog 2 (oddBankSize src.crtBound+1)+1+d) ⊕ Fin src.residueWidth) → Bool) :
    sourceReconstructionFinish kernel.query src d w x =
      reconstructionFinish (oddBankSize src.crtBound)
        (Nat.clog 2 (oddBankSize src.crtBound+1)+1) d src.residueWidth w
        (∏ i, oddBankModulus src.crtBound i) src.modulus.toNat x := by
  rw [← ShorCorrection.reconstructionFinishFromTable_eq]
  simp only [sourceReconstructionFinish, ShorCorrection.reconstructionFinishFromTable,
    sourceCorrectionTape_output kernel src pos, sourceCorrectionLookup_eval kernel src d pos]

end DepthReduction.Uniform.ShorWideCorrectionTape

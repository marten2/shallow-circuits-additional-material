module

public import DepthReduction.Uniform.Logspace
public import DepthReduction.Uniform.ContractingStackArith
public import DepthReduction.Uniform.ContractingStackFSM
public import DepthReduction.Uniform.ContractingStackDriver
public import DepthReduction.Uniform.ContractingStackRec

/-! # Contracting Stack Combinator for Strict-Logspace Mutual Recursion

Compiles any quadratically contracting mutually recursive system of constant-depth
`Logspace.Transducer`s (`ContractingSystem`) into genuine `Logspace.Transducer`s backed by a single
`Logspace.CounterMachine` with one packed geometric-radix stack register (`tieTransducers`,
`tieTransducersWith`), automatically inheriting strict `O(log N)` workspace via
`Transducer.workspaceBits_le`.

Also exports ready-made `Logspace.Query` / `Logspace.Transducer` extractors (`framedScaleQuery`,
`framedAuxQuery`, `framedChildLengthQuery`, `framedChildBitQuery`, `framedChildTransducer`) for
reading parameters and child tapes from `framedInput` / `headerInput`.
-/

@[expose] public section

namespace DepthReduction.Uniform.ContractingStack

/-! ## Section 1: `ContractingSystem` and its mathematical specification -/

/-- A mutually recursive system of `tags` constant-depth `Logspace.Transducer`s indexed by
`(tag, scale, aux)` where:
- for `scale < baseLimit`, `base tag` runs directly on `headerInput scale aux`;
- for `baseLimit ≤ scale`, `step tag` runs on `framedInput scale aux children`, where each child
  slot `c : Fin childCount` has parameters `(childTag, childScale, childAux)` computed by fixed
  `Logspace.Query`s on `headerInput scale aux` with quadratic scale contraction
  `(childScale + 2) ^ 2 ≤ scale + 2`. -/
structure ContractingSystem where
  tags : ℕ
  tags_pos : 0 < tags
  childCount : ℕ
  baseLimit : ℕ
  auxExp : ℕ
  outExp : ℕ
  base : Fin tags → Transducer
  step : Fin tags → Transducer
  childTag : Fin tags → Fin childCount → Query
  childScale : Fin tags → Fin childCount → Query
  childAux : Fin tags → Fin childCount → Query

namespace ContractingSystem

/-- Mathematical recursive output tape defined unconditionally by well-founded recursion on
`scale`. Out-of-range child calls (never reached under `Valid`) default to the empty tape. -/
def specOutput (sys : ContractingSystem) (tag : Fin sys.tags) (scale aux : ℕ) : Input :=
  WellFounded.fix (C := fun _ => Fin sys.tags → ℕ → Input) Nat.lt_wfRel.wf
    (fun s recF => fun (t : Fin sys.tags) (a : ℕ) =>
      if s < sys.baseLimit then
        (sys.base t).output (headerInput s a)
      else
        let hdr := headerInput s a
        let children : Fin sys.childCount → Input := fun c =>
          let ct := (sys.childTag t c).eval hdr 0
          let cs := (sys.childScale t c).eval hdr 0
          let ca := (sys.childAux t c).eval hdr 0
          if h : ct < sys.tags ∧ cs < s then
            recF cs h.2 ⟨ct, h.1⟩ ca
          else
            ⟨0, fun i => nomatch i⟩
        (sys.step t).output (framedInput s a children))
    scale tag aux

theorem specOutput_base (sys : ContractingSystem) (tag : Fin sys.tags) {scale aux : ℕ}
    (hbase : scale < sys.baseLimit) :
    sys.specOutput tag scale aux = (sys.base tag).output (headerInput scale aux) := by
  unfold specOutput
  rw [WellFounded.fix_eq]
  simp [hbase]

theorem specOutput_step (sys : ContractingSystem) (tag : Fin sys.tags) {scale aux : ℕ}
    (hstep : sys.baseLimit ≤ scale)
    (hTag : ∀ c : Fin sys.childCount, (sys.childTag tag c).eval (headerInput scale aux) 0 < sys.tags)
    (hScale : ∀ c : Fin sys.childCount, (sys.childScale tag c).eval (headerInput scale aux) 0 < scale) :
    sys.specOutput tag scale aux =
      (sys.step tag).output
        (framedInput scale aux fun c =>
          sys.specOutput
            ⟨(sys.childTag tag c).eval (headerInput scale aux) 0, hTag c⟩
            ((sys.childScale tag c).eval (headerInput scale aux) 0)
            ((sys.childAux tag c).eval (headerInput scale aux) 0)) := by
  unfold specOutput
  rw [WellFounded.fix_eq]
  have hnot : ¬ scale < sys.baseLimit := by omega
  simp only [hnot, ite_false]
  congr 2
  funext c
  have hboth :
      (sys.childTag tag c).eval (headerInput scale aux) 0 < sys.tags ∧
      (sys.childScale tag c).eval (headerInput scale aux) 0 < scale :=
    ⟨hTag c, hScale c⟩
  rw [dif_pos hboth]

/-- Semantic validity of a `ContractingSystem` relative to a domain invariant `Inv`. -/
structure Valid (sys : ContractingSystem) (Inv : Fin sys.tags → ℕ → ℕ → Prop) : Prop where
  aux_lt : ∀ tag scale aux, Inv tag scale aux → aux < (scale + 2) ^ sys.auxExp
  child_tag_lt : ∀ tag scale aux, Inv tag scale aux → sys.baseLimit ≤ scale →
    ∀ c : Fin sys.childCount, (sys.childTag tag c).eval (headerInput scale aux) 0 < sys.tags
  child_contract : ∀ tag scale aux, Inv tag scale aux → sys.baseLimit ≤ scale →
    ∀ c : Fin sys.childCount,
      ((sys.childScale tag c).eval (headerInput scale aux) 0 + 2) ^ 2 ≤ scale + 2
  child_inv : ∀ tag scale aux (hinv : Inv tag scale aux) (hstep : sys.baseLimit ≤ scale)
    (c : Fin sys.childCount),
      Inv ⟨(sys.childTag tag c).eval (headerInput scale aux) 0,
            child_tag_lt tag scale aux hinv hstep c⟩
          ((sys.childScale tag c).eval (headerInput scale aux) 0)
          ((sys.childAux tag c).eval (headerInput scale aux) 0)
  output_length_lt : ∀ tag scale aux, Inv tag scale aux →
    (sys.specOutput tag scale aux).length < (scale + 2) ^ sys.outExp

/-- Inductive constructor for `Valid`: proves `output_length_lt` automatically by strong induction
on `scale` from base-case and step-case output-length bounds. -/
theorem Valid.of_inductive {sys : ContractingSystem} {Inv : Fin sys.tags → ℕ → ℕ → Prop}
    (aux_lt : ∀ tag scale aux, Inv tag scale aux → aux < (scale + 2) ^ sys.auxExp)
    (child_tag_lt : ∀ tag scale aux, Inv tag scale aux → sys.baseLimit ≤ scale →
      ∀ c : Fin sys.childCount, (sys.childTag tag c).eval (headerInput scale aux) 0 < sys.tags)
    (child_contract : ∀ tag scale aux, Inv tag scale aux → sys.baseLimit ≤ scale →
      ∀ c : Fin sys.childCount,
        ((sys.childScale tag c).eval (headerInput scale aux) 0 + 2) ^ 2 ≤ scale + 2)
    (child_inv : ∀ tag scale aux (hinv : Inv tag scale aux) (hstep : sys.baseLimit ≤ scale)
      (c : Fin sys.childCount),
        Inv ⟨(sys.childTag tag c).eval (headerInput scale aux) 0,
              child_tag_lt tag scale aux hinv hstep c⟩
            ((sys.childScale tag c).eval (headerInput scale aux) 0)
            ((sys.childAux tag c).eval (headerInput scale aux) 0))
    (base_length_lt : ∀ tag scale aux, Inv tag scale aux → scale < sys.baseLimit →
      ((sys.base tag).output (headerInput scale aux)).length < (scale + 2) ^ sys.outExp)
    (step_length_lt : ∀ tag scale aux (hinv : Inv tag scale aux) (hstep : sys.baseLimit ≤ scale),
      (∀ c : Fin sys.childCount,
        (sys.specOutput
          ⟨(sys.childTag tag c).eval (headerInput scale aux) 0,
            child_tag_lt tag scale aux hinv hstep c⟩
          ((sys.childScale tag c).eval (headerInput scale aux) 0)
          ((sys.childAux tag c).eval (headerInput scale aux) 0)).length <
        ((sys.childScale tag c).eval (headerInput scale aux) 0 + 2) ^ sys.outExp) →
      ((sys.step tag).output
        (framedInput scale aux fun c =>
          sys.specOutput
            ⟨(sys.childTag tag c).eval (headerInput scale aux) 0,
              child_tag_lt tag scale aux hinv hstep c⟩
            ((sys.childScale tag c).eval (headerInput scale aux) 0)
            ((sys.childAux tag c).eval (headerInput scale aux) 0))).length <
        (scale + 2) ^ sys.outExp) :
    sys.Valid Inv := by
  refine ⟨aux_lt, child_tag_lt, child_contract, child_inv, ?_⟩
  intro tag scale
  induction scale using Nat.strong_induction_on generalizing tag with
  | ind scale ih =>
    intro aux hinv
    by_cases hbase : scale < sys.baseLimit
    · rw [sys.specOutput_base tag hbase]
      exact base_length_lt tag scale aux hinv hbase
    · have hstep : sys.baseLimit ≤ scale := by omega
      have hTag := child_tag_lt tag scale aux hinv hstep
      have hScale : ∀ c : Fin sys.childCount,
          (sys.childScale tag c).eval (headerInput scale aux) 0 < scale := fun c =>
        lt_of_sq_add_two_le (child_contract tag scale aux hinv hstep c)
      rw [sys.specOutput_step tag hstep hTag hScale]
      exact step_length_lt tag scale aux hinv hstep fun c =>
        ih _ (hScale c) _ _ (child_inv tag scale aux hinv hstep c)

/-- Scalar specification matching the `RecFSM` oracle convention (`isBit = 0` → length,
`isBit ≠ 0` → bit as `0`/`1`). -/
def specVal (sys : ContractingSystem) (tag scale aux isBit pos : ℕ) : ℕ :=
  if h : tag < sys.tags then
    let out := sys.specOutput ⟨tag, h⟩ scale aux
    if isBit = 0 then out.length
    else (out.read pos).toNat
  else 0

/-- Valid call domain for the `RecFSM` compiled from `sys`. -/
def Dom (sys : ContractingSystem) (Inv : Fin sys.tags → ℕ → ℕ → Prop)
    (tag scale aux isBit pos : ℕ) : Prop :=
  ∃ h : tag < sys.tags,
    Inv ⟨tag, h⟩ scale aux ∧
    ((isBit = 0 ∧ pos = 0) ∨ (isBit = 1 ∧ pos < (sys.specOutput ⟨tag, h⟩ scale aux).length))

end ContractingSystem

/-! ## Section 2: Compiling a `ContractingSystem` into a verified `RecFSM` -/

section SysCompiler

private theorem map_finRange_eq_ofFn {α : Type} {n : ℕ} (f : Fin n → α) :
    (List.finRange n).map f = List.ofFn f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

private theorem testBit_zero_toNat_eq_mod_two (n : ℕ) :
    (n.testBit 0).toNat = n % 2 := by
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

private theorem bool_toNat_testBit_zero (b : Bool) :
    b.toNat.testBit 0 = b := by
  cases b <;> rfl

/-- Maximum of a function over `Fin n`. -/
def maxFin {n : ℕ} (f : Fin n → ℕ) : ℕ :=
  (List.finRange n).foldl (fun acc i => max acc (f i)) 0

private theorem foldl_max_ge_init {α : Type} (f : α → ℕ) (init : ℕ) (xs : List α) :
    init ≤ xs.foldl (fun acc x => max acc (f x)) init := by
  induction xs generalizing init with
  | nil => exact le_refl _
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact (le_max_left init (f x)).trans (ih _)

private theorem foldl_max_ge_mem {α : Type} (f : α → ℕ) {init : ℕ} {xs : List α} {x : α}
    (hx : x ∈ xs) :
    f x ≤ xs.foldl (fun acc y => max acc (f y)) init := by
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    simp only [List.foldl_cons]
    rcases hx with rfl | ht
    · exact (le_max_right init (f x)).trans (foldl_max_ge_init f _ ys)
    · exact ih ht

theorem le_maxFin {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : f i ≤ maxFin f :=
  foldl_max_ge_mem f (List.mem_finRange i)

private theorem fin_ne_of_val_ne {w : ℕ} {a b : Fin w} (h : a.val ≠ b.val) : a ≠ b :=
  fun hab => h (congrArg Fin.val hab)

/-- Pre-compiled queries of a `ContractingSystem`. -/
def cqBaseLen (sys : ContractingSystem) (t : Fin sys.tags) :=
  compileQuery (sys.base t).lengthQuery

def cqBaseBit (sys : ContractingSystem) (t : Fin sys.tags) :=
  compileQuery (sys.base t).bitQuery

def cqStepLen (sys : ContractingSystem) (t : Fin sys.tags) :=
  compileQuery (sys.step t).lengthQuery

def cqStepBit (sys : ContractingSystem) (t : Fin sys.tags) :=
  compileQuery (sys.step t).bitQuery

def cqChildTag (sys : ContractingSystem) (t : Fin sys.tags) (c : Fin sys.childCount) :=
  compileQuery (sys.childTag t c)

def cqChildScale (sys : ContractingSystem) (t : Fin sys.tags) (c : Fin sys.childCount) :=
  compileQuery (sys.childScale t c)

def cqChildAux (sys : ContractingSystem) (t : Fin sys.tags) (c : Fin sys.childCount) :=
  compileQuery (sys.childAux t c)

/-- Register bank size for child-parameter queries (`childTag`, `childScale`, `childAux`). -/
def paramBankSize (sys : ContractingSystem) : ℕ :=
  max 1 (maxFin fun t : Fin sys.tags => maxFin fun c : Fin sys.childCount =>
    max ((cqChildTag sys t c).fsm.words + 1)
      (max ((cqChildScale sys t c).fsm.words + 1) ((cqChildAux sys t c).fsm.words + 1)))

/-- Register bank size for base/step length & bit queries. -/
def mainBankSize (sys : ContractingSystem) : ℕ :=
  max 1 (maxFin fun t : Fin sys.tags =>
    max (max ((cqBaseLen sys t).fsm.words + 1) ((cqBaseBit sys t).fsm.words + 1))
      (max ((cqStepLen sys t).fsm.words + 1) ((cqStepBit sys t).fsm.words + 1)))

/-- Total `words` field of `sysToRecFSM sys`, so `sysWords sys + 1 = 18 + paramBankSize + mainBankSize`. -/
def sysWords (sys : ContractingSystem) : ℕ :=
  17 + paramBankSize sys + mainBankSize sys

theorem childTag_words_le (sys : ContractingSystem) (t : Fin sys.tags) (c : Fin sys.childCount) :
    (cqChildTag sys t c).fsm.words + 1 ≤ paramBankSize sys := by
  unfold paramBankSize
  refine le_trans ?_ (le_max_right ..)
  refine le_trans ?_ (le_maxFin _ t)
  refine le_trans ?_ (le_maxFin _ c)
  exact le_max_left ..

theorem childScale_words_le (sys : ContractingSystem) (t : Fin sys.tags) (c : Fin sys.childCount) :
    (cqChildScale sys t c).fsm.words + 1 ≤ paramBankSize sys := by
  unfold paramBankSize
  refine le_trans ?_ (le_max_right ..)
  refine le_trans ?_ (le_maxFin _ t)
  refine le_trans ?_ (le_maxFin _ c)
  exact (le_max_left ..).trans (le_max_right ..)

theorem childAux_words_le (sys : ContractingSystem) (t : Fin sys.tags) (c : Fin sys.childCount) :
    (cqChildAux sys t c).fsm.words + 1 ≤ paramBankSize sys := by
  unfold paramBankSize
  refine le_trans ?_ (le_max_right ..)
  refine le_trans ?_ (le_maxFin _ t)
  refine le_trans ?_ (le_maxFin _ c)
  exact (le_max_right ..).trans (le_max_right ..)

theorem baseLen_words_le (sys : ContractingSystem) (t : Fin sys.tags) :
    (cqBaseLen sys t).fsm.words + 1 ≤ mainBankSize sys := by
  unfold mainBankSize
  refine le_trans ?_ (le_max_right ..)
  refine le_trans ?_ (le_maxFin _ t)
  exact (le_max_left ..).trans (le_max_left ..)

theorem baseBit_words_le (sys : ContractingSystem) (t : Fin sys.tags) :
    (cqBaseBit sys t).fsm.words + 1 ≤ mainBankSize sys := by
  unfold mainBankSize
  refine le_trans ?_ (le_max_right ..)
  refine le_trans ?_ (le_maxFin _ t)
  exact (le_max_right ..).trans (le_max_left ..)

theorem stepLen_words_le (sys : ContractingSystem) (t : Fin sys.tags) :
    (cqStepLen sys t).fsm.words + 1 ≤ mainBankSize sys := by
  unfold mainBankSize
  refine le_trans ?_ (le_max_right ..)
  refine le_trans ?_ (le_maxFin _ t)
  exact (le_max_left ..).trans (le_max_right ..)

theorem stepBit_words_le (sys : ContractingSystem) (t : Fin sys.tags) :
    (cqStepBit sys t).fsm.words + 1 ≤ mainBankSize sys := by
  unfold mainBankSize
  refine le_trans ?_ (le_max_right ..)
  refine le_trans ?_ (le_maxFin _ t)
  exact (le_max_right ..).trans (le_max_right ..)

/-! ### Fixed scalar registers (`0..17`) and disjoint bank embeddings -/

def rRet (sys : ContractingSystem) : Fin (sysWords sys + 1) := ⟨0, by unfold sysWords; omega⟩
def sTmp1 (sys : ContractingSystem) : Fin (sysWords sys + 1) := ⟨1, by unfold sysWords; omega⟩
def sTmp2 (sys : ContractingSystem) : Fin (sysWords sys + 1) := ⟨2, by unfold sysWords; omega⟩
def sTmp3 (sys : ContractingSystem) : Fin (sysWords sys + 1) := ⟨3, by unfold sysWords; omega⟩
def rVLen (sys : ContractingSystem) : Fin (sysWords sys + 1) := ⟨4, by unfold sysWords; omega⟩
def rBitIdx (sys : ContractingSystem) : Fin (sysWords sys + 1) := ⟨5, by unfold sysWords; omega⟩
def rBitAns (sys : ContractingSystem) : Fin (sysWords sys + 1) := ⟨6, by unfold sysWords; omega⟩
def rRetSite (sys : ContractingSystem) : Fin (sysWords sys + 1) := ⟨7, by unfold sysWords; omega⟩
def rOffset (sys : ContractingSystem) : Fin (sysWords sys + 1) := ⟨8, by unfold sysWords; omega⟩
def rChildLen (sys : ContractingSystem) : Fin (sysWords sys + 1) := ⟨9, by unfold sysWords; omega⟩
def rCTag (sys : ContractingSystem) : Fin (sysWords sys + 1) := ⟨10, by unfold sysWords; omega⟩
def rCScale (sys : ContractingSystem) : Fin (sysWords sys + 1) := ⟨11, by unfold sysWords; omega⟩
def rCAux (sys : ContractingSystem) : Fin (sysWords sys + 1) := ⟨12, by unfold sysWords; omega⟩
def rCIsBit (sys : ContractingSystem) : Fin (sysWords sys + 1) := ⟨13, by unfold sysWords; omega⟩
def rCPos (sys : ContractingSystem) : Fin (sysWords sys + 1) := ⟨14, by unfold sysWords; omega⟩
def rHdrLen (sys : ContractingSystem) : Fin (sysWords sys + 1) := ⟨15, by unfold sysWords; omega⟩
def rScale1 (sys : ContractingSystem) : Fin (sysWords sys + 1) := ⟨16, by unfold sysWords; omega⟩
def rAux (sys : ContractingSystem) : Fin (sysWords sys + 1) := ⟨17, by unfold sysWords; omega⟩

@[simp] theorem rRet_val (sys : ContractingSystem) : (rRet sys).val = 0 := rfl
@[simp] theorem sTmp1_val (sys : ContractingSystem) : (sTmp1 sys).val = 1 := rfl
@[simp] theorem sTmp2_val (sys : ContractingSystem) : (sTmp2 sys).val = 2 := rfl
@[simp] theorem sTmp3_val (sys : ContractingSystem) : (sTmp3 sys).val = 3 := rfl
@[simp] theorem rVLen_val (sys : ContractingSystem) : (rVLen sys).val = 4 := rfl
@[simp] theorem rBitIdx_val (sys : ContractingSystem) : (rBitIdx sys).val = 5 := rfl
@[simp] theorem rBitAns_val (sys : ContractingSystem) : (rBitAns sys).val = 6 := rfl
@[simp] theorem rRetSite_val (sys : ContractingSystem) : (rRetSite sys).val = 7 := rfl
@[simp] theorem rOffset_val (sys : ContractingSystem) : (rOffset sys).val = 8 := rfl
@[simp] theorem rChildLen_val (sys : ContractingSystem) : (rChildLen sys).val = 9 := rfl
@[simp] theorem rCTag_val (sys : ContractingSystem) : (rCTag sys).val = 10 := rfl
@[simp] theorem rCScale_val (sys : ContractingSystem) : (rCScale sys).val = 11 := rfl
@[simp] theorem rCAux_val (sys : ContractingSystem) : (rCAux sys).val = 12 := rfl
@[simp] theorem rCIsBit_val (sys : ContractingSystem) : (rCIsBit sys).val = 13 := rfl
@[simp] theorem rCPos_val (sys : ContractingSystem) : (rCPos sys).val = 14 := rfl
@[simp] theorem rHdrLen_val (sys : ContractingSystem) : (rHdrLen sys).val = 15 := rfl
@[simp] theorem rScale1_val (sys : ContractingSystem) : (rScale1 sys).val = 16 := rfl
@[simp] theorem rAux_val (sys : ContractingSystem) : (rAux sys).val = 17 := rfl

/-- Register embedding into the `param` bank `[18, 18 + paramBankSize)`. -/
def eParam (sys : ContractingSystem) (n : ℕ) (hn : n ≤ paramBankSize sys) :
    Fin n ↪ Fin (sysWords sys + 1) :=
  shiftEmb 18 (by unfold sysWords; omega)

/-- Register embedding into the `main` bank `[18 + paramBankSize, sysWords + 1)`. -/
def eMain (sys : ContractingSystem) (n : ℕ) (hn : n ≤ mainBankSize sys) :
    Fin n ↪ Fin (sysWords sys + 1) :=
  shiftEmb (18 + paramBankSize sys) (by unfold sysWords; omega)

@[simp] theorem eParam_val (sys : ContractingSystem) {n : ℕ} (hn : n ≤ paramBankSize sys) (i : Fin n) :
    (eParam sys n hn i).val = 18 + i.val := rfl

@[simp] theorem eMain_val (sys : ContractingSystem) {n : ℕ} (hn : n ≤ mainBankSize sys) (i : Fin n) :
    (eMain sys n hn i).val = 18 + paramBankSize sys + i.val := rfl

private theorem headerAsk_nodup (sys : ContractingSystem) :
    [sTmp1 sys, sTmp2 sys, sTmp3 sys, rScale1 sys, rAux sys].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
  refine ⟨⟨fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp),
      fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp)⟩,
    ⟨fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp)⟩,
    ⟨fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp)⟩,
    ⟨fin_ne_of_val_ne (by simp), ⟨not_false, List.nodup_nil⟩⟩⟩

/-! ### Exponent & step-constant calculations for `sysToRecFSM` -/

/-- Exponent bounding `headerInput.length + 2 ≤ (scale + 2) ^ hdrExp`. -/
def hdrExp (sys : ContractingSystem) : ℕ :=
  max 1 sys.auxExp + 2

/-- Exponent bounding `framedInput.length + 2 ≤ (scale + 2) ^ frameExp` and `pos + 2 ≤ (scale + 2) ^ frameExp`. -/
def frameExp (sys : ContractingSystem) : ℕ :=
  max (hdrExp sys) sys.outExp + Nat.clog 2 (2 * sys.childCount + 2) + 1

/-- Maximum `CompiledQuery.wordExp` across all queries in `sys` (at least `1`). -/
def maxQWordExp (sys : ContractingSystem) : ℕ :=
  max 1 (max
    (maxFin fun t : Fin sys.tags =>
      max (max (cqBaseLen sys t).wordExp (cqBaseBit sys t).wordExp)
        (max (cqStepLen sys t).wordExp (cqStepBit sys t).wordExp))
    (maxFin fun t : Fin sys.tags => maxFin fun c : Fin sys.childCount =>
      max (cqChildTag sys t c).wordExp
        (max (cqChildScale sys t c).wordExp (cqChildAux sys t c).wordExp)))

/-- Maximum `CompiledQuery.stepExp` across all queries in `sys`. -/
def maxQStepExp (sys : ContractingSystem) : ℕ :=
  max
    (maxFin fun t : Fin sys.tags =>
      max (max (cqBaseLen sys t).stepExp (cqBaseBit sys t).stepExp)
        (max (cqStepLen sys t).stepExp (cqStepBit sys t).stepExp))
    (maxFin fun t : Fin sys.tags => maxFin fun c : Fin sys.childCount =>
      max (cqChildTag sys t c).stepExp
        (max (cqChildScale sys t c).stepExp (cqChildAux sys t c).stepExp))

/-- Maximum compiled FlatFSM program length among step queries. -/
def maxStepProgLen (sys : ContractingSystem) : ℕ :=
  maxFin fun t : Fin sys.tags =>
    max (cqStepLen sys t).fsm.prog.length (cqStepBit sys t).fsm.prog.length

/-- Word exponent for `sysToRecFSM sys`. -/
def sysWordExp (sys : ContractingSystem) : ℕ :=
  max (frameExp sys * maxQWordExp sys)
    (Nat.clog 2 (max (max sys.tags sys.baseLimit) (maxStepProgLen sys) + 2) + 2)

/-- Static step-multiplier constant for `sysToRecFSM sys`. -/
def sysStepConst (sys : ContractingSystem) : ℕ :=
  3 * sys.tags + mainBankSize sys + 60 +
    sys.childCount * (6 * paramBankSize sys + 98) + 3 * maxStepProgLen sys

/-- Local step exponent for `sysToRecFSM sys`. -/
def sysLocalStepExp (sys : ContractingSystem) : ℕ :=
  Nat.clog 2 (sysStepConst sys + 1) + 2 * (frameExp sys * maxQStepExp sys)

/-! ### Query-exponent helper bounds -/

private theorem baseLen_wordExp_le (sys : ContractingSystem) (t : Fin sys.tags) :
    (cqBaseLen sys t).wordExp ≤ maxQWordExp sys := by
  unfold maxQWordExp
  refine le_trans ?_ (le_max_right ..)
  refine le_trans ?_ (le_max_left ..)
  refine le_trans ?_ (le_maxFin _ t)
  exact (le_max_left ..).trans (le_max_left ..)

private theorem baseBit_wordExp_le (sys : ContractingSystem) (t : Fin sys.tags) :
    (cqBaseBit sys t).wordExp ≤ maxQWordExp sys := by
  unfold maxQWordExp
  refine le_trans ?_ (le_max_right ..)
  refine le_trans ?_ (le_max_left ..)
  refine le_trans ?_ (le_maxFin _ t)
  exact (le_max_right ..).trans (le_max_left ..)

private theorem stepLen_wordExp_le (sys : ContractingSystem) (t : Fin sys.tags) :
    (cqStepLen sys t).wordExp ≤ maxQWordExp sys := by
  unfold maxQWordExp
  refine le_trans ?_ (le_max_right ..)
  refine le_trans ?_ (le_max_left ..)
  refine le_trans ?_ (le_maxFin _ t)
  exact (le_max_left ..).trans (le_max_right ..)

private theorem stepBit_wordExp_le (sys : ContractingSystem) (t : Fin sys.tags) :
    (cqStepBit sys t).wordExp ≤ maxQWordExp sys := by
  unfold maxQWordExp
  refine le_trans ?_ (le_max_right ..)
  refine le_trans ?_ (le_max_left ..)
  refine le_trans ?_ (le_maxFin _ t)
  exact (le_max_right ..).trans (le_max_right ..)

private theorem childTag_wordExp_le (sys : ContractingSystem) (t : Fin sys.tags) (c : Fin sys.childCount) :
    (cqChildTag sys t c).wordExp ≤ maxQWordExp sys := by
  unfold maxQWordExp
  refine le_trans ?_ (le_max_right ..)
  refine le_trans ?_ (le_max_right ..)
  refine le_trans ?_ (le_maxFin _ t)
  refine le_trans ?_ (le_maxFin _ c)
  exact le_max_left ..

private theorem childScale_wordExp_le (sys : ContractingSystem) (t : Fin sys.tags) (c : Fin sys.childCount) :
    (cqChildScale sys t c).wordExp ≤ maxQWordExp sys := by
  unfold maxQWordExp
  refine le_trans ?_ (le_max_right ..)
  refine le_trans ?_ (le_max_right ..)
  refine le_trans ?_ (le_maxFin _ t)
  refine le_trans ?_ (le_maxFin _ c)
  exact (le_max_left ..).trans (le_max_right ..)

private theorem childAux_wordExp_le (sys : ContractingSystem) (t : Fin sys.tags) (c : Fin sys.childCount) :
    (cqChildAux sys t c).wordExp ≤ maxQWordExp sys := by
  unfold maxQWordExp
  refine le_trans ?_ (le_max_right ..)
  refine le_trans ?_ (le_max_right ..)
  refine le_trans ?_ (le_maxFin _ t)
  refine le_trans ?_ (le_maxFin _ c)
  exact (le_max_right ..).trans (le_max_right ..)

private theorem baseLen_stepExp_le (sys : ContractingSystem) (t : Fin sys.tags) :
    (cqBaseLen sys t).stepExp ≤ maxQStepExp sys := by
  unfold maxQStepExp
  refine le_trans ?_ (le_max_left ..)
  refine le_trans ?_ (le_maxFin _ t)
  exact (le_max_left ..).trans (le_max_left ..)

private theorem baseBit_stepExp_le (sys : ContractingSystem) (t : Fin sys.tags) :
    (cqBaseBit sys t).stepExp ≤ maxQStepExp sys := by
  unfold maxQStepExp
  refine le_trans ?_ (le_max_left ..)
  refine le_trans ?_ (le_maxFin _ t)
  exact (le_max_right ..).trans (le_max_left ..)

private theorem stepLen_stepExp_le (sys : ContractingSystem) (t : Fin sys.tags) :
    (cqStepLen sys t).stepExp ≤ maxQStepExp sys := by
  unfold maxQStepExp
  refine le_trans ?_ (le_max_left ..)
  refine le_trans ?_ (le_maxFin _ t)
  exact (le_max_left ..).trans (le_max_right ..)

private theorem stepBit_stepExp_le (sys : ContractingSystem) (t : Fin sys.tags) :
    (cqStepBit sys t).stepExp ≤ maxQStepExp sys := by
  unfold maxQStepExp
  refine le_trans ?_ (le_max_left ..)
  refine le_trans ?_ (le_maxFin _ t)
  exact (le_max_right ..).trans (le_max_right ..)

private theorem childTag_stepExp_le (sys : ContractingSystem) (t : Fin sys.tags) (c : Fin sys.childCount) :
    (cqChildTag sys t c).stepExp ≤ maxQStepExp sys := by
  unfold maxQStepExp
  refine le_trans ?_ (le_max_right ..)
  refine le_trans ?_ (le_maxFin _ t)
  refine le_trans ?_ (le_maxFin _ c)
  exact le_max_left ..

private theorem childScale_stepExp_le (sys : ContractingSystem) (t : Fin sys.tags) (c : Fin sys.childCount) :
    (cqChildScale sys t c).stepExp ≤ maxQStepExp sys := by
  unfold maxQStepExp
  refine le_trans ?_ (le_max_right ..)
  refine le_trans ?_ (le_maxFin _ t)
  refine le_trans ?_ (le_maxFin _ c)
  exact (le_max_left ..).trans (le_max_right ..)

private theorem childAux_stepExp_le (sys : ContractingSystem) (t : Fin sys.tags) (c : Fin sys.childCount) :
    (cqChildAux sys t c).stepExp ≤ maxQStepExp sys := by
  unfold maxQStepExp
  refine le_trans ?_ (le_max_right ..)
  refine le_trans ?_ (le_maxFin _ t)
  refine le_trans ?_ (le_maxFin _ c)
  exact (le_max_right ..).trans (le_max_right ..)

private theorem stepLen_progLen_le (sys : ContractingSystem) (t : Fin sys.tags) :
    (cqStepLen sys t).fsm.prog.length ≤ maxStepProgLen sys := by
  unfold maxStepProgLen
  refine le_trans ?_ (le_maxFin _ t)
  exact le_max_left ..

private theorem stepBit_progLen_le (sys : ContractingSystem) (t : Fin sys.tags) :
    (cqStepBit sys t).fsm.prog.length ≤ maxStepProgLen sys := by
  unfold maxStepProgLen
  refine le_trans ?_ (le_maxFin _ t)
  exact le_max_right ..

private theorem headerInput_len_add_two_le (sys : ContractingSystem) {scale aux : ℕ}
    (haux : aux < (scale + 2) ^ sys.auxExp) :
    (headerInput scale aux).length + 2 ≤ (scale + 2) ^ hdrExp sys := by
  rw [headerInput_length]
  let m := max 1 sys.auxExp
  have hm1 : 1 ≤ m := le_max_left ..
  have hma : sys.auxExp ≤ m := le_max_right ..
  have h1 : scale + 2 ≤ (scale + 2) ^ m := by
    calc scale + 2 = (scale + 2) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (scale + 2) ^ m := Nat.pow_le_pow_right (by omega) hm1
  have h2 : aux < (scale + 2) ^ m :=
    haux.trans_le (Nat.pow_le_pow_right (by omega) hma)
  have h3 : 2 ≤ (scale + 2) ^ m := le_trans (by omega) h1
  have h4 : 4 ≤ (scale + 2) ^ 2 := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ (scale + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hsum : scale + aux + 2 + 2 ≤ 4 * (scale + 2) ^ m := by omega
  calc scale + aux + 2 + 2
    ≤ 4 * (scale + 2) ^ m := hsum
    _ ≤ (scale + 2) ^ 2 * (scale + 2) ^ m := Nat.mul_le_mul_right _ h4
    _ = (scale + 2) ^ (m + 2) := by rw [← Nat.pow_add, Nat.add_comm 2 m]

private theorem framedInput_len_add_two_le (sys : ContractingSystem) {scale aux : ℕ}
    {children : Fin sys.childCount → Input}
    (haux : aux < (scale + 2) ^ sys.auxExp)
    (hclen : ∀ c : Fin sys.childCount, (children c).length < (scale + 2) ^ sys.outExp) :
    (framedInput scale aux children).length + 2 ≤ (scale + 2) ^ frameExp sys := by
  rw [framedInput_length]
  let M := max (hdrExp sys) sys.outExp
  have hhdr : scale + aux + 2 + 2 ≤ (scale + 2) ^ M := by
    calc scale + aux + 2 + 2
      = (headerInput scale aux).length + 2 := by rw [headerInput_length]
      _ ≤ (scale + 2) ^ hdrExp sys := headerInput_len_add_two_le sys haux
      _ ≤ (scale + 2) ^ M := Nat.pow_le_pow_right (by omega) (le_max_left ..)
  have hlist_sum : (List.ofFn fun c : Fin sys.childCount => 2 * (children c).length + 1).sum ≤
      sys.childCount * (2 * (scale + 2) ^ M) := by
    have hgen : ∀ (cs : List (Fin sys.childCount)),
        (cs.map fun c => 2 * (children c).length + 1).sum ≤ cs.length * (2 * (scale + 2) ^ M) := by
      intro cs
      induction cs with
      | nil => simp
      | cons c rest ih =>
        have hc : (children c).length < (scale + 2) ^ M :=
          (hclen c).trans_le (Nat.pow_le_pow_right (by omega) (le_max_right ..))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [Nat.add_mul, Nat.one_mul]
        omega
    rw [← map_finRange_eq_ofFn]
    simpa using hgen (List.finRange sys.childCount)
  have hclog : 2 * sys.childCount + 1 ≤ (scale + 2) ^ (Nat.clog 2 (2 * sys.childCount + 2)) := by
    calc 2 * sys.childCount + 1
      ≤ 2 * sys.childCount + 2 := by omega
      _ ≤ 2 ^ Nat.clog 2 (2 * sys.childCount + 2) := Nat.le_pow_clog (by decide) _
      _ ≤ (scale + 2) ^ Nat.clog 2 (2 * sys.childCount + 2) := Nat.pow_le_pow_left (by omega) _
  have htot : scale + aux + 2 + (List.ofFn fun c => 2 * (children c).length + 1).sum + 2 ≤
      (2 * sys.childCount + 1) * (scale + 2) ^ M := by
    have hmul : sys.childCount * (2 * (scale + 2) ^ M) = (2 * sys.childCount) * (scale + 2) ^ M := by
      rw [← Nat.mul_assoc, Nat.mul_comm sys.childCount 2]
    rw [Nat.add_mul, Nat.one_mul]
    omega
  calc scale + aux + 2 + (List.ofFn fun c => 2 * (children c).length + 1).sum + 2
    ≤ (2 * sys.childCount + 1) * (scale + 2) ^ M := htot
    _ ≤ (scale + 2) ^ Nat.clog 2 (2 * sys.childCount + 2) * (scale + 2) ^ M :=
      Nat.mul_le_mul_right _ hclog
    _ = (scale + 2) ^ (M + Nat.clog 2 (2 * sys.childCount + 2)) := by
      rw [← Nat.pow_add, Nat.add_comm _ M]
    _ ≤ (scale + 2) ^ frameExp sys :=
      Nat.pow_le_pow_right (by omega) (by dsimp [frameExp, M]; omega)

private theorem pos_add_two_le_framePow (sys : ContractingSystem) {scale pos : ℕ}
    (hpos : pos < (scale + 2) ^ sys.outExp) :
    pos + 2 ≤ (scale + 2) ^ frameExp sys := by
  have h1 : pos + 2 ≤ 2 * (scale + 2) ^ sys.outExp := by
    have hp : 1 ≤ (scale + 2) ^ sys.outExp := Nat.one_le_pow _ _ (by omega)
    omega
  calc pos + 2
    ≤ 2 * (scale + 2) ^ sys.outExp := h1
    _ ≤ (scale + 2) * (scale + 2) ^ sys.outExp := Nat.mul_le_mul_right _ (by omega)
    _ = (scale + 2) ^ (sys.outExp + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ ≤ (scale + 2) ^ frameExp sys :=
      Nat.pow_le_pow_right (by omega) (by
        unfold frameExp
        have : sys.outExp ≤ max (hdrExp sys) sys.outExp := le_max_right ..
        omega)

/-! ### Reusable `RecInstr` compiler blocks -/

/-- Run a compiled query `cq` on `headerInput scale aux` inside register bank `e`, writing the
result (optionally `% 2` if `isMod2 = true`) into `dst`. -/
def emitHeaderQueryBlock (sys : ContractingSystem) {q : Query} (cq : CompiledQuery q)
    (e : Fin (cq.fsm.words + 1) ↪ Fin (sysWords sys + 1))
    (dst : Fin (sysWords sys + 1)) (usePos isMod2 : Bool) (basePc : ℕ) :
    List (RecInstr (sysWords sys + 1)) :=
  recZeroBank e ++
  expandFlatProg e cq.fsm.prog (basePc + (cq.fsm.words + 1)) (rHdrLen sys) usePos 10
    (fun _ d idx => headerAskBlock (sTmp1 sys) (sTmp2 sys) (sTmp3 sys) (rScale1 sys) (rAux sys) (e d) (e idx)) ++
  (if isMod2 then [.setConst (sTmp1 sys) 2, .arith .mod dst (e 0) (sTmp1 sys)]
   else [.copy dst (e 0)])

def headerQueryBlockLen {q : Query} (cq : CompiledQuery q) (isMod2 : Bool) : ℕ :=
  (cq.fsm.words + 1) + expOffset cq.fsm.prog 10 cq.fsm.prog.length + (if isMod2 then 2 else 1)

@[simp] theorem emitHeaderQueryBlock_length (sys : ContractingSystem) {q : Query} (cq : CompiledQuery q)
    (e : Fin (cq.fsm.words + 1) ↪ Fin (sysWords sys + 1))
    (dst : Fin (sysWords sys + 1)) (usePos isMod2 : Bool) (basePc : ℕ) :
    (emitHeaderQueryBlock sys cq e dst usePos isMod2 basePc).length =
      headerQueryBlockLen cq isMod2 := by
  unfold emitHeaderQueryBlock headerQueryBlockLen
  rw [List.length_append, List.length_append, recZeroBank_length,
    expandFlatProg_length _ _ _ _ _ _ _ (fun _ _ _ => headerAskBlock_length ..)]
  cases isMod2 <;> simp

theorem emitHeaderQueryBlock_targets (sys : ContractingSystem) {q : Query} (cq : CompiledQuery q)
    (e : Fin (cq.fsm.words + 1) ↪ Fin (sysWords sys + 1))
    (dst : Fin (sysWords sys + 1)) (usePos isMod2 : Bool) (basePc M : ℕ)
    (hend : basePc + headerQueryBlockLen cq isMod2 ≤ M) :
    recValidTargets (emitHeaderQueryBlock sys cq e dst usePos isMod2 basePc) M := by
  unfold emitHeaderQueryBlock
  apply recValidTargets_append
  · apply recValidTargets_append
    · exact recZeroBank_targets e
    · apply expandFlatProg_targets
      · intro _ _ d idx
        exact headerAskBlock_targets (sTmp1 sys) (sTmp2 sys) (sTmp3 sys) (rScale1 sys) (rAux sys) (e d) (e idx)
      · unfold headerQueryBlockLen at hend; cases isMod2 <;> simp at hend <;> omega
  · cases isMod2
    · exact recValidTargets_cons trivial recValidTargets_nil
    · exact recValidTargets_cons trivial (recValidTargets_cons trivial recValidTargets_nil)

theorem emitHeaderQueryBlock_runs (sys : ContractingSystem)
    {prog : List (RecInstr (sysWords sys + 1))}
    {spec : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {Dom : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    {tag scale aux isBit pos bound basePc B : ℕ}
    {q : Query} (cq : CompiledQuery q)
    (e : Fin (cq.fsm.words + 1) ↪ Fin (sysWords sys + 1))
    (dst : Fin (sysWords sys + 1)) (usePos isMod2 : Bool)
    (he_ge : ∀ j, 18 ≤ (e j).val)
    (hscale_lt : scale < bound) (h2_lt : 2 < bound)
    (hB_hdr : (headerInput scale aux).length + 2 ≤ B)
    (hB_pos : (if usePos then pos else 0) + 2 ≤ B)
    (hB_word : B ^ cq.wordExp ≤ bound)
    (hslice : SliceAt prog (emitHeaderQueryBlock sys cq e dst usePos isMod2 basePc) basePc)
    {regs : Fin (sysWords sys + 1) → ℕ}
    (hb : ∀ r, regs r < bound)
    (hHdrLen : regs (rHdrLen sys) = scale + aux + 2)
    (hScale1 : regs (rScale1 sys) = scale + 1)
    (hAux : regs (rAux sys) = aux) :
    ∃ s ≤ (cq.fsm.words + 1) + 10 * B ^ cq.stepExp + 2, ∃ regsEnd,
      RecRunsProg prog spec Dom tag scale aux isBit pos bound
        basePc (basePc + headerQueryBlockLen cq isMod2) s regs regsEnd ∧
      regsEnd dst =
        (if isMod2 then (q.eval (headerInput scale aux) (if usePos then pos else 0)) % 2
         else q.eval (headerInput scale aux) (if usePos then pos else 0)) ∧
      (∀ r, r ∉ Set.range e → r ≠ dst → r ≠ sTmp1 sys → r ≠ sTmp2 sys → r ≠ sTmp3 sys →
        regsEnd r = regs r) := by
  have hb0 : 0 < bound := by omega
  have h2_le : 2 ≤ bound := by omega
  -- Split slice into 3 parts: zeroBank, expandFlatProg, finalize
  have hs_12 := hslice.append_left
  have hs_zero : SliceAt prog (recZeroBank e) basePc := hs_12.append_left
  have hs_exp : SliceAt prog
      (expandFlatProg e cq.fsm.prog (basePc + (cq.fsm.words + 1)) (rHdrLen sys) usePos 10
        (fun _ d idx => headerAskBlock (sTmp1 sys) (sTmp2 sys) (sTmp3 sys) (rScale1 sys) (rAux sys) (e d) (e idx)))
      (basePc + (cq.fsm.words + 1)) := by
    simpa [recZeroBank_length] using hs_12.append_right
  have hs_fin : SliceAt prog
      (if isMod2 then [.setConst (sTmp1 sys) 2, .arith .mod dst (e 0) (sTmp1 sys)]
       else [.copy dst (e 0)])
      (basePc + (cq.fsm.words + 1) + expOffset cq.fsm.prog 10 cq.fsm.prog.length) := by
    simpa [List.length_append, recZeroBank_length,
      expandFlatProg_length _ _ _ _ _ _ _ (fun _ _ _ => headerAskBlock_length ..),
      Nat.add_assoc] using hslice.append_right
  -- Step 1: zero bank e
  obtain ⟨r1, hrun1, hr1_zero, hr1_pres⟩ :=
    recZeroBank_runs (spec := spec) (Dom := Dom) (tag := tag) (scale := scale) (aux := aux)
      (isBit := isBit) (pos := pos) e hb0 hs_zero hb
  have hb1 : ∀ r, r1 r < bound := hrun1.end_bound
  have hnot_e : ∀ r : Fin (sysWords sys + 1), r.val < 18 → r ∉ Set.range e := by
    intro r hr ⟨j, hj⟩
    have := he_ge j
    have : (e j).val = r.val := congrArg Fin.val hj
    omega
  have hr1_hdr : r1 (rHdrLen sys) = (headerInput scale aux).length := by
    rw [hr1_pres _ (hnot_e _ (by simp)), hHdrLen, headerInput_length]
  have hr1_s1 : r1 (rScale1 sys) = scale + 1 := by
    rw [hr1_pres _ (hnot_e _ (by simp)), hScale1]
  have hr1_aux : r1 (rAux sys) = aux := by
    rw [hr1_pres _ (hnot_e _ (by simp)), hAux]
  -- Step 2: evaluate cq via expandFlatProg_runs
  obtain ⟨subSteps, hsubSteps_le, subEnd, hsubRun, hsubVal⟩ :=
    cq.evaluates (headerInput scale aux) (if usePos then pos else 0) B hB_hdr hB_pos
  have hcomp0 : r1 ∘ e = fun _ => 0 := funext hr1_zero
  have hsubRun' : cq.fsm.RunsTo (headerInput scale aux).length (headerInput scale aux).read
      (if usePos then pos else 0) bound subSteps (r1 ∘ e) subEnd := by
    rw [hcomp0]
    exact ⟨hsubRun.1.mono_bound hB_word, hsubRun.2⟩
  let Pres : Fin (sysWords sys + 1) → Prop := fun r =>
    r ∉ Set.range e ∧ r ≠ sTmp1 sys ∧ r ≠ sTmp2 sys ∧ r ≠ sTmp3 sys
  have hPres_disj : ∀ j, ¬ Pres (e j) := fun j h => h.1 ⟨j, rfl⟩
  have hPres_len : Pres (rHdrLen sys) :=
    ⟨hnot_e _ (by simp), fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp),
      fin_ne_of_val_ne (by simp)⟩
  have hPres_s1 : Pres (rScale1 sys) :=
    ⟨hnot_e _ (by simp), fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp),
      fin_ne_of_val_ne (by simp)⟩
  have hPres_aux : Pres (rAux sys) :=
    ⟨hnot_e _ (by simp), fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp),
      fin_ne_of_val_ne (by simp)⟩
  obtain ⟨hostSteps, hhostSteps_le, r2, hrun2, hr2_comp, hr2_pres⟩ :=
    expandFlatProg_runs (spec := spec) (Dom := Dom) (tag := tag) (scale := scale) (aux := aux)
      (isBit := isBit) (pos := pos) cq.validTargets e (rHdrLen sys) usePos 10 10 (by omega)
      (fun _ d idx => headerAskBlock (sTmp1 sys) (sTmp2 sys) (sTmp3 sys) (rScale1 sys) (rAux sys) (e d) (e idx))
      (fun _ _ _ => headerAskBlock_length ..) Pres hPres_disj hPres_len hs_exp hb1 hr1_hdr hsubRun'
      (by
        intro i _ d idx regsK _ hslK hbK hpresK
        have hidx_t1 : e idx ≠ sTmp1 sys := fin_ne_of_val_ne (by have := he_ge idx; simp; omega)
        have hidx_t2 : e idx ≠ sTmp2 sys := fin_ne_of_val_ne (by have := he_ge idx; simp; omega)
        have hidx_t3 : e idx ≠ sTmp3 sys := fin_ne_of_val_ne (by have := he_ge idx; simp; omega)
        obtain ⟨regs', hrunA, hansA, hpresA⟩ :=
          headerAskBlock_runs (spec := spec) (Dom := Dom) (tag := tag) (isBit := isBit) (pos := pos)
            (headerAsk_nodup sys) hidx_t1 hidx_t2 hidx_t3 hscale_lt h2_le
            hslK hbK (by rw [hpresK _ hPres_s1, hr1_s1]) (by rw [hpresK _ hPres_aux, hr1_aux])
        refine ⟨10, le_refl 10, regs', hrunA, ?_, ?_⟩
        · funext j
          by_cases hj : j = d
          · subst hj; simpa using hansA
          · have hne_d : e j ≠ e d := fun h => hj (e.injective h)
            have hne_t1 : e j ≠ sTmp1 sys := fin_ne_of_val_ne (by have := he_ge j; simp; omega)
            have hne_t2 : e j ≠ sTmp2 sys := fin_ne_of_val_ne (by have := he_ge j; simp; omega)
            have hne_t3 : e j ≠ sTmp3 sys := fin_ne_of_val_ne (by have := he_ge j; simp; omega)
            simp [Function.comp_apply, Function.update_of_ne hj, hpresA _ hne_d hne_t1 hne_t2 hne_t3]
        · intro r hr
          have hne_d : r ≠ e d := fun h => hr.1 ⟨d, h.symm⟩
          exact hpresA r hne_d hr.2.1 hr.2.2.1 hr.2.2.2)
  have hb2 : ∀ r, r2 r < bound := hrun2.end_bound
  have hr2_0 : r2 (e 0) = q.eval (headerInput scale aux) (if usePos then pos else 0) := by
    have := congrFun hr2_comp 0
    simpa [hsubVal] using this
  have hhost_bound : hostSteps ≤ 10 * B ^ cq.stepExp := by
    calc hostSteps ≤ subSteps * 10 := hhostSteps_le
      _ = 10 * subSteps := Nat.mul_comm _ _
      _ ≤ 10 * B ^ cq.stepExp := Nat.mul_le_mul_left 10 hsubSteps_le
  -- Step 3: finalize into dst
  cases isMod2 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hs_fin ⊢
    let r3 := Function.update r2 dst (r2 (e 0))
    have hb3 : ∀ r, r3 r < bound := update_lt_bound hb2 (hb2 (e 0))
    have hrun3 : RecRunsProg prog spec Dom tag scale aux isBit pos bound
        (basePc + (cq.fsm.words + 1) + expOffset cq.fsm.prog 10 cq.fsm.prog.length)
        (basePc + (cq.fsm.words + 1) + expOffset cq.fsm.prog 10 cq.fsm.prog.length + 1) 1 r2 r3 :=
      RecRunsProg.single hs_fin.single (fun _ _ _ _ _ h => by cases h) hb2 hb3
    have htot := (hrun1.trans hrun2).trans hrun3
    refine ⟨(cq.fsm.words + 1) + hostSteps + 1, by omega, r3, ?_, ?_, ?_⟩
    · simpa [headerQueryBlockLen, Nat.add_assoc] using htot
    · simp [r3, hr2_0]
    · intro r hre hrd h1 h2 h3
      have hr3 : r3 r = r2 r := by simp only [r3, Function.update_of_ne hrd]
      rw [hr3, hr2_pres r ⟨hre, h1, h2, h3⟩, hr1_pres r hre]
  | true =>
    simp only [↓reduceIte] at hs_fin ⊢
    let r3 := Function.update r2 (sTmp1 sys) 2
    have hb3 : ∀ r, r3 r < bound := update_lt_bound hb2 h2_lt
    have hrun3 : RecRunsProg prog spec Dom tag scale aux isBit pos bound
        (basePc + (cq.fsm.words + 1) + expOffset cq.fsm.prog 10 cq.fsm.prog.length)
        (basePc + (cq.fsm.words + 1) + expOffset cq.fsm.prog 10 cq.fsm.prog.length + 1) 1 r2 r3 :=
      RecRunsProg.single hs_fin.cons_head (fun _ _ _ _ _ h => by cases h) hb2 hb3
    have hr3_e0 : r3 (e 0) = r2 (e 0) := by
      have hne : e 0 ≠ sTmp1 sys := fin_ne_of_val_ne (by have := he_ge 0; simp only [sTmp1]; omega)
      simp only [r3, Function.update_of_ne hne]
    have hr3_t1 : r3 (sTmp1 sys) = 2 := Function.update_self ..
    have hmod_lt : r2 (e 0) % 2 < bound := lt_trans (Nat.mod_lt _ (by decide)) h2_lt
    let r4 := Function.update r3 dst (r2 (e 0) % 2)
    have hb4 : ∀ r, r4 r < bound := update_lt_bound hb3 hmod_lt
    have hrun4 : RecRunsProg prog spec Dom tag scale aux isBit pos bound
        (basePc + (cq.fsm.words + 1) + expOffset cq.fsm.prog 10 cq.fsm.prog.length + 1)
        (basePc + (cq.fsm.words + 1) + expOffset cq.fsm.prog 10 cq.fsm.prog.length + 2) 1 r3 r4 := by
      simpa [RecInstr.execWith, Arith.eval, hr3_e0, hr3_t1, r4] using
        RecRunsProg.single (spec := spec) (Dom := Dom) (tag := tag) (scale := scale)
          (aux := aux) (isBit := isBit) (pos := pos) hs_fin.cons_tail.cons_head
          (fun _ _ _ _ _ h => by cases h) hb3
          (by simpa [RecInstr.execWith, Arith.eval, hr3_e0, hr3_t1] using hb4)
    have htot := ((hrun1.trans hrun2).trans hrun3).trans hrun4
    refine ⟨(cq.fsm.words + 1) + hostSteps + 1 + 1, by omega, r4, ?_, ?_, ?_⟩
    · simpa [headerQueryBlockLen, Nat.add_assoc] using htot
    · simp [r4, hr2_0]
    · intro r hre hrd h1 h2 h3
      have hr4 : r4 r = r3 r := by simp only [r4, Function.update_of_ne hrd]
      have hr3 : r3 r = r2 r := by simp only [r3, Function.update_of_ne h1]
      rw [hr4, hr3, hr2_pres r ⟨hre, h1, h2, h3⟩, hr1_pres r hre]

/-! ### Child parameter computation (`emitChildParamsCode`) -/

/-- Compute `(rCTag, rCScale, rCAux)` for child slot `c` of `tag` on `headerInput scale aux`. -/
def emitChildParamsCode (sys : ContractingSystem) (tag : Fin sys.tags) (c : Fin sys.childCount)
    (basePc : ℕ) : List (RecInstr (sysWords sys + 1)) :=
  let b1 := emitHeaderQueryBlock sys (cqChildTag sys tag c)
    (eParam sys _ (childTag_words_le sys tag c)) (rCTag sys) false false basePc
  let p2 := basePc + headerQueryBlockLen (cqChildTag sys tag c) false
  let b2 := emitHeaderQueryBlock sys (cqChildScale sys tag c)
    (eParam sys _ (childScale_words_le sys tag c)) (rCScale sys) false false p2
  let p3 := p2 + headerQueryBlockLen (cqChildScale sys tag c) false
  let b3 := emitHeaderQueryBlock sys (cqChildAux sys tag c)
    (eParam sys _ (childAux_words_le sys tag c)) (rCAux sys) false false p3
  b1 ++ b2 ++ b3

def childParamsLen (sys : ContractingSystem) (tag : Fin sys.tags) (c : Fin sys.childCount) : ℕ :=
  headerQueryBlockLen (cqChildTag sys tag c) false +
  headerQueryBlockLen (cqChildScale sys tag c) false +
  headerQueryBlockLen (cqChildAux sys tag c) false

@[simp] theorem emitChildParamsCode_length (sys : ContractingSystem) (tag : Fin sys.tags)
    (c : Fin sys.childCount) (basePc : ℕ) :
    (emitChildParamsCode sys tag c basePc).length = childParamsLen sys tag c := by
  simp [emitChildParamsCode, childParamsLen, Nat.add_assoc]

theorem emitChildParamsCode_targets (sys : ContractingSystem) (tag : Fin sys.tags)
    (c : Fin sys.childCount) (basePc M : ℕ)
    (hend : basePc + childParamsLen sys tag c ≤ M) :
    recValidTargets (emitChildParamsCode sys tag c basePc) M := by
  unfold emitChildParamsCode
  unfold childParamsLen at hend
  apply recValidTargets_append
  · apply recValidTargets_append
    · exact emitHeaderQueryBlock_targets sys _ _ _ _ _ _ M (by omega)
    · exact emitHeaderQueryBlock_targets sys _ _ _ _ _ _ M (by omega)
  · exact emitHeaderQueryBlock_targets sys _ _ _ _ _ _ M (by omega)

/-- Registers preserved by `emitChildParamsCode`. -/
def ParamPres (sys : ContractingSystem) (r : Fin (sysWords sys + 1)) : Prop :=
  (r.val < 18 ∧ r ≠ sTmp1 sys ∧ r ≠ sTmp2 sys ∧ r ≠ sTmp3 sys ∧
    r ≠ rCTag sys ∧ r ≠ rCScale sys ∧ r ≠ rCAux sys) ∨
  18 + paramBankSize sys ≤ r.val

private theorem paramPres_not_in_eParam (sys : ContractingSystem) {n : ℕ}
    (hn : n ≤ paramBankSize sys) {r : Fin (sysWords sys + 1)} (hr : ParamPres sys r) :
    r ∉ Set.range (eParam sys n hn) := by
  apply not_mem_range_shiftEmb
  rcases hr with ⟨hlt, _⟩ | hge
  · exact Or.inl hlt
  · exact Or.inr (by omega)

theorem emitChildParamsCode_runs (sys : ContractingSystem)
    {prog : List (RecInstr (sysWords sys + 1))}
    {spec : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {Dom : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    {tagVal scale aux isBit pos bound basePc B : ℕ}
    (tag : Fin sys.tags) (c : Fin sys.childCount)
    (hscale_lt : scale < bound) (h2_lt : 2 < bound)
    (hB_hdr : (headerInput scale aux).length + 2 ≤ B)
    (hB_word : B ^ maxQWordExp sys ≤ bound)
    (hslice : SliceAt prog (emitChildParamsCode sys tag c basePc) basePc)
    {regs : Fin (sysWords sys + 1) → ℕ}
    (hb : ∀ r, regs r < bound)
    (hHdrLen : regs (rHdrLen sys) = scale + aux + 2)
    (hScale1 : regs (rScale1 sys) = scale + 1)
    (hAux : regs (rAux sys) = aux) :
    ∃ s ≤ (3 * paramBankSize sys + 36) * B ^ maxQStepExp sys, ∃ regsEnd,
      RecRunsProg prog spec Dom tagVal scale aux isBit pos bound
        basePc (basePc + childParamsLen sys tag c) s regs regsEnd ∧
      regsEnd (rCTag sys) = (sys.childTag tag c).eval (headerInput scale aux) 0 ∧
      regsEnd (rCScale sys) = (sys.childScale tag c).eval (headerInput scale aux) 0 ∧
      regsEnd (rCAux sys) = (sys.childAux tag c).eval (headerInput scale aux) 0 ∧
      (∀ r, ParamPres sys r → regsEnd r = regs r) := by
  have hB2 : 2 ≤ B := by omega
  have hB0 : 0 + 2 ≤ B := hB2
  have h1_SQ : 1 ≤ B ^ maxQStepExp sys := Nat.one_le_pow _ _ (by omega)
  let L1 := headerQueryBlockLen (cqChildTag sys tag c) false
  let L2 := headerQueryBlockLen (cqChildScale sys tag c) false
  let L3 := headerQueryBlockLen (cqChildAux sys tag c) false
  have hs12 := hslice.append_left
  have hs1 := hs12.append_left
  have hs2 := hs12.append_right.cast_base (b2 := basePc + L1) (by simp [L1])
  have hs3 := hslice.append_right.cast_base (b2 := basePc + L1 + L2) (by simp [L1, L2, Nat.add_assoc])
  have hW1 : B ^ (cqChildTag sys tag c).wordExp ≤ bound :=
    (Nat.pow_le_pow_right (by omega) (childTag_wordExp_le sys tag c)).trans hB_word
  have hW2 : B ^ (cqChildScale sys tag c).wordExp ≤ bound :=
    (Nat.pow_le_pow_right (by omega) (childScale_wordExp_le sys tag c)).trans hB_word
  have hW3 : B ^ (cqChildAux sys tag c).wordExp ≤ bound :=
    (Nat.pow_le_pow_right (by omega) (childAux_wordExp_le sys tag c)).trans hB_word
  have hS1 : B ^ (cqChildTag sys tag c).stepExp ≤ B ^ maxQStepExp sys :=
    Nat.pow_le_pow_right (by omega) (childTag_stepExp_le sys tag c)
  have hS2 : B ^ (cqChildScale sys tag c).stepExp ≤ B ^ maxQStepExp sys :=
    Nat.pow_le_pow_right (by omega) (childScale_stepExp_le sys tag c)
  have hS3 : B ^ (cqChildAux sys tag c).stepExp ≤ B ^ maxQStepExp sys :=
    Nat.pow_le_pow_right (by omega) (childAux_stepExp_le sys tag c)
  -- Block 1: childTag -> rCTag
  obtain ⟨s1, hs1_le, r1, hrun1, hr1_tag, hr1_pres⟩ :=
    emitHeaderQueryBlock_runs sys (spec := spec) (Dom := Dom) (tag := tagVal) (isBit := isBit)
      (pos := pos) (cqChildTag sys tag c) (eParam sys _ (childTag_words_le sys tag c))
      (rCTag sys) false false (fun j => by simp) hscale_lt h2_lt hB_hdr hB0 hW1 hs1 hb hHdrLen hScale1 hAux
  have hb1 : ∀ r, r1 r < bound := hrun1.end_bound
  have hr1_hdr : r1 (rHdrLen sys) = scale + aux + 2 := by
    rw [hr1_pres _ (not_mem_range_shiftEmb (Or.inl (by simp))) (fin_ne_of_val_ne (by simp))
      (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp)), hHdrLen]
  have hr1_s1 : r1 (rScale1 sys) = scale + 1 := by
    rw [hr1_pres _ (not_mem_range_shiftEmb (Or.inl (by simp))) (fin_ne_of_val_ne (by simp))
      (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp)), hScale1]
  have hr1_aux : r1 (rAux sys) = aux := by
    rw [hr1_pres _ (not_mem_range_shiftEmb (Or.inl (by simp))) (fin_ne_of_val_ne (by simp))
      (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp)), hAux]
  -- Block 2: childScale -> rCScale
  obtain ⟨s2, hs2_le, r2, hrun2, hr2_sc, hr2_pres⟩ :=
    emitHeaderQueryBlock_runs sys (spec := spec) (Dom := Dom) (tag := tagVal) (isBit := isBit)
      (pos := pos) (cqChildScale sys tag c) (eParam sys _ (childScale_words_le sys tag c))
      (rCScale sys) false false (fun j => by simp) hscale_lt h2_lt hB_hdr hB0 hW2 hs2 hb1 hr1_hdr hr1_s1 hr1_aux
  have hb2 : ∀ r, r2 r < bound := hrun2.end_bound
  have hr2_hdr : r2 (rHdrLen sys) = scale + aux + 2 := by
    rw [hr2_pres _ (not_mem_range_shiftEmb (Or.inl (by simp))) (fin_ne_of_val_ne (by simp))
      (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp)), hr1_hdr]
  have hr2_s1 : r2 (rScale1 sys) = scale + 1 := by
    rw [hr2_pres _ (not_mem_range_shiftEmb (Or.inl (by simp))) (fin_ne_of_val_ne (by simp))
      (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp)), hr1_s1]
  have hr2_aux : r2 (rAux sys) = aux := by
    rw [hr2_pres _ (not_mem_range_shiftEmb (Or.inl (by simp))) (fin_ne_of_val_ne (by simp))
      (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp)), hr1_aux]
  -- Block 3: childAux -> rCAux
  obtain ⟨s3, hs3_le, r3, hrun3, hr3_aux, hr3_pres⟩ :=
    emitHeaderQueryBlock_runs sys (spec := spec) (Dom := Dom) (tag := tagVal) (isBit := isBit)
      (pos := pos) (cqChildAux sys tag c) (eParam sys _ (childAux_words_le sys tag c))
      (rCAux sys) false false (fun j => by simp) hscale_lt h2_lt hB_hdr hB0 hW3 hs3 hb2 hr2_hdr hr2_s1 hr2_aux
  have htot := (hrun1.trans hrun2).trans hrun3
  have hsteps_le : s1 + s2 + s3 ≤ (3 * paramBankSize sys + 36) * B ^ maxQStepExp sys := by
    have hw1 := childTag_words_le sys tag c
    have hw2 := childScale_words_le sys tag c
    have hw3 := childAux_words_le sys tag c
    have hsum : s1 + s2 + s3 ≤ 3 * paramBankSize sys + 6 + 30 * B ^ maxQStepExp sys := by omega
    have hmul : 3 * paramBankSize sys + 6 ≤ (3 * paramBankSize sys + 6) * B ^ maxQStepExp sys :=
      Nat.le_mul_of_pos_right _ h1_SQ
    calc s1 + s2 + s3
      ≤ (3 * paramBankSize sys + 6) * B ^ maxQStepExp sys + 30 * B ^ maxQStepExp sys := by omega
      _ = (3 * paramBankSize sys + 36) * B ^ maxQStepExp sys := by rw [← Nat.add_mul]
  refine ⟨s1 + s2 + s3, hsteps_le, r3, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [childParamsLen, L1, L2, L3, Nat.add_assoc] using htot
  · rw [hr3_pres _ (not_mem_range_shiftEmb (Or.inl (by simp))) (fin_ne_of_val_ne (by simp))
        (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp)),
      hr2_pres _ (not_mem_range_shiftEmb (Or.inl (by simp))) (fin_ne_of_val_ne (by simp))
        (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp))]
    simpa using hr1_tag
  · rw [hr3_pres _ (not_mem_range_shiftEmb (Or.inl (by simp))) (fin_ne_of_val_ne (by simp))
        (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp))]
    simpa using hr2_sc
  · simpa using hr3_aux
  · intro r hr
    have hne_t1 : r ≠ sTmp1 sys := by
      rcases hr with ⟨_, h, _⟩ | hge; exact h; exact fin_ne_of_val_ne (by simp; omega)
    have hne_t2 : r ≠ sTmp2 sys := by
      rcases hr with ⟨_, _, h, _⟩ | hge; exact h; exact fin_ne_of_val_ne (by simp; omega)
    have hne_t3 : r ≠ sTmp3 sys := by
      rcases hr with ⟨_, _, _, h, _⟩ | hge; exact h; exact fin_ne_of_val_ne (by simp; omega)
    have hne_ct : r ≠ rCTag sys := by
      rcases hr with ⟨_, _, _, _, h, _⟩ | hge; exact h; exact fin_ne_of_val_ne (by simp; omega)
    have hne_cs : r ≠ rCScale sys := by
      rcases hr with ⟨_, _, _, _, _, h, _⟩ | hge; exact h; exact fin_ne_of_val_ne (by simp; omega)
    have hne_ca : r ≠ rCAux sys := by
      rcases hr with ⟨_, _, _, _, _, _, h⟩ | hge; exact h; exact fin_ne_of_val_ne (by simp; omega)
    rw [hr3_pres r (paramPres_not_in_eParam sys _ hr) hne_ca hne_t1 hne_t2 hne_t3,
      hr2_pres r (paramPres_not_in_eParam sys _ hr) hne_cs hne_t1 hne_t2 hne_t3,
      hr1_pres r (paramPres_not_in_eParam sys _ hr) hne_ct hne_t1 hne_t2 hne_t3]

/-! ### Computing `framedInput.length` (`emitComputeFramedLen`) -/

/-- Loop summing `2 * child_c.length + 1` into `rVLen` over a list of child slots `cs`. -/
def emitFramedLenLoop (sys : ContractingSystem) (tag : Fin sys.tags) :
    List (Fin sys.childCount) → ℕ → List (RecInstr (sysWords sys + 1))
  | [], _ => []
  | c :: rest, curPc =>
      emitChildParamsCode sys tag c curPc ++
      [ .setConst (rCIsBit sys) 0,
        .setConst (rCPos sys) 0,
        .callRec (rCTag sys) (rCScale sys) (rCAux sys) (rCIsBit sys) (rCPos sys),
        .arith .add (sTmp1 sys) (rRet sys) (rRet sys),
        .setConst (sTmp2 sys) 1,
        .arith .add (sTmp1 sys) (sTmp1 sys) (sTmp2 sys),
        .arith .add (rVLen sys) (rVLen sys) (sTmp1 sys) ] ++
      emitFramedLenLoop sys tag rest (curPc + childParamsLen sys tag c + 7)

def framedLenLoopLen (sys : ContractingSystem) (tag : Fin sys.tags)
    (cs : List (Fin sys.childCount)) : ℕ :=
  (cs.map fun c => childParamsLen sys tag c + 7).sum

@[simp] theorem emitFramedLenLoop_length (sys : ContractingSystem) (tag : Fin sys.tags)
    (cs : List (Fin sys.childCount)) (curPc : ℕ) :
    (emitFramedLenLoop sys tag cs curPc).length = framedLenLoopLen sys tag cs := by
  induction cs generalizing curPc with
  | nil => rfl
  | cons c rest ih =>
    simp [emitFramedLenLoop, framedLenLoopLen, ih]; omega

theorem emitFramedLenLoop_targets (sys : ContractingSystem) (tag : Fin sys.tags)
    (cs : List (Fin sys.childCount)) (curPc M : ℕ)
    (hend : curPc + framedLenLoopLen sys tag cs ≤ M) :
    recValidTargets (emitFramedLenLoop sys tag cs curPc) M := by
  induction cs generalizing curPc with
  | nil => exact recValidTargets_nil
  | cons c rest ih =>
    simp only [framedLenLoopLen, List.map_cons, List.sum_cons] at hend
    unfold emitFramedLenLoop
    apply recValidTargets_append
    · apply recValidTargets_append
      · exact emitChildParamsCode_targets sys tag c curPc M (by omega)
      · repeat (first | exact recValidTargets_nil | apply recValidTargets_cons trivial)
    · exact ih (curPc + childParamsLen sys tag c + 7) (by unfold framedLenLoopLen; omega)

theorem emitFramedLenLoop_runs (sys : ContractingSystem)
    {Inv : Fin sys.tags → ℕ → ℕ → Prop} (hval : sys.Valid Inv)
    {prog : List (RecInstr (sysWords sys + 1))}
    {tagVal scale aux isBit pos bound curPc B : ℕ}
    (tag : Fin sys.tags) (hinv : Inv tag scale aux) (hstep : sys.baseLimit ≤ scale)
    (hscale_lt : scale < bound) (h2_lt : 2 < bound)
    (hB_hdr : (headerInput scale aux).length + 2 ≤ B)
    (hB_word : B ^ maxQWordExp sys ≤ bound)
    (cs : List (Fin sys.childCount))
    (hslice : SliceAt prog (emitFramedLenLoop sys tag cs curPc) curPc)
    {regs : Fin (sysWords sys + 1) → ℕ}
    (hb : ∀ r, regs r < bound)
    (hHdrLen : regs (rHdrLen sys) = scale + aux + 2)
    (hScale1 : regs (rScale1 sys) = scale + 1)
    (hAux : regs (rAux sys) = aux)
    (hacc_lt : regs (rVLen sys) +
      (cs.map fun c => 2 * (sys.specOutput
        ⟨(sys.childTag tag c).eval (headerInput scale aux) 0, hval.child_tag_lt tag scale aux hinv hstep c⟩
        ((sys.childScale tag c).eval (headerInput scale aux) 0)
        ((sys.childAux tag c).eval (headerInput scale aux) 0)).length + 1).sum < bound) :
    ∃ s ≤ cs.length * ((3 * paramBankSize sys + 43) * B ^ maxQStepExp sys), ∃ regsEnd,
      RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
        curPc (curPc + framedLenLoopLen sys tag cs) s regs regsEnd ∧
      regsEnd (rVLen sys) = regs (rVLen sys) +
        (cs.map fun c => 2 * (sys.specOutput
          ⟨(sys.childTag tag c).eval (headerInput scale aux) 0, hval.child_tag_lt tag scale aux hinv hstep c⟩
          ((sys.childScale tag c).eval (headerInput scale aux) 0)
          ((sys.childAux tag c).eval (headerInput scale aux) 0)).length + 1).sum ∧
      regsEnd (rHdrLen sys) = scale + aux + 2 ∧
      regsEnd (rScale1 sys) = scale + 1 ∧
      regsEnd (rAux sys) = aux := by
  have h1_SQ : 1 ≤ B ^ maxQStepExp sys := Nat.one_le_pow _ _ (by omega)
  induction cs generalizing curPc regs with
  | nil =>
    exact ⟨0, by simp, regs, by simpa [framedLenLoopLen] using RecRunsProg.refl hb,
      by simp, hHdrLen, hScale1, hAux⟩
  | cons c rest ih =>
    simp only [List.map_cons, List.sum_cons] at hacc_lt ⊢
    let cTag := (sys.childTag tag c).eval (headerInput scale aux) 0
    let cScale := (sys.childScale tag c).eval (headerInput scale aux) 0
    let cAux := (sys.childAux tag c).eval (headerInput scale aux) 0
    have hcTag_lt : cTag < sys.tags := hval.child_tag_lt tag scale aux hinv hstep c
    have hcContract : (cScale + 2) ^ 2 ≤ scale + 2 := hval.child_contract tag scale aux hinv hstep c
    have hcInv : Inv ⟨cTag, hcTag_lt⟩ cScale cAux := hval.child_inv tag scale aux hinv hstep c
    let cLen := (sys.specOutput ⟨cTag, hcTag_lt⟩ cScale cAux).length
    have hV_new_lt : regs (rVLen sys) + (2 * cLen + 1) < bound := by
      dsimp only [cLen, cTag, cScale, cAux]; omega
    have hcLen_lt : cLen < bound := by omega
    have h2cLen_lt : cLen + cLen < bound := by omega
    have h2cLen1_lt : cLen + cLen + 1 < bound := by omega
    -- Slices
    have hs12 := hslice.append_left
    have hsP := hs12.append_left
    have hsBody : SliceAt prog
        [ .setConst (rCIsBit sys) 0,
          .setConst (rCPos sys) 0,
          .callRec (rCTag sys) (rCScale sys) (rCAux sys) (rCIsBit sys) (rCPos sys),
          .arith .add (sTmp1 sys) (rRet sys) (rRet sys),
          .setConst (sTmp2 sys) 1,
          .arith .add (sTmp1 sys) (sTmp1 sys) (sTmp2 sys),
          .arith .add (rVLen sys) (rVLen sys) (sTmp1 sys) ]
        (curPc + childParamsLen sys tag c) := by
      simpa using hs12.append_right
    have hsRest : SliceAt prog (emitFramedLenLoop sys tag rest (curPc + childParamsLen sys tag c + 7))
        (curPc + childParamsLen sys tag c + 7) := by
      simpa [Nat.add_assoc] using hslice.append_right
    -- 1. Compute child params
    obtain ⟨sP, hsP_le, rP, hrunP, hrP_tag, hrP_sc, hrP_aux, hrP_pres⟩ :=
      emitChildParamsCode_runs sys (spec := sys.specVal) (Dom := sys.Dom Inv) (tagVal := tagVal)
        (isBit := isBit) (pos := pos) tag c hscale_lt h2_lt hB_hdr hB_word hsP hb hHdrLen hScale1 hAux
    have hbP : ∀ r, rP r < bound := hrunP.end_bound
    have hrP_V : rP (rVLen sys) = regs (rVLen sys) :=
      hrP_pres _ (Or.inl ⟨by simp, fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp),
        fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp),
        fin_ne_of_val_ne (by simp)⟩)
    have hrP_hdr : rP (rHdrLen sys) = scale + aux + 2 := by
      rw [hrP_pres _ (Or.inl ⟨by simp, fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp),
        fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp),
        fin_ne_of_val_ne (by simp)⟩), hHdrLen]
    have hrP_s1 : rP (rScale1 sys) = scale + 1 := by
      rw [hrP_pres _ (Or.inl ⟨by simp, fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp),
        fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp),
        fin_ne_of_val_ne (by simp)⟩), hScale1]
    have hrP_a : rP (rAux sys) = aux := by
      rw [hrP_pres _ (Or.inl ⟨by simp, fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp),
        fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp),
        fin_ne_of_val_ne (by simp)⟩), hAux]
    -- 2. Execute the 7 body instructions
    let pB := curPc + childParamsLen sys tag c
    let r1 := Function.update rP (rCIsBit sys) 0
    let r2 := Function.update r1 (rCPos sys) 0
    let r3 := Function.update r2 ⟨0, NeZero.pos _⟩ cLen
    let r4 := Function.update r3 (sTmp1 sys) (cLen + cLen)
    let r5 := Function.update r4 (sTmp2 sys) 1
    let r6 := Function.update r5 (sTmp1 sys) (cLen + cLen + 1)
    let r7 := Function.update r6 (rVLen sys) (regs (rVLen sys) + (cLen + cLen + 1))
    have hb1 : ∀ r, r1 r < bound := update_lt_bound hbP (by omega)
    have hb2 : ∀ r, r2 r < bound := update_lt_bound hb1 (by omega)
    have hb3 : ∀ r, r3 r < bound := update_lt_bound hb2 hcLen_lt
    have hb4 : ∀ r, r4 r < bound := update_lt_bound hb3 h2cLen_lt
    have hb5 : ∀ r, r5 r < bound := update_lt_bound hb4 (by omega)
    have hb6 : ∀ r, r6 r < bound := update_lt_bound hb5 h2cLen1_lt
    have hb7 : ∀ r, r7 r < bound := update_lt_bound hb6 (by omega)
    have hs0 := RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
      (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
      hsBody.cons_head (fun _ _ _ _ _ h => by cases h) hbP hb1
    have hs1 := RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
      (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
      hsBody.cons_tail.cons_head (fun _ _ _ _ _ h => by cases h) hb1 hb2
    have hr2_tag : r2 (rCTag sys) = cTag := by
      simp [r2, r1, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCTag sys ≠ rCPos sys),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCTag sys ≠ rCIsBit sys), hrP_tag, cTag]
    have hr2_sc : r2 (rCScale sys) = cScale := by
      simp [r2, r1, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCScale sys ≠ rCPos sys),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCScale sys ≠ rCIsBit sys), hrP_sc, cScale]
    have hr2_aux : r2 (rCAux sys) = cAux := by
      simp [r2, r1, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCAux sys ≠ rCPos sys),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCAux sys ≠ rCIsBit sys), hrP_aux, cAux]
    have hr2_ib : r2 (rCIsBit sys) = 0 := by
      simp [r2, r1, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCIsBit sys ≠ rCPos sys)]
    have hr2_pos : r2 (rCPos sys) = 0 := by simp [r2]
    have hspec_c : sys.specVal (r2 (rCTag sys)) (r2 (rCScale sys)) (r2 (rCAux sys))
        (r2 (rCIsBit sys)) (r2 (rCPos sys)) = cLen := by
      rw [hr2_tag, hr2_sc, hr2_aux, hr2_ib, hr2_pos]
      simp [ContractingSystem.specVal, hcTag_lt, cLen]
    have hdom_c : sys.Dom Inv (r2 (rCTag sys)) (r2 (rCScale sys)) (r2 (rCAux sys))
        (r2 (rCIsBit sys)) (r2 (rCPos sys)) := by
      rw [hr2_tag, hr2_sc, hr2_aux, hr2_ib, hr2_pos]
      exact ⟨hcTag_lt, hcInv, Or.inl ⟨rfl, rfl⟩⟩
    have hs2 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
        (pB + 2) (pB + 3) 1 r2 r3 := by
      have hc := RecRunsProg.singleCall (spec := sys.specVal) (Dom := sys.Dom Inv)
        (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
        hsBody.cons_tail.cons_tail.cons_head hb2 (by rw [hspec_c]; exact hcLen_lt) hdom_c
        (by rw [hr2_sc]; exact hcContract)
      simpa [hspec_c, r3] using hc
    have hr3_ret : r3 (rRet sys) = cLen := by simp [r3, rRet]
    have hs3 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
        (pB + 3) (pB + 4) 1 r3 r4 := by
      simpa [RecInstr.execWith, Arith.eval, hr3_ret, r4] using
        RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
          (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
          hsBody.cons_tail.cons_tail.cons_tail.cons_head (fun _ _ _ _ _ h => by cases h) hb3
          (by simpa [RecInstr.execWith, Arith.eval, hr3_ret] using hb4)
    have hs4 := RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
      (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
      hsBody.cons_tail.cons_tail.cons_tail.cons_tail.cons_head
      (fun _ _ _ _ _ h => by cases h) hb4 hb5
    have hr5_t1 : r5 (sTmp1 sys) = cLen + cLen := by
      simp [r5, r4, Function.update_of_ne (fin_ne_of_val_ne (by simp) : sTmp1 sys ≠ sTmp2 sys)]
    have hr5_t2 : r5 (sTmp2 sys) = 1 := by simp [r5]
    have hs5 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
        (pB + 5) (pB + 6) 1 r5 r6 := by
      simpa [RecInstr.execWith, Arith.eval, hr5_t1, hr5_t2, r6] using
        RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
          (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
          hsBody.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_head
          (fun _ _ _ _ _ h => by cases h) hb5
          (by simpa [RecInstr.execWith, Arith.eval, hr5_t1, hr5_t2] using hb6)
    have hr6_V : r6 (rVLen sys) = regs (rVLen sys) := by
      simp only [r6, r5, r4, r3, r2, r1,
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rVLen sys ≠ sTmp1 sys),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rVLen sys ≠ sTmp2 sys),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rVLen sys ≠ ⟨0, NeZero.pos _⟩),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rVLen sys ≠ rCPos sys),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rVLen sys ≠ rCIsBit sys), hrP_V]
    have hr6_t1 : r6 (sTmp1 sys) = cLen + cLen + 1 := by simp [r6]
    have hs6 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
        (pB + 6) (pB + 7) 1 r6 r7 := by
      simpa [RecInstr.execWith, Arith.eval, hr6_V, hr6_t1, r7] using
        RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
          (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
          hsBody.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_head
          (fun _ _ _ _ _ h => by cases h) hb6
          (by simpa [RecInstr.execWith, Arith.eval, hr6_V, hr6_t1] using hb7)
    have hrunIter := ((((((hrunP.trans hs0).trans hs1).trans hs2).trans hs3).trans hs4).trans hs5).trans hs6
    have hr7_V : r7 (rVLen sys) = regs (rVLen sys) + (2 * cLen + 1) := by simp [r7]; omega
    have hr7_hdr : r7 (rHdrLen sys) = scale + aux + 2 := by
      simp only [r7, r6, r5, r4, r3, r2, r1,
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rHdrLen sys ≠ rVLen sys),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rHdrLen sys ≠ sTmp1 sys),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rHdrLen sys ≠ sTmp2 sys),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rHdrLen sys ≠ ⟨0, NeZero.pos _⟩),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rHdrLen sys ≠ rCPos sys),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rHdrLen sys ≠ rCIsBit sys), hrP_hdr]
    have hr7_s1 : r7 (rScale1 sys) = scale + 1 := by
      simp only [r7, r6, r5, r4, r3, r2, r1,
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rScale1 sys ≠ rVLen sys),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rScale1 sys ≠ sTmp1 sys),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rScale1 sys ≠ sTmp2 sys),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rScale1 sys ≠ ⟨0, NeZero.pos _⟩),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rScale1 sys ≠ rCPos sys),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rScale1 sys ≠ rCIsBit sys), hrP_s1]
    have hr7_a : r7 (rAux sys) = aux := by
      simp only [r7, r6, r5, r4, r3, r2, r1,
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rAux sys ≠ rVLen sys),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rAux sys ≠ sTmp1 sys),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rAux sys ≠ sTmp2 sys),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rAux sys ≠ ⟨0, NeZero.pos _⟩),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rAux sys ≠ rCPos sys),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rAux sys ≠ rCIsBit sys), hrP_a]
    -- 3. Recurse on rest
    obtain ⟨sRest, hsRest_le, rEnd, hrunRest, hrEnd_V, hrEnd_hdr, hrEnd_s1, hrEnd_a⟩ :=
      ih hsRest hb7 hr7_hdr hr7_s1 hr7_a (by rw [hr7_V]; dsimp only [cLen, cTag, cScale, cAux]; omega)
    have hstep1 : sP + 1 + 1 + 1 + 1 + 1 + 1 + 1 ≤ (3 * paramBankSize sys + 43) * B ^ maxQStepExp sys := by
      have h7 : 7 ≤ 7 * B ^ maxQStepExp sys := Nat.le_mul_of_pos_right 7 h1_SQ
      calc sP + 1 + 1 + 1 + 1 + 1 + 1 + 1
        ≤ (3 * paramBankSize sys + 36) * B ^ maxQStepExp sys + 7 * B ^ maxQStepExp sys := by omega
        _ = (3 * paramBankSize sys + 43) * B ^ maxQStepExp sys := by rw [← Nat.add_mul]
    refine ⟨sP + 1 + 1 + 1 + 1 + 1 + 1 + 1 + sRest, ?_, rEnd, ?_, ?_, hrEnd_hdr, hrEnd_s1, hrEnd_a⟩
    · rw [List.length_cons, Nat.add_mul rest.length 1, Nat.one_mul]; omega
    · simpa [framedLenLoopLen, Nat.add_assoc, pB] using hrunIter.trans hrunRest
    · rw [hrEnd_V, hr7_V]; dsimp only [cLen, cTag, cScale, cAux]; omega

/-- Compute `rVLen := (framedInput scale aux children).length`. -/
def emitComputeFramedLen (sys : ContractingSystem) (tag : Fin sys.tags) (basePc : ℕ) :
    List (RecInstr (sysWords sys + 1)) :=
  [.copy (rVLen sys) (rHdrLen sys)] ++
  emitFramedLenLoop sys tag (List.finRange sys.childCount) (basePc + 1)

def computeFramedLenLen (sys : ContractingSystem) (tag : Fin sys.tags) : ℕ :=
  1 + framedLenLoopLen sys tag (List.finRange sys.childCount)

@[simp] theorem emitComputeFramedLen_length (sys : ContractingSystem) (tag : Fin sys.tags) (basePc : ℕ) :
    (emitComputeFramedLen sys tag basePc).length = computeFramedLenLen sys tag := by
  simp [emitComputeFramedLen, computeFramedLenLen]; omega

theorem emitComputeFramedLen_targets (sys : ContractingSystem) (tag : Fin sys.tags) (basePc M : ℕ)
    (hend : basePc + computeFramedLenLen sys tag ≤ M) :
    recValidTargets (emitComputeFramedLen sys tag basePc) M := by
  unfold emitComputeFramedLen
  apply recValidTargets_append
  · exact recValidTargets_cons trivial recValidTargets_nil
  · exact emitFramedLenLoop_targets sys tag _ (basePc + 1) M (by unfold computeFramedLenLen at hend; omega)

/-! ### Framed virtual-tape bit handler (`emitFramedBitHandler`) -/

/-- Registers preserved across `emitFramedBitHandler`. -/
def HandlerPres (sys : ContractingSystem) (r : Fin (sysWords sys + 1)) : Prop :=
  r = rVLen sys ∨ r = rRetSite sys ∨ r = rHdrLen sys ∨ r = rScale1 sys ∨ r = rAux sys ∨
    18 + paramBankSize sys ≤ r.val

private theorem handlerPres_imp_paramPres (sys : ContractingSystem) {r : Fin (sysWords sys + 1)}
    (hr : HandlerPres sys r) : ParamPres sys r := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | hge
  · exact Or.inl ⟨by simp, fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp),
      fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp),
      fin_ne_of_val_ne (by simp)⟩
  · exact Or.inl ⟨by simp, fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp),
      fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp),
      fin_ne_of_val_ne (by simp)⟩
  · exact Or.inl ⟨by simp, fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp),
      fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp),
      fin_ne_of_val_ne (by simp)⟩
  · exact Or.inl ⟨by simp, fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp),
      fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp),
      fin_ne_of_val_ne (by simp)⟩
  · exact Or.inl ⟨by simp, fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp),
      fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp),
      fin_ne_of_val_ne (by simp)⟩
  · exact Or.inr hge

private theorem handlerPres_ne_of_val (sys : ContractingSystem) {r : Fin (sysWords sys + 1)}
    (hr : HandlerPres sys r) {d : Fin (sysWords sys + 1)}
    (hd : d.val < 18 ∧ d.val ≠ 4 ∧ d.val ≠ 7 ∧ d.val ≠ 15 ∧ d.val ≠ 16 ∧ d.val ≠ 17) :
    r ≠ d := by
  intro h; subst h
  rcases hr with rfl | rfl | rfl | rfl | rfl | hge
  all_goals (simp at hd; try omega)

/-- Loop scanning child blocks in `framedInput` starting at `rOffset` and jumping to `dispatchPc`
with `rBitAns := bit.toNat`. -/
def emitFramedBitLoop (sys : ContractingSystem) (tag : Fin sys.tags) :
    List (Fin sys.childCount) → ℕ → ℕ → List (RecInstr (sysWords sys + 1))
  | [], _, dispatchPc =>
      [ .setConst (rBitAns sys) 0,
        .jump dispatchPc ]
  | c :: rest, curPc, dispatchPc =>
      let pB := curPc + childParamsLen sys tag c
      emitChildParamsCode sys tag c curPc ++
      [ .setConst (rCIsBit sys) 0,                                                     -- pB + 0
        .setConst (rCPos sys) 0,                                                       -- pB + 1
        .callRec (rCTag sys) (rCScale sys) (rCAux sys) (rCIsBit sys) (rCPos sys),      -- pB + 2
        .copy (rChildLen sys) (rRet sys),                                              -- pB + 3
        .setConst (sTmp1 sys) 1,                                                       -- pB + 4
        .arith .add (sTmp2 sys) (rChildLen sys) (sTmp1 sys),                           -- pB + 5
        .arith .less (sTmp3 sys) (rOffset sys) (sTmp2 sys),                            -- pB + 6
        .branchZero (sTmp3 sys) (pB + 10),                                             -- pB + 7
        .arith .less (rBitAns sys) (rOffset sys) (rChildLen sys),                      -- pB + 8
        .jump dispatchPc,                                                              -- pB + 9
        .arith .add (sTmp3 sys) (sTmp2 sys) (rChildLen sys),                           -- pB + 10
        .arith .less (sTmp1 sys) (rOffset sys) (sTmp3 sys),                            -- pB + 11
        .branchZero (sTmp1 sys) (pB + 18),                                             -- pB + 12
        .arith .sub (rCPos sys) (rOffset sys) (sTmp2 sys),                             -- pB + 13
        .setConst (rCIsBit sys) 1,                                                     -- pB + 14
        .callRec (rCTag sys) (rCScale sys) (rCAux sys) (rCIsBit sys) (rCPos sys),      -- pB + 15
        .copy (rBitAns sys) (rRet sys),                                                -- pB + 16
        .jump dispatchPc,                                                              -- pB + 17
        .arith .sub (rOffset sys) (rOffset sys) (sTmp3 sys) ] ++                       -- pB + 18
      emitFramedBitLoop sys tag rest (pB + 19) dispatchPc

def framedBitLoopLen (sys : ContractingSystem) (tag : Fin sys.tags)
    (cs : List (Fin sys.childCount)) : ℕ :=
  2 + (cs.map fun c => childParamsLen sys tag c + 19).sum

@[simp] theorem emitFramedBitLoop_length (sys : ContractingSystem) (tag : Fin sys.tags)
    (cs : List (Fin sys.childCount)) (curPc dispatchPc : ℕ) :
    (emitFramedBitLoop sys tag cs curPc dispatchPc).length = framedBitLoopLen sys tag cs := by
  induction cs generalizing curPc with
  | nil => rfl
  | cons c rest ih =>
    simp only [emitFramedBitLoop, framedBitLoopLen, List.length_append, emitChildParamsCode_length,
      List.length_cons, List.length_nil, ih, List.map_cons, List.sum_cons]
    omega

theorem emitFramedBitLoop_targets (sys : ContractingSystem) (tag : Fin sys.tags)
    (cs : List (Fin sys.childCount)) (curPc dispatchPc M : ℕ)
    (hdisp : dispatchPc ≤ M)
    (hend : curPc + framedBitLoopLen sys tag cs ≤ M) :
    recValidTargets (emitFramedBitLoop sys tag cs curPc dispatchPc) M := by
  induction cs generalizing curPc with
  | nil =>
    exact recValidTargets_cons trivial (recValidTargets_cons hdisp recValidTargets_nil)
  | cons c rest ih =>
    simp only [framedBitLoopLen, List.map_cons, List.sum_cons] at hend
    unfold emitFramedBitLoop
    apply recValidTargets_append
    · apply recValidTargets_append
      · exact emitChildParamsCode_targets sys tag c curPc M (by omega)
      · exact recValidTargets_cons trivial (recValidTargets_cons trivial
          (recValidTargets_cons trivial (recValidTargets_cons trivial
          (recValidTargets_cons trivial (recValidTargets_cons trivial
          (recValidTargets_cons trivial (recValidTargets_cons (by omega)
          (recValidTargets_cons trivial (recValidTargets_cons hdisp
          (recValidTargets_cons trivial (recValidTargets_cons trivial
          (recValidTargets_cons (by omega) (recValidTargets_cons trivial
          (recValidTargets_cons trivial (recValidTargets_cons trivial
          (recValidTargets_cons trivial (recValidTargets_cons hdisp
          (recValidTargets_cons trivial recValidTargets_nil))))))))))))))))))
    · exact ih (curPc + childParamsLen sys tag c + 19) (by unfold framedBitLoopLen; omega)

theorem emitFramedBitLoop_runs (sys : ContractingSystem)
    {Inv : Fin sys.tags → ℕ → ℕ → Prop} (hval : sys.Valid Inv)
    {prog : List (RecInstr (sysWords sys + 1))}
    {tagVal scale aux isBit pos bound curPc dispatchPc B : ℕ}
    (tag : Fin sys.tags) (hinv : Inv tag scale aux) (hstep : sys.baseLimit ≤ scale)
    (hscale_lt : scale < bound) (h2_lt : 2 < bound)
    (hB_hdr : (headerInput scale aux).length + 2 ≤ B)
    (hB_word : B ^ maxQWordExp sys ≤ bound)
    (hChildBnd : ∀ c : Fin sys.childCount,
      2 * (sys.specOutput
        ⟨(sys.childTag tag c).eval (headerInput scale aux) 0, hval.child_tag_lt tag scale aux hinv hstep c⟩
        ((sys.childScale tag c).eval (headerInput scale aux) 0)
        ((sys.childAux tag c).eval (headerInput scale aux) 0)).length + 1 < bound)
    (cs : List (Fin sys.childCount))
    (hslice : SliceAt prog (emitFramedBitLoop sys tag cs curPc dispatchPc) curPc)
    {regs : Fin (sysWords sys + 1) → ℕ}
    (hb : ∀ r, regs r < bound)
    (hHdrLen : regs (rHdrLen sys) = scale + aux + 2)
    (hScale1 : regs (rScale1 sys) = scale + 1)
    (hAux : regs (rAux sys) = aux) :
    ∃ s ≤ 2 + cs.length * ((3 * paramBankSize sys + 55) * B ^ maxQStepExp sys), ∃ regsEnd,
      RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
        curPc dispatchPc s regs regsEnd ∧
      regsEnd (rBitAns sys) =
        ((appendInputs (cs.map fun c => framedChild (sys.specOutput
          ⟨(sys.childTag tag c).eval (headerInput scale aux) 0, hval.child_tag_lt tag scale aux hinv hstep c⟩
          ((sys.childScale tag c).eval (headerInput scale aux) 0)
          ((sys.childAux tag c).eval (headerInput scale aux) 0)))).read (regs (rOffset sys))).toNat ∧
      (∀ r, HandlerPres sys r → regsEnd r = regs r) := by
  have h1_SQ : 1 ≤ B ^ maxQStepExp sys := Nat.one_le_pow _ _ (by omega)
  induction cs generalizing curPc regs with
  | nil =>
    let r1 := Function.update regs (rBitAns sys) 0
    have hb1 : ∀ r, r1 r < bound := update_lt_bound hb (by omega)
    have hs0 := RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
      (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
      hslice.cons_head (fun _ _ _ _ _ h => by cases h) hb hb1
    have hs1 := RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
      (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
      hslice.cons_tail.cons_head (fun _ _ _ _ _ h => by cases h) hb1 hb1
    refine ⟨2, by simp, r1, hs0.trans hs1, by simp [r1, appendInputs_read_nil], ?_⟩
    intro r hr
    simp only [r1, Function.update_of_ne (handlerPres_ne_of_val sys hr (d := rBitAns sys) (by simp))]
  | cons c rest ih =>
    let cTag := (sys.childTag tag c).eval (headerInput scale aux) 0
    let cScale := (sys.childScale tag c).eval (headerInput scale aux) 0
    let cAux := (sys.childAux tag c).eval (headerInput scale aux) 0
    have hcTag_lt : cTag < sys.tags := hval.child_tag_lt tag scale aux hinv hstep c
    have hcContract : (cScale + 2) ^ 2 ≤ scale + 2 := hval.child_contract tag scale aux hinv hstep c
    have hcInv : Inv ⟨cTag, hcTag_lt⟩ cScale cAux := hval.child_inv tag scale aux hinv hstep c
    let childT := sys.specOutput ⟨cTag, hcTag_lt⟩ cScale cAux
    let cLen := childT.length
    have h2c1_lt : 2 * cLen + 1 < bound := hChildBnd c
    have hcLen_lt : cLen < bound := by omega
    have hcLen1_lt : cLen + 1 < bound := by omega
    let off := regs (rOffset sys)
    have hoff_lt : off < bound := hb (rOffset sys)
    -- Slices
    let pB := curPc + childParamsLen sys tag c
    have hs12 := hslice.append_left
    have hsP := hs12.append_left
    have hsBody := hs12.append_right.cast_base (b2 := pB) (by simp [pB])
    have hsRest : SliceAt prog (emitFramedBitLoop sys tag rest (pB + 19) dispatchPc) (pB + 19) := by
      simpa [pB, Nat.add_assoc] using hslice.append_right
    -- 1. Compute child params
    obtain ⟨sP, hsP_le, rP, hrunP, hrP_tag, hrP_sc, hrP_aux, hrP_pres⟩ :=
      emitChildParamsCode_runs sys (spec := sys.specVal) (Dom := sys.Dom Inv) (tagVal := tagVal)
        (isBit := isBit) (pos := pos) tag c hscale_lt h2_lt hB_hdr hB_word hsP hb hHdrLen hScale1 hAux
    have hbP : ∀ r, rP r < bound := hrunP.end_bound
    have hrP_off : rP (rOffset sys) = off :=
      hrP_pres _ (Or.inl ⟨by simp, fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp),
        fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp), fin_ne_of_val_ne (by simp),
        fin_ne_of_val_ne (by simp)⟩)
    -- 2. Execute pB+0 .. pB+6 (fetch childLen and test off < cLen + 1)
    let r1 := Function.update rP (rCIsBit sys) 0
    let r2 := Function.update r1 (rCPos sys) 0
    let r3 := Function.update r2 ⟨0, NeZero.pos _⟩ cLen
    let r4 := Function.update r3 (rChildLen sys) cLen
    let r5 := Function.update r4 (sTmp1 sys) 1
    let r6 := Function.update r5 (sTmp2 sys) (cLen + 1)
    let bPref := if off < cLen + 1 then 1 else 0
    let r7 := Function.update r6 (sTmp3 sys) bPref
    have hb1 : ∀ r, r1 r < bound := update_lt_bound hbP (by omega)
    have hb2 : ∀ r, r2 r < bound := update_lt_bound hb1 (by omega)
    have hb3 : ∀ r, r3 r < bound := update_lt_bound hb2 hcLen_lt
    have hb4 : ∀ r, r4 r < bound := update_lt_bound hb3 hcLen_lt
    have hb5 : ∀ r, r5 r < bound := update_lt_bound hb4 (by omega)
    have hb6 : ∀ r, r6 r < bound := update_lt_bound hb5 hcLen1_lt
    have hb7 : ∀ r, r7 r < bound := update_lt_bound hb6 (by dsimp [bPref]; split <;> omega)
    have hs0 := RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
      (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
      hsBody.cons_head (fun _ _ _ _ _ h => by cases h) hbP hb1
    have hs1 := RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
      (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
      hsBody.cons_tail.cons_head (fun _ _ _ _ _ h => by cases h) hb1 hb2
    have hr2_tag : r2 (rCTag sys) = cTag := by
      simp [r2, r1, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCTag sys ≠ rCPos sys),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCTag sys ≠ rCIsBit sys), hrP_tag, cTag]
    have hr2_sc : r2 (rCScale sys) = cScale := by
      simp [r2, r1, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCScale sys ≠ rCPos sys),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCScale sys ≠ rCIsBit sys), hrP_sc, cScale]
    have hr2_aux : r2 (rCAux sys) = cAux := by
      simp [r2, r1, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCAux sys ≠ rCPos sys),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCAux sys ≠ rCIsBit sys), hrP_aux, cAux]
    have hr2_ib : r2 (rCIsBit sys) = 0 := by
      simp [r2, r1, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCIsBit sys ≠ rCPos sys)]
    have hr2_pos : r2 (rCPos sys) = 0 := by simp [r2]
    have hspec_len : sys.specVal (r2 (rCTag sys)) (r2 (rCScale sys)) (r2 (rCAux sys))
        (r2 (rCIsBit sys)) (r2 (rCPos sys)) = cLen := by
      rw [hr2_tag, hr2_sc, hr2_aux, hr2_ib, hr2_pos]
      simp [ContractingSystem.specVal, hcTag_lt, cLen, childT]
    have hdom_len : sys.Dom Inv (r2 (rCTag sys)) (r2 (rCScale sys)) (r2 (rCAux sys))
        (r2 (rCIsBit sys)) (r2 (rCPos sys)) := by
      rw [hr2_tag, hr2_sc, hr2_aux, hr2_ib, hr2_pos]
      exact ⟨hcTag_lt, hcInv, Or.inl ⟨rfl, rfl⟩⟩
    have hs2 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
        (pB + 2) (pB + 3) 1 r2 r3 := by
      simpa [hspec_len, r3] using
        RecRunsProg.singleCall (spec := sys.specVal) (Dom := sys.Dom Inv)
          (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
          hsBody.cons_tail.cons_tail.cons_head hb2 (by rw [hspec_len]; exact hcLen_lt) hdom_len
          (by rw [hr2_sc]; exact hcContract)
    have hr3_ret : r3 (rRet sys) = cLen := by simp [r3, rRet]
    have hs3 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
        (pB + 3) (pB + 4) 1 r3 r4 := by
      simpa [RecInstr.execWith, hr3_ret, r4] using
        RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
          (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
          hsBody.cons_tail.cons_tail.cons_tail.cons_head (fun _ _ _ _ _ h => by cases h) hb3
          (by simpa [RecInstr.execWith, hr3_ret] using hb4)
    have hs4 := RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
      (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
      hsBody.cons_tail.cons_tail.cons_tail.cons_tail.cons_head
      (fun _ _ _ _ _ h => by cases h) hb4 hb5
    have hr5_cl : r5 (rChildLen sys) = cLen := by
      simp [r5, r4, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rChildLen sys ≠ sTmp1 sys)]
    have hr5_t1 : r5 (sTmp1 sys) = 1 := by simp [r5]
    have hs5 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
        (pB + 5) (pB + 6) 1 r5 r6 := by
      simpa [RecInstr.execWith, Arith.eval, hr5_cl, hr5_t1, r6] using
        RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
          (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
          hsBody.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_head
          (fun _ _ _ _ _ h => by cases h) hb5
          (by simpa [RecInstr.execWith, Arith.eval, hr5_cl, hr5_t1] using hb6)
    have hr6_off : r6 (rOffset sys) = off := by
      simp only [r6, r5, r4, r3, r2, r1,
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rOffset sys ≠ sTmp2 sys),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rOffset sys ≠ sTmp1 sys),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rOffset sys ≠ rChildLen sys),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rOffset sys ≠ ⟨0, NeZero.pos _⟩),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rOffset sys ≠ rCPos sys),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rOffset sys ≠ rCIsBit sys), hrP_off]
    have hr6_t2 : r6 (sTmp2 sys) = cLen + 1 := by simp [r6]
    have hs6 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
        (pB + 6) (pB + 7) 1 r6 r7 := by
      simpa [RecInstr.execWith, Arith.eval, hr6_off, hr6_t2, r7, bPref] using
        RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
          (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
          hsBody.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_head
          (fun _ _ _ _ _ h => by cases h) hb6
          (by simpa [RecInstr.execWith, Arith.eval, hr6_off, hr6_t2, bPref] using hb7)
    have hpre := ((((((hrunP.trans hs0).trans hs1).trans hs2).trans hs3).trans hs4).trans hs5).trans hs6
    have hr7_pres : ∀ r, HandlerPres sys r → r7 r = regs r := by
      intro r hr
      simp only [r7, r6, r5, r4, r3, r2, r1,
        Function.update_of_ne (handlerPres_ne_of_val sys hr (d := sTmp3 sys) (by simp)),
        Function.update_of_ne (handlerPres_ne_of_val sys hr (d := sTmp2 sys) (by simp)),
        Function.update_of_ne (handlerPres_ne_of_val sys hr (d := sTmp1 sys) (by simp)),
        Function.update_of_ne (handlerPres_ne_of_val sys hr (d := rChildLen sys) (by simp)),
        Function.update_of_ne (handlerPres_ne_of_val sys hr (d := ⟨0, NeZero.pos _⟩) (by simp)),
        Function.update_of_ne (handlerPres_ne_of_val sys hr (d := rCPos sys) (by simp)),
        Function.update_of_ne (handlerPres_ne_of_val sys hr (d := rCIsBit sys) (by simp))]
      exact hrP_pres r (handlerPres_imp_paramPres sys hr)
    have hr7_off : r7 (rOffset sys) = off := by
      simp [r7, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rOffset sys ≠ sTmp3 sys), hr6_off]
    have hr7_cl : r7 (rChildLen sys) = cLen := by
      simp [r7, r6,
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rChildLen sys ≠ sTmp3 sys),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rChildLen sys ≠ sTmp2 sys), hr5_cl]
    have hr7_t2 : r7 (sTmp2 sys) = cLen + 1 := by
      simp [r7, Function.update_of_ne (fin_ne_of_val_ne (by simp) : sTmp2 sys ≠ sTmp3 sys), hr6_t2]
    have hsBody7 := hsBody.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail
    -- Branch 1: off < cLen + 1 (length prefix of child c)
    by_cases hpref : off < cLen + 1
    · have ht3_nz : r7 (sTmp3 sys) ≠ 0 := by simp [r7, bPref, hpref]
      have hs7 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
          (pB + 7) (pB + 8) 1 r7 r7 := by
        simpa [RecInstr.execWith, ht3_nz] using
          RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
            (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
            hsBody7.cons_head (fun _ _ _ _ _ h => by cases h) hb7 hb7
      let ans := if off < cLen then 1 else 0
      let r8 := Function.update r7 (rBitAns sys) ans
      have hb8 : ∀ r, r8 r < bound := update_lt_bound hb7 (by dsimp [ans]; split <;> omega)
      have hs8 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
          (pB + 8) (pB + 9) 1 r7 r8 := by
        simpa [RecInstr.execWith, Arith.eval, hr7_off, hr7_cl, r8, ans] using
          RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
            (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
            hsBody7.cons_tail.cons_head (fun _ _ _ _ _ h => by cases h) hb7
            (by simpa [RecInstr.execWith, Arith.eval, hr7_off, hr7_cl, ans] using hb8)
      have hs9 := RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
        (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
        hsBody7.cons_tail.cons_tail.cons_head (fun _ _ _ _ _ h => by cases h) hb8 hb8
      have htot := ((hpre.trans hs7).trans hs8).trans hs9
      have hst : sP + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 ≤
          2 + (c :: rest).length * ((3 * paramBankSize sys + 55) * B ^ maxQStepExp sys) := by
        have h19 : 19 ≤ 19 * B ^ maxQStepExp sys := Nat.le_mul_of_pos_right 19 h1_SQ
        rw [List.length_cons, Nat.add_mul rest.length 1, Nat.one_mul]
        have : (3 * paramBankSize sys + 36) * B ^ maxQStepExp sys + 19 * B ^ maxQStepExp sys =
            (3 * paramBankSize sys + 55) * B ^ maxQStepExp sys := by rw [← Nat.add_mul]
        omega
      refine ⟨_, hst, r8, htot, ?_, ?_⟩
      · have hlt_fc : off < (framedChild childT).length := by rw [framedChild_length]; omega
        simp only [r8, Function.update_self, List.map_cons, appendInputs_read_cons]
        change ans = ((if off < (framedChild childT).length then (framedChild childT).read off else _)).toNat
        rw [if_pos hlt_fc, framedChild_read, if_pos hpref]
        by_cases hlt : off < cLen <;> simp [ans, hlt, cLen]
      · intro r hr
        have h8 : r8 r = r7 r := by
          simp only [r8, Function.update_of_ne (handlerPres_ne_of_val sys hr (d := rBitAns sys) (by simp))]
        rw [h8, hr7_pres r hr]
    · -- Branch 2: off ≥ cLen + 1 -> jump to pB + 10
      have ht3_z : r7 (sTmp3 sys) = 0 := by simp [r7, bPref, hpref]
      have hs7 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
          (pB + 7) (pB + 10) 1 r7 r7 := by
        simpa [RecInstr.execWith, ht3_z] using
          RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
            (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
            hsBody7.cons_head (fun _ _ _ _ _ h => by cases h) hb7 hb7
      have hsBody10 := hsBody7.cons_tail.cons_tail.cons_tail
      let r10 := Function.update r7 (sTmp3 sys) (2 * cLen + 1)
      let bIn := if off < 2 * cLen + 1 then 1 else 0
      let r11 := Function.update r10 (sTmp1 sys) bIn
      have hb10 : ∀ r, r10 r < bound := update_lt_bound hb7 h2c1_lt
      have hb11 : ∀ r, r11 r < bound := update_lt_bound hb10 (by dsimp [bIn]; split <;> omega)
      have hs10 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
          (pB + 10) (pB + 11) 1 r7 r10 := by
        have hadd : (cLen + 1) + cLen = 2 * cLen + 1 := by omega
        simpa [RecInstr.execWith, Arith.eval, hr7_t2, hr7_cl, hadd, r10] using
          RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
            (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
            hsBody10.cons_head (fun _ _ _ _ _ h => by cases h) hb7
            (by simpa [RecInstr.execWith, Arith.eval, hr7_t2, hr7_cl, hadd] using hb10)
      have hr10_off : r10 (rOffset sys) = off := by
        simp [r10, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rOffset sys ≠ sTmp3 sys), hr7_off]
      have hr10_t3 : r10 (sTmp3 sys) = 2 * cLen + 1 := by simp [r10]
      have hs11 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
          (pB + 11) (pB + 12) 1 r10 r11 := by
        simpa [RecInstr.execWith, Arith.eval, hr10_off, hr10_t3, r11, bIn] using
          RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
            (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
            hsBody10.cons_tail.cons_head (fun _ _ _ _ _ h => by cases h) hb10
            (by simpa [RecInstr.execWith, Arith.eval, hr10_off, hr10_t3, bIn] using hb11)
      have hpre12 := ((hpre.trans hs7).trans hs10).trans hs11
      have hr11_pres : ∀ r, HandlerPres sys r → r11 r = regs r := by
        intro r hr
        simp only [r11, r10,
          Function.update_of_ne (handlerPres_ne_of_val sys hr (d := sTmp1 sys) (by simp)),
          Function.update_of_ne (handlerPres_ne_of_val sys hr (d := sTmp3 sys) (by simp))]
        exact hr7_pres r hr
      have hsBody12 := hsBody10.cons_tail.cons_tail
      -- Branch 2a: off < 2 * cLen + 1 (payload bit of child c!)
      by_cases hin : off < 2 * cLen + 1
      · have ht1_nz : r11 (sTmp1 sys) ≠ 0 := by simp [r11, bIn, hin]
        have hs12 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
            (pB + 12) (pB + 13) 1 r11 r11 := by
          simpa [RecInstr.execWith, ht1_nz] using
            RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
              (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
              hsBody12.cons_head (fun _ _ _ _ _ h => by cases h) hb11 hb11
        let cPos := off - (cLen + 1)
        have hcPos_lt_len : cPos < cLen := by omega
        have hcPos_lt : cPos < bound := lt_trans hcPos_lt_len hcLen_lt
        let bitAns := (childT.read cPos).toNat
        have hbitAns_lt : bitAns < bound := by
          dsimp [bitAns]; cases childT.read cPos <;> simp <;> omega
        let r13 := Function.update r11 (rCPos sys) cPos
        let r14 := Function.update r13 (rCIsBit sys) 1
        let r15 := Function.update r14 ⟨0, NeZero.pos _⟩ bitAns
        let r16 := Function.update r15 (rBitAns sys) bitAns
        have hb13 : ∀ r, r13 r < bound := update_lt_bound hb11 hcPos_lt
        have hb14 : ∀ r, r14 r < bound := update_lt_bound hb13 (by omega)
        have hb15 : ∀ r, r15 r < bound := update_lt_bound hb14 hbitAns_lt
        have hb16 : ∀ r, r16 r < bound := update_lt_bound hb15 hbitAns_lt
        have hr11_off : r11 (rOffset sys) = off := by
          simp [r11, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rOffset sys ≠ sTmp1 sys), hr10_off]
        have hr11_t2 : r11 (sTmp2 sys) = cLen + 1 := by
          simp [r11, r10,
            Function.update_of_ne (fin_ne_of_val_ne (by simp) : sTmp2 sys ≠ sTmp1 sys),
            Function.update_of_ne (fin_ne_of_val_ne (by simp) : sTmp2 sys ≠ sTmp3 sys), hr7_t2]
        have hs13 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
            (pB + 13) (pB + 14) 1 r11 r13 := by
          simpa [RecInstr.execWith, Arith.eval, hr11_off, hr11_t2, r13, cPos] using
            RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
              (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
              hsBody12.cons_tail.cons_head (fun _ _ _ _ _ h => by cases h) hb11
              (by simpa [RecInstr.execWith, Arith.eval, hr11_off, hr11_t2, cPos] using hb13)
        have hs14 := RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
          (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
          hsBody12.cons_tail.cons_tail.cons_head (fun _ _ _ _ _ h => by cases h) hb13 hb14
        have hr14_tag : r14 (rCTag sys) = cTag := by
          simp only [r14, r13, r11, r10, r7, r6, r5, r4, r3,
            Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCTag sys ≠ rCIsBit sys),
            Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCTag sys ≠ rCPos sys),
            Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCTag sys ≠ sTmp1 sys),
            Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCTag sys ≠ sTmp3 sys),
            Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCTag sys ≠ sTmp2 sys),
            Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCTag sys ≠ rChildLen sys),
            Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCTag sys ≠ ⟨0, NeZero.pos _⟩), hr2_tag]
        have hr14_sc : r14 (rCScale sys) = cScale := by
          simp only [r14, r13, r11, r10, r7, r6, r5, r4, r3,
            Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCScale sys ≠ rCIsBit sys),
            Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCScale sys ≠ rCPos sys),
            Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCScale sys ≠ sTmp1 sys),
            Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCScale sys ≠ sTmp3 sys),
            Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCScale sys ≠ sTmp2 sys),
            Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCScale sys ≠ rChildLen sys),
            Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCScale sys ≠ ⟨0, NeZero.pos _⟩), hr2_sc]
        have hr14_aux : r14 (rCAux sys) = cAux := by
          simp only [r14, r13, r11, r10, r7, r6, r5, r4, r3,
            Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCAux sys ≠ rCIsBit sys),
            Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCAux sys ≠ rCPos sys),
            Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCAux sys ≠ sTmp1 sys),
            Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCAux sys ≠ sTmp3 sys),
            Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCAux sys ≠ sTmp2 sys),
            Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCAux sys ≠ rChildLen sys),
            Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCAux sys ≠ ⟨0, NeZero.pos _⟩), hr2_aux]
        have hr14_ib : r14 (rCIsBit sys) = 1 := by simp [r14]
        have hr14_pos : r14 (rCPos sys) = cPos := by
          simp [r14, r13, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rCPos sys ≠ rCIsBit sys)]
        have hspec_bit : sys.specVal (r14 (rCTag sys)) (r14 (rCScale sys)) (r14 (rCAux sys))
            (r14 (rCIsBit sys)) (r14 (rCPos sys)) = bitAns := by
          rw [hr14_tag, hr14_sc, hr14_aux, hr14_ib, hr14_pos]
          simp [ContractingSystem.specVal, hcTag_lt, bitAns, childT]
        have hdom_bit : sys.Dom Inv (r14 (rCTag sys)) (r14 (rCScale sys)) (r14 (rCAux sys))
            (r14 (rCIsBit sys)) (r14 (rCPos sys)) := by
          rw [hr14_tag, hr14_sc, hr14_aux, hr14_ib, hr14_pos]
          exact ⟨hcTag_lt, hcInv, Or.inr ⟨rfl, hcPos_lt_len⟩⟩
        have hs15 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
            (pB + 15) (pB + 16) 1 r14 r15 := by
          simpa [hspec_bit, r15] using
            RecRunsProg.singleCall (spec := sys.specVal) (Dom := sys.Dom Inv)
              (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
              hsBody12.cons_tail.cons_tail.cons_tail.cons_head hb14 (by rw [hspec_bit]; exact hbitAns_lt)
              hdom_bit (by rw [hr14_sc]; exact hcContract)
        have hr15_ret : r15 (rRet sys) = bitAns := by simp [r15, rRet]
        have hs16 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
            (pB + 16) (pB + 17) 1 r15 r16 := by
          simpa [RecInstr.execWith, hr15_ret, r16] using
            RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
              (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
              hsBody12.cons_tail.cons_tail.cons_tail.cons_tail.cons_head
              (fun _ _ _ _ _ h => by cases h) hb15
              (by simpa [RecInstr.execWith, hr15_ret] using hb16)
        have hs17 := RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
          (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
          hsBody12.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_head
          (fun _ _ _ _ _ h => by cases h) hb16 hb16
        have htot := (((((hpre12.trans hs12).trans hs13).trans hs14).trans hs15).trans hs16).trans hs17
        have hst : sP + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 ≤
            2 + (c :: rest).length * ((3 * paramBankSize sys + 55) * B ^ maxQStepExp sys) := by
          have h19 : 19 ≤ 19 * B ^ maxQStepExp sys := Nat.le_mul_of_pos_right 19 h1_SQ
          rw [List.length_cons, Nat.add_mul rest.length 1, Nat.one_mul]
          have : (3 * paramBankSize sys + 36) * B ^ maxQStepExp sys + 19 * B ^ maxQStepExp sys =
              (3 * paramBankSize sys + 55) * B ^ maxQStepExp sys := by rw [← Nat.add_mul]
          omega
        refine ⟨_, hst, r16, htot, ?_, ?_⟩
        · simp only [r16, Function.update_self, List.map_cons, appendInputs_read_cons]
          change bitAns = ((if off < (framedChild childT).length then (framedChild childT).read off else _)).toNat
          rw [framedChild_length, if_pos hin, framedChild_read, if_neg hpref]
        · intro r hr
          simp only [r16, r15, r14, r13,
            Function.update_of_ne (handlerPres_ne_of_val sys hr (d := rBitAns sys) (by simp)),
            Function.update_of_ne (handlerPres_ne_of_val sys hr (d := ⟨0, NeZero.pos _⟩) (by simp)),
            Function.update_of_ne (handlerPres_ne_of_val sys hr (d := rCIsBit sys) (by simp)),
            Function.update_of_ne (handlerPres_ne_of_val sys hr (d := rCPos sys) (by simp))]
          exact hr11_pres r hr
      · -- Branch 2b: off ≥ 2 * cLen + 1 -> jump to pB + 18, subtract, recurse on rest
        have ht1_z : r11 (sTmp1 sys) = 0 := by simp [r11, bIn, hin]
        have hs12 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
            (pB + 12) (pB + 18) 1 r11 r11 := by
          simpa [RecInstr.execWith, ht1_z] using
            RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
              (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
              hsBody12.cons_head (fun _ _ _ _ _ h => by cases h) hb11 hb11
        have hsBody18 := hsBody12.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail
        have hr11_off : r11 (rOffset sys) = off := by
          simp [r11, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rOffset sys ≠ sTmp1 sys), hr10_off]
        have hr11_t3 : r11 (sTmp3 sys) = 2 * cLen + 1 := by
          simp [r11, Function.update_of_ne (fin_ne_of_val_ne (by simp) : sTmp3 sys ≠ sTmp1 sys), hr10_t3]
        let r18 := Function.update r11 (rOffset sys) (off - (2 * cLen + 1))
        have hb18 : ∀ r, r18 r < bound := update_lt_bound hb11 ((Nat.sub_le ..).trans_lt hoff_lt)
        have hs18 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
            (pB + 18) (pB + 19) 1 r11 r18 := by
          simpa [RecInstr.execWith, Arith.eval, hr11_off, hr11_t3, r18] using
            RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
              (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
              hsBody18.cons_head (fun _ _ _ _ _ h => by cases h) hb11
              (by simpa [RecInstr.execWith, Arith.eval, hr11_off, hr11_t3] using hb18)
        have hr18_pres : ∀ r, HandlerPres sys r → r18 r = regs r := by
          intro r hr
          have h18 : r18 r = r11 r := by
            simp only [r18, Function.update_of_ne (handlerPres_ne_of_val sys hr (d := rOffset sys) (by simp))]
          rw [h18, hr11_pres r hr]
        obtain ⟨sRest, hsRest_le, rEnd, hrunRest, hrEnd_ans, hrEnd_pres⟩ :=
          ih hsRest hb18 (by rw [hr18_pres _ (Or.inr (Or.inr (Or.inl rfl))), hHdrLen])
            (by rw [hr18_pres _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hScale1])
            (by rw [hr18_pres _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), hAux])
        have htot := ((hpre12.trans hs12).trans hs18).trans hrunRest
        have hst : sP + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + sRest ≤
            2 + (c :: rest).length * ((3 * paramBankSize sys + 55) * B ^ maxQStepExp sys) := by
          have h19 : 19 ≤ 19 * B ^ maxQStepExp sys := Nat.le_mul_of_pos_right 19 h1_SQ
          rw [List.length_cons, Nat.add_mul rest.length 1, Nat.one_mul]
          have : (3 * paramBankSize sys + 36) * B ^ maxQStepExp sys + 19 * B ^ maxQStepExp sys =
              (3 * paramBankSize sys + 55) * B ^ maxQStepExp sys := by rw [← Nat.add_mul]
          omega
        refine ⟨_, hst, rEnd, htot, ?_, ?_⟩
        · simp only [List.map_cons, appendInputs_read_cons]
          have hnot_lt : ¬ off < (framedChild childT).length := by rw [framedChild_length]; omega
          rw [if_neg hnot_lt, framedChild_length]
          simpa [r18, off, cLen] using hrEnd_ans
        · intro r hr
          rw [hrEnd_pres r hr, hr18_pres r hr]

/-- Full bit-handler for `framedInput scale aux children`: checks header prefix first, then scans
all `sys.childCount` children, and jumps to `dispatchPc` with `rBitAns := bit.toNat`. -/
def emitFramedBitHandler (sys : ContractingSystem) (tag : Fin sys.tags)
    (basePc dispatchPc : ℕ) : List (RecInstr (sysWords sys + 1)) :=
  [ .arith .less (sTmp1 sys) (rBitIdx sys) (rHdrLen sys),
    .branchZero (sTmp1 sys) (basePc + 13) ] ++
  headerAskBlock (sTmp1 sys) (sTmp2 sys) (sTmp3 sys) (rScale1 sys) (rAux sys)
    (rBitAns sys) (rBitIdx sys) ++
  [ .jump dispatchPc,
    .arith .sub (rOffset sys) (rBitIdx sys) (rHdrLen sys) ] ++
  emitFramedBitLoop sys tag (List.finRange sys.childCount) (basePc + 14) dispatchPc

def framedBitHandlerLen (sys : ContractingSystem) (tag : Fin sys.tags) : ℕ :=
  14 + framedBitLoopLen sys tag (List.finRange sys.childCount)

@[simp] theorem emitFramedBitHandler_length (sys : ContractingSystem) (tag : Fin sys.tags)
    (basePc dispatchPc : ℕ) :
    (emitFramedBitHandler sys tag basePc dispatchPc).length = framedBitHandlerLen sys tag := by
  simp [emitFramedBitHandler, framedBitHandlerLen]
  omega

theorem emitFramedBitHandler_targets (sys : ContractingSystem) (tag : Fin sys.tags)
    (basePc dispatchPc M : ℕ) (hdisp : dispatchPc ≤ M)
    (hend : basePc + framedBitHandlerLen sys tag ≤ M) :
    recValidTargets (emitFramedBitHandler sys tag basePc dispatchPc) M := by
  unfold emitFramedBitHandler
  unfold framedBitHandlerLen at hend
  apply recValidTargets_append
  · apply recValidTargets_append
    · apply recValidTargets_append
      · exact recValidTargets_cons trivial (recValidTargets_cons (by omega) recValidTargets_nil)
      · exact headerAskBlock_targets (sTmp1 sys) (sTmp2 sys) (sTmp3 sys) (rScale1 sys) (rAux sys)
          (rBitAns sys) (rBitIdx sys)
    · exact recValidTargets_cons hdisp (recValidTargets_cons trivial recValidTargets_nil)
  · exact emitFramedBitLoop_targets sys tag _ (basePc + 14) dispatchPc M hdisp (by omega)

theorem emitFramedBitHandler_runs (sys : ContractingSystem)
    {Inv : Fin sys.tags → ℕ → ℕ → Prop} (hval : sys.Valid Inv)
    {prog : List (RecInstr (sysWords sys + 1))}
    {tagVal scale aux isBit pos bound basePc dispatchPc B : ℕ}
    (tag : Fin sys.tags) (hinv : Inv tag scale aux) (hstep : sys.baseLimit ≤ scale)
    (hscale_lt : scale < bound) (h2_lt : 2 < bound)
    (hB_hdr : (headerInput scale aux).length + 2 ≤ B)
    (hB_word : B ^ maxQWordExp sys ≤ bound)
    (hChildBnd : ∀ c : Fin sys.childCount,
      2 * (sys.specOutput
        ⟨(sys.childTag tag c).eval (headerInput scale aux) 0, hval.child_tag_lt tag scale aux hinv hstep c⟩
        ((sys.childScale tag c).eval (headerInput scale aux) 0)
        ((sys.childAux tag c).eval (headerInput scale aux) 0)).length + 1 < bound)
    (hslice : SliceAt prog (emitFramedBitHandler sys tag basePc dispatchPc) basePc)
    {regs : Fin (sysWords sys + 1) → ℕ}
    (hb : ∀ r, regs r < bound)
    (hHdrLen : regs (rHdrLen sys) = scale + aux + 2)
    (hScale1 : regs (rScale1 sys) = scale + 1)
    (hAux : regs (rAux sys) = aux) :
    ∃ s ≤ 13 + sys.childCount * ((3 * paramBankSize sys + 55) * B ^ maxQStepExp sys), ∃ regsEnd,
      RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
        basePc dispatchPc s regs regsEnd ∧
      regsEnd (rBitAns sys) =
        ((framedInput scale aux fun c => sys.specOutput
          ⟨(sys.childTag tag c).eval (headerInput scale aux) 0, hval.child_tag_lt tag scale aux hinv hstep c⟩
          ((sys.childScale tag c).eval (headerInput scale aux) 0)
          ((sys.childAux tag c).eval (headerInput scale aux) 0)).read (regs (rBitIdx sys))).toNat ∧
      (∀ r, HandlerPres sys r → regsEnd r = regs r) := by
  let idx := regs (rBitIdx sys)
  have hidx_lt : idx < bound := hb (rBitIdx sys)
  have h2_le : 2 ≤ bound := by omega
  -- Extract slices
  have hs123 := hslice.append_left
  have hs12 := hs123.append_left
  have hs01 := hs12.append_left
  have hsHdr := hs12.append_right.cast_base (b2 := basePc + 2) (by simp)
  have hsMid : SliceAt prog [.jump dispatchPc, .arith .sub (rOffset sys) (rBitIdx sys) (rHdrLen sys)]
      (basePc + 12) := by
    simpa [List.length_append, headerAskBlock_length] using hs123.append_right
  have hsLoop : SliceAt prog
      (emitFramedBitLoop sys tag (List.finRange sys.childCount) (basePc + 14) dispatchPc)
      (basePc + 14) := by
    simpa [List.length_append, headerAskBlock_length] using hslice.append_right
  -- Step 0: sTmp1 := [idx < scale + aux + 2]
  let bHdr := if idx < scale + aux + 2 then 1 else 0
  let r1 := Function.update regs (sTmp1 sys) bHdr
  have hb1 : ∀ r, r1 r < bound := update_lt_bound hb (by dsimp [bHdr]; split <;> omega)
  have hs0 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
      basePc (basePc + 1) 1 regs r1 := by
    simpa [RecInstr.execWith, Arith.eval, hHdrLen, r1, bHdr, idx] using
      RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
        (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
        hs01.cons_head (fun _ _ _ _ _ h => by cases h) hb
        (by simpa [RecInstr.execWith, Arith.eval, hHdrLen, bHdr, idx] using hb1)
  have hr1_idx : r1 (rBitIdx sys) = idx := by
    simp only [r1, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rBitIdx sys ≠ sTmp1 sys), idx]
  have hr1_hdr : r1 (rHdrLen sys) = scale + aux + 2 := by
    simp only [r1, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rHdrLen sys ≠ sTmp1 sys), hHdrLen]
  have hr1_s1 : r1 (rScale1 sys) = scale + 1 := by
    simp only [r1, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rScale1 sys ≠ sTmp1 sys), hScale1]
  have hr1_a : r1 (rAux sys) = aux := by
    simp only [r1, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rAux sys ≠ sTmp1 sys), hAux]
  by_cases hlt : idx < scale + aux + 2
  · -- Header path
    have ht1_nz : r1 (sTmp1 sys) ≠ 0 := by simp [r1, bHdr, hlt]
    have hs1 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
        (basePc + 1) (basePc + 2) 1 r1 r1 := by
      simpa [RecInstr.execWith, ht1_nz] using
        RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
          (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
          hs01.cons_tail.cons_head (fun _ _ _ _ _ h => by cases h) hb1 hb1
    obtain ⟨r2, hrunHdr, hr2_ans, hr2_pres⟩ :=
      headerAskBlock_runs (spec := sys.specVal) (Dom := sys.Dom Inv) (tag := tagVal)
        (isBit := isBit) (pos := pos) (headerAsk_nodup sys)
        (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp))
        hscale_lt h2_le hsHdr hb1 hr1_s1 hr1_a
    have hb2 : ∀ r, r2 r < bound := hrunHdr.end_bound
    have hsJmp := RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
      (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
      hsMid.cons_head (fun _ _ _ _ _ h => by cases h) hb2 hb2
    have htot := ((hs0.trans hs1).trans hrunHdr).trans hsJmp
    refine ⟨13, by omega, r2, htot, ?_, ?_⟩
    · rw [framedInput_read, if_pos hlt]
      simpa [hr1_idx] using hr2_ans
    · intro r hr
      have h1 : r1 r = regs r := by
        simp only [r1, Function.update_of_ne (handlerPres_ne_of_val sys hr (d := sTmp1 sys) (by simp))]
      rw [hr2_pres r (handlerPres_ne_of_val sys hr (d := rBitAns sys) (by simp))
          (handlerPres_ne_of_val sys hr (d := sTmp1 sys) (by simp))
          (handlerPres_ne_of_val sys hr (d := sTmp2 sys) (by simp))
          (handlerPres_ne_of_val sys hr (d := sTmp3 sys) (by simp)), h1]
  · -- Child loop path
    have ht1_z : r1 (sTmp1 sys) = 0 := by simp [r1, bHdr, hlt]
    have hs1 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
        (basePc + 1) (basePc + 13) 1 r1 r1 := by
      simpa [RecInstr.execWith, ht1_z] using
        RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
          (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
          hs01.cons_tail.cons_head (fun _ _ _ _ _ h => by cases h) hb1 hb1
    let r2 := Function.update r1 (rOffset sys) (idx - (scale + aux + 2))
    have hb2 : ∀ r, r2 r < bound := update_lt_bound hb1 ((Nat.sub_le ..).trans_lt hidx_lt)
    have hsSub : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
        (basePc + 13) (basePc + 14) 1 r1 r2 := by
      simpa [RecInstr.execWith, Arith.eval, hr1_idx, hr1_hdr, r2] using
        RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
          (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
          hsMid.cons_tail.cons_head (fun _ _ _ _ _ h => by cases h) hb1
          (by simpa [RecInstr.execWith, Arith.eval, hr1_idx, hr1_hdr] using hb2)
    have hr2_hdr : r2 (rHdrLen sys) = scale + aux + 2 := by
      simp only [r2, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rHdrLen sys ≠ rOffset sys), hr1_hdr]
    have hr2_s1 : r2 (rScale1 sys) = scale + 1 := by
      simp only [r2, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rScale1 sys ≠ rOffset sys), hr1_s1]
    have hr2_a : r2 (rAux sys) = aux := by
      simp only [r2, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rAux sys ≠ rOffset sys), hr1_a]
    obtain ⟨sLoop, hsLoop_le, rEnd, hrunLoop, hrEnd_ans, hrEnd_pres⟩ :=
      emitFramedBitLoop_runs sys hval (tagVal := tagVal) (isBit := isBit) (pos := pos)
        tag hinv hstep hscale_lt h2_lt hB_hdr hB_word hChildBnd
        (List.finRange sys.childCount) hsLoop hb2 hr2_hdr hr2_s1 hr2_a
    have htot := ((hs0.trans hs1).trans hsSub).trans hrunLoop
    refine ⟨3 + sLoop, by simp only [List.length_finRange] at hsLoop_le; omega, rEnd, htot, ?_, ?_⟩
    · rw [framedInput_read, if_neg hlt, ← map_finRange_eq_ofFn]
      simpa [r2, idx] using hrEnd_ans
    · intro r hr
      have h2 : r2 r = r1 r := by
        simp only [r2, Function.update_of_ne (handlerPres_ne_of_val sys hr (d := rOffset sys) (by simp))]
      have h1 : r1 r = regs r := by
        simp only [r1, Function.update_of_ne (handlerPres_ne_of_val sys hr (d := sTmp1 sys) (by simp))]
      rw [hrEnd_pres r hr, h2, h1]

/-! ### Step query block (`emitStepQueryBlock`) -/

/-- Run a compiled `step` query (`stepLen` or `stepBit`) on `framedInput scale aux children`,
writing the result (mod 2 if `isMod2`) into `rRet` and jumping to `endPc`. -/
def emitStepQueryBlock (sys : ContractingSystem) (tag : Fin sys.tags)
    {q : Query} (cq : CompiledQuery q) (hmain : cq.fsm.words + 1 ≤ mainBankSize sys)
    (usePos isMod2 : Bool) (basePc endPc : ℕ) : List (RecInstr (sysWords sys + 1)) :=
  let e := eMain sys (cq.fsm.words + 1) hmain
  let pExp := basePc + (cq.fsm.words + 1)
  let expLen := expOffset cq.fsm.prog 4 cq.fsm.prog.length
  let pFin := pExp + expLen
  let finCode : List (RecInstr (sysWords sys + 1)) :=
    if isMod2 then
      [.setConst (sTmp1 sys) 2, .arith .mod (rRet sys) (e 0) (sTmp1 sys), .jump endPc]
    else
      [.copy (rRet sys) (e 0), .jump endPc]
  let pBitHandler := pFin + (if isMod2 then 3 else 2)
  let pDispatch := pBitHandler + framedBitHandlerLen sys tag
  let targets := List.ofFn fun i : Fin cq.fsm.prog.length =>
    min (pExp + expOffset cq.fsm.prog 4 i.val + 3) pFin
  recZeroBank e ++
  expandFlatProg e cq.fsm.prog pExp (rVLen sys) usePos 4
    (fun i d idx =>
      [ .copy (rBitIdx sys) (e idx),
        .setConst (rRetSite sys) i,
        .jump pBitHandler,
        .copy (e d) (rBitAns sys) ]) ++
  finCode ++
  emitFramedBitHandler sys tag pBitHandler pDispatch ++
  recReturnDispatch (rRetSite sys) (sTmp1 sys) targets

def stepQueryBlockLen (sys : ContractingSystem) (tag : Fin sys.tags)
    {q : Query} (cq : CompiledQuery q) (isMod2 : Bool) : ℕ :=
  (cq.fsm.words + 1) + expOffset cq.fsm.prog 4 cq.fsm.prog.length +
    (if isMod2 then 3 else 2) + framedBitHandlerLen sys tag + 3 * cq.fsm.prog.length

@[simp] theorem emitStepQueryBlock_length (sys : ContractingSystem) (tag : Fin sys.tags)
    {q : Query} (cq : CompiledQuery q) (hmain : cq.fsm.words + 1 ≤ mainBankSize sys)
    (usePos isMod2 : Bool) (basePc endPc : ℕ) :
    (emitStepQueryBlock sys tag cq hmain usePos isMod2 basePc endPc).length =
      stepQueryBlockLen sys tag cq isMod2 := by
  unfold emitStepQueryBlock stepQueryBlockLen
  rw [List.length_append, List.length_append, List.length_append, List.length_append,
    recZeroBank_length, expandFlatProg_length _ _ _ _ _ 4 _ (fun _ _ _ => rfl),
    emitFramedBitHandler_length, recReturnDispatch_length, List.length_ofFn]
  cases isMod2 <;> simp

theorem emitStepQueryBlock_targets (sys : ContractingSystem) (tag : Fin sys.tags)
    {q : Query} (cq : CompiledQuery q) (hmain : cq.fsm.words + 1 ≤ mainBankSize sys)
    (usePos isMod2 : Bool) (basePc endPc M : ℕ)
    (hendPc : endPc ≤ M)
    (hend : basePc + stepQueryBlockLen sys tag cq isMod2 ≤ M) :
    recValidTargets (emitStepQueryBlock sys tag cq hmain usePos isMod2 basePc endPc) M := by
  unfold emitStepQueryBlock
  unfold stepQueryBlockLen at hend
  apply recValidTargets_append
  · apply recValidTargets_append
    · apply recValidTargets_append
      · apply recValidTargets_append
        · exact recZeroBank_targets _
        · apply expandFlatProg_targets
          · intro _ _ _ _
            exact recValidTargets_cons trivial (recValidTargets_cons trivial
              (recValidTargets_cons (by cases isMod2 <;> simp at hend ⊢ <;> omega)
                (recValidTargets_cons trivial recValidTargets_nil)))
          · cases isMod2 <;> simp at hend <;> omega
      · cases isMod2
        · exact recValidTargets_cons trivial (recValidTargets_cons hendPc recValidTargets_nil)
        · exact recValidTargets_cons trivial (recValidTargets_cons trivial
            (recValidTargets_cons hendPc recValidTargets_nil))
    · exact emitFramedBitHandler_targets sys tag _ _ M
        (by cases isMod2 <;> simp at hend ⊢ <;> omega)
        (by cases isMod2 <;> simp at hend ⊢ <;> omega)
  · apply recReturnDispatch_targets
    intro tgt htgt
    rw [List.mem_ofFn] at htgt
    obtain ⟨i, rfl⟩ := htgt
    exact le_trans (Nat.min_le_right ..) (by cases isMod2 <;> simp at hend ⊢ <;> omega)

theorem emitStepQueryBlock_runs (sys : ContractingSystem)
    {Inv : Fin sys.tags → ℕ → ℕ → Prop} (hval : sys.Valid Inv)
    {prog : List (RecInstr (sysWords sys + 1))}
    {tagVal scale aux isBit pos bound basePc endPc B : ℕ}
    (tag : Fin sys.tags) (hinv : Inv tag scale aux) (hstep : sys.baseLimit ≤ scale)
    {q : Query} (cq : CompiledQuery q) (hmain : cq.fsm.words + 1 ≤ mainBankSize sys)
    (hprogLen : cq.fsm.prog.length ≤ maxStepProgLen sys)
    (usePos isMod2 : Bool)
    (hscale_lt : scale < bound) (h2_lt : 2 < bound)
    (hprog_lt : maxStepProgLen sys < bound)
    (hB_hdr : (headerInput scale aux).length + 2 ≤ B)
    (hB_frm : (framedInput scale aux fun c => sys.specOutput
      ⟨(sys.childTag tag c).eval (headerInput scale aux) 0, hval.child_tag_lt tag scale aux hinv hstep c⟩
      ((sys.childScale tag c).eval (headerInput scale aux) 0)
      ((sys.childAux tag c).eval (headerInput scale aux) 0)).length + 2 ≤ B)
    (hB_pos : (if usePos then pos else 0) + 2 ≤ B)
    (hB_word : B ^ maxQWordExp sys ≤ bound)
    (hcq_word : cq.wordExp ≤ maxQWordExp sys)
    (hcq_step : cq.stepExp ≤ maxQStepExp sys)
    (hChildBnd : ∀ c : Fin sys.childCount,
      2 * (sys.specOutput
        ⟨(sys.childTag tag c).eval (headerInput scale aux) 0, hval.child_tag_lt tag scale aux hinv hstep c⟩
        ((sys.childScale tag c).eval (headerInput scale aux) 0)
        ((sys.childAux tag c).eval (headerInput scale aux) 0)).length + 1 < bound)
    (hslice : SliceAt prog (emitStepQueryBlock sys tag cq hmain usePos isMod2 basePc endPc) basePc)
    {regs : Fin (sysWords sys + 1) → ℕ}
    (hb : ∀ r, regs r < bound)
    (hVLen : regs (rVLen sys) = (framedInput scale aux fun c => sys.specOutput
      ⟨(sys.childTag tag c).eval (headerInput scale aux) 0, hval.child_tag_lt tag scale aux hinv hstep c⟩
      ((sys.childScale tag c).eval (headerInput scale aux) 0)
      ((sys.childAux tag c).eval (headerInput scale aux) 0)).length)
    (hHdrLen : regs (rHdrLen sys) = scale + aux + 2)
    (hScale1 : regs (rScale1 sys) = scale + 1)
    (hAux : regs (rAux sys) = aux) :
    ∃ s ≤ (mainBankSize sys + 3 +
        (18 + 3 * maxStepProgLen sys + sys.childCount * (3 * paramBankSize sys + 55))) *
        (B ^ maxQStepExp sys) ^ 2,
      ∃ regsEnd,
        RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
          basePc endPc s regs regsEnd ∧
        regsEnd (rRet sys) =
          (if isMod2 then
            (q.eval (framedInput scale aux fun c => sys.specOutput
              ⟨(sys.childTag tag c).eval (headerInput scale aux) 0, hval.child_tag_lt tag scale aux hinv hstep c⟩
              ((sys.childScale tag c).eval (headerInput scale aux) 0)
              ((sys.childAux tag c).eval (headerInput scale aux) 0))
              (if usePos then pos else 0)) % 2
          else
            q.eval (framedInput scale aux fun c => sys.specOutput
              ⟨(sys.childTag tag c).eval (headerInput scale aux) 0, hval.child_tag_lt tag scale aux hinv hstep c⟩
              ((sys.childScale tag c).eval (headerInput scale aux) 0)
              ((sys.childAux tag c).eval (headerInput scale aux) 0))
              (if usePos then pos else 0)) := by
  let children : Fin sys.childCount → Input := fun c => sys.specOutput
    ⟨(sys.childTag tag c).eval (headerInput scale aux) 0, hval.child_tag_lt tag scale aux hinv hstep c⟩
    ((sys.childScale tag c).eval (headerInput scale aux) 0)
    ((sys.childAux tag c).eval (headerInput scale aux) 0)
  let v := framedInput scale aux children
  let e := eMain sys (cq.fsm.words + 1) hmain
  let pExp := basePc + (cq.fsm.words + 1)
  let expLen := expOffset cq.fsm.prog 4 cq.fsm.prog.length
  let pFin := pExp + expLen
  let finLen := if isMod2 then 3 else 2
  let finCode : List (RecInstr (sysWords sys + 1)) :=
    if isMod2 then
      [.setConst (sTmp1 sys) 2, .arith .mod (rRet sys) (e 0) (sTmp1 sys), .jump endPc]
    else
      [.copy (rRet sys) (e 0), .jump endPc]
  let pBitHandler := pFin + finLen
  let pDispatch := pBitHandler + framedBitHandlerLen sys tag
  let targets := List.ofFn fun i : Fin cq.fsm.prog.length =>
    min (pExp + expOffset cq.fsm.prog 4 i.val + 3) pFin
  have hB2 : 2 ≤ B := by omega
  have h1_SQ : 1 ≤ B ^ maxQStepExp sys := Nat.one_le_pow _ _ (by omega)
  have hSQ_le_sq : B ^ maxQStepExp sys ≤ (B ^ maxQStepExp sys) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ h1_SQ
  have hexpLen : (expandFlatProg e cq.fsm.prog pExp (rVLen sys) usePos 4
      (fun i d idx => [.copy (rBitIdx sys) (e idx), .setConst (rRetSite sys) i,
        .jump pBitHandler, .copy (e d) (rBitAns sys)])).length = expLen :=
    expandFlatProg_length _ _ _ _ _ _ _ (fun _ _ _ => rfl)
  have hfinLen : finCode.length = finLen := by cases isMod2 <;> rfl
  -- Extract the 5 slices
  have hs1234 := hslice.append_left
  have hs123 := hs1234.append_left
  have hs12 := hs123.append_left
  have hsZero : SliceAt prog (recZeroBank e) basePc := hs12.append_left
  have hsExp : SliceAt prog
      (expandFlatProg e cq.fsm.prog pExp (rVLen sys) usePos 4
        (fun i d idx => [.copy (rBitIdx sys) (e idx), .setConst (rRetSite sys) i,
          .jump pBitHandler, .copy (e d) (rBitAns sys)]))
      pExp := by
    simpa [pExp, recZeroBank_length] using hs12.append_right
  have hsFin : SliceAt prog finCode pFin :=
    hs123.append_right.cast_base (by
      rw [List.length_append, recZeroBank_length, hexpLen]; dsimp [pFin, pExp]; omega)
  have hsHandler : SliceAt prog (emitFramedBitHandler sys tag pBitHandler pDispatch) pBitHandler :=
    hs1234.append_right.cast_base (by
      rw [List.length_append, List.length_append, recZeroBank_length, hexpLen, hfinLen]
      dsimp [pBitHandler, pFin, pExp]; omega)
  have hsDisp : SliceAt prog (recReturnDispatch (rRetSite sys) (sTmp1 sys) targets) pDispatch :=
    hslice.append_right.cast_base (by
      rw [List.length_append, List.length_append, List.length_append, recZeroBank_length, hexpLen,
        hfinLen, emitFramedBitHandler_length]
      dsimp [pDispatch, pBitHandler, pFin, pExp]; omega)
  -- Step 1: zero bank e
  obtain ⟨r1, hrun1, hr1_zero, hr1_pres⟩ :=
    recZeroBank_runs (spec := sys.specVal) (Dom := sys.Dom Inv) (tag := tagVal) (scale := scale)
      (aux := aux) (isBit := isBit) (pos := pos) e (by omega) hsZero hb
  have hb1 : ∀ r, r1 r < bound := hrun1.end_bound
  have hnot_e : ∀ r : Fin (sysWords sys + 1), r.val < 18 → r ∉ Set.range e :=
    fun r hr => not_mem_range_shiftEmb (Or.inl (by omega))
  have hr1_V : r1 (rVLen sys) = v.length := by rw [hr1_pres _ (hnot_e _ (by simp)), hVLen]
  have hr1_hdr : r1 (rHdrLen sys) = scale + aux + 2 := by rw [hr1_pres _ (hnot_e _ (by simp)), hHdrLen]
  have hr1_s1 : r1 (rScale1 sys) = scale + 1 := by rw [hr1_pres _ (hnot_e _ (by simp)), hScale1]
  have hr1_a : r1 (rAux sys) = aux := by rw [hr1_pres _ (hnot_e _ (by simp)), hAux]
  -- Step 2: run cq via expandFlatProg_runs
  obtain ⟨subSteps, hsubSteps_le, subEnd, hsubRun, hsubVal⟩ :=
    cq.evaluates v (if usePos then pos else 0) B hB_frm hB_pos
  have hW_cq : B ^ cq.wordExp ≤ bound :=
    (Nat.pow_le_pow_right (by omega) hcq_word).trans hB_word
  have hcomp0 : r1 ∘ e = fun _ => 0 := funext hr1_zero
  have hsubRun' : cq.fsm.RunsTo v.length v.read (if usePos then pos else 0) bound subSteps (r1 ∘ e) subEnd := by
    rw [hcomp0]; exact ⟨hsubRun.1.mono_bound hW_cq, hsubRun.2⟩
  let Pres : Fin (sysWords sys + 1) → Prop := fun r =>
    r = rVLen sys ∨ r = rHdrLen sys ∨ r = rScale1 sys ∨ r = rAux sys
  have hPres_disj : ∀ j, ¬ Pres (e j) := by
    intro j hp
    have hge : 18 ≤ (e j).val := by simp [e]; omega
    rcases hp with h | h | h | h <;> (have := congrArg Fin.val h; simp at this; omega)
  have hPres_H : ∀ r, Pres r → HandlerPres sys r := by
    intro r hr; rcases hr with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  let askSteps := 18 + 3 * maxStepProgLen sys + sys.childCount * ((3 * paramBankSize sys + 55) * B ^ maxQStepExp sys)
  obtain ⟨hostSteps, hhostSteps_le, r2, hrun2, hr2_comp, _⟩ :=
    expandFlatProg_runs cq.validTargets e (rVLen sys) usePos 4 askSteps (by omega)
      (fun i d idx => [.copy (rBitIdx sys) (e idx), .setConst (rRetSite sys) i,
        .jump pBitHandler, .copy (e d) (rBitAns sys)])
      (fun _ _ _ => rfl) Pres hPres_disj (Or.inl rfl) hsExp hb1 hr1_V hsubRun'
      (by
        intro i hi d idx regsK hinstr hslK hbK hpresK
        have hi_lt_b : i < bound := lt_trans (lt_of_lt_of_le hi hprogLen) hprog_lt
        let rA1 := Function.update regsK (rBitIdx sys) (regsK (e idx))
        let rA2 := Function.update rA1 (rRetSite sys) i
        have hbA1 : ∀ r, rA1 r < bound := update_lt_bound hbK (hbK _)
        have hbA2 : ∀ r, rA2 r < bound := update_lt_bound hbA1 hi_lt_b
        have hsA0 := RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
          (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
          hslK.cons_head (fun _ _ _ _ _ h => by cases h) hbK hbA1
        have hsA1 := RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
          (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
          hslK.cons_tail.cons_head (fun _ _ _ _ _ h => by cases h) hbA1 hbA2
        have hsA2 := RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
          (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
          hslK.cons_tail.cons_tail.cons_head (fun _ _ _ _ _ h => by cases h) hbA2 hbA2
        have hrA2_hdr : rA2 (rHdrLen sys) = scale + aux + 2 := by
          simp [rA2, rA1,
            Function.update_of_ne (fin_ne_of_val_ne (by simp) : rHdrLen sys ≠ rRetSite sys),
            Function.update_of_ne (fin_ne_of_val_ne (by simp) : rHdrLen sys ≠ rBitIdx sys),
            hpresK _ (Or.inr (Or.inl rfl)), hr1_hdr]
        have hrA2_s1 : rA2 (rScale1 sys) = scale + 1 := by
          simp [rA2, rA1,
            Function.update_of_ne (fin_ne_of_val_ne (by simp) : rScale1 sys ≠ rRetSite sys),
            Function.update_of_ne (fin_ne_of_val_ne (by simp) : rScale1 sys ≠ rBitIdx sys),
            hpresK _ (Or.inr (Or.inr (Or.inl rfl))), hr1_s1]
        have hrA2_a : rA2 (rAux sys) = aux := by
          simp [rA2, rA1,
            Function.update_of_ne (fin_ne_of_val_ne (by simp) : rAux sys ≠ rRetSite sys),
            Function.update_of_ne (fin_ne_of_val_ne (by simp) : rAux sys ≠ rBitIdx sys),
            hpresK _ (Or.inr (Or.inr (Or.inr rfl))), hr1_a]
        -- Run emitFramedBitHandler
        obtain ⟨sH, hsH_le, rH, hrunH, hrH_ans, hrH_pres⟩ :=
          emitFramedBitHandler_runs sys hval (tagVal := tagVal) (isBit := isBit) (pos := pos)
            tag hinv hstep hscale_lt h2_lt hB_hdr hB_word
            hChildBnd hsHandler hbA2 hrA2_hdr hrA2_s1 hrA2_a
        have hbH : ∀ r, rH r < bound := hrunH.end_bound
        have hrH_site : rH (rRetSite sys) = i := by
          rw [hrH_pres _ (Or.inr (Or.inl rfl))]; simp [rA2]
        -- Run recReturnDispatch back to pExp + expOffset cq.fsm.prog 4 i + 3
        obtain ⟨rD, hrunD, hrD_pres⟩ :=
          recReturnDispatch_runs (spec := sys.specVal) (Dom := sys.Dom Inv) (tag := tagVal)
            (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
            (fin_ne_of_val_ne (by simp)) (by omega) targets hsDisp hbH
            (by simpa [targets] using hi) hrH_site
        have htgt_eq : targets[i]'(by simpa [targets] using hi) =
            pExp + expOffset cq.fsm.prog 4 i + 3 := by
          simp only [targets, List.getElem_ofFn]
          have hle_fin : pExp + expOffset cq.fsm.prog 4 i + 3 ≤ pFin := by
            have hsucc := expOffset_succ cq.fsm.prog 4 hi
            rw [hinstr] at hsucc
            have hmono := expOffset_mono cq.fsm.prog 4 (Nat.succ_le_of_lt hi)
            rw [Nat.succ_eq_add_one] at hmono
            simp only [instrWidth] at hsucc
            dsimp [pFin, expLen]; omega
          exact Nat.min_eq_left hle_fin
        rw [htgt_eq] at hrunD
        have hbD : ∀ r, rD r < bound := hrunD.end_bound
        -- Final copy: e d := rBitAns
        have hrD_ans : rD (rBitAns sys) = (v.read (regsK (e idx))).toNat := by
          rw [hrD_pres _ (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp)), hrH_ans]
          simp [rA2, rA1, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rBitIdx sys ≠ rRetSite sys), v, children]
        let rF := Function.update rD (e d) (rD (rBitAns sys))
        have hbF : ∀ r, rF r < bound := update_lt_bound hbD (hbD _)
        have hsF : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
            (pExp + expOffset cq.fsm.prog 4 i + 3) (pExp + expOffset cq.fsm.prog 4 i + 4) 1 rD rF := by
          have hsl3 := hslK.cons_tail.cons_tail.cons_tail.cons_head
          simpa [Nat.add_assoc, RecInstr.execWith, rF] using
            RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
              (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
              hsl3 (fun _ _ _ _ _ h => by cases h) hbD hbF
        have htotA := ((((hsA0.trans hsA1).trans hsA2).trans hrunH).trans hrunD).trans hsF
        refine ⟨1 + 1 + 1 + sH + (3 * i + 1) + 1, by omega, rF, htotA, ?_, ?_⟩
        · funext j
          by_cases hj : j = d
          · subst hj; simp [rF, hrD_ans]
          · have hne_ed : e j ≠ e d := fun h => hj (e.injective h)
            have he_H : HandlerPres sys (e j) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [e])))))
            simp only [Function.comp_apply, Function.update_of_ne hj, rF, Function.update_of_ne hne_ed]
            rw [hrD_pres (e j) (fin_ne_of_val_ne (by simp [e]; omega)) (fin_ne_of_val_ne (by simp [e]; omega)),
              hrH_pres (e j) he_H]
            simp [rA2, rA1, Function.update_of_ne (fin_ne_of_val_ne (by simp [e]; omega) : e j ≠ rRetSite sys),
              Function.update_of_ne (fin_ne_of_val_ne (by simp [e]; omega) : e j ≠ rBitIdx sys)]
        · intro r hr
          have hne_ed : r ≠ e d := fun h => hPres_disj d (h ▸ hr)
          have hne_site : r ≠ rRetSite sys := by rcases hr with rfl | rfl | rfl | rfl <;> exact fin_ne_of_val_ne (by simp)
          have hne_idx : r ≠ rBitIdx sys := by rcases hr with rfl | rfl | rfl | rfl <;> exact fin_ne_of_val_ne (by simp)
          rw [show rF r = rD r by simp [rF, Function.update_of_ne hne_ed],
            hrD_pres r hne_site (handlerPres_ne_of_val sys (hPres_H r hr) (d := sTmp1 sys) (by simp)),
            hrH_pres r (hPres_H r hr)]
          simp [rA2, rA1, Function.update_of_ne hne_site, Function.update_of_ne hne_idx])
  have hb2 : ∀ r, r2 r < bound := hrun2.end_bound
  have hr2_0 : r2 (e 0) = q.eval v (if usePos then pos else 0) := by
    have := congrFun hr2_comp 0
    simpa [hsubVal] using this
  -- Step bound helper
  have hsteps_core : (cq.fsm.words + 1) + hostSteps + 3 ≤
      (mainBankSize sys + 3 +
        (18 + 3 * maxStepProgLen sys + sys.childCount * (3 * paramBankSize sys + 55))) *
        (B ^ maxQStepExp sys) ^ 2 := by
    have hsub_SQ : subSteps ≤ B ^ maxQStepExp sys :=
      hsubSteps_le.trans (Nat.pow_le_pow_right (by omega) hcq_step)
    have hask_le : askSteps ≤
        (18 + 3 * maxStepProgLen sys + sys.childCount * (3 * paramBankSize sys + 55)) *
          B ^ maxQStepExp sys := by
      dsimp only [askSteps]
      have h18 : 18 + 3 * maxStepProgLen sys ≤ (18 + 3 * maxStepProgLen sys) * B ^ maxQStepExp sys :=
        Nat.le_mul_of_pos_right _ h1_SQ
      rw [Nat.add_mul (18 + 3 * maxStepProgLen sys), Nat.mul_assoc sys.childCount]
      omega
    have hhost_le : hostSteps ≤
        (18 + 3 * maxStepProgLen sys + sys.childCount * (3 * paramBankSize sys + 55)) *
          (B ^ maxQStepExp sys) ^ 2 := by
      calc hostSteps
        ≤ subSteps * askSteps := hhostSteps_le
        _ ≤ B ^ maxQStepExp sys *
            ((18 + 3 * maxStepProgLen sys + sys.childCount * (3 * paramBankSize sys + 55)) *
              B ^ maxQStepExp sys) := Nat.mul_le_mul hsub_SQ hask_le
        _ = (18 + 3 * maxStepProgLen sys + sys.childCount * (3 * paramBankSize sys + 55)) *
            (B ^ maxQStepExp sys) ^ 2 := by
          rw [Nat.pow_two, ← Nat.mul_assoc, Nat.mul_comm (B ^ maxQStepExp sys), Nat.mul_assoc]
    have hm3 : mainBankSize sys + 3 ≤ (mainBankSize sys + 3) * (B ^ maxQStepExp sys) ^ 2 :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    rw [Nat.add_mul]
    omega
  -- Step 3: finalize into rRet and jump to endPc
  cases isMod2 with
  | false =>
    simp only [finCode, Bool.false_eq_true, ↓reduceIte] at hsFin ⊢
    let r3 := Function.update r2 (rRet sys) (r2 (e 0))
    have hb3 : ∀ r, r3 r < bound := update_lt_bound hb2 (hb2 _)
    have hsF0 := RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
      (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
      hsFin.cons_head (fun _ _ _ _ _ h => by cases h) hb2 hb3
    have hsF1 := RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
      (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
      hsFin.cons_tail.cons_head (fun _ _ _ _ _ h => by cases h) hb3 hb3
    have htot := ((hrun1.trans hrun2).trans hsF0).trans hsF1
    refine ⟨(cq.fsm.words + 1) + hostSteps + 1 + 1, by omega, r3, htot, by simp [r3, hr2_0, v, children]⟩
  | true =>
    simp only [finCode, ↓reduceIte] at hsFin ⊢
    let r3 := Function.update r2 (sTmp1 sys) 2
    have hb3 : ∀ r, r3 r < bound := update_lt_bound hb2 h2_lt
    have hsF0 := RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
      (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
      hsFin.cons_head (fun _ _ _ _ _ h => by cases h) hb2 hb3
    have hr3_e0 : r3 (e 0) = r2 (e 0) := by
      simp [r3, Function.update_of_ne (fin_ne_of_val_ne (by simp [e]; omega) : e 0 ≠ sTmp1 sys)]
    have hr3_t1 : r3 (sTmp1 sys) = 2 := Function.update_self ..
    have hmod_lt : r2 (e 0) % 2 < bound := lt_trans (Nat.mod_lt _ (by decide)) h2_lt
    let r4 := Function.update r3 (rRet sys) (r2 (e 0) % 2)
    have hb4 : ∀ r, r4 r < bound := update_lt_bound hb3 hmod_lt
    have hsF1 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
        (pFin + 1) (pFin + 2) 1 r3 r4 := by
      simpa [RecInstr.execWith, Arith.eval, hr3_e0, hr3_t1, r4] using
        RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
          (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
          hsFin.cons_tail.cons_head (fun _ _ _ _ _ h => by cases h) hb3
          (by simpa [RecInstr.execWith, Arith.eval, hr3_e0, hr3_t1] using hb4)
    have hsF2 := RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
      (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
      hsFin.cons_tail.cons_tail.cons_head (fun _ _ _ _ _ h => by cases h) hb4 hb4
    have htot := (((hrun1.trans hrun2).trans hsF0).trans hsF1).trans hsF2
    refine ⟨(cq.fsm.words + 1) + hostSteps + 1 + 1 + 1, by omega, r4, htot, by simp [r4, hr2_0, v, children]⟩

/-! ### Per-tag block (`emitTagBlock`) and full `sysToRecFSM` -/

/-- Complete base/step dispatch block for a single tag `tag : Fin sys.tags`. -/
def emitTagBlock (sys : ContractingSystem) (tag : Fin sys.tags) (basePc endPc : ℕ) :
    List (RecInstr (sysWords sys + 1)) :=
  let pBase := basePc + 4
  let pBaseBit := pBase + 2
  let baseBitLen := headerQueryBlockLen (cqBaseBit sys tag) true + 1
  let pBaseLen := pBaseBit + baseBitLen
  let baseLenLen := headerQueryBlockLen (cqBaseLen sys tag) false + 1
  let pStep := pBaseLen + baseLenLen
  let pStepBranch := pStep + computeFramedLenLen sys tag
  let pStepBit := pStepBranch + 2
  let stepBitLen := stepQueryBlockLen sys tag (cqStepBit sys tag) true
  let pStepLen := pStepBit + stepBitLen
  [ .loadScale (sTmp1 sys),
    .setConst (sTmp2 sys) sys.baseLimit,
    .arith .less (sTmp1 sys) (sTmp1 sys) (sTmp2 sys),
    .branchZero (sTmp1 sys) pStep,
    .loadIsBit (sTmp1 sys),
    .branchZero (sTmp1 sys) pBaseLen ] ++
  emitHeaderQueryBlock sys (cqBaseBit sys tag)
    (eMain sys _ (baseBit_words_le sys tag)) (rRet sys) true true pBaseBit ++
  [.jump endPc] ++
  emitHeaderQueryBlock sys (cqBaseLen sys tag)
    (eMain sys _ (baseLen_words_le sys tag)) (rRet sys) false false pBaseLen ++
  [.jump endPc] ++
  emitComputeFramedLen sys tag pStep ++
  [ .loadIsBit (sTmp1 sys),
    .branchZero (sTmp1 sys) pStepLen ] ++
  emitStepQueryBlock sys tag (cqStepBit sys tag) (stepBit_words_le sys tag) true true pStepBit endPc ++
  emitStepQueryBlock sys tag (cqStepLen sys tag) (stepLen_words_le sys tag) false false pStepLen endPc

def tagBlockLen (sys : ContractingSystem) (tag : Fin sys.tags) : ℕ :=
  6 + (headerQueryBlockLen (cqBaseBit sys tag) true + 1) +
    (headerQueryBlockLen (cqBaseLen sys tag) false + 1) +
    computeFramedLenLen sys tag + 2 +
    stepQueryBlockLen sys tag (cqStepBit sys tag) true +
    stepQueryBlockLen sys tag (cqStepLen sys tag) false

@[simp] theorem emitTagBlock_length (sys : ContractingSystem) (tag : Fin sys.tags) (basePc endPc : ℕ) :
    (emitTagBlock sys tag basePc endPc).length = tagBlockLen sys tag := by
  unfold emitTagBlock tagBlockLen
  simp only [List.length_append, List.length_cons, List.length_nil,
    emitHeaderQueryBlock_length, emitComputeFramedLen_length, emitStepQueryBlock_length]
  omega

theorem emitTagBlock_targets (sys : ContractingSystem) (tag : Fin sys.tags) (basePc endPc M : ℕ)
    (hendPc : endPc ≤ M) (hend : basePc + tagBlockLen sys tag ≤ M) :
    recValidTargets (emitTagBlock sys tag basePc endPc) M := by
  unfold emitTagBlock
  unfold tagBlockLen at hend
  apply recValidTargets_append
  · apply recValidTargets_append
    · apply recValidTargets_append
      · apply recValidTargets_append
        · apply recValidTargets_append
          · apply recValidTargets_append
            · apply recValidTargets_append
              · apply recValidTargets_append
                · exact recValidTargets_cons trivial (recValidTargets_cons trivial
                    (recValidTargets_cons trivial (recValidTargets_cons (by omega)
                    (recValidTargets_cons trivial (recValidTargets_cons (by omega)
                      recValidTargets_nil)))))
                · exact emitHeaderQueryBlock_targets sys _ _ _ _ _ _ M (by omega)
              · exact recValidTargets_cons hendPc recValidTargets_nil
            · exact emitHeaderQueryBlock_targets sys _ _ _ _ _ _ M (by omega)
          · exact recValidTargets_cons hendPc recValidTargets_nil
        · exact emitComputeFramedLen_targets sys tag _ M (by omega)
      · exact recValidTargets_cons trivial (recValidTargets_cons (by omega) recValidTargets_nil)
    · exact emitStepQueryBlock_targets sys tag _ _ true true _ endPc M hendPc (by omega)
  · exact emitStepQueryBlock_targets sys tag _ _ false false _ endPc M hendPc (by omega)

/-- Concatenate `emitTagBlock` across a list of tags, threading PC offsets. -/
def emitTagList (sys : ContractingSystem) :
    List (Fin sys.tags) → ℕ → ℕ → List (RecInstr (sysWords sys + 1))
  | [], _, _ => []
  | t :: rest, curPc, endPc =>
      emitTagBlock sys t curPc endPc ++ emitTagList sys rest (curPc + tagBlockLen sys t) endPc

@[simp] theorem emitTagList_length (sys : ContractingSystem)
    (ts : List (Fin sys.tags)) (curPc endPc : ℕ) :
    (emitTagList sys ts curPc endPc).length = (ts.map (tagBlockLen sys)).sum := by
  induction ts generalizing curPc with
  | nil => rfl
  | cons t rest ih => simp [emitTagList, ih]

theorem emitTagList_targets (sys : ContractingSystem)
    (ts : List (Fin sys.tags)) (curPc endPc M : ℕ)
    (hendPc : endPc ≤ M) (hend : curPc + (ts.map (tagBlockLen sys)).sum ≤ M) :
    recValidTargets (emitTagList sys ts curPc endPc) M := by
  induction ts generalizing curPc with
  | nil => exact recValidTargets_nil
  | cons t rest ih =>
    simp only [List.map_cons, List.sum_cons] at hend
    apply recValidTargets_append
    · exact emitTagBlock_targets sys t curPc endPc M hendPc (by omega)
    · exact ih (curPc + tagBlockLen sys t) (by omega)

theorem emitTagList_slice (sys : ContractingSystem)
    {prog : List (RecInstr (sysWords sys + 1))}
    (ts : List (Fin sys.tags)) (curPc endPc : ℕ)
    (hslice : SliceAt prog (emitTagList sys ts curPc endPc) curPc)
    {i : ℕ} (hi : i < ts.length) :
    SliceAt prog
      (emitTagBlock sys ts[i] (curPc + ((ts.take i).map (tagBlockLen sys)).sum) endPc)
      (curPc + ((ts.take i).map (tagBlockLen sys)).sum) := by
  induction ts generalizing curPc i with
  | nil => simp at hi
  | cons t rest ih =>
    unfold emitTagList at hslice
    cases i with
    | zero => simpa using hslice.append_left
    | succ i' =>
      have hi' : i' < rest.length := by simpa using hi
      have htail : SliceAt prog (emitTagList sys rest (curPc + tagBlockLen sys t) endPc)
          (curPc + tagBlockLen sys t) := by
        simpa using hslice.append_right
      simpa [Nat.add_assoc] using ih (curPc + tagBlockLen sys t) htail hi'

/-- Starting PC of tag `t`'s block inside `sysToRecFSM sys`. -/
def tagPcOf (sys : ContractingSystem) (t : Fin sys.tags) : ℕ :=
  7 + 3 * sys.tags + (((List.finRange sys.tags).take t.val).map (tagBlockLen sys)).sum

/-- Compile a `ContractingSystem` into a single `RecFSM`. -/
def sysToRecFSM (sys : ContractingSystem) : RecFSM where
  words := sysWords sys
  prog :=
    let pTagsStart := 7 + 3 * sys.tags
    let endPc := pTagsStart + ((List.finRange sys.tags).map (tagBlockLen sys)).sum
    let tagPcs := List.ofFn (tagPcOf sys)
    [ .loadScale (sTmp1 sys),
      .setConst (sTmp2 sys) 1,
      .arith .add (rScale1 sys) (sTmp1 sys) (sTmp2 sys),
      .loadAux (rAux sys),
      .arith .add (rHdrLen sys) (rScale1 sys) (rAux sys),
      .arith .add (rHdrLen sys) (rHdrLen sys) (sTmp2 sys),
      .loadTag (sTmp1 sys) ] ++
    recReturnDispatch (sTmp1 sys) (sTmp2 sys) tagPcs ++
    emitTagList sys (List.finRange sys.tags) pTagsStart endPc

theorem sysToRecFSM_prog_length (sys : ContractingSystem) :
    (sysToRecFSM sys).prog.length =
      7 + 3 * sys.tags + ((List.finRange sys.tags).map (tagBlockLen sys)).sum := by
  simp [sysToRecFSM]; omega

theorem sysToRecFSM_validTargets (sys : ContractingSystem) :
    (sysToRecFSM sys).ValidTargets := by
  have hvt : recValidTargets (sysToRecFSM sys).prog (sysToRecFSM sys).prog.length := by
    rw [sysToRecFSM_prog_length sys]
    unfold sysToRecFSM
    dsimp only
    apply recValidTargets_append
    · apply recValidTargets_append
      · repeat (first | exact recValidTargets_nil | apply recValidTargets_cons trivial)
      · apply recReturnDispatch_targets
        intro tgt htgt
        rw [List.mem_ofFn] at htgt
        obtain ⟨t, rfl⟩ := htgt
        unfold tagPcOf
        have htake : (((List.finRange sys.tags).take t.val).map (tagBlockLen sys)).sum ≤
            ((List.finRange sys.tags).map (tagBlockLen sys)).sum := by
          have hsp := List.take_append_drop t.val (List.finRange sys.tags)
          have hsum : (((List.finRange sys.tags).take t.val).map (tagBlockLen sys)).sum +
              (((List.finRange sys.tags).drop t.val).map (tagBlockLen sys)).sum =
              ((List.finRange sys.tags).map (tagBlockLen sys)).sum := by
            rw [← List.sum_append, ← List.map_append, hsp]
          omega
        omega
    · exact emitTagList_targets sys (List.finRange sys.tags) _ _ _ (le_refl _) (le_refl _)
  intro instr hmem
  cases instr <;> exact hvt _ hmem

/-- Step-case branch of `sysToRecFSM_implements`, factored out for modular proof size. -/
private theorem sysToRecFSM_step_aux {sys : ContractingSystem} {Inv : Fin sys.tags → ℕ → ℕ → Prop}
    (hval : sys.Valid Inv)
    {tagVal scale aux isBit pos preSteps basePc pStep pStepBranch pStepBit pStepLen : ℕ}
    (htag : tagVal < sys.tags) (hinv : Inv ⟨tagVal, htag⟩ scale aux)
    (hstep : sys.baseLimit ≤ scale)
    (hcase : isBit = 0 ∧ pos = 0 ∨ isBit = 1 ∧ pos < (sys.specOutput ⟨tagVal, htag⟩ scale aux).length)
    (hpre_le : preSteps ≤ 3 * sys.tags + 11)
    (hpStepBranch : pStepBranch = pStep + computeFramedLenLen sys ⟨tagVal, htag⟩)
    (hpStepBit : pStepBit = pStepBranch + 2)
    (hpStepLen : pStepLen = pStepBit + stepQueryBlockLen sys ⟨tagVal, htag⟩ (cqStepBit sys ⟨tagVal, htag⟩) true)
    (hB_word : ((scale + 2) ^ frameExp sys) ^ maxQWordExp sys ≤ (scale + 2) ^ sysWordExp sys)
    (hB_le_bound : (scale + 2) ^ frameExp sys ≤ (scale + 2) ^ sysWordExp sys)
    (h2_lt : 2 < (scale + 2) ^ sysWordExp sys)
    (haux_exp : aux < (scale + 2) ^ sys.auxExp)
    (hB_hdr : (headerInput scale aux).length + 2 ≤ (scale + 2) ^ frameExp sys)
    (hscale_lt : scale < (scale + 2) ^ sysWordExp sys)
    (hmaxProg_lt : maxStepProgLen sys < (scale + 2) ^ sysWordExp sys)
    (hSQ_le_sq : ((scale + 2) ^ frameExp sys) ^ maxQStepExp sys ≤
      (((scale + 2) ^ frameExp sys) ^ maxQStepExp sys) ^ 2)
    (hbudget_step : sysStepConst sys * (((scale + 2) ^ frameExp sys) ^ maxQStepExp sys) ^ 2 ≤
      (scale + 2) ^ sysLocalStepExp sys)
    (hBrStep : ((sysToRecFSM sys).prog : List (RecInstr (sysWords sys + 1)))[basePc + 3]? =
      some (.branchZero (sTmp1 sys) pStep))
    (hslCompLen : SliceAt ((sysToRecFSM sys).prog : List (RecInstr (sysWords sys + 1)))
      (emitComputeFramedLen sys ⟨tagVal, htag⟩ pStep) pStep)
    (hslStepBr : SliceAt ((sysToRecFSM sys).prog : List (RecInstr (sysWords sys + 1)))
      [.loadIsBit (sTmp1 sys), .branchZero (sTmp1 sys) pStepLen] pStepBranch)
    (hslStepBit : SliceAt ((sysToRecFSM sys).prog : List (RecInstr (sysWords sys + 1)))
      (emitStepQueryBlock sys ⟨tagVal, htag⟩ (cqStepBit sys ⟨tagVal, htag⟩)
        (stepBit_words_le sys ⟨tagVal, htag⟩) true true pStepBit (sysToRecFSM sys).prog.length) pStepBit)
    (hslStepLen : SliceAt ((sysToRecFSM sys).prog : List (RecInstr (sysWords sys + 1)))
      (emitStepQueryBlock sys ⟨tagVal, htag⟩ (cqStepLen sys ⟨tagVal, htag⟩)
        (stepLen_words_le sys ⟨tagVal, htag⟩) false false pStepLen (sysToRecFSM sys).prog.length) pStepLen)
    {rC3 : Fin (sysWords sys + 1) → ℕ}
    (hrunCheck : RecRunsProg ((sysToRecFSM sys).prog : List (RecInstr (sysWords sys + 1)))
      sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos ((scale + 2) ^ sysWordExp sys)
      0 (basePc + 3) preSteps (fun _ => 0) rC3)
    (hbC3 : ∀ r, rC3 r < (scale + 2) ^ sysWordExp sys)
    (ht1_z : rC3 (sTmp1 sys) = 0)
    (hrC3_hdr : rC3 (rHdrLen sys) = scale + aux + 2)
    (hrC3_s1 : rC3 (rScale1 sys) = scale + 1)
    (hrC3_a : rC3 (rAux sys) = aux) :
    ∃ s ≤ (scale + 2) ^ sysLocalStepExp sys, ∃ endRegs,
      (sysToRecFSM sys).RunsFrame sys.specVal tagVal scale aux isBit pos
        ((scale + 2) ^ sysWordExp sys) s (fun _ => 0) endRegs ∧
      endRegs 0 = sys.specVal tagVal scale aux isBit pos ∧
      ∀ k < s,
        let st := ((sysToRecFSM sys).stepWith sys.specVal tagVal scale aux isBit pos)^[k] (0, fun _ => 0)
        ∀ tr sr ar br pr, (sysToRecFSM sys).prog[st.1]? = some (.callRec tr sr ar br pr) →
          sys.Dom Inv (st.2 tr) (st.2 sr) (st.2 ar) (st.2 br) (st.2 pr) ∧ (st.2 sr + 2) ^ 2 ≤ scale + 2 := by
  let tag : Fin sys.tags := ⟨tagVal, htag⟩
  let bound := (scale + 2) ^ sysWordExp sys
  let B := (scale + 2) ^ frameExp sys
  let prog : List (RecInstr (sysWords sys + 1)) := (sysToRecFSM sys).prog
  let r0 : Fin (sysWords sys + 1) → ℕ := fun _ => 0
  have hTag := hval.child_tag_lt tag scale aux hinv hstep
  have hScale : ∀ c : Fin sys.childCount,
      (sys.childScale tag c).eval (headerInput scale aux) 0 < scale := fun c =>
    lt_of_sq_add_two_le (hval.child_contract tag scale aux hinv hstep c)
  let children : Fin sys.childCount → Input := fun c => sys.specOutput
    ⟨(sys.childTag tag c).eval (headerInput scale aux) 0, hTag c⟩
    ((sys.childScale tag c).eval (headerInput scale aux) 0)
    ((sys.childAux tag c).eval (headerInput scale aux) 0)
  have hclen : ∀ c : Fin sys.childCount, (children c).length < (scale + 2) ^ sys.outExp := fun c => by
    have h1 := hval.output_length_lt _ _ _ (hval.child_inv tag scale aux hinv hstep c)
    have h2 := hScale c
    exact h1.trans_le (Nat.pow_le_pow_left (by omega) _)
  have hB_frm : (framedInput scale aux children).length + 2 ≤ B :=
    framedInput_len_add_two_le sys haux_exp hclen
  have hChildBnd : ∀ c : Fin sys.childCount, 2 * (children c).length + 1 < bound := fun c => by
    have h1 := hclen c
    have h2 : 2 * (children c).length + 1 ≤ 2 * (scale + 2) ^ sys.outExp := by omega
    have h3 : 2 * (scale + 2) ^ sys.outExp ≤ (scale + 2) ^ (sys.outExp + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    have h4 : (scale + 2) ^ (sys.outExp + 1) ≤ B :=
      Nat.pow_le_pow_right (by omega) (by unfold frameExp; have := le_max_right (hdrExp sys) sys.outExp; omega)
    have hlt : 2 * (children c).length + 1 < 2 * (scale + 2) ^ sys.outExp := by omega
    omega
  have hBrStep' : prog[basePc + 3]? = some (.branchZero (sTmp1 sys) pStep) := hBrStep
  have hslCompLen' : SliceAt prog (emitComputeFramedLen sys tag pStep) pStep := hslCompLen
  have hslStepBr' : SliceAt prog [.loadIsBit (sTmp1 sys), .branchZero (sTmp1 sys) pStepLen] pStepBranch := hslStepBr
  have hslStepBit' : SliceAt prog (emitStepQueryBlock sys tag (cqStepBit sys tag)
      (stepBit_words_le sys tag) true true pStepBit (sysToRecFSM sys).prog.length) pStepBit := hslStepBit
  have hslStepLen' : SliceAt prog (emitStepQueryBlock sys tag (cqStepLen sys tag)
      (stepLen_words_le sys tag) false false pStepLen (sysToRecFSM sys).prog.length) pStepLen := hslStepLen
  have hrunCheck' : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
      0 (basePc + 3) preSteps r0 rC3 := hrunCheck
  have hc3 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
      (basePc + 3) pStep 1 rC3 rC3 := by
    simpa [RecInstr.execWith, ht1_z] using
      RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
        (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
        hBrStep' (fun _ _ _ _ _ h => by cases h) hbC3 hbC3
  -- Compute framedInput.length into rVLen
  let rV0 := Function.update rC3 (rVLen sys) (rC3 (rHdrLen sys))
  have hbV0 : ∀ r, rV0 r < bound := update_lt_bound hbC3 (hbC3 _)
  have hsV0 := RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
    (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
    hslCompLen'.append_left.single (fun _ _ _ _ _ h => by cases h) hbC3 hbV0
  have hslLenLoop : SliceAt prog (emitFramedLenLoop sys tag (List.finRange sys.childCount) (pStep + 1))
      (pStep + 1) := by simpa using hslCompLen'.append_right
  have hrV0_V : rV0 (rVLen sys) = scale + aux + 2 := by simp [rV0, hrC3_hdr]
  have hrV0_hdr : rV0 (rHdrLen sys) = scale + aux + 2 := by
    simp only [rV0, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rHdrLen sys ≠ rVLen sys), hrC3_hdr]
  have hrV0_s1 : rV0 (rScale1 sys) = scale + 1 := by
    simp only [rV0, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rScale1 sys ≠ rVLen sys), hrC3_s1]
  have hrV0_a : rV0 (rAux sys) = aux := by
    simp only [rV0, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rAux sys ≠ rVLen sys), hrC3_a]
  have hacc_lt : rV0 (rVLen sys) +
      ((List.finRange sys.childCount).map fun c => 2 * (children c).length + 1).sum < bound := by
    rw [hrV0_V, map_finRange_eq_ofFn]
    have := framedInput_length scale aux children
    omega
  obtain ⟨sLen, hsLen_le, rV1, hrunLen, hrV1_V, hrV1_hdr, hrV1_s1, hrV1_a⟩ :=
    emitFramedLenLoop_runs sys hval (tagVal := tagVal) (isBit := isBit) (pos := pos)
      tag hinv hstep hscale_lt h2_lt hB_hdr hB_word
      (List.finRange sys.childCount) hslLenLoop hbV0 hrV0_hdr hrV0_s1 hrV0_a hacc_lt
  have hbV1 : ∀ r, rV1 r < bound := hrunLen.end_bound
  have hrV1_V' : rV1 (rVLen sys) = (framedInput scale aux children).length := by
    rw [hrV1_V, hrV0_V, map_finRange_eq_ofFn, framedInput_length]
  have hpStepBr_eq : pStep + 1 + framedLenLoopLen sys tag (List.finRange sys.childCount) = pStepBranch := by
    rw [hpStepBranch]; dsimp only [tag]; unfold computeFramedLenLen; omega
  rw [hpStepBr_eq] at hrunLen
  -- Load isBit and branch
  let rV2 := Function.update rV1 (sTmp1 sys) isBit
  have hib_lt : isBit < bound := by rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hbV2 : ∀ r, rV2 r < bound := update_lt_bound hbV1 hib_lt
  have hsBr0 := RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
    (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
    hslStepBr'.cons_head (fun _ _ _ _ _ h => by cases h) hbV1 hbV2
  have hrV2_V : rV2 (rVLen sys) = (framedInput scale aux children).length := by
    simp only [rV2, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rVLen sys ≠ sTmp1 sys), hrV1_V']
  have hrV2_hdr : rV2 (rHdrLen sys) = scale + aux + 2 := by
    simp only [rV2, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rHdrLen sys ≠ sTmp1 sys), hrV1_hdr]
  have hrV2_s1 : rV2 (rScale1 sys) = scale + 1 := by
    simp only [rV2, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rScale1 sys ≠ sTmp1 sys), hrV1_s1]
  have hrV2_a : rV2 (rAux sys) = aux := by
    simp only [rV2, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rAux sys ≠ sTmp1 sys), hrV1_a]
  have hrunPreStep := (((hrunCheck'.trans hc3).trans hsV0).trans hrunLen).trans hsBr0
  have hsLen_sq : sLen ≤ (sys.childCount * (3 * paramBankSize sys + 43)) * (B ^ maxQStepExp sys) ^ 2 := by
    simp only [List.length_finRange] at hsLen_le
    calc sLen ≤ sys.childCount * ((3 * paramBankSize sys + 43) * B ^ maxQStepExp sys) := hsLen_le
      _ = (sys.childCount * (3 * paramBankSize sys + 43)) * B ^ maxQStepExp sys := by rw [← Nat.mul_assoc]
      _ ≤ (sys.childCount * (3 * paramBankSize sys + 43)) * (B ^ maxQStepExp sys) ^ 2 :=
        Nat.mul_le_mul_left _ hSQ_le_sq
  have hB_pos0 : (if false = true then 0 else 0) + 2 ≤ B :=
    Nat.le_trans (Nat.le_add_left 2 _) hB_hdr
  have hSQ_pos : 1 ≤ B ^ maxQStepExp sys := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, hpos_lt⟩
  · -- Step + length (isBit = 0)
    have hsBr1 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux 0 0 bound
        (pStepBranch + 1) pStepLen 1 rV2 rV2 := by
      simpa [RecInstr.execWith, rV2] using
        RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
          (tag := tagVal) (scale := scale) (aux := aux) (isBit := 0) (pos := 0)
          hslStepBr'.cons_tail.cons_head (fun _ _ _ _ _ h => by cases h) hbV2 hbV2
    obtain ⟨sQ, hsQ_le, rEnd, hrunQ, hrEnd_ret⟩ :=
      emitStepQueryBlock_runs sys hval (tagVal := tagVal) (isBit := 0) (pos := 0)
        tag hinv hstep (cqStepLen sys tag)
        (stepLen_words_le sys tag) (stepLen_progLen_le sys tag) false false
        hscale_lt h2_lt hmaxProg_lt hB_hdr hB_frm hB_pos0 hB_word
        (stepLen_wordExp_le sys tag) (stepLen_stepExp_le sys tag) hChildBnd
        hslStepLen' hbV2 hrV2_V hrV2_hdr hrV2_s1 hrV2_a
    have htot := (hrunPreStep.trans hsBr1).trans hrunQ
    obtain ⟨s', hs'_le, hrf, hcalls⟩ :=
      RecFSM.runsFrame_of_validTargets (sysToRecFSM_validTargets sys) htot
    have htot_le : preSteps + 1 + 1 + sLen + 1 + 1 + sQ ≤ (scale + 2) ^ sysLocalStepExp sys := by
      have hsQ_le' : sQ ≤ (mainBankSize sys + 3 +
          (18 + 3 * maxStepProgLen sys + sys.childCount * (3 * paramBankSize sys + 55))) *
          (B ^ maxQStepExp sys) ^ 2 := hsQ_le
      have h1 : preSteps + 1 + 1 + sLen + 1 + 1 + sQ ≤
          sysStepConst sys * (B ^ maxQStepExp sys) ^ 2 := by
        have hlin : 3 * sys.tags + 16 ≤ (3 * sys.tags + 16) * (B ^ maxQStepExp sys) ^ 2 :=
          Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
        have hconst : (3 * sys.tags + 16) + sys.childCount * (3 * paramBankSize sys + 43) +
            (mainBankSize sys + 3 + (18 + 3 * maxStepProgLen sys + sys.childCount * (3 * paramBankSize sys + 55))) ≤
            sysStepConst sys := by
          unfold sysStepConst
          have hc : sys.childCount * (3 * paramBankSize sys + 43) +
              sys.childCount * (3 * paramBankSize sys + 55) =
              sys.childCount * (6 * paramBankSize sys + 98) := by
            rw [← Nat.mul_add]; congr 1; omega
          omega
        have hmul := Nat.mul_le_mul_right ((B ^ maxQStepExp sys) ^ 2) hconst
        rw [Nat.add_mul, Nat.add_mul] at hmul
        omega
      exact h1.trans hbudget_step
    refine ⟨s', hs'_le.trans htot_le, rEnd, hrf, ?_, hcalls⟩
    change rEnd (rRet sys) = _
    rw [hrEnd_ret]
    simp [ContractingSystem.specVal, htag, sys.specOutput_step tag hstep hTag hScale,
      Transducer.output, tag]
  · -- Step + bit (isBit = 1)
    have hsBr1 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux 1 pos bound
        (pStepBranch + 1) pStepBit 1 rV2 rV2 := by
      simpa [RecInstr.execWith, rV2, hpStepBit] using
        RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
          (tag := tagVal) (scale := scale) (aux := aux) (isBit := 1) (pos := pos)
          hslStepBr'.cons_tail.cons_head (fun _ _ _ _ _ h => by cases h) hbV2 hbV2
    have hB_pos : pos + 2 ≤ B :=
      pos_add_two_le_framePow sys (hpos_lt.trans (hval.output_length_lt tag scale aux hinv))
    obtain ⟨sQ, hsQ_le, rEnd, hrunQ, hrEnd_ret⟩ :=
      emitStepQueryBlock_runs sys hval (tagVal := tagVal) (isBit := 1) (pos := pos)
        tag hinv hstep (cqStepBit sys tag)
        (stepBit_words_le sys tag) (stepBit_progLen_le sys tag) true true
        hscale_lt h2_lt hmaxProg_lt hB_hdr hB_frm hB_pos hB_word
        (stepBit_wordExp_le sys tag) (stepBit_stepExp_le sys tag) hChildBnd
        hslStepBit' hbV2 hrV2_V hrV2_hdr hrV2_s1 hrV2_a
    have htot := (hrunPreStep.trans hsBr1).trans hrunQ
    obtain ⟨s', hs'_le, hrf, hcalls⟩ :=
      RecFSM.runsFrame_of_validTargets (sysToRecFSM_validTargets sys) htot
    have htot_le : preSteps + 1 + 1 + sLen + 1 + 1 + sQ ≤ (scale + 2) ^ sysLocalStepExp sys := by
      have hsQ_le' : sQ ≤ (mainBankSize sys + 3 +
          (18 + 3 * maxStepProgLen sys + sys.childCount * (3 * paramBankSize sys + 55))) *
          (B ^ maxQStepExp sys) ^ 2 := hsQ_le
      have h1 : preSteps + 1 + 1 + sLen + 1 + 1 + sQ ≤
          sysStepConst sys * (B ^ maxQStepExp sys) ^ 2 := by
        have hlin : 3 * sys.tags + 16 ≤ (3 * sys.tags + 16) * (B ^ maxQStepExp sys) ^ 2 :=
          Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
        have hconst : (3 * sys.tags + 16) + sys.childCount * (3 * paramBankSize sys + 43) +
            (mainBankSize sys + 3 + (18 + 3 * maxStepProgLen sys + sys.childCount * (3 * paramBankSize sys + 55))) ≤
            sysStepConst sys := by
          unfold sysStepConst
          have hc : sys.childCount * (3 * paramBankSize sys + 43) +
              sys.childCount * (3 * paramBankSize sys + 55) =
              sys.childCount * (6 * paramBankSize sys + 98) := by
            rw [← Nat.mul_add]; congr 1; omega
          omega
        have hmul := Nat.mul_le_mul_right ((B ^ maxQStepExp sys) ^ 2) hconst
        rw [Nat.add_mul, Nat.add_mul] at hmul
        omega
      exact h1.trans hbudget_step
    refine ⟨s', hs'_le.trans htot_le, rEnd, hrf, ?_, hcalls⟩
    change rEnd (rRet sys) = _
    rw [hrEnd_ret]
    simp only [↓reduceIte, ContractingSystem.specVal, htag, dite_true, Nat.one_ne_zero]
    have hread : (sys.specOutput tag scale aux).read pos =
        ((sys.step tag).bitQuery.eval (framedInput scale aux children) pos).testBit 0 := by
      have hpos_out : pos < ((sys.step tag).output (framedInput scale aux children)).length := by
        rwa [← sys.specOutput_step tag hstep hTag hScale]
      rw [sys.specOutput_step tag hstep hTag hScale]
      unfold Transducer.output at hpos_out
      simp [Input.read, Transducer.output, hpos_out, children]
    change _ = ((sys.specOutput tag scale aux).read pos).toNat
    rw [hread]
    exact (testBit_zero_toNat_eq_mod_two _).symm

/-- Main Layer-3B correctness theorem: `sysToRecFSM sys` implements `sys.specVal` on `sys.Dom Inv`
with fixed polynomial word exponent `sysWordExp sys` and local step exponent `sysLocalStepExp sys`. -/
theorem sysToRecFSM_implements {sys : ContractingSystem} {Inv : Fin sys.tags → ℕ → ℕ → Prop}
    (hval : sys.Valid Inv) :
    (sysToRecFSM sys).Implements sys.specVal (sys.Dom Inv) (sysWordExp sys) (sysLocalStepExp sys) := by
  have hwe_ge_2 : 2 ≤ sysWordExp sys := by
    unfold sysWordExp
    exact le_trans (by omega) (le_max_right ..)
  have hwe_pos : 1 ≤ sysWordExp sys := by omega
  have hwe_prod : frameExp sys * maxQWordExp sys ≤ sysWordExp sys := le_max_left ..
  have hwe_clog : Nat.clog 2 (max (max sys.tags sys.baseLimit) (maxStepProgLen sys) + 2) + 2 ≤
      sysWordExp sys := le_max_right ..
  have hconst_lt : ∀ scale,
      max (max sys.tags sys.baseLimit) (maxStepProgLen sys) < (scale + 2) ^ sysWordExp sys := by
    intro scale
    set M := max (max sys.tags sys.baseLimit) (maxStepProgLen sys)
    have h1 : M + 2 ≤ 2 ^ Nat.clog 2 (M + 2) := Nat.le_pow_clog (by decide) _
    have h2 : 2 ^ Nat.clog 2 (M + 2) ≤ (scale + 2) ^ sysWordExp sys :=
      (Nat.pow_le_pow_left (by omega : 2 ≤ scale + 2) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  refine ⟨hwe_pos, sysToRecFSM_validTargets sys, ?_, ?_⟩
  · -- dom_bounds
    intro tag scale aux isBit pos ⟨htag, hinv, hcase⟩
    have htags_lt : sys.tags < (scale + 2) ^ sysWordExp sys :=
      lt_of_le_of_lt ((le_max_left ..).trans (le_max_left ..)) (hconst_lt scale)
    have h2_lt : 2 < (scale + 2) ^ sysWordExp sys := by
      calc 2 < 2 ^ 2 := by decide
        _ ≤ (scale + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ (scale + 2) ^ sysWordExp sys := Nat.pow_le_pow_right (by omega) hwe_ge_2
    have haux_lt : aux < (scale + 2) ^ sysWordExp sys := by
      have h1 := hval.aux_lt ⟨tag, htag⟩ scale aux hinv
      have h2 : sys.auxExp ≤ sysWordExp sys := by
        have ha : sys.auxExp ≤ hdrExp sys := le_trans (le_max_right 1 sys.auxExp) (by unfold hdrExp; omega)
        have hf : hdrExp sys ≤ frameExp sys := le_trans (le_max_left (hdrExp sys) sys.outExp) (by unfold frameExp; omega)
        have hm : 1 ≤ maxQWordExp sys := le_max_left ..
        have hfm : frameExp sys ≤ frameExp sys * maxQWordExp sys := Nat.le_mul_of_pos_right _ hm
        omega
      exact h1.trans_le (Nat.pow_le_pow_right (by omega) h2)
    have hscale_lt : scale < (scale + 2) ^ sysWordExp sys := by
      calc scale < scale + 2 := by omega
        _ = (scale + 2) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (scale + 2) ^ sysWordExp sys := Nat.pow_le_pow_right (by omega) hwe_pos
    have hpos_lt : pos < (scale + 2) ^ sysWordExp sys := by
      rcases hcase with ⟨_, rfl⟩ | ⟨_, hplt⟩
      · omega
      · have hlen := hval.output_length_lt ⟨tag, htag⟩ scale aux hinv
        have ho : sys.outExp ≤ sysWordExp sys := by
          have hf : sys.outExp ≤ frameExp sys := le_trans (le_max_right (hdrExp sys) sys.outExp) (by unfold frameExp; omega)
          have hm : 1 ≤ maxQWordExp sys := le_max_left ..
          have hfm : frameExp sys ≤ frameExp sys * maxQWordExp sys := Nat.le_mul_of_pos_right _ hm
          omega
        exact (hplt.trans hlen).trans_le (Nat.pow_le_pow_right (by omega) ho)
    have hib_lt : isBit < (scale + 2) ^ sysWordExp sys := by
      rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    exact ⟨htag.trans htags_lt, hscale_lt, haux_lt, hib_lt, hpos_lt⟩
  · -- runs
    intro tagVal scale aux isBit pos ⟨htag, hinv, hcase⟩
    let tag : Fin sys.tags := ⟨tagVal, htag⟩
    let bound := (scale + 2) ^ sysWordExp sys
    let B := (scale + 2) ^ frameExp sys
    let prog : List (RecInstr (sysWords sys + 1)) := (sysToRecFSM sys).prog
    let endPc := prog.length
    have h1_maxW : 1 ≤ maxQWordExp sys := le_max_left ..
    have hB_word : B ^ maxQWordExp sys ≤ bound := by
      dsimp only [B, bound]
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by omega) hwe_prod
    have hB_le_bound : B ≤ bound := by
      calc B = B ^ 1 := (Nat.pow_one _).symm
        _ ≤ B ^ maxQWordExp sys := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) h1_maxW
        _ ≤ bound := hB_word
    have h2_lt : 2 < bound := by
      calc 2 < 2 ^ 2 := by decide
        _ ≤ (scale + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ bound := Nat.pow_le_pow_right (by omega) hwe_ge_2
    have haux_exp : aux < (scale + 2) ^ sys.auxExp := hval.aux_lt tag scale aux hinv
    have hB_hdr : (headerInput scale aux).length + 2 ≤ B :=
      (headerInput_len_add_two_le sys haux_exp).trans
        (Nat.pow_le_pow_right (by omega) (by unfold frameExp; have := le_max_left (hdrExp sys) sys.outExp; omega))
    have hhdr_lt : scale + aux + 2 < bound := by
      have := headerInput_length scale aux; omega
    have hscale_lt : scale < bound := by omega
    have htags_lt : sys.tags < bound :=
      lt_of_le_of_lt ((le_max_left ..).trans (le_max_left ..)) (hconst_lt scale)
    have hbaseLim_lt : sys.baseLimit < bound :=
      lt_of_le_of_lt ((le_max_right ..).trans (le_max_left ..)) (hconst_lt scale)
    have hmaxProg_lt : maxStepProgLen sys < bound :=
      lt_of_le_of_lt (le_max_right ..) (hconst_lt scale)
    have hSQ_pos : 1 ≤ B ^ maxQStepExp sys := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))
    have hSQ_le_sq : B ^ maxQStepExp sys ≤ (B ^ maxQStepExp sys) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ hSQ_pos
    have hbudget_step :
        sysStepConst sys * (B ^ maxQStepExp sys) ^ 2 ≤ (scale + 2) ^ sysLocalStepExp sys := by
      have hc : sysStepConst sys ≤ (scale + 2) ^ Nat.clog 2 (sysStepConst sys + 1) := by
        calc sysStepConst sys
          ≤ sysStepConst sys + 1 := Nat.le_succ _
          _ ≤ 2 ^ Nat.clog 2 (sysStepConst sys + 1) := Nat.le_pow_clog (by decide) _
          _ ≤ (scale + 2) ^ Nat.clog 2 (sysStepConst sys + 1) := Nat.pow_le_pow_left (by omega) _
      have hsq : (B ^ maxQStepExp sys) ^ 2 = (scale + 2) ^ (2 * (frameExp sys * maxQStepExp sys)) := by
        dsimp only [B]
        rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm _ 2]
        congr 1; rw [Nat.mul_left_comm]
      rw [hsq]
      calc sysStepConst sys * (scale + 2) ^ (2 * (frameExp sys * maxQStepExp sys))
        ≤ (scale + 2) ^ Nat.clog 2 (sysStepConst sys + 1) *
            (scale + 2) ^ (2 * (frameExp sys * maxQStepExp sys)) := Nat.mul_le_mul_right _ hc
        _ = (scale + 2) ^ sysLocalStepExp sys := by rw [← Nat.pow_add]; rfl
    -- Top-level slices of `prog`
    have hslAll : SliceAt prog prog 0 := SliceAt.refl prog
    have hslTop12 := hslAll.append_left
    have hslPre := hslTop12.append_left
    have hslDisp : SliceAt prog (recReturnDispatch (sTmp1 sys) (sTmp2 sys) (List.ofFn (tagPcOf sys))) 7 :=
      hslTop12.append_right.cast_base (by simp)
    have hslTags : SliceAt prog
        (emitTagList sys (List.finRange sys.tags) (7 + 3 * sys.tags) endPc)
        (7 + 3 * sys.tags) := by
      have hend_eq : endPc = 7 + 3 * sys.tags + ((List.finRange sys.tags).map (tagBlockLen sys)).sum :=
        sysToRecFSM_prog_length sys
      rw [hend_eq]
      exact hslAll.append_right.cast_base (by simp; omega)
    -- Preamble execution (0 -> 7 -> tagPcOf sys tag)
    let r0 : Fin (sysWords sys + 1) → ℕ := fun _ => 0
    have hb0 : ∀ r, r0 r < bound := fun _ => by dsimp [r0]; omega
    let rp1 := Function.update r0 (sTmp1 sys) scale
    let rp2 := Function.update rp1 (sTmp2 sys) 1
    let rp3 := Function.update rp2 (rScale1 sys) (scale + 1)
    let rp4 := Function.update rp3 (rAux sys) aux
    let rp5 := Function.update rp4 (rHdrLen sys) (scale + 1 + aux)
    let rp6 := Function.update rp5 (rHdrLen sys) (scale + 1 + aux + 1)
    let rp7 := Function.update rp6 (sTmp1 sys) tagVal
    have hbp1 : ∀ r, rp1 r < bound := update_lt_bound hb0 hscale_lt
    have hbp2 : ∀ r, rp2 r < bound := update_lt_bound hbp1 (by omega)
    have hbp3 : ∀ r, rp3 r < bound := update_lt_bound hbp2 (by omega)
    have hbp4 : ∀ r, rp4 r < bound := update_lt_bound hbp3 (by omega)
    have hbp5 : ∀ r, rp5 r < bound := update_lt_bound hbp4 (by omega)
    have hbp6 : ∀ r, rp6 r < bound := update_lt_bound hbp5 (by omega)
    have hbp7 : ∀ r, rp7 r < bound := update_lt_bound hbp6 (htag.trans htags_lt)
    have hp0 := RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
      (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
      hslPre.cons_head (fun _ _ _ _ _ h => by cases h) hb0 hbp1
    have hp1 := RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
      (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
      hslPre.cons_tail.cons_head (fun _ _ _ _ _ h => by cases h) hbp1 hbp2
    have hrp2_t1 : rp2 (sTmp1 sys) = scale := by
      simp [rp2, rp1, Function.update_of_ne (fin_ne_of_val_ne (by simp) : sTmp1 sys ≠ sTmp2 sys)]
    have hrp2_t2 : rp2 (sTmp2 sys) = 1 := by simp [rp2]
    have hp2 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound 2 3 1 rp2 rp3 := by
      simpa [RecInstr.execWith, Arith.eval, hrp2_t1, hrp2_t2, rp3] using
        RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
          (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
          hslPre.cons_tail.cons_tail.cons_head (fun _ _ _ _ _ h => by cases h) hbp2
          (by simpa [RecInstr.execWith, Arith.eval, hrp2_t1, hrp2_t2] using hbp3)
    have hp3 := RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
      (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
      hslPre.cons_tail.cons_tail.cons_tail.cons_head (fun _ _ _ _ _ h => by cases h) hbp3 hbp4
    have hrp4_s1 : rp4 (rScale1 sys) = scale + 1 := by
      simp [rp4, rp3, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rScale1 sys ≠ rAux sys)]
    have hrp4_a : rp4 (rAux sys) = aux := by simp [rp4]
    have hp4 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound 4 5 1 rp4 rp5 := by
      simpa [RecInstr.execWith, Arith.eval, hrp4_s1, hrp4_a, rp5] using
        RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
          (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
          hslPre.cons_tail.cons_tail.cons_tail.cons_tail.cons_head
          (fun _ _ _ _ _ h => by cases h) hbp4
          (by simpa [RecInstr.execWith, Arith.eval, hrp4_s1, hrp4_a] using hbp5)
    have hrp5_h : rp5 (rHdrLen sys) = scale + 1 + aux := by simp [rp5]
    have hrp5_t2 : rp5 (sTmp2 sys) = 1 := by
      simp [rp5, rp4, rp3,
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : sTmp2 sys ≠ rHdrLen sys),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : sTmp2 sys ≠ rAux sys),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : sTmp2 sys ≠ rScale1 sys), hrp2_t2]
    have hp5 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound 5 6 1 rp5 rp6 := by
      simpa [RecInstr.execWith, Arith.eval, hrp5_h, hrp5_t2, rp6] using
        RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
          (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
          hslPre.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_head
          (fun _ _ _ _ _ h => by cases h) hbp5
          (by simpa [RecInstr.execWith, Arith.eval, hrp5_h, hrp5_t2] using hbp6)
    have hp6 := RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
      (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
      hslPre.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_head
      (fun _ _ _ _ _ h => by cases h) hbp6 hbp7
    obtain ⟨rT0, hrunDisp, hrT0_pres⟩ :=
      recReturnDispatch_runs (spec := sys.specVal) (Dom := sys.Dom Inv) (tag := tagVal)
        (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
        (fin_ne_of_val_ne (by simp)) (by omega)
        (List.ofFn (tagPcOf sys)) hslDisp hbp7 (by simpa using htag) (by simp [rp7])
    have htgt_tag : (List.ofFn (tagPcOf sys))[tagVal]'(by simpa using htag) = tagPcOf sys tag := by
      simp [tag]
    rw [htgt_tag] at hrunDisp
    have hrunPreamble := ((((((hp0.trans hp1).trans hp2).trans hp3).trans hp4).trans hp5).trans hp6).trans hrunDisp
    have hbT0 : ∀ r, rT0 r < bound := hrunPreamble.end_bound
    have hrT0_hdr : rT0 (rHdrLen sys) = scale + aux + 2 := by
      rw [hrT0_pres _ (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp))]
      simp [rp7, rp6, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rHdrLen sys ≠ sTmp1 sys)]
      omega
    have hrT0_s1 : rT0 (rScale1 sys) = scale + 1 := by
      rw [hrT0_pres _ (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp))]
      simp [rp7, rp6, rp5,
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rScale1 sys ≠ sTmp1 sys),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rScale1 sys ≠ rHdrLen sys), hrp4_s1]
    have hrT0_a : rT0 (rAux sys) = aux := by
      rw [hrT0_pres _ (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp))]
      simp [rp7, rp6, rp5,
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rAux sys ≠ sTmp1 sys),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rAux sys ≠ rHdrLen sys), hrp4_a]
    -- Extract slice for `emitTagBlock sys tag (tagPcOf sys tag) endPc`
    let basePc := tagPcOf sys tag
    have hslTag : SliceAt prog (emitTagBlock sys tag basePc endPc) basePc := by
      have hsl := emitTagList_slice sys (List.finRange sys.tags) (7 + 3 * sys.tags) endPc hslTags
        (by simpa using htag)
      simpa [basePc, tagPcOf, tag] using hsl
    -- Sub-slices of `emitTagBlock`
    let pBase := basePc + 4
    let pBaseBit := pBase + 2
    let baseBitLen := headerQueryBlockLen (cqBaseBit sys tag) true + 1
    let pBaseLen := pBaseBit + baseBitLen
    let baseLenLen := headerQueryBlockLen (cqBaseLen sys tag) false + 1
    let pStep := pBaseLen + baseLenLen
    let pStepBranch := pStep + computeFramedLenLen sys tag
    let pStepBit := pStepBranch + 2
    let stepBitLen := stepQueryBlockLen sys tag (cqStepBit sys tag) true
    let pStepLen := pStepBit + stepBitLen
    have hst8 := hslTag.append_left
    have hst7 := hst8.append_left
    have hst6 := hst7.append_left
    have hst5 := hst6.append_left
    have hst4 := hst5.append_left
    have hst3 := hst4.append_left
    have hst2 := hst3.append_left
    have hslTagHead := hst2.append_left
    have hslBaseBit := hst2.append_right.cast_base (b2 := pBaseBit) (by simp [pBaseBit, pBase])
    have hslBaseBitJmp : SliceAt prog [.jump endPc] (pBaseBit + headerQueryBlockLen (cqBaseBit sys tag) true) :=
      hst3.append_right.cast_base (by simp [pBaseBit, pBase]; omega)
    have hslBaseLen := hst4.append_right.cast_base (b2 := pBaseLen) (by simp [pBaseLen, baseBitLen, pBaseBit, pBase]; omega)
    have hslBaseLenJmp : SliceAt prog [.jump endPc] (pBaseLen + headerQueryBlockLen (cqBaseLen sys tag) false) :=
      hst5.append_right.cast_base (by simp [pBaseLen, baseBitLen, pBaseBit, pBase]; omega)
    have hslCompLen : SliceAt prog (emitComputeFramedLen sys tag pStep) pStep :=
      hst6.append_right.cast_base (by simp [pStep, baseLenLen, pBaseLen, baseBitLen, pBaseBit, pBase]; omega)
    have hslStepBr : SliceAt prog [.loadIsBit (sTmp1 sys), .branchZero (sTmp1 sys) pStepLen] pStepBranch :=
      hst7.append_right.cast_base (by simp [pStepBranch, pStep, baseLenLen, pBaseLen, baseBitLen, pBaseBit, pBase]; omega)
    have hslStepBit := hst8.append_right.cast_base (b2 := pStepBit) (by simp [pStepBit, pStepBranch, pStep, baseLenLen, pBaseLen, baseBitLen, pBaseBit, pBase]; omega)
    have hslStepLen := hslTag.append_right.cast_base (b2 := pStepLen) (by simp [pStepLen, stepBitLen, pStepBit, pStepBranch, pStep, baseLenLen, pBaseLen, baseBitLen, pBaseBit, pBase]; omega)
    -- Check `scale < sys.baseLimit` (instructions basePc+0 .. basePc+2)
    let rC1 := Function.update rT0 (sTmp1 sys) scale
    let rC2 := Function.update rC1 (sTmp2 sys) sys.baseLimit
    let bBase := if scale < sys.baseLimit then 1 else 0
    let rC3 := Function.update rC2 (sTmp1 sys) bBase
    have hbC1 : ∀ r, rC1 r < bound := update_lt_bound hbT0 hscale_lt
    have hbC2 : ∀ r, rC2 r < bound := update_lt_bound hbC1 hbaseLim_lt
    have hbC3 : ∀ r, rC3 r < bound := update_lt_bound hbC2 (by dsimp [bBase]; split <;> omega)
    have hc0 := RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
      (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
      hslTagHead.cons_head (fun _ _ _ _ _ h => by cases h) hbT0 hbC1
    have hc1 := RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
      (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
      hslTagHead.cons_tail.cons_head (fun _ _ _ _ _ h => by cases h) hbC1 hbC2
    have hrC2_t1 : rC2 (sTmp1 sys) = scale := by
      simp [rC2, rC1, Function.update_of_ne (fin_ne_of_val_ne (by simp) : sTmp1 sys ≠ sTmp2 sys)]
    have hrC2_t2 : rC2 (sTmp2 sys) = sys.baseLimit := by simp [rC2]
    have hc2 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
        (basePc + 2) (basePc + 3) 1 rC2 rC3 := by
      simpa [RecInstr.execWith, Arith.eval, hrC2_t1, hrC2_t2, rC3, bBase] using
        RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
          (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
          hslTagHead.cons_tail.cons_tail.cons_head (fun _ _ _ _ _ h => by cases h) hbC2
          (by simpa [RecInstr.execWith, Arith.eval, hrC2_t1, hrC2_t2, bBase] using hbC3)
    have hrC3_hdr : rC3 (rHdrLen sys) = scale + aux + 2 := by
      simp [rC3, rC2, rC1,
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rHdrLen sys ≠ sTmp1 sys),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rHdrLen sys ≠ sTmp2 sys), hrT0_hdr]
    have hrC3_s1 : rC3 (rScale1 sys) = scale + 1 := by
      simp [rC3, rC2, rC1,
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rScale1 sys ≠ sTmp1 sys),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rScale1 sys ≠ sTmp2 sys), hrT0_s1]
    have hrC3_a : rC3 (rAux sys) = aux := by
      simp [rC3, rC2, rC1,
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rAux sys ≠ sTmp1 sys),
        Function.update_of_ne (fin_ne_of_val_ne (by simp) : rAux sys ≠ sTmp2 sys), hrT0_a]
    have hrunCheck := ((hrunPreamble.trans hc0).trans hc1).trans hc2
    -- Split: base case vs step case
    by_cases hbase : scale < sys.baseLimit
    · -- BASE CASE
      have ht1_nz : rC3 (sTmp1 sys) ≠ 0 := by simp [rC3, bBase, hbase]
      have hc3 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
          (basePc + 3) pBase 1 rC3 rC3 := by
        simpa [RecInstr.execWith, ht1_nz, pBase] using
          RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
            (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
            hslTagHead.cons_tail.cons_tail.cons_tail.cons_head (fun _ _ _ _ _ h => by cases h) hbC3 hbC3
      let rC4 := Function.update rC3 (sTmp1 sys) isBit
      have hib_lt : isBit < bound := by rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      have hbC4 : ∀ r, rC4 r < bound := update_lt_bound hbC3 hib_lt
      have hc4 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux isBit pos bound
          pBase (pBase + 1) 1 rC3 rC4 := by
        simpa [RecInstr.execWith, rC4, pBase] using
          RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
            (tag := tagVal) (scale := scale) (aux := aux) (isBit := isBit) (pos := pos)
            hslTagHead.cons_tail.cons_tail.cons_tail.cons_tail.cons_head
            (fun _ _ _ _ _ h => by cases h) hbC3 hbC4
      have hrC4_hdr : rC4 (rHdrLen sys) = scale + aux + 2 := by
        simp only [rC4, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rHdrLen sys ≠ sTmp1 sys), hrC3_hdr]
      have hrC4_s1 : rC4 (rScale1 sys) = scale + 1 := by
        simp only [rC4, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rScale1 sys ≠ sTmp1 sys), hrC3_s1]
      have hrC4_a : rC4 (rAux sys) = aux := by
        simp only [rC4, Function.update_of_ne (fin_ne_of_val_ne (by simp) : rAux sys ≠ sTmp1 sys), hrC3_a]
      have hrunPreBase := (hrunCheck.trans hc3).trans hc4
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, hpos_lt⟩
      · -- Base + length (isBit = 0)
        have hc5 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux 0 0 bound
            (pBase + 1) pBaseLen 1 rC4 rC4 := by
          simpa [RecInstr.execWith, rC4, pBase] using
            RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
              (tag := tagVal) (scale := scale) (aux := aux) (isBit := 0) (pos := 0)
              hslTagHead.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_head
              (fun _ _ _ _ _ h => by cases h) hbC4 hbC4
        have hW : B ^ (cqBaseLen sys tag).wordExp ≤ bound :=
          (Nat.pow_le_pow_right (by omega) (baseLen_wordExp_le sys tag)).trans hB_word
        obtain ⟨sQ, hsQ_le, rEnd, hrunQ, hrEnd_ret, _⟩ :=
          emitHeaderQueryBlock_runs sys (spec := sys.specVal) (Dom := sys.Dom Inv)
            (tag := tagVal) (isBit := 0) (pos := 0) (cqBaseLen sys tag)
            (eMain sys _ (baseLen_words_le sys tag)) (rRet sys) false false
            (fun j => by simp; omega) hscale_lt h2_lt hB_hdr (by change 0 + 2 ≤ B; omega) hW
            hslBaseLen hbC4 hrC4_hdr hrC4_s1 hrC4_a
        have hbEnd : ∀ r, rEnd r < bound := hrunQ.end_bound
        have hsJmp := RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
          (tag := tagVal) (scale := scale) (aux := aux) (isBit := 0) (pos := 0)
          hslBaseLenJmp.single (fun _ _ _ _ _ h => by cases h) hbEnd hbEnd
        have htot := ((hrunPreBase.trans hc5).trans hrunQ).trans hsJmp
        obtain ⟨s', hs'_le, hrf, hcalls⟩ :=
          RecFSM.runsFrame_of_validTargets (sysToRecFSM_validTargets sys) htot
        have htot_le : 1 + 1 + 1 + 1 + 1 + 1 + 1 + (3 * tagVal + 1) + 1 + 1 + 1 + 1 + 1 + 1 + sQ + 1 ≤
            (scale + 2) ^ sysLocalStepExp sys := by
          have hw := baseLen_words_le sys tag
          have hs_e : B ^ (cqBaseLen sys tag).stepExp ≤ B ^ maxQStepExp sys :=
            Nat.pow_le_pow_right (by omega) (baseLen_stepExp_le sys tag)
          have h1 : 1 + 1 + 1 + 1 + 1 + 1 + 1 + (3 * tagVal + 1) + 1 + 1 + 1 + 1 + 1 + 1 + sQ + 1 ≤
              sysStepConst sys * (B ^ maxQStepExp sys) ^ 2 := by
            have hlin : 3 * sys.tags + mainBankSize sys + 18 ≤
                (3 * sys.tags + mainBankSize sys + 18) * (B ^ maxQStepExp sys) ^ 2 :=
              Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
            have h10 : 10 * B ^ (cqBaseLen sys tag).stepExp ≤ 10 * (B ^ maxQStepExp sys) ^ 2 :=
              Nat.mul_le_mul_left 10 (hs_e.trans hSQ_le_sq)
            have hconst : 3 * sys.tags + mainBankSize sys + 18 + 10 ≤ sysStepConst sys := by
              unfold sysStepConst; omega
            have hmul := Nat.mul_le_mul_right ((B ^ maxQStepExp sys) ^ 2) hconst
            rw [Nat.add_mul] at hmul
            omega
          exact h1.trans hbudget_step
        refine ⟨s', hs'_le.trans htot_le, rEnd, hrf, ?_, hcalls⟩
        change rEnd (rRet sys) = _
        rw [hrEnd_ret]
        simp [ContractingSystem.specVal, htag, sys.specOutput_base tag hbase, Transducer.output, tag]
      · -- Base + bit (isBit = 1)
        have hc5 : RecRunsProg prog sys.specVal (sys.Dom Inv) tagVal scale aux 1 pos bound
            (pBase + 1) pBaseBit 1 rC4 rC4 := by
          simpa [RecInstr.execWith, rC4, pBaseBit, pBase] using
            RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
              (tag := tagVal) (scale := scale) (aux := aux) (isBit := 1) (pos := pos)
              hslTagHead.cons_tail.cons_tail.cons_tail.cons_tail.cons_tail.cons_head
              (fun _ _ _ _ _ h => by cases h) hbC4 hbC4
        have hW : B ^ (cqBaseBit sys tag).wordExp ≤ bound :=
          (Nat.pow_le_pow_right (by omega) (baseBit_wordExp_le sys tag)).trans hB_word
        have hB_pos : pos + 2 ≤ B :=
          pos_add_two_le_framePow sys (hpos_lt.trans (hval.output_length_lt tag scale aux hinv))
        obtain ⟨sQ, hsQ_le, rEnd, hrunQ, hrEnd_ret, _⟩ :=
          emitHeaderQueryBlock_runs sys (spec := sys.specVal) (Dom := sys.Dom Inv)
            (tag := tagVal) (isBit := 1) (pos := pos) (cqBaseBit sys tag)
            (eMain sys _ (baseBit_words_le sys tag)) (rRet sys) true true
            (fun j => by simp; omega) hscale_lt h2_lt hB_hdr hB_pos hW
            hslBaseBit hbC4 hrC4_hdr hrC4_s1 hrC4_a
        have hbEnd : ∀ r, rEnd r < bound := hrunQ.end_bound
        have hsJmp := RecRunsProg.single (spec := sys.specVal) (Dom := sys.Dom Inv)
          (tag := tagVal) (scale := scale) (aux := aux) (isBit := 1) (pos := pos)
          hslBaseBitJmp.single (fun _ _ _ _ _ h => by cases h) hbEnd hbEnd
        have htot := ((hrunPreBase.trans hc5).trans hrunQ).trans hsJmp
        obtain ⟨s', hs'_le, hrf, hcalls⟩ :=
          RecFSM.runsFrame_of_validTargets (sysToRecFSM_validTargets sys) htot
        have htot_le : 1 + 1 + 1 + 1 + 1 + 1 + 1 + (3 * tagVal + 1) + 1 + 1 + 1 + 1 + 1 + 1 + sQ + 1 ≤
            (scale + 2) ^ sysLocalStepExp sys := by
          have hw := baseBit_words_le sys tag
          have hs_e : B ^ (cqBaseBit sys tag).stepExp ≤ B ^ maxQStepExp sys :=
            Nat.pow_le_pow_right (by omega) (baseBit_stepExp_le sys tag)
          have h1 : 1 + 1 + 1 + 1 + 1 + 1 + 1 + (3 * tagVal + 1) + 1 + 1 + 1 + 1 + 1 + 1 + sQ + 1 ≤
              sysStepConst sys * (B ^ maxQStepExp sys) ^ 2 := by
            have hlin : 3 * sys.tags + mainBankSize sys + 18 ≤
                (3 * sys.tags + mainBankSize sys + 18) * (B ^ maxQStepExp sys) ^ 2 :=
              Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
            have h10 : 10 * B ^ (cqBaseBit sys tag).stepExp ≤ 10 * (B ^ maxQStepExp sys) ^ 2 :=
              Nat.mul_le_mul_left 10 (hs_e.trans hSQ_le_sq)
            have hconst : 3 * sys.tags + mainBankSize sys + 18 + 10 ≤ sysStepConst sys := by
              unfold sysStepConst; omega
            have hmul := Nat.mul_le_mul_right ((B ^ maxQStepExp sys) ^ 2) hconst
            rw [Nat.add_mul] at hmul
            omega
          exact h1.trans hbudget_step
        refine ⟨s', hs'_le.trans htot_le, rEnd, hrf, ?_, hcalls⟩
        change rEnd (rRet sys) = _
        rw [hrEnd_ret]
        simp only [↓reduceIte, ContractingSystem.specVal, htag, dite_true, Nat.one_ne_zero]
        have hread : (sys.specOutput tag scale aux).read pos =
            ((sys.base tag).bitQuery.eval (headerInput scale aux) pos).testBit 0 := by
          have hpos_out : pos < ((sys.base tag).output (headerInput scale aux)).length := by
            rwa [← sys.specOutput_base tag hbase]
          rw [sys.specOutput_base tag hbase]
          unfold Transducer.output at hpos_out
          simp [Input.read, Transducer.output, hpos_out]
        change _ = ((sys.specOutput tag scale aux).read pos).toNat
        rw [hread]
        exact (testBit_zero_toNat_eq_mod_two _).symm
    · -- STEP CASE
      have hstep : sys.baseLimit ≤ scale := by omega
      have ht1_z : rC3 (sTmp1 sys) = 0 := by simp [rC3, bBase, hbase]
      exact sysToRecFSM_step_aux hval htag hinv hstep hcase (by omega) rfl rfl rfl
        hB_word hB_le_bound h2_lt haux_exp hB_hdr hscale_lt hmaxProg_lt hSQ_le_sq hbudget_step
        hslTagHead.cons_tail.cons_tail.cons_tail.cons_head
        hslCompLen hslStepBr hslStepBit hslStepLen hrunCheck hbC3 ht1_z hrC3_hdr hrC3_s1 hrC3_a

end SysCompiler

/-! ## Section 3: Top-Level Combinators (`tieTransducers` and `tieTransducersWith`) -/

/-- Tie a mutually recursive contracting system of `Logspace.Transducer`s into genuine
strict-logspace `Logspace.Transducer`s (one per tag), each backed by a single `CounterMachine`
using one packed geometric-radix contracting stack register.

The returned transducer expects input in `headerInput scale aux` format
(`unaryInput scale ++ unaryInput aux`). For arbitrary caller input formats, use
`tieTransducersWith`. -/
def tieTransducers (sys : ContractingSystem) (tag : Fin sys.tags) : Transducer where
  lengthQuery :=
    .counter (compileRecFSM (sysToRecFSM sys) (sysWordExp sys) (sysLocalStepExp sys) tag.val 0)
  bitQuery :=
    .counter (compileRecFSM (sysToRecFSM sys) (sysWordExp sys) (sysLocalStepExp sys) tag.val 1)

theorem tieTransducers_length (sys : ContractingSystem)
    {Inv : Fin sys.tags → ℕ → ℕ → Prop} (hval : sys.Valid Inv)
    (tag : Fin sys.tags) {scale aux : ℕ} (hinv : Inv tag scale aux) :
    (tieTransducers sys tag).lengthQuery.eval (headerInput scale aux) 0 =
      (sys.specOutput tag scale aux).length := by
  unfold tieTransducers Query.eval
  rw [compileRecFSM_eval (sysToRecFSM_implements hval) tag.val 0 scale aux 0
    ⟨tag.isLt, hinv, Or.inl ⟨rfl, rfl⟩⟩]
  simp [ContractingSystem.specVal, tag.isLt]

theorem tieTransducers_bit (sys : ContractingSystem)
    {Inv : Fin sys.tags → ℕ → ℕ → Prop} (hval : sys.Valid Inv)
    (tag : Fin sys.tags) {scale aux j : ℕ} (hinv : Inv tag scale aux)
    (hj : j < (sys.specOutput tag scale aux).length) :
    (tieTransducers sys tag).bitQuery.eval (headerInput scale aux) j =
      ((sys.specOutput tag scale aux).read j).toNat := by
  unfold tieTransducers Query.eval
  rw [compileRecFSM_eval (sysToRecFSM_implements hval) tag.val 1 scale aux j
    ⟨tag.isLt, hinv, Or.inr ⟨rfl, hj⟩⟩]
  simp [ContractingSystem.specVal, tag.isLt]

/-- Exact functional correctness of `tieTransducers`: on `headerInput scale aux`, the compiled
strict-logspace `Transducer` outputs the exact well-founded recursive specification
`sys.specOutput tag scale aux`. -/
theorem tieTransducers_spec (sys : ContractingSystem)
    {Inv : Fin sys.tags → ℕ → ℕ → Prop} (hval : sys.Valid Inv)
    (tag : Fin sys.tags) {scale aux : ℕ} (hinv : Inv tag scale aux) :
    (tieTransducers sys tag).output (headerInput scale aux) =
      sys.specOutput tag scale aux := by
  have hlen := tieTransducers_length sys hval tag hinv
  apply Input.eq_of_read hlen
  intro j
  unfold Transducer.output Input.read
  rw [hlen]
  by_cases hj : j < (sys.specOutput tag scale aux).length
  · simp only [hj, dite_true]
    rw [tieTransducers_bit sys hval tag hinv hj]
    have hread : (sys.specOutput tag scale aux).read j =
        (sys.specOutput tag scale aux).bit ⟨j, hj⟩ := by
      simp [Input.read, hj]
    rw [hread]
    cases (sys.specOutput tag scale aux).bit ⟨j, hj⟩ <;> decide
  · simp only [hj, dite_false]

/-- Automatic strict `O(log N)` workspace bound for `tieTransducers`, inherited directly from
`Transducer.workspaceBits_le`. -/
theorem tieTransducers_workspace (sys : ContractingSystem) (tag : Fin sys.tags) :
    ∃ C : ℕ, ∀ n : ℕ, (tieTransducers sys tag).workspaceBits n ≤ C * Nat.clog 2 (n + 2) :=
  ⟨_, fun n => Transducer.workspaceBits_le (tieTransducers sys tag) n⟩

/-! ### Header encoder (`makeHeaderTransducer`) and `tieTransducersWith` -/

/-- Constant `Logspace.Query` returning `k` on every input and position. -/
def constQuery (k : ℕ) : Query :=
  .counter ⟨0, Nat.clog 2 (k + 1), .set 0 (.const k)⟩

theorem constQuery_eval (k : ℕ) (t : Input) (i : ℕ) :
    (constQuery k).eval t i = k := by
  unfold constQuery Query.eval CounterMachine.eval
  simp only [Code.run, Expr.eval, Function.update_self]
  have hlt : k < (t.length + 2) ^ (Nat.clog 2 (k + 1) + 1) := by
    have h1 : k + 1 ≤ 2 ^ Nat.clog 2 (k + 1) := Nat.le_pow_clog (by decide) _
    have h2 : 2 ^ Nat.clog 2 (k + 1) ≤ (t.length + 2) ^ (Nat.clog 2 (k + 1) + 1) :=
      (Nat.pow_le_pow_left (by omega : 2 ≤ t.length + 2) _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
    omega
  exact Nat.mod_eq_of_lt hlt

/-- Position query with capacity `(t.length + 2) ^ (d + 1)`. -/
def posQueryDeg (d : ℕ) : Query :=
  .counter ⟨0, d, .set 0 .position⟩

theorem posQueryDeg_eval (d : ℕ) (t : Input) {i : ℕ} (hi : i < (t.length + 2) ^ (d + 1)) :
    (posQueryDeg d).eval t i = i := by
  unfold posQueryDeg Query.eval CounterMachine.eval
  simp only [Code.run, Expr.eval, Function.update_self]
  exact Nat.mod_eq_of_lt hi

/-- Transducer mapping an arbitrary input `t` to `unaryInput (q.eval t 0)`. -/
def unaryTransducer (q : Query) : Transducer where
  lengthQuery := .arithAt .add q (constQuery 1)
  bitQuery := .arithAt .less (posQueryDeg q.outputDegree) (.reindex q (constQuery 0))

theorem unaryTransducer_output (q : Query) (t : Input) :
    (unaryTransducer q).output t = unaryInput (q.eval t 0) := by
  have hlen : ((unaryTransducer q).output t).length = (unaryInput (q.eval t 0)).length := by
    simp [unaryTransducer, Transducer.output, Query.eval, Arith.eval, constQuery_eval, unaryInput]
  apply Input.eq_of_read hlen
  intro j
  rw [unaryInput_read]
  unfold Transducer.output Input.read
  change (if h : j < (unaryTransducer q).lengthQuery.eval t 0 then
      ((unaryTransducer q).bitQuery.eval t j).testBit 0
    else false) = decide (j < q.eval t 0)
  have hlen_eval : (unaryTransducer q).lengthQuery.eval t 0 = q.eval t 0 + 1 := by
    simp [unaryTransducer, Query.eval, Arith.eval, constQuery_eval]
  rw [hlen_eval]
  by_cases hj : j < q.eval t 0 + 1
  · simp only [hj, dite_true]
    have hq_lt : q.eval t 0 < (t.length + 2) ^ q.outputDegree := q.eval_lt t 0
    have hj_cap : j < (t.length + 2) ^ (q.outputDegree + 1) := by
      have hp : 1 ≤ (t.length + 2) ^ q.outputDegree := Nat.one_le_pow _ _ (by omega)
      rw [Nat.pow_succ]
      have h2 : (t.length + 2) ^ q.outputDegree * 2 ≤ (t.length + 2) ^ q.outputDegree * (t.length + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    simp only [unaryTransducer, Query.eval, Arith.eval, constQuery_eval,
      posQueryDeg_eval q.outputDegree t hj_cap]
    by_cases hlt : j < q.eval t 0 <;> simp [hlt]
  · have hlt : ¬ j < q.eval t 0 := by omega
    simp [hj, hlt]

/-- Encode `(readScale.eval t 0, readAux.eval t 0)` into `headerInput` format. -/
def makeHeaderTransducer (readScale readAux : Query) : Transducer :=
  (unaryTransducer readScale).append (unaryTransducer readAux)

theorem makeHeaderTransducer_output (readScale readAux : Query) (t : Input) :
    (makeHeaderTransducer readScale readAux).output t =
      headerInput (readScale.eval t 0) (readAux.eval t 0) := by
  rw [makeHeaderTransducer, Transducer.append_output, unaryTransducer_output, unaryTransducer_output]
  rfl

/-- Tie a `ContractingSystem` on an arbitrary caller input encoding `t`, parsing `(scale, aux)`
using caller-supplied `Logspace.Query`s `readScale` and `readAux`. -/
def tieTransducersWith (sys : ContractingSystem) (readScale readAux : Query)
    (tag : Fin sys.tags) : Transducer :=
  (tieTransducers sys tag).comp (makeHeaderTransducer readScale readAux)

/-- Exact functional correctness of `tieTransducersWith` on arbitrary input tapes `t`. -/
theorem tieTransducersWith_spec (sys : ContractingSystem)
    {Inv : Fin sys.tags → ℕ → ℕ → Prop} (hval : sys.Valid Inv)
    (readScale readAux : Query) (tag : Fin sys.tags) (t : Input)
    (hinv : Inv tag (readScale.eval t 0) (readAux.eval t 0)) :
    (tieTransducersWith sys readScale readAux tag).output t =
      sys.specOutput tag (readScale.eval t 0) (readAux.eval t 0) := by
  rw [tieTransducersWith, Transducer.comp_output, makeHeaderTransducer_output]
  exact tieTransducers_spec sys hval tag hinv

/-- Automatic strict `O(log N)` workspace bound for `tieTransducersWith`. -/
theorem tieTransducersWith_workspace (sys : ContractingSystem) (readScale readAux : Query)
    (tag : Fin sys.tags) :
    ∃ C : ℕ, ∀ n : ℕ,
      (tieTransducersWith sys readScale readAux tag).workspaceBits n ≤ C * Nat.clog 2 (n + 2) :=
  ⟨_, fun n => Transducer.workspaceBits_le (tieTransducersWith sys readScale readAux tag) n⟩

/-! ## Section 4: Ready-Made `framedInput` and `headerInput` Extractors -/

theorem headerInput_eq_framedInput_zero (scale aux : ℕ) :
    headerInput scale aux = framedInput scale aux Fin.elim0 := by
  unfold framedInput
  apply Input.eq_of_read
  · simp [Input.append]
  · intro i
    rw [Input.read_append, headerInput_length]
    by_cases h : i < scale + aux + 2
    · simp [h]
    · simp only [h, ↓reduceIte]
      have hnil : (appendInputs (List.ofFn fun c : Fin 0 => framedChild (Fin.elim0 c))).read (i - (scale + aux + 2)) = false := by
        simp [appendInputs_read_nil]
      rw [hnil]
      simp [Input.read, h]

theorem appendInputs_prefix_le (ts : List Input) {k : ℕ} (hk : k < ts.length) :
    ((ts.take k).map Input.length).sum + ts[k].length ≤ (appendInputs ts).length := by
  induction ts generalizing k with
  | nil => simp at hk
  | cons t rest ih =>
    cases k with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add,
        List.getElem_cons_zero, appendInputs_cons_length]
      omega
    | succ k' =>
      have hk' : k' < rest.length := by simpa using hk
      have hrec := ih hk'
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons,
        List.getElem_cons_succ, appendInputs_cons_length]
      omega

theorem appendInputs_read_at (ts : List Input) {k : ℕ} (hk : k < ts.length)
    {j : ℕ} (hj : j < ts[k].length) :
    (appendInputs ts).read (((ts.take k).map Input.length).sum + j) = ts[k].read j := by
  induction ts generalizing k with
  | nil => simp at hk
  | cons t rest ih =>
    cases k with
    | zero =>
      have hj' : j < t.length := hj
      simp [appendInputs_read_cons, hj']
    | succ k' =>
      have hk' : k' < rest.length := by simpa using hk
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons,
        List.getElem_cons_succ, appendInputs_read_cons, Nat.add_assoc]
      have hnot : ¬ t.length + (((rest.take k').map Input.length).sum + j) < t.length := by omega
      simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
      exact ih hk' hj

private theorem framed_cap_gt_len (t : Input) :
    1 < (t.length + 2) ^ 2 ∧ t.length < (t.length + 2) ^ 2 := by
  have hsq : (t.length + 2) ^ 2 = (t.length + 2) * (t.length + 2) := Nat.pow_two _
  have h2 : 2 * (t.length + 2) ≤ (t.length + 2) * (t.length + 2) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- Extract `scale` from `framedInput scale aux children` (or `headerInput scale aux`). -/
def framedScaleQuery : Query :=
  .counter ⟨1, 1, scanUnaryCode 0 1 (.const 0)⟩

theorem framedScaleQuery_eval {C : ℕ} (scale aux : ℕ) (children : Fin C → Input) (pos : ℕ) :
    framedScaleQuery.eval (framedInput scale aux children) pos = scale := by
  unfold framedScaleQuery Query.eval CounterMachine.eval
  set t := framedInput scale aux children
  have hlen : t.length = scale + aux + 2 + (List.ofFn fun c => 2 * (children c).length + 1).sum :=
    framedInput_length scale aux children
  have ⟨h1_lt, hlen_lt⟩ := framed_cap_gt_len t
  have hrun := scanUnaryCode_run (r := 2) (cap := (t.length + 2) ^ 2)
    (by omega) t pos 0 1 (by decide) (.const 0) 0 scale (fun _ => ⟨0, by omega⟩)
    (fun _ _ => by simp [Expr.eval]) h1_lt hlen_lt (by omega) (by omega)
    (fun j hj => by
      simp only [Nat.zero_add, t, framedInput_read, headerInput_read]
      have h1 : j < scale + aux + 2 := by omega
      have h2 : j < scale + 1 := by omega
      simp [h1, h2, hj])
    (by
      simp only [Nat.zero_add, t, framedInput_read, headerInput_read]
      have h1 : scale < scale + aux + 2 := by omega
      have h2 : scale < scale + 1 := by omega
      simp [h1, h2])
  exact hrun.1

theorem framedScaleQuery_header (scale aux pos : ℕ) :
    framedScaleQuery.eval (headerInput scale aux) pos = scale := by
  rw [headerInput_eq_framedInput_zero]
  exact framedScaleQuery_eval scale aux Fin.elim0 pos

/-- Extract `aux` from `framedInput scale aux children` (or `headerInput scale aux`). -/
def framedAuxQuery : Query :=
  .counter ⟨2, 1,
    codeSeq
      [ scanUnaryCode 1 2 (.const 0),
        scanUnaryCode 0 2 (.arith .add (.reg 1) (.const 1)) ]⟩

theorem framedAuxQuery_eval {C : ℕ} (scale aux : ℕ) (children : Fin C → Input) (pos : ℕ) :
    framedAuxQuery.eval (framedInput scale aux children) pos = aux := by
  unfold framedAuxQuery Query.eval CounterMachine.eval
  set t := framedInput scale aux children
  set cap := (t.length + 2) ^ 2
  have hlen : t.length = scale + aux + 2 + (List.ofFn fun c => 2 * (children c).length + 1).sum :=
    framedInput_length scale aux children
  have ⟨h1_lt, hlen_lt⟩ := framed_cap_gt_len t
  have hpos_cap : 0 < cap := by omega
  let r0 : Fin 3 → Fin cap := fun _ => ⟨0, hpos_cap⟩
  let r1 := (scanUnaryCode 1 2 (.const 0)).run hpos_cap t pos r0
  have hrun1 := scanUnaryCode_run hpos_cap t pos 1 2 (by decide) (.const 0) 0 scale r0
    (fun _ _ => by simp [Expr.eval]) h1_lt hlen_lt (by omega) (by omega)
    (fun j hj => by
      simp only [Nat.zero_add, t, framedInput_read, headerInput_read]
      have h1 : j < scale + aux + 2 := by omega
      have h2 : j < scale + 1 := by omega
      simp [h1, h2, hj])
    (by
      simp only [Nat.zero_add, t, framedInput_read, headerInput_read]
      have h1 : scale < scale + aux + 2 := by omega
      have h2 : scale < scale + 1 := by omega
      simp [h1, h2])
  have hr1_1 : (r1 1).val = scale := hrun1.1
  have h1_cap : 1 < cap := h1_lt
  have hrun2 := scanUnaryCode_run hpos_cap t pos 0 2 (by decide)
    (.arith .add (.reg 1) (.const 1)) (scale + 1) aux r1
    (fun r' hpres => by
      have h1eq : r' 1 = r1 1 := hpres 1 (by decide) (by decide)
      simp only [Expr.eval, Arith.eval, h1eq, hr1_1, Nat.mod_eq_of_lt h1_cap]
      exact Nat.mod_eq_of_lt (by omega))
    h1_cap hlen_lt (by omega) (by omega)
    (fun j hj => by
      simp only [t, framedInput_read, headerInput_read]
      have h1 : scale + 1 + j < scale + aux + 2 := by omega
      have h2 : ¬ scale + 1 + j < scale + 1 := by omega
      simp [h1, h2, hj])
    (by
      simp only [t, framedInput_read, headerInput_read]
      have h1 : scale + 1 + aux < scale + aux + 2 := by omega
      have h2 : ¬ scale + 1 + aux < scale + 1 := by omega
      simp [h1, h2])
  change ((codeSeq [scanUnaryCode 1 2 (.const 0),
    scanUnaryCode 0 2 (.arith .add (.reg 1) (.const 1))]).run hpos_cap t pos r0 0).val = aux
  simp only [codeSeq, Code.run]
  exact hrun2.1

theorem framedAuxQuery_header (scale aux pos : ℕ) :
    framedAuxQuery.eval (headerInput scale aux) pos = aux := by
  rw [headerInput_eq_framedInput_zero]
  exact framedAuxQuery_eval scale aux Fin.elim0 pos

section FramedChildExtractors

def skipHeaderCode : Code 4 :=
  codeSeq
    [ scanUnaryCode 2 3 (.const 0),
      .set 1 (.arith .add (.reg 2) (.const 1)),
      scanUnaryCode 2 3 (.reg 1),
      .set 1 (.arith .add (.reg 1) (.arith .add (.reg 2) (.const 1))) ]

def skipOneChildCode : Code 4 :=
  codeSeq
    [ scanUnaryCode 0 3 (.reg 1),
      .set 1 (.arith .add (.reg 1) (.arith .add (.arith .add (.reg 0) (.reg 0)) (.const 1))) ]

def skipChildrenCode : ℕ → Code 4
  | 0 => .skip
  | k + 1 => .seq (skipChildrenCode k) skipOneChildCode

def seekChildCode (c : ℕ) : Code 4 :=
  codeSeq [skipHeaderCode, skipChildrenCode c, scanUnaryCode 0 3 (.reg 1)]

private theorem skipHeaderCode_run {C : ℕ} (scale aux pos : ℕ) (children : Fin C → Input)
    (regs : Fin 4 → Fin (((framedInput scale aux children).length + 2) ^ 2)) :
    let t := framedInput scale aux children
    let cap := (t.length + 2) ^ 2
    have hpos : 0 < cap := by have := (framed_cap_gt_len t).1; omega
    ((skipHeaderCode.run hpos t pos regs) 1).val = scale + aux + 2 := by
  intro t cap hpos
  have hlen : t.length = scale + aux + 2 + (List.ofFn fun c => 2 * (children c).length + 1).sum :=
    framedInput_length scale aux children
  have ⟨h1_lt, hlen_lt⟩ := framed_cap_gt_len t
  have h1_cap : 1 < cap := h1_lt
  let r1 := (scanUnaryCode 2 3 (.const 0)).run hpos t pos regs
  have hrun1 := scanUnaryCode_run hpos t pos 2 3 (by decide) (.const 0) 0 scale regs
    (fun _ _ => by simp [Expr.eval]) h1_cap hlen_lt (by omega) (by omega)
    (fun j hj => by
      simp only [Nat.zero_add, t, framedInput_read, headerInput_read]
      have h1 : j < scale + aux + 2 := by omega
      have h2 : j < scale + 1 := by omega
      simp [h1, h2, hj])
    (by
      simp only [Nat.zero_add, t, framedInput_read, headerInput_read]
      have h1 : scale < scale + aux + 2 := by omega
      have h2 : scale < scale + 1 := by omega
      simp [h1, h2])
  have hr1_2 : (r1 2).val = scale := hrun1.1
  let r2 := (Code.set (1 : Fin 4) (.arith .add (.reg 2) (.const 1))).run hpos t pos r1
  have hr2_1 : (r2 1).val = scale + 1 := by
    simp only [r2, Code.run, Expr.eval, Arith.eval, Function.update_self, hr1_2,
      Nat.mod_eq_of_lt h1_cap]
    exact Nat.mod_eq_of_lt (by omega)
  let r3 := (scanUnaryCode 2 3 (.reg 1)).run hpos t pos r2
  have hrun3 := scanUnaryCode_run hpos t pos 2 3 (by decide) (.reg 1) (scale + 1) aux r2
    (fun r' hpres => by
      have h1eq : r' 1 = r2 1 := hpres 1 (by decide) (by decide)
      simp only [Expr.eval, h1eq, hr2_1])
    h1_cap hlen_lt (by omega) (by omega)
    (fun j hj => by
      simp only [t, framedInput_read, headerInput_read]
      have h1 : scale + 1 + j < scale + aux + 2 := by omega
      have h2 : ¬ scale + 1 + j < scale + 1 := by omega
      simp [h1, h2, hj])
    (by
      simp only [t, framedInput_read, headerInput_read]
      have h1 : scale + 1 + aux < scale + aux + 2 := by omega
      have h2 : ¬ scale + 1 + aux < scale + 1 := by omega
      simp [h1, h2])
  have hr3_1 : (r3 1).val = scale + 1 := by
    have hr3_eq : r3 1 = r2 1 := hrun3.2 1 (by decide) (by decide)
    rw [hr3_eq, hr2_1]
  have hr3_2 : (r3 2).val = aux := hrun3.1
  change ((skipHeaderCode.run hpos t pos regs) 1).val = scale + aux + 2
  simp only [skipHeaderCode, codeSeq, Code.run]
  change ((Code.set (1 : Fin 4)
    (.arith .add (.reg 1) (.arith .add (.reg 2) (.const 1)))).run hpos t pos r3 1).val = _
  simp only [Code.run, Expr.eval, Arith.eval, Function.update_self, hr3_1, hr3_2,
    Nat.mod_eq_of_lt h1_cap, Nat.mod_eq_of_lt (show aux + 1 < cap by omega)]
  have hsum : scale + 1 + (aux + 1) = scale + aux + 2 := by omega
  rw [hsum]
  exact Nat.mod_eq_of_lt (by omega)

private theorem scanFramedChildLen_run {C : ℕ} (scale aux pos : ℕ) (children : Fin C → Input)
    {k : ℕ} (hk : k < C)
    (regs : Fin 4 → Fin (((framedInput scale aux children).length + 2) ^ 2))
    (hr1 : (regs 1).val = scale + aux + 2 +
      (((List.ofFn fun i : Fin C => framedChild (children i)).take k).map Input.length).sum) :
    let t := framedInput scale aux children
    let cap := (t.length + 2) ^ 2
    have hpos : 0 < cap := by have := (framed_cap_gt_len t).1; omega
    let regs' := (scanUnaryCode 0 3 (.reg 1)).run hpos t pos regs
    (regs' 0).val = (children ⟨k, hk⟩).length ∧ (regs' 1).val = (regs 1).val := by
  intro t cap hpos regs'
  let fcList := List.ofFn fun i : Fin C => framedChild (children i)
  have hfcLen : fcList.length = C := List.length_ofFn
  have hk_fc : k < fcList.length := by omega
  have hfc_k : fcList[k] = framedChild (children ⟨k, hk⟩) := by simp [fcList]
  have hpref_le : ((fcList.take k).map Input.length).sum + (2 * (children ⟨k, hk⟩).length + 1) ≤
      (appendInputs fcList).length := by
    have h := appendInputs_prefix_le fcList hk_fc
    rw [hfc_k, framedChild_length] at h
    exact h
  have ht_len : t.length = scale + aux + 2 + (appendInputs fcList).length := by
    unfold t framedInput
    change (headerInput scale aux).length + (appendInputs fcList).length = _
    rw [headerInput_length]
  have ⟨h1_lt, hlen_lt⟩ := framed_cap_gt_len t
  have h1_cap : 1 < cap := h1_lt
  set pref := ((fcList.take k).map Input.length).sum
  set off := scale + aux + 2 + pref
  set cLen := (children ⟨k, hk⟩).length
  have hrun := scanUnaryCode_run hpos t pos 0 3 (by decide) (.reg 1) off cLen regs
    (fun r' hpres => by
      have h1eq : r' 1 = regs 1 := hpres 1 (by decide) (by decide)
      simp only [Expr.eval, h1eq, hr1, off, pref, fcList])
    h1_cap hlen_lt (by omega) (by omega)
    (fun j hj => by
      have hge : ¬ off + j < scale + aux + 2 := by omega
      have hsub : off + j - (scale + aux + 2) = pref + j := by omega
      have hj_fc : j < fcList[k].length := by rw [hfc_k, framedChild_length]; omega
      simp only [t, framedInput_read, hge, ↓reduceIte, hsub]
      change (appendInputs fcList).read (pref + j) = true
      rw [appendInputs_read_at fcList hk_fc hj_fc, hfc_k, framedChild_read]
      have hj1 : j < cLen + 1 := by omega
      simp [hj1, hj, cLen])
    (by
      have hge : ¬ off + cLen < scale + aux + 2 := by omega
      have hsub : off + cLen - (scale + aux + 2) = pref + cLen := by omega
      have hj_fc : cLen < fcList[k].length := by rw [hfc_k, framedChild_length]; omega
      simp only [t, framedInput_read, hge, ↓reduceIte, hsub]
      change (appendInputs fcList).read (pref + cLen) = false
      rw [appendInputs_read_at fcList hk_fc hj_fc, hfc_k, framedChild_read]
      have hj1 : cLen < cLen + 1 := by omega
      simp [hj1, cLen])
  refine ⟨hrun.1, ?_⟩
  have heq : regs' 1 = regs 1 := hrun.2 1 (by decide) (by decide)
  rw [heq]

private theorem skipChildrenCode_run {C : ℕ} (scale aux pos : ℕ) (children : Fin C → Input)
    (k : ℕ) (hk : k ≤ C)
    (regs : Fin 4 → Fin (((framedInput scale aux children).length + 2) ^ 2))
    (hr1 : (regs 1).val = scale + aux + 2) :
    let t := framedInput scale aux children
    let cap := (t.length + 2) ^ 2
    have hpos : 0 < cap := by have := (framed_cap_gt_len t).1; omega
    (((skipChildrenCode k).run hpos t pos regs) 1).val = scale + aux + 2 +
      (((List.ofFn fun i : Fin C => framedChild (children i)).take k).map Input.length).sum := by
  intro t cap hpos
  let fcList := List.ofFn fun i : Fin C => framedChild (children i)
  have ⟨h1_lt, hlen_lt⟩ := framed_cap_gt_len t
  have h1_cap : 1 < cap := h1_lt
  have ht_len : t.length = scale + aux + 2 + (appendInputs fcList).length := by
    unfold t framedInput
    change (headerInput scale aux).length + (appendInputs fcList).length = _
    rw [headerInput_length]
  induction k with
  | zero =>
    simpa [skipChildrenCode, Code.run] using hr1
  | succ k' ih =>
    have hk'_lt : k' < C := by omega
    have hih := ih (by omega)
    let rMid := (skipChildrenCode k').run hpos t pos regs
    have hrMid_1 : (rMid 1).val = scale + aux + 2 + ((fcList.take k').map Input.length).sum := hih
    let rScan := (scanUnaryCode 0 3 (.reg 1)).run hpos t pos rMid
    have hscan := scanFramedChildLen_run scale aux pos children hk'_lt rMid hrMid_1
    have hrScan_0 : (rScan 0).val = (children ⟨k', hk'_lt⟩).length := hscan.1
    have hrScan_1 : (rScan 1).val = scale + aux + 2 + ((fcList.take k').map Input.length).sum := by
      rw [hscan.2, hrMid_1]
    have hfcLen : fcList.length = C := List.length_ofFn
    have hk'_fc : k' < fcList.length := by omega
    have hfc_k : fcList[k'] = framedChild (children ⟨k', hk'_lt⟩) := by simp [fcList]
    have hpref_le : ((fcList.take k').map Input.length).sum + (2 * (children ⟨k', hk'_lt⟩).length + 1) ≤
        (appendInputs fcList).length := by
      have h := appendInputs_prefix_le fcList hk'_fc
      rw [hfc_k, framedChild_length] at h
      exact h
    have htake_succ : ((fcList.take (k' + 1)).map Input.length).sum =
        ((fcList.take k').map Input.length).sum + (2 * (children ⟨k', hk'_lt⟩).length + 1) := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk'_fc, Option.toList_some,
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        hfc_k, framedChild_length]
    change (((skipChildrenCode (k' + 1)).run hpos t pos regs) 1).val = _
    simp only [skipChildrenCode, skipOneChildCode, codeSeq, Code.run]
    change ((Code.set (1 : Fin 4)
      (.arith .add (.reg 1) (.arith .add (.arith .add (.reg 0) (.reg 0)) (.const 1)))).run
        hpos t pos rScan 1).val = _
    simp only [Code.run, Expr.eval, Arith.eval, Function.update_self, hrScan_0, hrScan_1,
      Nat.mod_eq_of_lt h1_cap]
    set cLen := (children ⟨k', hk'_lt⟩).length
    have h2c : cLen + cLen < cap := by omega
    have h2c1 : cLen + cLen + 1 < cap := by omega
    rw [Nat.mod_eq_of_lt h2c, Nat.mod_eq_of_lt h2c1,
      Nat.mod_eq_of_lt (show scale + aux + 2 + ((fcList.take k').map Input.length).sum + (cLen + cLen + 1) < cap by omega),
      htake_succ]
    omega

private theorem seekChildCode_run {C : ℕ} (scale aux pos : ℕ) (children : Fin C → Input)
    (c : Fin C) (regs : Fin 4 → Fin (((framedInput scale aux children).length + 2) ^ 2)) :
    let t := framedInput scale aux children
    let cap := (t.length + 2) ^ 2
    have hpos : 0 < cap := by have := (framed_cap_gt_len t).1; omega
    let regs' := (seekChildCode c.val).run hpos t pos regs
    (regs' 0).val = (children c).length ∧
    (regs' 1).val = scale + aux + 2 +
      (((List.ofFn fun i : Fin C => framedChild (children i)).take c.val).map Input.length).sum := by
  intro t cap hpos regs'
  have h1 := skipHeaderCode_run scale aux pos children regs
  have h2 := skipChildrenCode_run scale aux pos children c.val (le_of_lt c.isLt)
    (skipHeaderCode.run hpos t pos regs) h1
  have h3 := scanFramedChildLen_run scale aux pos children c.isLt
    ((skipChildrenCode c.val).run hpos t pos (skipHeaderCode.run hpos t pos regs)) h2
  have hregs' : regs' = (scanUnaryCode 0 3 (.reg 1)).run hpos t pos
      ((skipChildrenCode c.val).run hpos t pos (skipHeaderCode.run hpos t pos regs)) := by
    simp [regs', seekChildCode, codeSeq, Code.run]
  rw [hregs']
  exact ⟨h3.1, by rw [h3.2, h2]⟩

end FramedChildExtractors

/-- Length query for child slot `c` inside `framedInput scale aux children`. -/
def framedChildLengthQuery (c : ℕ) : Query :=
  .counter ⟨3, 1, seekChildCode c⟩

theorem framedChildLengthQuery_eval {C : ℕ} (scale aux : ℕ) (children : Fin C → Input)
    (c : Fin C) (pos : ℕ) :
    (framedChildLengthQuery c.val).eval (framedInput scale aux children) pos = (children c).length := by
  unfold framedChildLengthQuery Query.eval CounterMachine.eval
  exact (seekChildCode_run scale aux pos children c _).1

/-- Bit query for child slot `c` inside `framedInput scale aux children`. -/
def framedChildBitQuery (c : ℕ) : Query :=
  .counter ⟨3, 1,
    .seq (seekChildCode c)
      (.branch (.arith .less .position (.reg 0))
        (.set 0 (.bit (.arith .add (.arith .add (.reg 1) (.arith .add (.reg 0) (.const 1))) .position)))
        (.set 0 (.const 0)))⟩

theorem framedChildBitQuery_eval {C : ℕ} (scale aux : ℕ) (children : Fin C → Input)
    (c : Fin C) {j : ℕ} (hj : j < (children c).length) :
    (framedChildBitQuery c.val).eval (framedInput scale aux children) j =
      ((children c).read j).toNat := by
  unfold framedChildBitQuery Query.eval CounterMachine.eval
  set t := framedInput scale aux children
  set cap := (t.length + 2) ^ 2
  have ⟨h1_lt, hlen_lt⟩ := framed_cap_gt_len t
  have h1_cap : 1 < cap := h1_lt
  have hpos : 0 < cap := by omega
  let fcList := List.ofFn fun i : Fin C => framedChild (children i)
  have hfcLen : fcList.length = C := List.length_ofFn
  have hc_fc : c.val < fcList.length := by omega
  have hfc_c : fcList[c.val] = framedChild (children c) := by simp [fcList]
  have ht_len : t.length = scale + aux + 2 + (appendInputs fcList).length := by
    unfold t framedInput
    change (headerInput scale aux).length + (appendInputs fcList).length = _
    rw [headerInput_length]
  have hpref_le : ((fcList.take c.val).map Input.length).sum + (2 * (children c).length + 1) ≤
      (appendInputs fcList).length := by
    have h := appendInputs_prefix_le fcList hc_fc
    rw [hfc_c, framedChild_length] at h
    exact h
  let r0 : Fin 4 → Fin cap := fun _ => ⟨0, hpos⟩
  let r1 := (seekChildCode c.val).run hpos t j r0
  have hseek := seekChildCode_run scale aux j children c r0
  have hr1_0 : (r1 0).val = (children c).length := hseek.1
  have hr1_1 : (r1 1).val = scale + aux + 2 + ((fcList.take c.val).map Input.length).sum := hseek.2
  set pref := ((fcList.take c.val).map Input.length).sum
  set off := scale + aux + 2 + pref
  set cLen := (children c).length
  have hj_cap : j < cap := by omega
  have hc1_cap : cLen + 1 < cap := by omega
  have hbase_cap : off + (cLen + 1) < cap := by omega
  have haddr_cap : off + (cLen + 1) + j < cap := by omega
  change ((Code.branch (.arith .less .position (.reg 0))
    (.set 0 (.bit (.arith .add (.arith .add (.reg 1) (.arith .add (.reg 0) (.const 1))) .position)))
    (.set 0 (.const 0))).run hpos t j r1 0).val = _
  have hcond : ((Expr.arith .less .position (.reg 0)).eval hpos t j r1).val ≠ 0 := by
    simp only [Expr.eval, Arith.eval, hr1_0, Nat.mod_eq_of_lt hj_cap, hj, ↓reduceIte,
      Nat.mod_eq_of_lt h1_cap]
    omega
  rw [Code.run, if_neg hcond]
  simp only [Code.run, Function.update_self, Expr.eval, Arith.eval,
    hr1_0, hr1_1, Nat.mod_eq_of_lt hj_cap, Nat.mod_eq_of_lt h1_cap,
    Nat.mod_eq_of_lt hc1_cap, Nat.mod_eq_of_lt hbase_cap, Nat.mod_eq_of_lt haddr_cap]
  have hbit_lt : (t.read (off + (cLen + 1) + j)).toNat < cap := by
    cases t.read (off + (cLen + 1) + j) <;> simp <;> omega
  rw [Nat.mod_eq_of_lt hbit_lt]
  have hge : ¬ off + (cLen + 1) + j < scale + aux + 2 := by omega
  have hsub : off + (cLen + 1) + j - (scale + aux + 2) = pref + (cLen + 1 + j) := by omega
  have hj_fc : cLen + 1 + j < fcList[c.val].length := by rw [hfc_c, framedChild_length]; omega
  simp only [t, framedInput_read, hge, ↓reduceIte, hsub]
  change ((appendInputs fcList).read (pref + (cLen + 1 + j))).toNat = _
  rw [appendInputs_read_at fcList hc_fc hj_fc, hfc_c, framedChild_read]
  have hnot_pref : ¬ cLen + 1 + j < cLen + 1 := by omega
  simp [hnot_pref, cLen]

/-- Genuine `Logspace.Transducer` extracting child slot `c` verbatim from
`framedInput scale aux children`. -/
def framedChildTransducer (c : ℕ) : Transducer where
  lengthQuery := framedChildLengthQuery c
  bitQuery := framedChildBitQuery c

/-- `framedChildTransducer c` extracts `children c` exactly from `framedInput scale aux children`. -/
theorem framedChildTransducer_output {C : ℕ} (scale aux : ℕ) (children : Fin C → Input)
    (c : Fin C) :
    (framedChildTransducer c.val).output (framedInput scale aux children) = children c := by
  have hlen : ((framedChildTransducer c.val).output (framedInput scale aux children)).length =
      (children c).length :=
    framedChildLengthQuery_eval scale aux children c 0
  apply Input.eq_of_read hlen
  intro j
  unfold framedChildTransducer Transducer.output Input.read
  rw [framedChildLengthQuery_eval scale aux children c 0]
  by_cases hj : j < (children c).length
  · simp only [hj, dite_true]
    rw [framedChildBitQuery_eval scale aux children c hj]
    have hread : (children c).read j = (children c).bit ⟨j, hj⟩ := by simp [Input.read, hj]
    rw [hread]
    cases (children c).bit ⟨j, hj⟩ <;> decide
  · simp only [hj, dite_false]

end DepthReduction.Uniform.ContractingStack

module

public import DepthReduction.Uniform.ShorCountPrepColumnFullEmit
public import DepthReduction.Uniform.ShorRadixPortQuery

/-! # Route a growing emitted radix column to an actual digit

The source column may have a variable number of private wires. The
circuit header supplies that count. Its data and dirty output are
routed to the node's digit, carry and result coordinates, while all
private words occupy one reusable suffix. -/

@[expose] public section

namespace DepthReduction.Uniform.ShorRadixColumnRoute

open Circuit CircuitCode Exact.RadixColumn Exact.RadixNode
open ShorCountPrepColumn (fullChart innerWidth CountWork logicalChart encoded)
open ShorCountPrepRadix (inputs work twoPowAt twoPowAt_eval)
open ShorRadixNodeProgram (coreWidth coreChart columnChart columnPorts digitProgram digitStep)
open SerializedCircuitRoute TerminalSeedSerialize
open TerminalMergeReceiver

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

abbrev scratchWidth (b s : ℕ) := work b+2*b+s
abbrev columnSize (b s : ℕ) := innerWidth b s+inputs b
abbrev nodeSize (b r s : ℕ) := coreWidth b r+scratchWidth b s

private def rearrange (D O C R : Type) : (D ⊕ C) ⊕ (O ⊕ R) ≃ (D ⊕ O) ⊕ (C ⊕ R) where
  toFun
    | .inl (.inl d) => .inl (.inl d)
    | .inl (.inr c) => .inr (.inl c)
    | .inr (.inl o) => .inl (.inr o)
    | .inr (.inr r) => .inr (.inr r)
  invFun
    | .inl (.inl d) => .inl (.inl d)
    | .inl (.inr o) => .inr (.inl o)
    | .inr (.inl c) => .inl (.inr c)
    | .inr (.inr r) => .inr (.inr r)
  left_inv := by rintro ((d|c)|(o|r)) <;> rfl
  right_inv := by rintro ((d|o)|(c|r)) <;> rfl

private def scratchChart (b s : ℕ) :
    (ShorCountPrepColumn.Copies b ⊕ CountWork (Out b) (Fin s)) ≃ Fin (scratchWidth b s) :=
  (Equiv.sumAssoc _ _ _).symm.trans (ShorCountPrepColumn.flatProducer (work b) (2*b) s)

/-- Typed source column layout with the caller's data/result ownership. -/
@[no_expose] def columnLayout (b s : ℕ) :
    StateWire b ⊕ Fin (scratchWidth b s) ≃ ShorCountPrepColumn.Wires b (CountWork (Out b) (Fin s)) :=
  (Equiv.sumCongr (logicalChart b) (scratchChart b s).symm).trans (rearrange _ _ _ _).symm

def sourceChart (b s : ℕ) : StateWire b ⊕ Fin (scratchWidth b s) ≃ Fin (columnSize b s) :=
  (columnLayout b s).trans (fullChart b s)

def nodeChart (b r s : ℕ) : Core b r ⊕ Fin (scratchWidth b s) ≃ Fin (nodeSize b r s) :=
  (Equiv.sumCongr (coreChart b r) (Equiv.refl _)).trans finSumFinEquiv

def placement {b r s : ℕ} (j : Fin r) : Fin (columnSize b s) ↪ Fin (nodeSize b r s) :=
  (sourceChart b s).symm.toEmbedding.trans
    (((columnPorts j).sumMap (Function.Embedding.refl _)).trans (nodeChart b r s).toEmbedding)

private theorem fullScratch (b s : ℕ) (u : ShorCountPrepColumn.Copies b ⊕ CountWork (Out b) (Fin s)) :
    (fullChart b s ((rearrange _ _ _ _).symm (.inr u))).val = (scratchChart b s u).val := by
  rcases u with c | o | w <;> rfl

private theorem sourceScratch (b s : ℕ) (i : Fin (scratchWidth b s)) :
    (sourceChart b s (.inr i)).val = i.val := by
  change (fullChart b s ((rearrange _ _ _ _).symm (.inr ((scratchChart b s).symm i)))).val = _
  rw [fullScratch,Equiv.apply_symm_apply]

private theorem sourceOut (b s : ℕ) (i : Out b) :
    (sourceChart b s (.inl (.inr i))).val = scratchWidth b s+i.val := rfl

private theorem sourceData (b s : ℕ) (i : Exact.SumCosetPrep.ColumnInput b) :
    (sourceChart b s (.inl (.inl i))).val =
      innerWidth b s+(ShorCountPrepRadix.dataChart b i).val := rfl

/-- All addresses use the node's real carry and output slots. Other
source words are assigned only to the clean workspace suffix. -/
def address (b r s digit i : ℕ) : ℕ :=
  if i < scratchWidth b s then coreWidth b r+i
  else if i < innerWidth b s then
    ShorRadixNodeProgram.portAddress (2^b) b r digit (inputs b+(i-scratchWidth b s))
  else if i < columnSize b s then
    ShorRadixNodeProgram.portAddress (2^b) b r digit (i-innerWidth b s)
  else 0

theorem placement_ordinal {b r s : ℕ} (digit : Fin r) (i : Fin (columnSize b s)) :
    address b r s digit.val i.val = (placement digit i).val := by
  obtain ⟨w,rfl⟩ := (sourceChart b s).surjective i
  have hin : innerWidth b s = scratchWidth b s+2*b := rfl
  have hcol : columnSize b s = innerWidth b s+inputs b := rfl
  have showPort (x : StateWire b) :
      (placement digit (sourceChart b s (.inl x))).val =
        ShorRadixNodeProgram.portAddress (2^b) b r digit.val (columnChart b x).val := by
    change (nodeChart b r s
      (((columnPorts digit).sumMap (Function.Embedding.refl _))
        ((sourceChart b s).symm (sourceChart b s (.inl x))))).val = _
    rw [Equiv.symm_apply_apply]
    exact ShorRadixNodeProgram.columnPorts_index digit x
  rcases w with (d|o)|i
  · rw [showPort,sourceData,address,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by
      have := (ShorCountPrepRadix.dataChart b d).isLt
      omega),Nat.add_sub_cancel_left]
    rfl
  · rw [showPort,sourceOut,address,ite_eq_right (by omega),ite_eq_left (by have := o.isLt; omega),
      Nat.add_sub_cancel_left]
    rfl
  · rw [sourceScratch,address,ite_eq_left i.isLt]
    change _ = (nodeChart b r s
      (((columnPorts digit).sumMap (Function.Embedding.refl _))
        ((sourceChart b s).symm (sourceChart b s (.inr i))))).val
    rw [Equiv.symm_apply_apply]
    rfl

private def bin := Query.arithAt
private def fixed (q : Query) : Query := .reindex q (smallQuery 0)
private def radixValue (b : Query) : Query := .reindex twoPowAt (fixed b)
private def dataWidth (b : Query) : Query := bin .mul (bin .add (radixValue b) (smallQuery 1)) (fixed b)
private def dataPrefix (m : Transducer) (b : Query) : Query :=
  bin .sub (declaredCircuitWidth m) (dataWidth b)
private def workWidth (m : Transducer) (b : Query) : Query :=
  bin .sub (dataPrefix m b) (bin .mul (smallQuery 2) (fixed b))
private def coreSize (b r : Query) : Query :=
  let n := fixed b
  let d := fixed r
  bin .add (bin .mul d (bin .mul (radixValue b) n))
    (bin .add (bin .mul (bin .add d (smallQuery 1)) n) (bin .mul d n))
private def widthQuery (m : Transducer) (b r : Query) : Query := bin .add (coreSize b r) (workWidth m b)

private def addrQuery (m : Transducer) (b r digit wire : Query) : Query :=
  let data := dataPrefix m b
  let work := workWidth m b
  let routes := ShorRadixNodeProgram.portQuery (radixValue b) (fixed b) (fixed r) (fixed digit)
  chooseQuery (lessQuery wire work) (bin .add (coreSize b r) wire)
    (chooseQuery (lessQuery wire data)
      (routes (bin .add (dataWidth b) (bin .sub wire work)))
      (chooseQuery (lessQuery wire (declaredCircuitWidth m))
        (routes (bin .sub wire data)) (smallQuery 0)))

private theorem fixed_eval (q : Query) (t : Input) (i : ℕ) :
    (fixed q).eval t i = q.eval t 0 := by simp [fixed,Query.eval,smallQuery_eval]

private theorem radix_eval (q : Query) (t : Input) (i b : ℕ) (shape : q.eval t 0 = b)
    (fit : 2^b ≤ t.length+2) : (radixValue q).eval t i = 2^b := by
  change twoPowAt.eval t ((fixed q).eval t i) = _
  rw [fixed_eval,shape,twoPowAt_eval t b fit]

private theorem dataWidth_eval (bq : Query) (t : Input) (b i : ℕ)
    (shape : bq.eval t 0 = b) (fit : 2^b ≤ t.length+2) :
    (dataWidth bq).eval t i = inputs b := by
  simp [dataWidth,bin,Query.eval,Arith.eval,fixed_eval,shape,radix_eval bq t i b shape fit,inputs]

private theorem dataPrefix_eval (m : Transducer) (bq : Query) (t : Input) {b s : ℕ}
    (p : Program (Fin (columnSize b s))) (shape : bq.eval t 0 = b)
    (fit : 2^b ≤ t.length+2) (src : read (m.output t).toList = some ⟨_,p⟩) (i : ℕ) :
    (dataPrefix m bq).eval t i = innerWidth b s := by
  change (declaredCircuitWidth m).eval t i - (dataWidth bq).eval t i = _
  rw [declaredCircuitWidth_eval m t p src,dataWidth_eval bq t b i shape fit]
  exact Nat.add_sub_cancel _ _

private theorem workWidth_eval (m : Transducer) (bq : Query) (t : Input) {b s : ℕ}
    (p : Program (Fin (columnSize b s))) (shape : bq.eval t 0 = b)
    (fit : 2^b ≤ t.length+2) (src : read (m.output t).toList = some ⟨_,p⟩) (i : ℕ) :
    (workWidth m bq).eval t i = scratchWidth b s := by
  change (dataPrefix m bq).eval t i - ((smallQuery 2).eval t i*(fixed bq).eval t i) = _
  rw [dataPrefix_eval m bq t p shape fit src,fixed_eval,shape,smallQuery_eval]
  exact Nat.add_sub_cancel _ _

private theorem coreSize_eval (bq rq : Query) (t : Input) (b r i : ℕ)
    (shape : bq.eval t 0 = b) (nd : rq.eval t 0 = r) (fit : 2^b ≤ t.length+2) :
    (coreSize bq rq).eval t i = coreWidth b r := by
  simp [coreSize,bin,Query.eval,Arith.eval,fixed_eval,shape,nd,radix_eval bq t i b shape fit]

private theorem compare_eval (x y yes no : Query) (t : Input) (i : ℕ) :
    (chooseQuery (lessQuery x y) yes no).eval t i =
      if x.eval t i < y.eval t i then yes.eval t i else no.eval t i := by
  rw [chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _),lessQuery_eval]
  split <;> simp_all

private theorem addrQuery_eval (m : Transducer) (bq rq dq wq : Query) (t : Input) {b r s : ℕ}
    (digit : Fin r) (p : Program (Fin (columnSize b s)))
    (shape : bq.eval t 0 = b) (nd : rq.eval t 0 = r) (atDigit : dq.eval t 0 = digit.val)
    (fit : 2^b ≤ t.length+2) (src : read (m.output t).toList = some ⟨_,p⟩) (i : ℕ) :
    (addrQuery m bq rq dq wq).eval t i = address b r s digit.val (wq.eval t i) := by
  simp only [addrQuery,compare_eval,ShorRadixNodeProgram.portQuery_eval,
    fixed_eval,shape,nd,atDigit,radix_eval bq t i b shape fit,bin,Query.eval,Arith.eval,
    dataPrefix_eval m bq t p shape fit src,workWidth_eval m bq t p shape fit src,
    coreSize_eval bq rq t b r i shape nd fit,declaredCircuitWidth_eval m t p src,
    dataWidth_eval bq t b i shape fit,smallQuery_eval,address]

/-- Rotate the real source-emitted column onto this digit's node ports.
The private region is recovered from the emitted width. -/
@[no_expose] def emitDigit (m : Transducer) (b r digit : Query) : Transducer :=
  routeCircuit m (widthQuery m b r) (addrQuery m b r digit)

theorem emitDigit_read (m : Transducer) (bq rq dq : Query) (t : Input) {b r s : ℕ}
    (digit : Fin r) (p : Program (Fin (columnSize b s)))
    (shape : bq.eval t 0 = b) (nd : rq.eval t 0 = r) (atDigit : dq.eval t 0 = digit.val)
    (fit : 2^b ≤ t.length+2) (src : read (m.output t).toList = some ⟨_,p⟩) :
    read ((emitDigit m bq rq dq).output t).toList =
      some ⟨nodeSize b r s,p.map (Layer.rename (placement digit))⟩ := by
  obtain ⟨cs,format,typed⟩ := decodedWidthSource m t p src
  let c : CircuitCode := ⟨columnSize b s,cs⟩
  refine routeCircuit_read m _ _ t c _ _ p (placement digit) format ?_ ?_ ?_
    (placement_ordinal digit) typed
  · intro j
    change (coreSize bq rq).eval t j + (workWidth m bq).eval t j = _
    rw [coreSize_eval bq rq t b r j shape nd fit,workWidth_eval m bq t p shape fit src]
  · exact fun a j => addrQuery_eval m bq rq dq a t digit p shape nd atDigit fit src j
  · intro j hj
    by_cases valid : j < columnSize b s
    · exact (placement_ordinal digit ⟨j,valid⟩).trans_le (placement digit ⟨j,valid⟩).isLt.le
    · have h1 : j ≥ scratchWidth b s := by
        have h : columnSize b s = scratchWidth b s+2*b+inputs b := rfl
        omega
      have h2 : j ≥ innerWidth b s := by
        have h : columnSize b s = innerWidth b s+inputs b := rfl
        omega
      simp [address,Nat.not_lt_of_ge h1,Nat.not_lt_of_ge h2,valid]

theorem emitDigit_depth {b r s : ℕ} (digit : Fin r) (p : Program (Fin (columnSize b s))) :
    depth (p.map (Layer.rename (placement digit))) = depth p := List.length_map ..

theorem emitDigit_workspace (m : Transducer) (b r digit : Query) :
    ∃ C, ∀ n, (emitDigit m b r digit).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitDigit m b r digit).workspaceBits_le⟩

private theorem columnLayout_clean (b s : ℕ) (ψ : Ket (StateWire b)) :
    relabel (columnLayout b s) (cleanInput ψ) =
      encoded (R := CountWork (Out b) (Fin s)) false (relabel (logicalChart b) ψ) := by
  funext v
  have zero : (∀ i, v (columnLayout b s (.inr i)) = false) ↔
      (∀ j, v (.inl (.inr j)) = false) ∧ (∀ j, v (.inr (.inr j)) = false) := by
    constructor
    · intro h
      constructor
      · intro j
        have h' := h (scratchChart b s (.inl j))
        change v ((rearrange _ _ _ _).symm
          (.inr ((scratchChart b s).symm (scratchChart b s (.inl j))))) = false at h'
        rwa [Equiv.symm_apply_apply] at h'
      · intro j
        have h' := h (scratchChart b s (.inr j))
        change v ((rearrange _ _ _ _).symm
          (.inr ((scratchChart b s).symm (scratchChart b s (.inr j))))) = false at h'
        rwa [Equiv.symm_apply_apply] at h'
    · intro h i
      change v ((rearrange _ _ _ _).symm
        (.inr ((scratchChart b s).symm i))) = false
      rcases (scratchChart b s).symm i with j|j
      · exact h.1 j
      · exact h.2 j
  simp only [relabel,cleanInput,encoded,Function.comp_apply,zero]
  congr 1
  apply congrArg ψ
  funext w
  rcases w with j|j <;> rfl

theorem sourceChart_clean (b s : ℕ) (ψ : Ket (StateWire b)) :
    relabel (sourceChart b s) (cleanInput ψ) =
      relabel (fullChart b s) (encoded false (relabel (logicalChart b) ψ)) := by
  change relabel (fullChart b s) (relabel (columnLayout b s) (cleanInput ψ)) = _
  rw [columnLayout_clean]

private def localColumn {b s : ℕ} (p : Program (Fin (columnSize b s))) :
    Program (StateWire b ⊕ Fin (scratchWidth b s)) :=
  p.map (Layer.rename (sourceChart b s).symm.toEmbedding)

private theorem localColumn_clean {b s : ℕ} (p : Program (Fin (columnSize b s)))
    (exact_p : ∀ ψ, run p (relabel (sourceChart b s) (cleanInput ψ)) =
      relabel (sourceChart b s) (cleanInput (result ψ))) :
    ∀ ψ, run (localColumn p) (cleanInput ψ) = cleanInput (result ψ) := by
  intro ψ
  have h := rename_run (sourceChart b s).symm p (relabel (sourceChart b s) (cleanInput ψ))
  rw [exact_p ψ] at h
  have cancel (φ : Ket (StateWire b ⊕ Fin (scratchWidth b s))) :
      relabel (sourceChart b s).symm (relabel (sourceChart b s) φ) = φ := by
    funext x
    unfold relabel
    apply congrArg φ
    funext j
    simp
  simpa only [localColumn,cancel] using h

/-- Clean arbitrary-input action at an actual digit, including dirty
carry/result targets and the reusable zero suffix. -/
theorem placed_exact {b r s : ℕ} (digit : Fin r) (p : Program (Fin (columnSize b s)))
    (exact_p : ∀ ψ, run p (relabel (sourceChart b s) (cleanInput ψ)) =
      relabel (sourceChart b s) (cleanInput (result ψ))) (ψ : Ket (Core b r)) :
    run (p.map (Layer.rename (placement digit))) (relabel (nodeChart b r s) (cleanInput ψ)) =
      relabel (nodeChart b r s) (cleanInput (ψ ∘ (digitStep digit).symm)) := by
  have same :
      (digitProgram digit (localColumn p)).map (Layer.rename (nodeChart b r s).toEmbedding) =
        p.map (Layer.rename (placement digit)) := by
    rw [ShorRadixNodeProgram.digitProgram_gates,localColumn,
      Manuscript.Pair.map_rename_rename,Manuscript.Pair.map_rename_rename]
    rfl
  rw [← same,rename_run]
  apply congrArg (relabel (nodeChart b r s))
  simp only [clean_tensor]
  exact ShorRadixNodeProgram.digitProgram_exact digit (localColumn p)
    (NativeBank.basis (fun _ => false))
    (fun φ => by simpa only [clean_tensor] using localColumn_clean p exact_p φ) ψ

/-- Join the variable-size dirty-target column to the node without a
separate scratch declaration or a bounded-arity template. -/
@[no_expose] def emitDigitFromCount (m : Transducer) (b r digit : Query) : Transducer :=
  emitDigit (ShorCountPrepColumn.emitRadixColumnFromCount m b) b r digit

theorem emitDigitFromCount_exact (m : Transducer) (bq rq dq : Query) (t : Input) {b r s : ℕ}
    (digit : Fin r)
    (p : Program ((ShorCountPrepColumn.Copies b ⊕ Out b) ⊕ Fin s))
    (shape : bq.eval t 0 = b) (nd : rq.eval t 0 = r) (atDigit : dq.eval t 0 = digit.val)
    (fit : 2^b ≤ t.length+2)
    (source : m.output t = Input.ofList (encode (p.map
      (Layer.rename (ShorCountPrepColumn.flatProducer (work b) (2*b) s).toEmbedding))).bits)
    (phase : (ShorCountPrepColumn.Copies b → Bool) → ℂ)
    (fresh : ∀ x : ShorCountPrepColumn.Copies b → Bool,
      run p (NativeBank.basis (ShorCountPrepColumn.countWord (R := Fin s) x (fun _ => false))) =
      phase x • NativeBank.basis (ShorCountPrepColumn.countWord x
        (fun i : Out b => (Exact.WeightProbe.weight x).testBit i.val))) :
    ∃ q : Program (Fin (nodeSize b r s)),
      read ((emitDigitFromCount m bq rq dq).output t).toList = some ⟨_,q⟩ ∧
      depth q = 5*depth p+3 ∧
      ∀ ψ : Ket (Core b r), run q (relabel (nodeChart b r s) (cleanInput ψ)) =
        relabel (nodeChart b r s) (cleanInput (ψ ∘ (digitStep digit).symm)) := by
  obtain ⟨rendered,dep,clean⟩ :=
    ShorCountPrepColumn.emitRadixColumnFromCount_exact m bq t p shape fit source phase fresh
  refine ⟨_,emitDigit_read _ bq rq dq t digit _ shape nd atDigit fit rendered,?_,?_⟩
  · rw [emitDigit_depth]
    exact dep
  · apply placed_exact
    intro ψ
    simpa only [sourceChart_clean] using clean ψ

theorem node_width_le (b r s : ℕ) :
    nodeSize b r s ≤ s+(3*r+4)*(2^b+1)^2 := by
  let B := 2^b
  have bB : b ≤ B := Nat.lt_two_pow_self.le
  let W := (B+1)^2
  have squares : B*B ≤ W := by
    dsimp [W]
    nlinarith
  have ws : (B+1)*(B-1) ≤ W := by
    rw [show W = (B+1)*(B+1) by simp [W,pow_two]]
    exact Nat.mul_le_mul_left _ (by omega)
  have ws' : B ≤ W := by dsimp [W]; nlinarith
  have bs : b ≤ W := bB.trans ws'
  change r*(B*b)+((r+1)*b+r*b)+((B+1)*(B-1)+2*b+s) ≤ _
  calc
    _ ≤ r*W+((r+1)*W+r*W)+(W+2*W+s) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ bB).trans squares))
        (Nat.add_le_add (Nat.mul_le_mul_left _ bs) (Nat.mul_le_mul_left _ bs)))
        (Nat.add_le_add (Nat.add_le_add ws (Nat.mul_le_mul_left _ bs)) le_rfl)
    _ = _ := by change _ = s+(3*r+4)*W; ring

theorem emitDigitFromCount_workspace (m : Transducer) (b r digit : Query) :
    ∃ C, ∀ n, (emitDigitFromCount m b r digit).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitDigitFromCount m b r digit).workspaceBits_le⟩

end DepthReduction.Uniform.ShorRadixColumnRoute

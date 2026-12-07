module

public import DepthReduction.Uniform.ShorCountDecodeSource
public import DepthReduction.Uniform.InversePaddedNativeEmit
public import DepthReduction.Uniform.ShorResidueSite
public import DepthReduction.Uniform.ShorManySumRadixFlagReadoutSource
public import DepthReduction.Uniform.SerializedCircuitSerial
public import DepthReduction.Uniform.TerminalMergeWidthEmit
public import DepthReduction.Uniform.ShorCountPrepColumn

/-! # Binary count from a source-emitted one-hot weight flag bank -/

@[expose] public section

namespace DepthReduction.Uniform.ShorOneHotFreshCount

open Circuit CircuitCode NativeBank Exact.PlacedReversibleRows
open Exact.WeightFlagDecoder (oneHot)
open Exact.WeightProbe (weight weight_le)
open Exact.VasconcelosWideCircuit (relabel_basis)
open ShorCountDecode (column column_oneHot)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

abbrev Digits (u : ℕ) := Fin (Nat.clog 2 (u+1))
abbrev flags (u : ℕ) := u+1
abbrev digits (u : ℕ) := Nat.clog 2 (u+1)
abbrev Cells (u : ℕ) := Fin (flags u*digits u)
abbrev Flags (u : ℕ) := Fin (flags u)
abbrev Source (u s : ℕ) := (Fin u ⊕ Flags u) ⊕ Fin s
abbrev Frame (u s : ℕ) := Source u s ⊕ (Cells u ⊕ Digits u)
abbrev Decode (u : ℕ) := ShorCountDecode.Wires (flags u) (digits u)
abbrev Logical (u : ℕ) := Fin u ⊕ Digits u
abbrev Scratch (u s : ℕ) := Flags u ⊕ (Fin s ⊕ Cells u)

def tally {u : ℕ} (x : Fin u → Bool) : Flags u :=
  ⟨weight x, Nat.lt_succ_of_le (weight_le x)⟩

noncomputable def readyFlag {u s : ℕ} (x : Fin u → Bool) (η : Ket (Fin s)) : Ket (Source u s) :=
  tensor (basis (Sum.elim x (oneHot (tally x)))) η

/-- Move the probe/flag producer's work out of the decoder cone. -/
def split (u s : ℕ) : Frame u s ≃ Decode u ⊕ (Fin u ⊕ Fin s) where
  toFun
    | .inl (.inl (.inl j)) => .inr (.inl j)
    | .inl (.inl (.inr j)) => .inl (.inl j)
    | .inl (.inr j) => .inr (.inr j)
    | .inr (.inl j) => .inl (.inr (.inr j))
    | .inr (.inr j) => .inl (.inr (.inl j))
  invFun
    | .inr (.inl j) => .inl (.inl (.inl j))
    | .inl (.inl j) => .inl (.inl (.inr j))
    | .inr (.inr j) => .inl (.inr j)
    | .inl (.inr (.inr j)) => .inr (.inl j)
    | .inl (.inr (.inl j)) => .inr (.inr j)
  left_inv := by rintro (((j|j)|j)|(j|j)) <;> rfl
  right_inv := by rintro ((j|(j|j))|(j|j)) <;> rfl

noncomputable def decoder (u s : ℕ) : Program (Frame u s) :=
  let e := ShorParityEmit.layout (flags u) (flags u) (digits u)
  let p := (ShorCountDecode.program (flags u) (digits u)).map (Layer.rename e.symm.toEmbedding)
  (parallel p ([] : Program (Fin u ⊕ Fin s))).map (Layer.rename (split u s).symm.toEmbedding)

theorem decoder_depth (u s : ℕ) : depth (decoder u s) = 5 := by
  unfold decoder
  change (List.map _ _).length = _
  rw [List.length_map]
  change depth (parallel _ []) = _
  rw [parallel_depth]
  change max (List.map _ _).length 0 = _
  rw [List.length_map,max_zero]
  exact ShorCountDecode.program_depth (flags u) (digits u)

private theorem decoder_local (u : ℕ) (x : Fin u → Bool) (out : Digits u → Bool) :
    let e := ShorParityEmit.layout (flags u) (flags u) (digits u)
    let p := (ShorCountDecode.program (flags u) (digits u)).map (Layer.rename e.symm.toEmbedding)
    let w : (Digits u → Bool) → Decode u → Bool := fun out =>
      Sum.elim (oneHot (tally x)) (Sum.elim out (fun _ => false))
    run p (basis (w out)) =
      basis (w (fun j => xor (out j) ((weight x).testBit j.val))) := by
  let e := ShorParityEmit.layout (flags u) (flags u) (digits u)
  let p := (ShorCountDecode.program (flags u) (digits u)).map (Layer.rename e.symm.toEmbedding)
  let w : (Digits u → Bool) → Decode u → Bool := fun out =>
    Sum.elim (oneHot (tally x)) (Sum.elim out (fun _ => false))
  have pack (b : Digits u → Bool) :
      ShorCountDecode.cleanFlags (ShorCountDecode.flaggedTarget (tally x) (basis b)) = basis (w b) := by
    funext y
    rw [ShorCountDecode.cleanFlags_coord]
    classical
    have eq : y = w b ↔ (∀ j, y (.inr (.inr j)) = false) ∧ y ∘ Sum.inl = oneHot (tally x) ∧
        y ∘ Sum.inr ∘ Sum.inl = b := by
      constructor
      · rintro rfl; exact ⟨fun _ => rfl,rfl,rfl⟩
      · rintro ⟨h,c,d⟩
        funext j
        rcases j with j|(j|j)
        · exact congrFun c j
        · exact congrFun d j
        · exact h j
    simp [ShorCountDecode.flaggedTarget,basis,eq]
    split <;> split <;> simp_all
  let f (b : Digits u → Bool) := fun j => xor (b j) ((weight x).testBit j.val)
  have toggle (b : Digits u → Bool) :
      basis b ∘ f = basis (f b) := by
    funext v
    have inv : Function.Involutive f := by
      intro b
      funext j
      simp [f]
    have same : f v = b ↔ v = f b :=
      ⟨fun h => by rw [← h,inv],fun h => by rw [h,inv]⟩
    simp [basis,same]
  have hw := ShorCountDecode.program_flagged (tally x) (basis (W := Digits u) out)
  change run (ShorCountDecode.program (flags u) (digits u))
    (relabel e (ShorCountDecode.cleanFlags (ShorCountDecode.flaggedTarget (tally x) (basis out)))) =
      relabel e (ShorCountDecode.cleanFlags (ShorCountDecode.flaggedTarget (tally x) (basis out ∘ f))) at hw
  rw [toggle,pack,pack] at hw
  have undo (φ : Ket (Decode u)) : relabel e.symm (relabel e φ) = φ := by
    funext j
    simp [relabel,Function.comp_def]
  have transport := rename_run e.symm (ShorCountDecode.program (flags u) (digits u))
    (relabel e (basis (w out)))
  rw [undo,hw,undo] at transport
  exact transport

noncomputable def decoderState {u s : ℕ} (x : Fin u → Bool) (η : Ket (Fin s)) (out : Digits u → Bool) :
    Ket (Frame u s) :=
  tensor (readyFlag x η) (basis (Sum.elim (fun _ => false) out))

theorem decoder_ready {u s : ℕ} (x : Fin u → Bool) (η : Ket (Fin s)) (out : Digits u → Bool) :
    run (decoder u s) (decoderState x η out) =
      decoderState x η (fun j => xor (out j) ((weight x).testBit j.val)) := by
  let f := split u s
  let ψ := tensor (basis x) η
  let w : (Digits u → Bool) → Decode u → Bool := fun out =>
    Sum.elim (oneHot (tally x)) (Sum.elim out (fun _ => false))
  have layout (b : Digits u → Bool) :
      relabel f.symm (tensor (basis (w b)) ψ) = decoderState x η b := by
    funext v
    classical
    simp only [relabel,decoderState,readyFlag,ψ,tensor,basis,Function.comp_assoc]
    have h₀ : (v ∘ f.symm ∘ Sum.inl) = w b ↔
      (v ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr = oneHot (tally x)) ∧
      (v ∘ Sum.inr = Sum.elim (fun _ => false) b) := by
      constructor
      · intro h
        constructor
        · funext j
          exact congrFun h (.inl j)
        · funext j
          rcases j with j|j
          · exact congrFun h (.inr (.inr j))
          · exact congrFun h (.inr (.inl j))
      · rintro ⟨c,d⟩
        funext j
        rcases j with j|(j|j)
        · exact congrFun c j
        · exact congrFun d (.inr j)
        · exact congrFun d (.inl j)
    have h₁ : v ∘ Sum.inl ∘ Sum.inl = Sum.elim x (oneHot (tally x)) ↔
        (v ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl = x) ∧
        (v ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr = oneHot (tally x)) := by
      constructor
      · exact fun h => ⟨funext (fun j => congrFun h (.inl j)),funext (fun j => congrFun h (.inr j))⟩
      · rintro ⟨left,right⟩
        funext j
        rcases j with j|j
        · exact congrFun left j
        · exact congrFun right j
    have data : (v ∘ f.symm ∘ Sum.inr ∘ Sum.inl) = v ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl := rfl
    have work : (v ∘ f.symm ∘ Sum.inr ∘ Sum.inr) = v ∘ Sum.inl ∘ Sum.inr := rfl
    simp only [data,work,h₀,h₁]
    by_cases hData : v ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl = x <;>
      by_cases hFlag : v ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr = oneHot (tally x) <;>
      by_cases hOut : v ∘ Sum.inr = Sum.elim (fun _ => false) b <;> simp [hData,hFlag,hOut]
  rw [← layout out,← layout (fun j => xor (out j) ((weight x).testBit j.val))]
  unfold decoder
  rw [rename_run,parallel_run,run_nil,decoder_local u x]

/-- Number the logical data/target and the restored flag/probe/decoder
work separately. -/
def initChart (u s : ℕ) : Logical u ⊕ Scratch u s ≃ Frame u s where
  toFun
    | .inl (.inl j) => .inl (.inl (.inl j))
    | .inl (.inr j) => .inr (.inr j)
    | .inr (.inl j) => .inl (.inl (.inr j))
    | .inr (.inr (.inl j)) => .inl (.inr j)
    | .inr (.inr (.inr j)) => .inr (.inl j)
  invFun
    | .inl (.inl (.inl j)) => .inl (.inl j)
    | .inr (.inr j) => .inl (.inr j)
    | .inl (.inl (.inr j)) => .inr (.inl j)
    | .inl (.inr j) => .inr (.inr (.inl j))
    | .inr (.inl j) => .inr (.inr (.inr j))
  left_inv := by rintro ((j|j)|(j|(j|j))) <;> rfl
  right_inv := by rintro (((j|j)|j)|(j|j)) <;> rfl

def countMove {u : ℕ} (x : Logical u → Bool) : Logical u → Bool :=
  Sum.elim (x ∘ Sum.inl) (fun j => xor (x (.inr j)) ((weight (x ∘ Sum.inl)).testBit j.val))

noncomputable def countProgram {u s : ℕ} (p : Program (Source u s)) : Program (Frame u s) :=
  let q := parallel p ([] : Program (Cells u ⊕ Digits u))
  q ++ decoder u s ++ InversePaddedNative.program q

theorem countProgram_depth {u s : ℕ} (p : Program (Source u s)) :
    depth (countProgram p) = 5*depth p+5 := by
  let q := parallel p ([] : Program (Cells u ⊕ Digits u))
  have d : depth q = depth p := by
    change depth (parallel p ([] : Program (Cells u ⊕ Digits u))) = _
    rw [parallel_depth,show depth ([] : Program (Cells u ⊕ Digits u)) = 0 from rfl,max_zero]
  have app (l r : Program (Frame u s)) : depth (l++r) = depth l + depth r := List.length_append
  change depth (q ++ decoder u s ++ InversePaddedNative.program q) = _
  rw [app,app,decoder_depth,InversePaddedNative.program_depth,d]
  omega

/-- Preparation may leave arbitrary input-dependent probe work and
phases. The decoder sees only the deterministic flags, and the same
physical preparation in reverse erases the entire private state. -/
theorem countProgram_exact {u s : ℕ} (p : Program (Source u s)) (η : (Fin u → Bool) → Ket (Fin s))
    (prepare : ∀ x : Fin u → Bool,
      run p (cleanInput (basis (Sum.elim x (fun _ : Flags u => false)))) = readyFlag x (η x))
    (ψ : Ket (Logical u)) :
    run (countProgram p) (relabel (initChart u s) (cleanInput ψ)) =
      relabel (initChart u s) (cleanInput (ψ ∘ countMove)) := by
  let e := initChart u s
  let q := parallel p ([] : Program (Cells u ⊕ Digits u))
  have basisAction (v : Logical u → Bool) :
      run (countProgram p) (relabel e (cleanInput (basis v))) =
        relabel e (cleanInput (basis (countMove v))) := by
    let x := v ∘ Sum.inl
    let y := v ∘ Sum.inr
    let y' := fun j => xor (y j) ((weight x).testBit j.val)
    have packed (b : Digits u → Bool) :
        relabel e (cleanInput (basis (Sum.elim x b))) =
          tensor (cleanInput (basis (Sum.elim x (fun _ : Flags u => false))))
            (basis (Sum.elim (fun _ => false) b)) := by
      rw [clean_basis,clean_basis,relabel_basis,← tensor_basis]
      congr 1
      funext i
      rcases i with (((i|i)|i)|(i|i)) <;> rfl
    have fwd (b : Digits u → Bool) :
        run q (relabel e (cleanInput (basis (Sum.elim x b)))) = decoderState x (η x) b := by
      rw [packed]
      change run (parallel p ([] : Program (Cells u ⊕ Digits u))) _ = _
      rw [parallel_run,prepare,run_nil]
      rfl
    have source : Sum.elim x y = v := by funext j; cases j <;> rfl
    have target : Sum.elim x y' = countMove v := rfl
    change run (q ++ decoder u s ++ InversePaddedNative.program q) _ = _
    rw [run_append,run_append]
    nth_rw 1 [← source]
    rw [fwd,decoder_ready,← fwd y',target,InversePaddedNative.program_cancel]
  let r := (countProgram p).map (Layer.rename e.symm.toEmbedding)
  have cancel (φ : Ket (Logical u ⊕ Scratch u s)) : relabel e.symm (relabel e φ) = φ := by
    funext v
    simp [relabel,Function.comp_def]
  have inv : Function.Involutive (countMove (u := u)) := by
    intro x
    funext j
    rcases j with j|j <;> simp [countMove,Function.comp_def]
  let enc : Equiv.Perm (Logical u → Bool) := ⟨countMove,countMove,inv,inv⟩
  have act := of_basis r enc (fun x => by
    have h := rename_run e.symm (countProgram p) (relabel e (cleanInput (basis x)))
    rw [cancel,basisAction,cancel] at h
    exact h) ψ
  have h := rename_run e.symm (countProgram p) (relabel e (cleanInput ψ))
  rw [cancel,act] at h
  have restore (φ : Ket (Frame u s)) : relabel e (relabel e.symm φ) = φ := by
    funext v
    simp [relabel,Function.comp_def]
  have fixed : (enc.symm : (Logical u → Bool) → Logical u → Bool) = countMove := rfl
  change _ = relabel e (cleanInput (ψ ∘ countMove))
  simpa only [restore,fixed] using (congrArg (relabel e) h).symm

abbrev sourceWidth (u s : ℕ) := u+flags u+s
abbrev extraWidth (u : ℕ) := flags u*digits u+digits u
abbrev width (u s : ℕ) := sourceWidth u s+extraWidth u

def sourceChart (u s : ℕ) : Source u s ≃ Fin (sourceWidth u s) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv

def chart (u s : ℕ) : Frame u s ≃ Fin (width u s) :=
  (Equiv.sumCongr (sourceChart u s) finSumFinEquiv).trans finSumFinEquiv

theorem private_width (u s : ℕ) : Fintype.card (Scratch u s) ≤ s+(u+2)^2 := by
  have digitBound : digits u ≤ u+1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have prod := Nat.mul_le_mul_left (u+1) digitBound
  simp only [Scratch,Flags,Cells,Fintype.card_sum,Fintype.card_fin]
  unfold flags at *
  nlinarith

theorem frame_width (u s : ℕ) : width u s ≤ s+(u+3)^2 := by
  have digitBound : digits u ≤ u+1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have prod := Nat.mul_le_mul_left (u+1) digitBound
  unfold width sourceWidth extraWidth flags
  nlinarith

def decoderPorts (u s : ℕ) : Fin (flags u+flags u*digits u+digits u) ↪ Fin (width u s) :=
  (ShorParityEmit.layout (flags u) (flags u) (digits u)).symm.toEmbedding.trans
    ((Function.Embedding.inl.trans (split u s).symm.toEmbedding).trans (chart u s).toEmbedding)

def decoderAddr (u s j : ℕ) : ℕ :=
  if j < flags u then u+j else min (width u s) (sourceWidth u s+(j-flags u))

theorem decoderPorts_val (u s : ℕ) (j : Fin (flags u+flags u*digits u+digits u)) :
    decoderAddr u s j.val = (decoderPorts u s j).val := by
  let e := ShorParityEmit.layout (flags u) (flags u) (digits u)
  obtain ⟨i,rfl⟩ := e.surjective j
  change decoderAddr u s (e i).val = (chart u s ((split u s).symm (.inl (e.symm (e i))))).val
  rw [Equiv.symm_apply_apply]
  rcases i with i|(i|i)
  · rw [decoderAddr,ShorParityEmit.layout_spectator,ite_eq_left i.isLt]
    rfl
  · rw [decoderAddr,ShorParityEmit.layout_target,ite_eq_right (by omega)]
    have room := i.isLt
    change min (width u s) (sourceWidth u s+(flags u+flags u*digits u+i.val-flags u)) =
      sourceWidth u s+(flags u*digits u+i.val)
    rw [show flags u+flags u*digits u+i.val-flags u = flags u*digits u+i.val by omega,
      min_eq_right (by unfold width extraWidth; omega)]
  · rw [decoderAddr,ShorParityEmit.layout_occurrence,ite_eq_right (by omega)]
    have room := i.isLt
    change min (width u s) (sourceWidth u s+(flags u+i.val-flags u)) = sourceWidth u s+i.val
    rw [Nat.add_sub_cancel_left,min_eq_right (by unfold width extraWidth; omega)]

noncomputable def numberedProgram {u s : ℕ} (p : Program (Source u s)) : Program (Fin (width u s)) :=
  (countProgram p).map (Layer.rename (chart u s).toEmbedding)

theorem numberedProgram_depth {u s : ℕ} (p : Program (Source u s)) :
    depth (numberedProgram p) = 5*depth p+5 := by
  simpa only [numberedProgram,depth,List.length_map] using countProgram_depth p

theorem numberedProgram_exact {u s : ℕ} (p : Program (Source u s)) (η : (Fin u → Bool) → Ket (Fin s))
    (pExact : ∀ x : Fin u → Bool,
      run p (cleanInput (basis (Sum.elim x (fun _ : Flags u => false)))) = readyFlag x (η x))
    (ψ : Ket (Logical u)) :
    let e := (initChart u s).trans (chart u s)
    run (numberedProgram p) (relabel e (cleanInput ψ)) =
      relabel e (cleanInput (ψ ∘ countMove)) := by
  change run (numberedProgram p) (relabel (chart u s) (relabel (initChart u s) (cleanInput ψ))) =
    relabel (chart u s) (relabel (initChart u s) (cleanInput (ψ ∘ countMove)))
  rw [numberedProgram,rename_run,countProgram_exact p η pExact]

/-- The generic decoder's bit count is exactly the radix column's
declared output width, including the zero-digit column. -/
theorem radix_digits (b : ℕ) : digits (ShorCountPrepRadix.work b) = 2*b := by
  have pos : 1 ≤ (2^b : ℕ)^2 := Nat.succ_le_of_lt (Nat.pow_pos (Nat.two_pow_pos b))
  change Nat.clog 2 (ShorCountPrepRadix.work b+1) = _
  rw [ShorCountPrepRadix.work_formula,Nat.sub_add_cancel pos,← pow_mul,
    Nat.clog_pow 2 _ (by decide),Nat.mul_comm]

def radixChart (b : ℕ) :
    Logical (ShorCountPrepRadix.work b) ≃
      ShorCountPrepColumn.Copies b ⊕ ShorCountPrepColumn.Out b :=
  Equiv.sumCongr (Equiv.refl _) (finCongr (radix_digits b))

theorem countMove_radix (b : ℕ) (ψ : Ket (ShorCountPrepColumn.Copies b ⊕ ShorCountPrepColumn.Out b)) :
    relabel (radixChart b) (relabel (radixChart b).symm ψ ∘ countMove) =
      ShorCountPrepColumn.writeWeight ψ := by
  funext v
  apply congrArg ψ
  funext j
  rcases j with j|j
  · rfl
  · change xor (v (.inr j)) ((weight (v ∘ Sum.inl)).testBit j.val) =
      xor (v (.inr j)) ((weight (v ∘ Sum.inl)).testBit j.val)
    rfl

open TerminalSeedSerialize SerializedCircuitRoute SerializedCircuitSerial
open ShorParityEmit (serialGen)
open TerminalMergeReceiver (declaredCircuitWidth declaredCircuitWidth_eval)
open ShorIntervalSource (idleFrame idleFrame_output parallelFrame parallelFrame_output)
open ShorWideCorrectionTape (blankLength emitUnary emitUnary_output)

private def N := smallQuery
private def a (op : Arith) := Query.arithAt op
private def uAt (u : Query) : Query := .reindex u (N 0)
private def flagsAt (u : Query) : Query := a .add (uAt u) (N 1)
private def bitsAt (u : Query) : Query :=
  .pullback ShorCountingSeed.probeWidthQuery (uAt u) (blankLength (uAt u)).bitQuery
private def cellsAt (u : Query) : Query := a .mul (flagsAt u) (bitsAt u)
private def added (u : Query) : Query := a .add (cellsAt u) (bitsAt u)
private def fullWidth (m : Transducer) (u : Query) : Query := a .add (declaredCircuitWidth m) (added u)

private def shape (u : Query) : Transducer :=
  (emitUnary (N 0)).append ((emitUnary (flagsAt u)).append (emitUnary (bitsAt u)))
private def makeDecoder (u : Query) : Transducer := ShorCountDecode.emitDecode.comp (shape u)
private def padded (m : Transducer) (u : Query) : Transducer := parallelFrame m (idleFrame (added u))

private def routedPort (m : Transducer) (u j : Query) : Query :=
  let v := a .add (declaredCircuitWidth m) (a .sub j (flagsAt u))
  let w := fullWidth m u
  chooseQuery (lessQuery j (flagsAt u)) (a .add (uAt u) j) (a .sub w (a .sub w v))

/-- The wrapper reads the signed-probe scratch width from the actual
flag circuit header. The one-hot decoder depends only on the arity query. -/
@[no_expose] def emit (m : Transducer) (u : Query) : Transducer :=
  let p := padded m u
  let w := fullWidth m u
  let q := routeCircuit (makeDecoder u) w (routedPort m u)
  serialGen (serialGen p q) (InversePaddedNative.emit p w)

theorem emit_workspace (m : Transducer) (u : Query) :
    ∃ C, ∀ n, (emit m u).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emit m u).workspaceBits_le⟩

private theorem uAt_eval (u : Query) (t : Input) (n i : ℕ) (size : u.eval t 0 = n) :
    (uAt u).eval t i = n := by
  simp only [uAt,N,Query.eval,smallQuery_eval,size]

private theorem flagsAt_eval (u : Query) (t : Input) (n i : ℕ) (size : u.eval t 0 = n) :
    (flagsAt u).eval t i = flags n := by
  simp only [flagsAt,a,Query.eval,Arith.eval,N,smallQuery_eval,uAt_eval _ _ _ i size]

private theorem bitsAt_eval (u : Query) (t : Input) (n i : ℕ) (size : u.eval t 0 = n) :
    (bitsAt u).eval t i = digits n := by
  let d := (blankLength (uAt u)).output t
  change ShorCountingSeed.probeWidthQuery.eval d i = _
  rw [ShorCountingSeed.probeWidthQuery_eval]
  change Nat.clog 2 ((uAt u).eval t 0+1) = _
  rw [uAt_eval _ _ _ 0 size]

private theorem added_eval (u : Query) (t : Input) (n i : ℕ) (size : u.eval t 0 = n) :
    (added u).eval t i = extraWidth n := by
  simp only [added,cellsAt,a,Query.eval,Arith.eval,flagsAt_eval _ _ _ i size,bitsAt_eval _ _ _ i size]

private theorem shape_output (u : Query) (t : Input) (n : ℕ) (size : u.eval t 0 = n) :
    (shape u).output t = ShorCountDecode.decodeTape (flags n) := by
  rw [shape,Transducer.append_output,Transducer.append_output,emitUnary_output,emitUnary_output,
    emitUnary_output,show (N 0).eval t 0 = 0 from smallQuery_eval ..,flagsAt_eval u t n 0 size,
    bitsAt_eval u t n 0 size,Input.append_ofList,Input.append_ofList]
  simp [ShorCountDecode.decodeTape,ShorParityEmit.dimensions,List.append_assoc]

private theorem makeDecoder_output (u : Query) (t : Input) (n : ℕ) (size : u.eval t 0 = n) :
    (makeDecoder u).output t = Input.ofList (ShorCountDecode.decodeCode (flags n)).bits := by
  rw [makeDecoder,Transducer.comp_output,shape_output _ _ _ size,ShorCountDecode.emitDecode_output]

private theorem decodeCode_decode (n : ℕ) :
    (ShorCountDecode.decodeCode (flags n)).decode =
      some (ShorCountDecode.program (flags n) (digits n)) := by
  have p := ShorCountDecode.emitDecode_read (flags n)
  rw [ShorCountDecode.emitDecode_output,Input.toList_ofList,read_bits] at p
  cases h : (ShorCountDecode.decodeCode (flags n)).decode with
  | none => simp [h] at p
  | some q =>
    simp only [h,Option.map_some,Option.some.injEq,Sigma.mk.inj_iff] at p
    rw [eq_of_heq p.2]

private theorem numbered_eq {u s : ℕ} (p : Program (Source u s)) :
    let q := (parallel p ([] : Program (Cells u ⊕ Digits u))).map (Layer.rename (chart u s).toEmbedding)
    numberedProgram p = q ++
      (ShorCountDecode.program (flags u) (digits u)).map (Layer.rename (decoderPorts u s)) ++
      InversePaddedNative.program q := by
  simp only [numberedProgram,countProgram,List.map_append,InversePaddedNative.program_rename]
  have middle : (decoder u s).map (Layer.rename (chart u s).toEmbedding) =
      (ShorCountDecode.program (flags u) (digits u)).map (Layer.rename (decoderPorts u s)) := by
    simp only [decoder,Manuscript.Pair.parallel_nil_eq,Manuscript.Pair.map_rename_rename]
    rfl
  rw [middle]

theorem emit_read (m : Transducer) (u : Query) (t : Input) {n s : ℕ}
    (p : Program (Source n s))
    (ok : m.output t = Input.ofList (encode (p.map (Layer.rename (sourceChart n s).toEmbedding))).bits)
    (size : u.eval t 0 = n) :
    read ((emit m u).output t).toList = some ⟨_,numberedProgram p⟩ := by
  let original := p.map (Layer.rename (sourceChart n s).toEmbedding)
  let pre := (parallel p ([] : Program (Cells n ⊕ Digits n))).map (Layer.rename (chart n s).toEmbedding)
  have readOld : read (m.output t).toList = some ⟨sourceWidth n s,original⟩ := by
    rw [ok,Input.toList_ofList,read_encode_bits]
  have old (i : ℕ) : (declaredCircuitWidth m).eval t i = sourceWidth n s :=
    declaredCircuitWidth_eval m t original readOld i
  have wide (i : ℕ) : (fullWidth m u).eval t i = width n s := by
    simp only [fullWidth,a,Query.eval,Arith.eval,old,added_eval u t n i size]
  have addr (j : Query) (i : ℕ) :
      (routedPort m u j).eval t i = decoderAddr n s (j.eval t i) := by
    rw [routedPort,chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _),lessQuery_eval]
    rw [flagsAt_eval u t n i size]
    by_cases small : j.eval t i < flags n
    · simp [small,decoderAddr,a,Query.eval,Arith.eval,uAt_eval _ _ _ i size]
    · simp only [small,decide_false,Bool.toNat_false,zero_ne_one,ite_false,decoderAddr,
        a,Query.eval,Arith.eval,wide,old,flagsAt_eval u t n i size]
      omega
  have mid := routeCircuit_read (makeDecoder u) (fullWidth m u) (routedPort m u) t
    (ShorCountDecode.decodeCode (flags n)) (width n s) (decoderAddr n s)
    (ShorCountDecode.program (flags n) (digits n)) (decoderPorts n s)
    (makeDecoder_output u t n size) wide addr
    (fun j _ => by
      unfold decoderAddr
      split
      · unfold width sourceWidth
        omega
      · exact min_le_left _ _)
    (decoderPorts_val n s) (decodeCode_decode n)
  have pad : (idleFrame (added u)).output t = Input.ofList (encode ([] : Program (Fin (extraWidth n)))).bits := by
    rw [idleFrame_output,added_eval _ _ _ 0 size]
    rfl
  have prep : (padded m u).output t = Input.ofList (encode pre).bits := by
    rw [padded,parallelFrame_output _ _ _ _ _ ok pad]
    let z := (parallel original ([] : Program (Fin (extraWidth n)))).map
      (Layer.rename finSumFinEquiv.toEmbedding)
    have h := TerminalMiddleBank.encode_parallel_offset finSumFinEquiv.toEmbedding rfl
      (fun _ => rfl) (fun _ => rfl) original ([] : Program (Fin (extraWidth n)))
    rw [← h]
    have eq : z = pre := by
      simp only [z,pre,original,Manuscript.Pair.parallel_nil_eq,Manuscript.Pair.map_rename_rename]
      rfl
    exact congrArg (fun q => Input.ofList (encode q).bits) eq
  have readPre : read ((padded m u).output t).toList = some ⟨width n s,pre⟩ := by
    rw [prep,Input.toList_ofList,read_encode_bits]
  have readInv := InversePaddedNative.emit_read _ _ _ pre prep (wide 0)
  rw [numbered_eq]
  exact serialGen_read _ _ _ _ _ _ (serialGen_read _ _ _ _ _ _ readPre mid) readInv

/-- The actual emitted circuit computes the fresh binary result and
restores the flags, probe work, and decoder copies. The only preparation
requirement is the actual one-hot flag stream on the same input tape. -/
theorem emit_fresh (m : Transducer) (u : Query) (t : Input) {n s : ℕ}
    (p : Program (Source n s))
    (ok : m.output t = Input.ofList (encode (p.map (Layer.rename (sourceChart n s).toEmbedding))).bits)
    (size : u.eval t 0 = n) (η : (Fin n → Bool) → Ket (Fin s))
    (pExact : ∀ x : Fin n → Bool,
      run p (cleanInput (basis (Sum.elim x (fun _ : Flags n => false)))) = readyFlag x (η x)) :
    let q := numberedProgram p
    let e := (initChart n s).trans (chart n s)
    read ((emit m u).output t).toList = some ⟨_,q⟩ ∧ depth q = 5*depth p+5 ∧
    width n s ≤ s+(n+3)^2 ∧
    ∀ x : Fin n → Bool,
      run q (relabel e (cleanInput (basis (Sum.elim x (fun _ : Digits n => false))))) =
        relabel e (cleanInput (basis (Sum.elim x (fun j : Digits n => (weight x).testBit j.val)))) := by
  refine ⟨emit_read m u t p ok size,numberedProgram_depth p,frame_width n s,fun x => ?_⟩
  rw [numberedProgram_exact p η pExact]
  congr 2
  classical
  let v : Logical n → Bool := Sum.elim x (fun _ => false)
  let f : Logical n → Bool := Sum.elim x (fun j => (weight x).testBit j.val)
  have vf : countMove v = f := by
    funext j
    rcases j with j|j
    · rfl
    · change xor false ((weight (v ∘ Sum.inl)).testBit j.val) = (weight x).testBit j.val
      rw [show v ∘ Sum.inl = x from rfl,Bool.false_xor]
  have inv : Function.Involutive (countMove (u := n)) := by
    intro w
    funext j
    rcases j with j|j <;> simp [countMove,Function.comp_def]
  funext y
  have test : countMove y = v ↔ y = f := by
    rw [← vf]
    exact ⟨fun h => by rw [← h,inv],fun h => by rw [h,inv]⟩
  change basis v (countMove y) = basis f y
  simp [basis,test]

open ShorManySumRadixFlagSupport (Supported markWord markWord_prefix markWord_target dataWire)
open ShorManySumRadixFlagReadout (embedPrefix targetWire)
abbrev FlagPrefix (u : ℕ) : ℕ := ShorManySumRadixFlagPrefix.width u
abbrev ProbeWork (u : ℕ) := FlagPrefix u-u

theorem prefix_has_data (u : ℕ) : u ≤ FlagPrefix u := by
  change u ≤ u+(u+1)*ShorManySumRadixFlagScatter.probes u + _ + _
  omega

def prefixChart (u : ℕ) : Fin u ⊕ Fin (ProbeWork u) ≃ Fin (FlagPrefix u) :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (prefix_has_data u)))

/-- The placed readout's flag bank follows the whole probe frame. This
chart brings those flag indices back next to the preserved input. -/
def flagChart (u : ℕ) : Source u (ProbeWork u) ≃ ShorManySumRadixFlagReadout.Frame u :=
  let move : (Fin u ⊕ Flags u) ⊕ Fin (ProbeWork u) ≃
      (Fin u ⊕ Fin (ProbeWork u)) ⊕ Flags u :=
    (Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
      (Equiv.sumAssoc _ _ _).symm)
  move.trans ((Equiv.sumCongr (prefixChart u) (Equiv.refl _)).trans finSumFinEquiv)

private theorem data_port (u : ℕ) (j : Fin u) :
    flagChart u (.inl (.inl j)) = dataWire u j := by
  apply Fin.ext
  rfl

private theorem flag_port (u : ℕ) (j : Flags u) :
    flagChart u (.inl (.inr j)) = targetWire u j := rfl

private theorem private_port (u : ℕ) (j : Fin (ProbeWork u)) :
    flagChart u (.inr j) = embedPrefix u (prefixChart u (.inr j)) := rfl

noncomputable def beforeFlag {u : ℕ} (x : Fin u → Bool) (η : Ket (Fin (ProbeWork u))) :
    Ket (ShorManySumRadixFlagReadout.Frame u) :=
  relabel (flagChart u) (tensor (basis (Sum.elim x (fun _ : Flags u => false))) η)

theorem marked_readyFlag {u : ℕ} (x : Fin u → Bool) (η : Ket (Fin (ProbeWork u))) :
    beforeFlag x η ∘ markWord = relabel (flagChart u) (readyFlag x η) := by
  funext v
  classical
  let m := markWord v
  let e := flagChart u
  let a := v ∘ dataWire u
  have dataEq : m ∘ e ∘ Sum.inl ∘ Sum.inl = a := by
    funext j
    change markWord v (e (.inl (.inl j))) = _
    rw [show e (.inl (.inl j)) = dataWire u j from data_port u j]
    exact markWord_prefix u v _
  have inputEq : v ∘ e ∘ Sum.inl ∘ Sum.inl = a := by
    funext j
    exact congrArg v (data_port u j)
  have ws : m ∘ e ∘ Sum.inr = v ∘ e ∘ Sum.inr := by
    funext j
    change markWord v (e (.inr j)) = v (e (.inr j))
    rw [show e (.inr j) = _ from private_port u j,markWord_prefix]
  have decoded (j : Flags u) :
      m (e (.inl (.inr j))) = xor (v (e (.inl (.inr j)))) (decide (weight a = j.val)) := by
    rw [show e (.inl (.inr j)) = targetWire u j from flag_port u j]
    exact markWord_target u v j
  have f : (m ∘ e ∘ Sum.inl = Sum.elim x (fun _ : Flags u => false)) ↔
      (v ∘ e ∘ Sum.inl = Sum.elim x (oneHot (tally x))) := by
    constructor
    · intro h
      have ax : a = x := dataEq.symm.trans (funext fun j => congrFun h (.inl j))
      funext j
      rcases j with j|j
      · exact (congrFun inputEq j).trans (congrFun ax j)
      · have val := congrFun h (.inr j)
        change m (e (.inl (.inr j))) = false at val
        rw [decoded,ax] at val
        have bit : (decide (weight x = j.val)) = oneHot (tally x) j := by
          simp [oneHot,tally,Fin.ext_iff,eq_comm]
        change v (e (.inl (.inr j))) = oneHot (tally x) j
        rw [← bit]
        cases h1 : v (e (.inl (.inr j))) <;> cases h2 : decide (weight x = j.val) <;> simp_all
    · intro h
      have ax : a = x := inputEq.symm.trans (funext fun j => congrFun h (.inl j))
      funext j
      rcases j with j|j
      · exact (congrFun dataEq j).trans (congrFun ax j)
      · have val := congrFun h (.inr j)
        change v (e (.inl (.inr j))) = oneHot (tally x) j at val
        change m (e (.inl (.inr j))) = false
        rw [decoded,ax,val,show (decide (weight x = j.val)) = oneHot (tally x) j by
          simp [oneHot,tally,Fin.ext_iff,eq_comm],Bool.xor_self]
  simp only [beforeFlag,readyFlag,Function.comp_apply,relabel,tensor,basis,Function.comp_assoc]
  have H₀ : (markWord v ∘ flagChart u ∘ Sum.inl = Sum.elim x (fun _ : Flags u => false)) ↔
      (v ∘ flagChart u ∘ Sum.inl = Sum.elim x (oneHot (tally x))) := f
  have H₁ : markWord v ∘ flagChart u ∘ Sum.inr = v ∘ flagChart u ∘ Sum.inr := ws
  simp only [H₀,H₁]
  by_cases same : v ∘ flagChart u ∘ Sum.inl = Sum.elim x (oneHot (tally x)) <;> simp [same]

/-- The actual source-emitted marked readout produces the deterministic
one-hot flags for each basis input as soon as the preceding signed probes
have the checked support. The probe ket may depend on the input. -/
theorem source_readout_ready (subtotal : Bool) (src : ShorUniform.Source)
    (x : Fin (ShorManySumRadixCountDecode.arity (ShorManySumRadixScatter.rows subtotal src)) → Bool)
    (η : Ket (Fin (ProbeWork (ShorManySumRadixCountDecode.arity (ShorManySumRadixScatter.rows subtotal src)))))
    (h : Supported (beforeFlag x η)) :
    let u := ShorManySumRadixCountDecode.arity (ShorManySumRadixScatter.rows subtotal src)
    let e := ShorCountingReadoutBankChart.bankChart u
    run (ShorCountingReadoutBankChart.numberedProgram u) (relabel e (cleanInput (beforeFlag x η))) =
      relabel e (cleanInput (relabel (flagChart u) (readyFlag x η))) := by
  dsimp only
  rw [ShorManySumRadixFlagReadoutSource.emitSourceBank_exact subtotal src _ h,marked_readyFlag]

end DepthReduction.Uniform.ShorOneHotFreshCount

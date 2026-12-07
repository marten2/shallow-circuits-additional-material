module

public import DepthReduction.Uniform.ShorCountPrepColumnCleanWrite
public import DepthReduction.Uniform.InversePaddedNativeEmit
public import DepthReduction.Uniform.SerializedCircuitSerial
public import DepthReduction.Uniform.ShorFrameSerial

/-! # Number and emit the clean count copy/uncompute sandwich -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountPrepColumn

open Circuit CircuitCode
open ShorIntervalSource (idleFrame idleFrame_output parallelFrame parallelFrame_output)
open ShorFrameSerial (emitScatter emitScatter_output)
open ShorParityEmit (serialGen)
open SerializedCircuitSerial (serialGen_read)
open TerminalSeedSerialize
open Manuscript.Pair (parallel_nil_eq map_rename_rename)

noncomputable section

def flatProducer (n o s : ℕ) : ((Fin n ⊕ Fin o) ⊕ Fin s) ≃ Fin (n+o+s) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv

def flatCountFrame (n o s : ℕ) : CountFrame (Fin n) (Fin o) (Fin s) ≃ Fin (n+o+s+o) :=
  (Equiv.sumCongr (flatProducer n o s) (Equiv.refl _)).trans finSumFinEquiv

def preparedFlat {n o s : ℕ} (p : Program ((Fin n ⊕ Fin o) ⊕ Fin s)) :
    Program (Fin (n+o+s+o)) :=
  (parallel (p.map (Layer.rename (flatProducer n o s).toEmbedding)) ([] : Program (Fin o))).map
    (Layer.rename finSumFinEquiv.toEmbedding)

private theorem preparedFlat_eq {n o s : ℕ} (p : Program ((Fin n ⊕ Fin o) ⊕ Fin s)) :
    preparedFlat p =
      (parallel p ([] : Program (Fin o))).map (Layer.rename (flatCountFrame n o s).toEmbedding) := by
  simp only [preparedFlat,parallel_nil_eq,map_rename_rename]
  rfl

def flatOrigin (n o s : ℕ) (j : Fin o) : Option (Fin (n+o+s)) :=
  some (flatProducer n o s (.inl (.inr j)))

theorem flatOrigin_val (n o s : ℕ) (j : Fin o) :
    (flatOrigin n o s j).elim 0 (fun i => i.val+1) = n+j.val+1 := rfl

def copyFlat (n o s : ℕ) : Program (Fin (n+o+s+o)) :=
  [(TerminalSource.generatedLayer (flatOrigin n o s)).rename finSumFinEquiv.toEmbedding]

def sandwichFlat {n o s : ℕ} (p : Program ((Fin n ⊕ Fin o) ⊕ Fin s)) :
    Program (Fin (n+o+s+o)) :=
  preparedFlat p ++ copyFlat n o s ++ InversePaddedNative.program (preparedFlat p)

private def a (op : Arith) := Query.arithAt op
private def one := smallQuery 1
private def copyField (data : Query) : Query :=
  a .add (a .add data (positionQuery 2)) one
private def prepareEmit (m : Transducer) (out : Query) : Transducer :=
  parallelFrame m (idleFrame out)

/-- The input compiler produces the fresh-result schedule. The remaining
clocks are a source-derived scatter and a streaming exact inverse. -/
@[no_expose] def emitCountSandwich (m : Transducer) (data out producerWidth : Query) : Transducer :=
  let forward := prepareEmit m out
  let copy := emitScatter producerWidth out (copyField data)
  serialGen (serialGen forward copy)
    (InversePaddedNative.emit forward (a .add producerWidth out))

theorem emitCountSandwich_workspace (m : Transducer) (data out producerWidth : Query) :
    ∃ C, ∀ n, (emitCountSandwich m data out producerWidth).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitCountSandwich m data out producerWidth).workspaceBits_le⟩

theorem sandwichFlat_depth {n o s : ℕ} (p : Program ((Fin n ⊕ Fin o) ⊕ Fin s)) :
    depth (sandwichFlat p) = 5*depth p+1 := by
  have prepared : depth (preparedFlat p) = depth p := by
    rw [preparedFlat_eq]
    change (List.map _ _).length = _
    rw [List.length_map]
    change depth (parallel p ([] : Program (Fin o))) = _
    rw [parallel_depth,show depth ([] : Program (Fin o)) = 0 from rfl,max_zero]
  have copy : depth (copyFlat n o s) = 1 := rfl
  change depth (preparedFlat p ++ copyFlat n o s ++ InversePaddedNative.program (preparedFlat p)) = _
  have app (l r : Program (Fin (n+o+s+o))) : depth (l++r) = depth l + depth r := List.length_append
  simp only [app,InversePaddedNative.program_depth,copy,prepared]
  omega

private theorem prepareEmit_output (m : Transducer) (out : Query) (t : Input)
    {n o s : ℕ} (p : Program ((Fin n ⊕ Fin o) ⊕ Fin s))
    (ok : m.output t = Input.ofList (encode (p.map (Layer.rename (flatProducer n o s).toEmbedding))).bits)
    (outputs : out.eval t 0 = o) :
    (prepareEmit m out).output t = Input.ofList (encode (preparedFlat p)).bits := by
  have idle : (idleFrame out).output t = Input.ofList (encode ([] : Program (Fin o))).bits := by
    rw [idleFrame_output,outputs]
    rfl
  rw [prepareEmit,parallelFrame_output _ _ _ _ _ ok idle,preparedFlat]
  have h := TerminalMiddleBank.encode_parallel_offset finSumFinEquiv.toEmbedding rfl
    (fun _ => rfl) (fun _ => rfl) (p.map (Layer.rename (flatProducer n o s).toEmbedding))
    ([] : Program (Fin o))
  exact congrArg (Input.ofList ∘ CircuitCode.bits) h.symm

theorem emitCountSandwich_read (m : Transducer) (data out producerWidth : Query) (t : Input)
    {n o s : ℕ} (p : Program ((Fin n ⊕ Fin o) ⊕ Fin s))
    (ok : m.output t = Input.ofList (encode (p.map (Layer.rename (flatProducer n o s).toEmbedding))).bits)
    (outputs : out.eval t 0 = o) (wide : producerWidth.eval t 0 = n+o+s)
    (fits : o ≤ (t.length+2)^2)
    (inputs : ∀ i, data.eval t i = n) :
    read ((emitCountSandwich m data out producerWidth).output t).toList =
      some ⟨_,sandwichFlat p⟩ := by
  have fwd := prepareEmit_output m out t p ok outputs
  have outW : (a .add producerWidth out).eval t 0 = n+o+s+o := by
    simp only [a,Query.eval,Arith.eval,wide,outputs]
  have backward := InversePaddedNative.emit_read _ _ _ (preparedFlat p) fwd outW
  have fw : read ((prepareEmit m out).output t).toList = some ⟨_,preparedFlat p⟩ := by
    rw [fwd,Input.toList_ofList,read_encode_bits]
  have cp := emitScatter_output producerWidth out (copyField data) t (flatOrigin n o s) wide outputs
    (fun j => by
      rw [flatOrigin_val]
      change (data.eval t j.val+(positionQuery 2).eval t j.val)+one.eval t j.val = _
      rw [inputs,positionQuery_eval _ _ _ (j.isLt.trans_le fits),show one.eval t j.val = 1 from smallQuery_eval ..])
  have scatter : read ((emitScatter producerWidth out (copyField data)).output t).toList =
      some ⟨_,copyFlat n o s⟩ := by rw [cp,Input.toList_ofList,read_encode_bits]; rfl
  exact serialGen_read _ _ _ _ _ _ (serialGen_read _ _ _ _ _ _ fw scatter) backward

private def bAt (b : Query) : Query := .reindex b (smallQuery 0)
private def radixAt (b : Query) : Query := .reindex ShorCountPrepRadix.twoPowAt (bAt b)
private def copiesAt (b : Query) : Query :=
  a .mul (a .add (radixAt b) one) (a .sub (radixAt b) one)
private def outputAt (b : Query) : Query := a .mul (smallQuery 2) (bAt b)
private def countWidthAt (b scratch : Query) : Query :=
  a .add (a .add (copiesAt b) (outputAt b)) scratch

/-- The wrapper derives actual radix-column data and output widths from
the source radix query. The fresh count emitter supplies its scratch
width query and its gate stream on the same input tape. -/
@[no_expose] def emitRadixCountSandwich (m : Transducer) (b scratch : Query) : Transducer :=
  emitCountSandwich m (copiesAt b) (outputAt b) (countWidthAt b scratch)

theorem emitRadixCountSandwich_read (m : Transducer) (radix scratch : Query) (t : Input)
    {b s : ℕ} (p : Program ((Copies b ⊕ Out b) ⊕ Fin s))
    (shape : radix.eval t 0 = b) (fit : 2^b ≤ t.length+2)
    (work : scratch.eval t 0 = s)
    (ok : m.output t = Input.ofList (encode (p.map
      (Layer.rename (flatProducer (ShorCountPrepRadix.work b) (2*b) s).toEmbedding))).bits) :
    read ((emitRadixCountSandwich m radix scratch).output t).toList = some ⟨_,sandwichFlat p⟩ := by
  have bNum (i : ℕ) : (bAt radix).eval t i = b := by
    change radix.eval t ((smallQuery 0).eval t i) = b
    rw [smallQuery_eval,shape]
  have BNum (i : ℕ) : (radixAt radix).eval t i = 2^b := by
    change ShorCountPrepRadix.twoPowAt.eval t ((bAt radix).eval t i) = 2^b
    rw [bNum,ShorCountPrepRadix.twoPowAt_eval _ _ fit]
  have inputs (i : ℕ) : (copiesAt radix).eval t i = ShorCountPrepRadix.work b := by
    simp only [copiesAt,a,Query.eval,Arith.eval,BNum,one,smallQuery_eval]
    rfl
  have outputs : (outputAt radix).eval t 0 = 2*b := by
    simp only [outputAt,a,Query.eval,Arith.eval,smallQuery_eval,bNum]
  have width : (countWidthAt radix scratch).eval t 0 = ShorCountPrepRadix.work b+2*b+s := by
    simp only [countWidthAt,a,Query.eval,Arith.eval,inputs,outputs,work]
  have inputSmall : b ≤ t.length+2 := (Nat.lt_two_pow_self (n := b)).le.trans fit
  have outputFit : 2*b ≤ (t.length+2)^2 := by
    calc
      _ ≤ 2*(t.length+2) := Nat.mul_le_mul_left _ inputSmall
      _ ≤ _ := by nlinarith
  exact emitCountSandwich_read _ _ _ _ _ p ok outputs width outputFit inputs

private theorem copyFlat_action (n o s : ℕ) (ψ : Ket (CountFrame (Fin n) (Fin o) (Fin s))) :
    run (copyFlat n o s) (relabel (flatCountFrame n o s) ψ) =
      relabel (flatCountFrame n o s) (run [Scatter.layer (countCopyOrigin (Fin n) (Fin o) (Fin s))] ψ) := by
  let e := Equiv.sumCongr (flatProducer n o s) (Equiv.refl (Fin o))
  let a : Fin (n+o+s) ⊕ Fin o ≃ Fin (n+o+s+o) := finSumFinEquiv
  let q := [TerminalSource.generatedLayer (flatOrigin n o s)]
  change run (q.map (Layer.rename a.toEmbedding)) (relabel a (relabel e ψ)) =
    relabel a (relabel e (run [Scatter.layer (countCopyOrigin (Fin n) (Fin o) (Fin s))] ψ))
  rw [rename_run,TerminalSource.generatedLayer_action]
  apply congrArg (relabel a)
  funext v
  simp only [run_singleton,Scatter.layer_act,relabel]
  apply congrArg ψ
  funext i
  rcases i with i|i
  · rfl
  · rfl

theorem sandwichFlat_action {n o s : ℕ}
    (p : Program ((Fin n ⊕ Fin o) ⊕ Fin s))
    (ψ : Ket (CountFrame (Fin n) (Fin o) (Fin s))) :
    run (sandwichFlat p) (relabel (flatCountFrame n o s) ψ) =
      relabel (flatCountFrame n o s) (run (countSandwich p) ψ) := by
  rw [sandwichFlat,run_append,run_append,preparedFlat_eq,rename_run,copyFlat_action,
    ← InversePaddedNative.program_rename,rename_run]
  simp only [countSandwich,run_append]

/-- The numbered circuit decoded by `emitCountSandwich_read` has the
phase-one dirty-target action under the typed initialized layout. -/
theorem sandwichFlat_clean {n o s : ℕ}
    (p : Program ((Fin n ⊕ Fin o) ⊕ Fin s)) (f : (Fin n → Bool) → Fin o → Bool)
    (z : (Fin n → Bool) → ℂ)
    (fresh : ∀ x, run p (NativeBank.basis (countWord (R := Fin s) x (fun _ => false))) =
      z x • NativeBank.basis (countWord x (f x))) (ψ : Ket (Fin n ⊕ Fin o)) :
    let e := (countChart (Fin n) (Fin o) (Fin s)).trans (flatCountFrame n o s)
    run (sandwichFlat p) (relabel e (cleanInput ψ)) =
      relabel e (cleanInput (ψ ∘ Exact.ThresholdLayer.writeMove f)) := by
  let e := countChart (Fin n) (Fin o) (Fin s)
  let a := flatCountFrame n o s
  change run (sandwichFlat p) (relabel a (relabel e (cleanInput ψ))) =
    relabel a (relabel e (cleanInput (ψ ∘ Exact.ThresholdLayer.writeMove f)))
  rw [sandwichFlat_action]
  apply congrArg (relabel a)
  have out := exactCountWrite_clean p f z fresh ψ
  have inv (φ : Ket ((Fin n ⊕ Fin o) ⊕ CountWork (Fin o) (Fin s))) :
      relabel e.symm (relabel e φ) = φ := by
    funext x
    simp [relabel,Function.comp_def]
  change run ((countSandwich p).map (Layer.rename e.symm.toEmbedding)) (cleanInput ψ) = _ at out
  rw [← inv (cleanInput ψ),rename_run] at out
  have result := congrArg (relabel e) out
  have cancel (φ : Ket (CountFrame (Fin n) (Fin o) (Fin s))) :
      relabel e (relabel e.symm φ) = φ := by
    funext x
    simp [relabel,Function.comp_def]
  simpa only [cancel] using result

/-- The actual emitted intermediate kernel writes the binary count into
dirty target wires in the common numbered layout. Its forward count
hypothesis concerns only fresh basis results, with arbitrary data phases. -/
theorem emitRadixCountSandwich_exact (m : Transducer) (radix scratch : Query) (t : Input)
    {b s : ℕ} (p : Program ((Copies b ⊕ Out b) ⊕ Fin s))
    (shape : radix.eval t 0 = b) (fit : 2^b ≤ t.length+2) (work : scratch.eval t 0 = s)
    (source : m.output t = Input.ofList (encode (p.map
      (Layer.rename (flatProducer (ShorCountPrepRadix.work b) (2*b) s).toEmbedding))).bits)
    (z : (Copies b → Bool) → ℂ)
    (fresh : ∀ x : Copies b → Bool,
      run p (NativeBank.basis (countWord (R := Fin s) x (fun _ => false))) =
      z x • NativeBank.basis (countWord x (fun i : Out b => (Exact.WeightProbe.weight x).testBit i.val))) :
    let q := sandwichFlat p
    let e := (countChart (Copies b) (Out b) (Fin s)).trans
      (flatCountFrame (ShorCountPrepRadix.work b) (2*b) s)
    read ((emitRadixCountSandwich m radix scratch).output t).toList = some ⟨_,q⟩ ∧
    depth q = 5*depth p+1 ∧
    ∀ ψ, run q (relabel e (cleanInput ψ)) = relabel e (cleanInput (writeWeight ψ)) :=
  ⟨emitRadixCountSandwich_read m radix scratch t p shape fit work source,sandwichFlat_depth p,
   fun ψ => sandwichFlat_clean p _ z fresh ψ⟩

end

end DepthReduction.Uniform.ShorCountPrepColumn

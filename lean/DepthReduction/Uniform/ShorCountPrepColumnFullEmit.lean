module

public import DepthReduction.Uniform.ShorCountPrepColumnCleanWriteEmit
public import DepthReduction.Uniform.SerializedCircuitRoute
public import DepthReduction.Uniform.TerminalMergeWidthEmit

/-! # Emit the complete numbered dirty-target radix column

Only the fresh-result counter is a library input. The original source
supplies all copy, output and idle ports, including the two enclosing
radix fanouts.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountPrepColumn

open Circuit CircuitCode ShorCountPrepRadix
open SerializedCircuitSerial ShorParityEmit TerminalSeedSerialize TerminalMergeReceiver SerializedCircuitRoute

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private def bin (a : Arith) := Query.arithAt a
private def zero := smallQuery 0
private def digits (radix : Query) : Query := .reindex radix zero
private def dataWidth (radix : Query) : Query :=
  bin .mul (bin .add (.reindex twoPowAt (digits radix)) (smallQuery 1)) (digits radix)

private def kernel (m : Transducer) (radix scratch : Query) : Transducer :=
  emitRadixCountSandwich m radix scratch

private def totalWidth (m : Transducer) (radix scratch : Query) : Query :=
  bin .add (declaredCircuitWidth (kernel m radix scratch)) (dataWidth radix)

private def fanWidth (radix : Query) : Query :=
  let r := (.reindex twoPowAt (digits radix) : Query)
  bin .add (dataWidth radix) (bin .mul (bin .add r (smallQuery 1)) (bin .sub r (smallQuery 1)))

private def fanPort (radix middle : Query) (port : Query) : Query :=
  chooseQuery (lessQuery port (fanWidth radix))
    (chooseQuery (lessQuery port (dataWidth radix)) (bin .add middle port) (bin .sub port (dataWidth radix)))
    zero

private def routedFan (m : Transducer) (radix scratch : Query) : Transducer :=
  routeCircuit (emitRadix radix) (totalWidth m radix scratch)
    (fanPort radix (declaredCircuitWidth (kernel m radix scratch)))

/-- Emit load, compute/copy/uncompute, and unload in one source layout. -/
@[no_expose] def emitRadixColumn (m : Transducer) (radix scratch : Query) : Transducer :=
  let f := routedFan m radix scratch
  let c := prefixCircuitEmitter (kernel m radix scratch) (totalWidth m radix scratch)
  serialGen (serialGen f c) f

abbrev innerWidth (b s : ℕ) := work b+2*b+s+2*b

def fullChart (b s : ℕ) :
    Wires b (CountWork (Out b) (Fin s)) ≃ Fin (innerWidth b s+inputs b) :=
  (placement b (CountWork (Out b) (Fin s))).symm.trans
    ((Equiv.sumComm _ _).trans ((Equiv.sumCongr
      ((countChart (Copies b) (Out b) (Fin s)).trans (flatCountFrame (work b) (2*b) s))
      (Equiv.refl _)).trans finSumFinEquiv))

def fanEmbedding (b s : ℕ) : Fin (width b) ↪ Fin (innerWidth b s+inputs b) :=
  (finSumFinEquiv.symm : Fin (width b) ≃ Data b ⊕ Copies b).toEmbedding.trans
    (Function.Embedding.inl.trans (fullChart b s).toEmbedding)

private theorem full_in_data {b s : ℕ} (i : Data b) :
    ((fullChart b s) (.inl (.inl i))).val = innerWidth b s+i.val := rfl
private theorem full_in_copy {b s : ℕ} (i : Copies b) :
    ((fullChart b s) (.inl (.inr i))).val = i.val := rfl

private theorem fanEmbedding_val (b s : ℕ) (j : Fin (width b)) :
    (fanEmbedding b s j).val =
      if j.val < inputs b then innerWidth b s+j.val else j.val-inputs b := by
  let e : Data b ⊕ Copies b ≃ Fin (width b) := finSumFinEquiv
  have computed (x : Data b ⊕ Copies b) :
      (fullChart b s (.inl x)).val =
        if (e x).val < inputs b then innerWidth b s+(e x).val else (e x).val-inputs b := by
    rcases x with x|x
    · rw [full_in_data]
      change innerWidth b s+x.val = if x.val < inputs b then _ else _
      exact (ite_eq_left x.isLt).symm
    · rw [full_in_copy]
      change x.val = if inputs b+x.val < inputs b then innerWidth b s+(inputs b+x.val)
        else (inputs b+x.val)-inputs b
      rw [ite_eq_right (by omega),Nat.add_sub_cancel_left]
  change ((fullChart b s) (.inl (e.symm j))).val = _
  simpa only [e.apply_symm_apply] using computed (e.symm j)

private theorem dataWidth_eval (radix : Query) (t : Input) (b : ℕ)
    (shape : radix.eval t 0 = b) (fit : 2^b ≤ t.length+2) (i : ℕ) :
    (dataWidth radix).eval t i = inputs b := by
  have D (j : ℕ) : (digits radix).eval t j = b := by simp [digits,zero,Query.eval,shape,smallQuery_eval]
  change ((.reindex twoPowAt (digits radix) : Query).eval t i + 1)*(digits radix).eval t i = _
  rw [show (.reindex twoPowAt (digits radix) : Query).eval t i = 2^b by
    change twoPowAt.eval t ((digits radix).eval t i) = _
    rw [D,twoPowAt_eval _ _ fit],D]
  rfl

private theorem fan_same {b s : ℕ} :
    (fan b (CountWork (Out b) (Fin s))).map (Layer.rename (fullChart b s).toEmbedding) =
      ([layer b] : Program (Fin (width b))).map (Layer.rename (fanEmbedding b s)) := by
  simp only [fan,Manuscript.Pair.parallel_nil_eq,layer,List.map_cons,List.map_nil]
  apply congrArg List.singleton
  let e : Data b ⊕ Copies b ≃ Fin (width b) := finSumFinEquiv
  let l := TerminalSource.generatedLayer (numberedSource b)
  change (l.rename Function.Embedding.inl).rename (fullChart b s).toEmbedding =
    (l.rename e.toEmbedding).rename (fanEmbedding b s)
  rw [Manuscript.Pair.layer_rename_rename,Manuscript.Pair.layer_rename_rename]
  apply congrArg (fun f => l.rename f)
  ext i
  change ((fullChart b s) (.inl i)).val = ((fullChart b s) (.inl (e.symm (e i)))).val
  rw [Equiv.symm_apply_apply]

private theorem middle_same {b s : ℕ}
    (p : Program ((Copies b ⊕ Out b) ⊕ Fin s)) (ξ : Ket (Fin (innerWidth b s+inputs b))) :
    run ((sandwichFlat p).map (Layer.rename (Fin.castLEEmb (Nat.le_add_right (innerWidth b s) (inputs b))))) ξ =
      run ((middle (exactCountWrite p)).map (Layer.rename (fullChart b s).toEmbedding)) ξ := by
  let c := countChart (Copies b) (Out b) (Fin s)
  let a := flatCountFrame (work b) (2*b) s
  let d : Data b ⊕ Fin (innerWidth b s) ≃ Fin (innerWidth b s+inputs b) :=
    (Equiv.sumComm _ _).trans finSumFinEquiv
  let good := (exactCountWrite p).map (Layer.rename (c.trans a).toEmbedding)
  have oldProg :
      (middle (exactCountWrite p)).map (Layer.rename (fullChart b s).toEmbedding) =
        (parallel ([] : Program (Data b)) good).map (Layer.rename d.toEmbedding) := by
    simp only [middle,Manuscript.Pair.nil_parallel_eq,Manuscript.Pair.map_rename_rename,good]
    apply congrArg (fun e => (exactCountWrite p).map (Layer.rename e))
    ext i
    change ((fullChart b s) (placement b (CountWork (Out b) (Fin s)) (.inr i))).val =
      (d (.inr (a (c i)))).val
    simp [fullChart,d,c,a]
  have newProg :
      (sandwichFlat p).map (Layer.rename (Fin.castLEEmb (Nat.le_add_right (innerWidth b s) (inputs b)))) =
        (parallel ([] : Program (Data b)) (sandwichFlat p)).map (Layer.rename d.toEmbedding) := by
    simp only [Manuscript.Pair.nil_parallel_eq,Manuscript.Pair.map_rename_rename]
    rfl
  have eq (χ : Ket (Fin (innerWidth b s))) : run (sandwichFlat p) χ = run good χ := by
    let ψ := relabel a.symm χ
    have round : relabel a ψ = χ := Manuscript.Kernels.relabel_relabel_symm a χ
    rw [← round,sandwichFlat_action]
    dsimp only [good]
    rw [exactCountWrite,Manuscript.Pair.map_rename_rename]
    have rel : c.symm.toEmbedding.trans (c.trans a).toEmbedding = a.toEmbedding := by ext i; simp
    rw [rel,rename_run]
  rw [newProg,oldProg,← Manuscript.Kernels.relabel_relabel_symm d ξ,rename_run,rename_run]
  apply congrArg (relabel d)
  let χ := relabel d.symm ξ
  funext v
  let x := v ∘ Sum.inl
  let y := v ∘ Sum.inr
  have glue : Sum.elim x y = v := by funext j; cases j <;> rfl
  rw [← glue]
  exact ((congrFun (Spectator.parallel_right_slice (sandwichFlat p) χ x) y).trans
    (congrFun (eq (Spectator.rightSlice χ x)) y)).trans
    (congrFun (Spectator.parallel_right_slice good χ x) y).symm

/-- The complete decoded radix column, with arbitrary old amplitudes
and phase-one cleanup, conditional on its actual fresh-result stream. -/
theorem emitRadixColumn_exact (m : Transducer) (radix scratch : Query) (t : Input)
    {b s : ℕ} (p : Program ((Copies b ⊕ Out b) ⊕ Fin s))
    (shape : radix.eval t 0 = b) (fit : 2^b ≤ t.length+2) (workSize : scratch.eval t 0 = s)
    (source : m.output t = Input.ofList (encode (p.map
      (Layer.rename (flatProducer (work b) (2*b) s).toEmbedding))).bits)
    (z : (Copies b → Bool) → ℂ)
    (fresh : ∀ x : Copies b → Bool,
      run p (NativeBank.basis (countWord (R := Fin s) x (fun _ => false))) =
      z x • NativeBank.basis (countWord x (fun i : Out b => (Exact.WeightProbe.weight x).testBit i.val))) :
    let e := fullChart b s
    let f := ([layer b] : Program (Fin (width b))).map (Layer.rename (fanEmbedding b s))
    let body := (sandwichFlat p).map (Layer.rename (Fin.castLEEmb (Nat.le_add_right (innerWidth b s) (inputs b))))
    let q := (f ++ body) ++ f
    read ((emitRadixColumn m radix scratch).output t).toList = some ⟨_,q⟩ ∧
    depth q = 5*depth p+3 ∧
    ∀ ψ, run q (relabel e (encoded false (relabel (logicalChart b) ψ))) =
      relabel e (encoded false (relabel (logicalChart b) (Exact.RadixColumn.result ψ))) := by
  let q := sandwichFlat p
  let k := kernel m radix scratch
  let w := totalWidth m radix scratch
  let front := ([layer b] : Program (Fin (width b))).map (Layer.rename (fanEmbedding b s))
  let body := q.map (Layer.rename (Fin.castLEEmb (Nat.le_add_right (innerWidth b s) (inputs b))))
  have readK : read (k.output t).toList = some ⟨innerWidth b s,q⟩ :=
    emitRadixCountSandwich_read m radix scratch t p shape fit workSize source
  have wK (i : ℕ) : (declaredCircuitWidth k).eval t i = innerWidth b s :=
    declaredCircuitWidth_eval k t q readK i
  have wAll : ∀ i, w.eval t i = innerWidth b s+inputs b := by
    intro i
    change (declaredCircuitWidth k).eval t i + (dataWidth radix).eval t i = _
    rw [wK,dataWidth_eval radix t b shape fit i]
  have wFan (i : ℕ) : (fanWidth radix).eval t i = width b := by
    have exp : (digits radix).eval t i = b := by simp [digits,zero,Query.eval,shape,smallQuery_eval]
    have r : (.reindex twoPowAt (digits radix) : Query).eval t i = 2^b := by
      change twoPowAt.eval t ((digits radix).eval t i) = _
      rw [exp,twoPowAt_eval _ _ fit]
    change (dataWidth radix).eval t i +
      (((.reindex twoPowAt (digits radix) : Query).eval t i+1)*
        ((.reindex twoPowAt (digits radix) : Query).eval t i-1)) = width b
    rw [dataWidth_eval radix t b shape fit i,r]
    rfl
  let place (j : ℕ) : ℕ := if j < width b then
    if j < inputs b then innerWidth b s+j else j-inputs b else 0
  have port (a : Query) (i : ℕ) : (fanPort radix (declaredCircuitWidth k) a).eval t i = place (a.eval t i) := by
    rw [fanPort,chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _),lessQuery_eval,wFan]
    by_cases valid : a.eval t i < width b
    · simp only [valid,decide_true,Bool.toNat_true,ite_true,place]
      rw [chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _),lessQuery_eval,
        dataWidth_eval radix t b shape fit i]
      by_cases sourceBit : a.eval t i < inputs b
      · simp only [sourceBit,decide_true,Bool.toNat_true,ite_true]
        change (declaredCircuitWidth k).eval t i + a.eval t i = _
        rw [wK]
      · simp only [sourceBit,decide_false,Bool.toNat_false,zero_ne_one,ite_false]
        change a.eval t i - (dataWidth radix).eval t i = _
        rw [dataWidth_eval radix t b shape fit i]
    · simp [valid,zero,smallQuery_eval,place]
  have agree (j : Fin (width b)) : place j.val = (fanEmbedding b s j).val := by
    rw [fanEmbedding_val,show place j.val = _ from ite_eq_left j.isLt]
  have bound (j : ℕ) (_ : j < (layerCode b).bits.length) : place j ≤ innerWidth b s+inputs b := by
    by_cases legal : j < width b
    · rw [agree ⟨j,legal⟩]
      exact (fanEmbedding b s ⟨j,legal⟩).isLt.le
    · simp [place,legal]
  have decodedFan : read ((routedFan m radix scratch).output t).toList = some ⟨_,front⟩ :=
    routeCircuit_read _ _ _ t (layerCode b) _ place [layer b] (fanEmbedding b s)
      (emitRadix_output radix t b shape fit) wAll port bound agree (layerCode_decode b)
  have decodedMid := prefixCircuitEmitter_read k w t q (Nat.le_add_right (innerWidth b s) (inputs b)) readK (wAll 0)
  have scalar := radix_exact_from_fresh_count p z fresh
  refine ⟨serialGen_read _ _ _ _ _ _ (serialGen_read _ _ _ _ _ _ decodedFan decodedMid) decodedFan,
    ?_,fun ψ => ?_⟩
  · change ((front++body)++front).length = _
    have dep : q.length = 5*depth p+1 := sandwichFlat_depth p
    simp only [List.length_append,front,List.length_map,List.length_cons,List.length_nil,body,dep]
    omega
  · have act := congrArg (relabel (fullChart b s)) (scalar.2 ψ)
    rw [← rename_run,program,List.map_append,List.map_append,fan_same] at act
    change run ((front ++ body) ++ front) _ = _
    rw [run_append,run_append,middle_same p]
    rwa [run_append,run_append] at act

private def freshRadixScratch (m : Transducer) (radix : Query) : Query :=
  let r := (.reindex twoPowAt (digits radix) : Query)
  let copies := bin .mul (bin .add r (smallQuery 1)) (bin .sub r (smallQuery 1))
  let result := bin .mul (smallQuery 2) (digits radix)
  bin .sub (declaredCircuitWidth m) (bin .add copies result)

/-- The fresh-result stream's own unary header supplies the private
width. No separate scratch count is read from the source. -/
@[no_expose] def emitRadixColumnFromCount (m : Transducer) (radix : Query) : Transducer :=
  emitRadixColumn m radix (freshRadixScratch m radix)

theorem emitRadixColumnFromCount_exact (m : Transducer) (radix : Query) (t : Input)
    {b s : ℕ} (p : Program ((Copies b ⊕ Out b) ⊕ Fin s))
    (shape : radix.eval t 0 = b) (fit : 2^b ≤ t.length+2)
    (source : m.output t = Input.ofList (encode (p.map
      (Layer.rename (flatProducer (work b) (2*b) s).toEmbedding))).bits)
    (z : (Copies b → Bool) → ℂ)
    (fresh : ∀ x : Copies b → Bool,
      run p (NativeBank.basis (countWord (R := Fin s) x (fun _ => false))) =
      z x • NativeBank.basis (countWord x (fun i : Out b => (Exact.WeightProbe.weight x).testBit i.val))) :
    let e := fullChart b s
    let f := ([layer b] : Program (Fin (width b))).map (Layer.rename (fanEmbedding b s))
    let body := (sandwichFlat p).map (Layer.rename (Fin.castLEEmb (Nat.le_add_right (innerWidth b s) (inputs b))))
    let q := (f ++ body) ++ f
    read ((emitRadixColumnFromCount m radix).output t).toList = some ⟨_,q⟩ ∧
    depth q = 5*depth p+3 ∧
    ∀ ψ, run q (relabel e (encoded false (relabel (logicalChart b) ψ))) =
      relabel e (encoded false (relabel (logicalChart b) (Exact.RadixColumn.result ψ))) := by
  let producer := p.map (Layer.rename (flatProducer (work b) (2*b) s).toEmbedding)
  have readP : read (m.output t).toList = some ⟨work b+2*b+s,producer⟩ := by
    rw [source,Input.toList_ofList,read_encode_bits]
  have result : (digits radix).eval t 0 = b := by simp [digits,zero,Query.eval,shape,smallQuery_eval]
  let r := (.reindex twoPowAt (digits radix) : Query)
  have power : r.eval t 0 = 2^b := by
    change twoPowAt.eval t ((digits radix).eval t 0) = _
    rw [result,twoPowAt_eval _ _ fit]
  have scratch : (freshRadixScratch m radix).eval t 0 = s := by
    simp only [freshRadixScratch,bin,Query.eval,Arith.eval,smallQuery_eval]
    change (declaredCircuitWidth m).eval t 0 -
      ((r.eval t 0+1)*(r.eval t 0-1)+2*(digits radix).eval t 0) = s
    rw [declaredCircuitWidth_eval m t producer readP 0,power,result]
    change work b+2*b+s-(work b+2*b) = s
    omega
  exact emitRadixColumn_exact m radix (freshRadixScratch m radix) t p shape fit scratch source z fresh

theorem emitRadixColumnFromCount_workspace (m : Transducer) (radix : Query) :
    ∃ C, ∀ n, (emitRadixColumnFromCount m radix).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitRadixColumnFromCount m radix).workspaceBits_le⟩

end

end DepthReduction.Uniform.ShorCountPrepColumn

module

public import DepthReduction.Uniform.ShorFrameSerial
public import DepthReduction.Uniform.ShorCountingSeedEmit
public import DepthReduction.Uniform.ShorCountPrepRadixEmit
public import DepthReduction.Uniform.TerminalMergeWidthEmit
public import DepthReduction.Exact.WeightFlagBank

/-! # Emit the source-dependent data broadcast for the full weight test

This is the outer fanout to every weight predicate, separate from the
inner translation controls. The prepared probe and coset registers and
all translation workspace are spectators of both copies of this clock.
The layout reserves probe registers by their real, growing sizes. -/

@[expose] public section

namespace DepthReduction.Uniform.ShorWeightFlagInputEmit

open Circuit CircuitCode Exact.WeightProbe Exact.WeightFlagBank
open TerminalSeedSerialize TerminalSource TerminalMergeReceiver
open ShorFrameSerial (emitScatter emitScatter_output)
open ShorWideCorrectionTape (blankLength)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

abbrev copies (u : ℕ) := (u+1)*u
abbrev copyPrefix (u : ℕ) := u+copies u
abbrev copyChart (u : ℕ) : (Tests u × Fin u) ≃ Fin (copies u) := finProdFinEquiv

def resourceWidth (u : ℕ) : ℕ := ∑ k : Probes u, (u+1)*(k.val+1)
def sideWidth (u s : ℕ) : ℕ := (Nat.clog 2 (u+1)+1)+(resourceWidth u+s)
abbrev tailWidth (u s : ℕ) := (u+1)*sideWidth u s
abbrev width (u s : ℕ) := copyPrefix u+tailWidth u s

/-- Within each test, number live coset coordinates by probe, row, bit,
using the growing width of each probe word. -/
def resourcesChart (u : ℕ) : Resources u ≃ Fin (resourceWidth u) :=
  (Equiv.sigmaCongrRight fun _ => finProdFinEquiv).trans finSigmaFinEquiv

theorem resourcesChart_val (u : ℕ) (k : Probes u) (row : Fin (u+1)) (bit : Fin (k.val+1)) :
    (resourcesChart u ⟨k,row,bit⟩).val =
      (∑ j : Fin k.val,(u+1)*(j.val+1))+((k.val+1)*row.val+bit.val) := by
  let size := fun j : Probes u => (u+1)*(j.val+1)
  change (finSigmaFinEquiv (n := size) ⟨k,finProdFinEquiv (row,bit)⟩).val = _
  rw [finSigmaFinEquiv_apply]
  congr 1
  change bit.val+(k.val+1)*row.val = _
  omega

def siteWork (u s : ℕ) : Work u := fun _ => ⟨Fin s,inferInstance,inferInstance⟩
private abbrev Side (u s : ℕ) := Readout u ⊕ (Resources u ⊕ Fin s)

private def sideChart (u s : ℕ) : Side u s ≃ Fin (sideWidth u s) :=
  (Equiv.sumCongr
    ((Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv)
    ((Equiv.sumCongr (resourcesChart u) (Equiv.refl _)).trans finSumFinEquiv)).trans finSumFinEquiv

private def memberSplit (u s : ℕ) (j : Tests u) : Member (siteWork u s) j ≃ Fin u ⊕ Side u s where
  toFun
    | .inl (.inr (.inl i)) => .inl i
    | .inl (.inr (.inr i)) => .inr (.inr (.inl i))
    | .inl (.inl i) => .inr (.inl i)
    | .inr i => .inr (.inr (.inr i))
  invFun
    | .inl i => .inl (.inr (.inl i))
    | .inr (.inl i) => .inl (.inl i)
    | .inr (.inr (.inl i)) => .inl (.inr (.inr i))
    | .inr (.inr (.inr i)) => .inr i
  left_inv := by rintro ((i|(i|i))|i) <;> rfl
  right_inv := by rintro (i|(i|(i|i))) <;> rfl

private def bankSplit (u s : ℕ) : Bank (siteWork u s) ≃ Fin (copies u) ⊕ Fin (tailWidth u s) :=
  (Equiv.sigmaCongrRight (memberSplit u s)).trans ((Equiv.sigmaSumDistrib _ _).trans
    (Equiv.sumCongr
      ((Equiv.sigmaEquivProd _ _).trans (copyChart u))
      ((Equiv.sigmaEquivProd _ _).trans ((Equiv.prodCongr (Equiv.refl _) (sideChart u s)).trans
        finProdFinEquiv))))

@[no_expose] def groupChart (u s : ℕ) :
    Physical (siteWork u s) ≃ (Fin u ⊕ Fin (copies u)) ⊕ Fin (tailWidth u s) :=
  (Equiv.sumCongr (Equiv.refl _) (bankSplit u s)).trans (Equiv.sumAssoc _ _ _).symm

private def numberedGroup (u tail : ℕ) :
    ((Fin u ⊕ Fin (copies u)) ⊕ Fin tail) ≃ Fin (copyPrefix u+tail) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv

@[no_expose] def layout (u s : ℕ) : Physical (siteWork u s) ≃ Fin (width u s) :=
  (groupChart u s).trans (numberedGroup u (tailWidth u s))

theorem layout_data_val (u s : ℕ) (i : Fin u) :
    (layout u s (.inl i)).val = i.val := by
  change i.val = i.val
  exact Eq.refl _

theorem layout_copy_val (u s : ℕ) (j : Tests u) (i : Fin u) :
    (layout u s (.inr ⟨j,.inl (.inr (.inl i))⟩)).val = u+j.val*u+i.val := by
  change u+(i.val+u*j.val) = _
  ring

theorem layout_probe_val (u s : ℕ) (j : Tests u) (k : Probes u) :
    (layout u s (.inr ⟨j,.inl (.inl (.inl k))⟩)).val =
      copyPrefix u+j.val*sideWidth u s+k.val := by
  change copyPrefix u+(k.val+sideWidth u s*j.val) = _
  ring

theorem layout_flag_val (u s : ℕ) (j : Tests u) :
    (layout u s (.inr ⟨j,.inl (.inl (.inr ()))⟩)).val =
      copyPrefix u+j.val*sideWidth u s+Nat.clog 2 (u+1) := by
  change copyPrefix u+((Nat.clog 2 (u+1)+0)+sideWidth u s*j.val) = _
  ring

theorem layout_resource_val (u s : ℕ) (j : Tests u) (v : Resources u) :
    (layout u s (.inr ⟨j,.inl (.inr (.inr v))⟩)).val =
      copyPrefix u+j.val*sideWidth u s+(Nat.clog 2 (u+1)+1)+(resourcesChart u v).val := by
  change copyPrefix u+((Nat.clog 2 (u+1)+1+(resourcesChart u v).val)+sideWidth u s*j.val) = _
  ring

theorem layout_work_val (u s : ℕ) (j : Tests u) (i : Fin s) :
    (layout u s (.inr ⟨j,.inr i⟩)).val =
      copyPrefix u+j.val*sideWidth u s+(Nat.clog 2 (u+1)+1)+resourceWidth u+i.val := by
  change copyPrefix u+((Nat.clog 2 (u+1)+1+(resourceWidth u+i.val))+sideWidth u s*j.val) = _
  ring

def origin (u : ℕ) (i : Fin (copies u)) : Option (Fin u) := some ((copyChart u).symm i).2

theorem origin_val (u : ℕ) (i : Fin (copies u)) :
    ((origin u i).map Fin.val).getD 0 = i.val % u := rfl

def gateProgram (u : ℕ) : Program (Fin (copyPrefix u)) :=
  [(generatedLayer (origin u)).rename finSumFinEquiv.toEmbedding]

def numbered (u s : ℕ) : Program (Fin (width u s)) :=
  (gateProgram u).map (Layer.rename (Fin.castLEEmb (Nat.le_add_right (copyPrefix u) (tailWidth u s))))

theorem numbered_depth (u s : ℕ) : depth (numbered u s) = 1 := rfl

private theorem numbered_eq (u s : ℕ) :
    numbered u s =
      (parallel [generatedLayer (origin u)] ([] : Program (Fin (tailWidth u s)))).map
        (Layer.rename (numberedGroup u (tailWidth u s)).toEmbedding) := by
  simp only [numbered,gateProgram,Manuscript.Pair.parallel_nil_eq,List.map_cons,List.map_nil,
    Manuscript.Pair.layer_rename_rename]
  rfl

private def groupMove (u tail : ℕ) (v : (Fin u ⊕ Fin (copies u)) ⊕ Fin tail → Bool) :
    (Fin u ⊕ Fin (copies u)) ⊕ Fin tail → Bool :=
  Sum.elim (Scatter.copyWord (origin u) (v ∘ Sum.inl)) (v ∘ Sum.inr)

private theorem grouped_exact (u tail : ℕ) (ψ : Ket ((Fin u ⊕ Fin (copies u)) ⊕ Fin tail)) :
    run (parallel [generatedLayer (origin u)] ([] : Program (Fin tail))) ψ =
      ψ ∘ groupMove u tail := by
  funext v
  let x := v ∘ Sum.inl
  let y := v ∘ Sum.inr
  have split : Sum.elim x y = v := by funext j; cases j <;> rfl
  rw [← split]
  have sector := congrFun (Spectator.parallel_slice [generatedLayer (origin u)] ψ y) x
  change run (parallel [generatedLayer (origin u)] ([] : Program (Fin tail))) ψ
      (Sum.elim x y) = _ at sector
  rw [sector,generatedLayer_action,run_singleton,Scatter.layer_act]
  rfl

/-- Update just the per-test input coordinate. This is the original
weight-flag bank's reversible broadcast word. -/
def copyMove {u s : ℕ} (x : Physical (siteWork u s) → Bool) : Physical (siteWork u s) → Bool :=
  fun i => match i with
  | .inr ⟨_, .inl (.inr (.inl j))⟩ => xor (x i) (x (.inl j))
  | _ => x i

private theorem groupMove_layout {u s : ℕ}
    (v : (Fin u ⊕ Fin (copies u)) ⊕ Fin (tailWidth u s) → Bool) :
    groupMove u (tailWidth u s) v ∘ groupChart u s = copyMove (v ∘ groupChart u s) := by
  funext i
  rcases i with i| ⟨j,((p|(data|res))|aux)⟩
  · rfl
  · rfl
  · change xor (v (.inl (.inr (copyChart u (j,data)))))
      ((Option.map (fun k => v (.inl (.inl k))) (origin u (copyChart u (j,data)))).getD false) = _
    simp only [origin,Equiv.symm_apply_apply,Option.map_some,Option.getD_some]
    rfl
  · rfl
  · rfl

/-- Exact, phase-one scatter on arbitrary entangled kets, including
the signed-coset and private work coordinates. -/
theorem numbered_exact (u s : ℕ) (ψ : Ket (Physical (siteWork u s))) :
    run (numbered u s) (relabel (layout u s) ψ) = relabel (layout u s) (ψ ∘ copyMove) := by
  rw [numbered_eq]
  change run (_ : Program (Fin (width u s)))
      (relabel (numberedGroup u (tailWidth u s)) (relabel (groupChart u s) ψ)) = _
  rw [rename_run,grouped_exact]
  change _ = relabel (numberedGroup u (tailWidth u s)) (relabel (groupChart u s) (ψ ∘ copyMove))
  apply congrArg (relabel (numberedGroup u (tailWidth u s)))
  funext v
  change ψ (groupMove u (tailWidth u s) v ∘ groupChart u s) = ψ (copyMove (v ∘ groupChart u s))
  rw [groupMove_layout]

theorem numbered_twice (u s : ℕ) (ψ : Ket (Physical (siteWork u s))) :
    run (numbered u s ++ numbered u s) (relabel (layout u s) ψ) = relabel (layout u s) ψ := by
  rw [run_append,numbered_exact,numbered_exact]
  apply congrArg (relabel (layout u s))
  funext v
  change ψ (copyMove (copyMove v)) = ψ v
  apply congrArg ψ
  funext i
  rcases i with i| ⟨j,((p|(data|res))|aux)⟩
  · rfl
  · rfl
  · simp [copyMove]
  · rfl
  · rfl

private theorem two_mul_triangular (k : ℕ) :
    2*(∑ j : Fin k, (j.val+1)) = k*(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [Nat.mul_add,ih]
    ring

private theorem triangular (k : ℕ) : (∑ j : Fin k, (j.val+1)) = k*(k+1)/2 := by
  rw [← two_mul_triangular]
  exact (Nat.mul_div_cancel_left _ (by decide : 0 < 2)).symm

theorem resourceWidth_closed (u : ℕ) :
    resourceWidth u = (u+1)*(Nat.clog 2 (u+1)*(Nat.clog 2 (u+1)+1)/2) := by
  rw [resourceWidth,← Finset.mul_sum,triangular]

theorem width_le (u s : ℕ) : width u s ≤ (u+1)*(s+2*(u+2)^3) := by
  let k := Nat.clog 2 (u+1)
  have hk : k ≤ u+1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have res : resourceWidth u ≤ (u+2)^3 := by
    rw [resourceWidth_closed]
    change (u+1)*(k*(k+1)/2) ≤ _
    calc
      _ ≤ (u+1)*(k*(k+1)) := Nat.mul_le_mul_left _ (Nat.div_le_self ..)
      _ ≤ (u+2)*((u+2)*(u+2)) := Nat.mul_le_mul (Nat.le_succ _)
        (Nat.mul_le_mul (hk.trans (Nat.le_succ _)) (Nat.succ_le_succ hk))
      _ = _ := by ring
  have pfit : copyPrefix u ≤ (u+1)*(u+1) := by
    change u+(u+1)*u ≤ (u+1)*(u+1)
    nlinarith
  have sfit : sideWidth u s ≤ u+2+((u+2)^3+s) :=
    Nat.add_le_add (Nat.add_le_add_right hk 1) (Nat.add_le_add res le_rfl)
  calc
    _ ≤ (u+1)*(u+1)+(u+1)*(u+2+((u+2)^3+s)) :=
      Nat.add_le_add pfit (Nat.mul_le_mul_left _ sfit)
    _ = (u+1)*(s+(u+2)^3+(2*u+3)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)

private def bin := Query.arithAt
private def fixed (q : Query) : Query := .reindex q (smallQuery 0)
private def siteCount (q : Query) : Query := bin .add (fixed q) (smallQuery 1)
private def copyCount (q : Query) : Query := bin .mul (siteCount q) (fixed q)
private def probeCount (q : Query) : Query :=
  .pullback ShorCountingSeed.probeWidthQuery (fixed q) (blankLength (fixed q)).bitQuery
private def probeRows (q : Query) : Query :=
  bin .div (bin .mul (probeCount q) (bin .add (probeCount q) (smallQuery 1))) (smallQuery 2)
private def siteOther (q scratch : Query) : Query :=
  bin .add (bin .add (probeCount q) (smallQuery 1))
    (bin .add (bin .mul (siteCount q) (probeRows q)) (fixed scratch))
private def fullSize (q scratch : Query) : Query :=
  bin .add (bin .add (fixed q) (copyCount q)) (bin .mul (siteCount q) (siteOther q scratch))

private def field (q : Query) : Query :=
  bin .add (bin .mod (positionQuery (copyCount q).outputDegree) (fixed q)) (smallQuery 1)

private theorem fixed_eval (q : Query) (t : Input) (i : ℕ) :
    (fixed q).eval t i = q.eval t 0 := by simp [fixed,Query.eval,smallQuery_eval]

private theorem probeCount_eval (q : Query) (t : Input) (i : ℕ) :
    (probeCount q).eval t i = Nat.clog 2 (q.eval t 0+1) := by
  change ShorCountingSeed.probeWidthQuery.eval ((blankLength (fixed q)).output t) i = _
  rw [ShorCountingSeed.probeWidthQuery_eval]
  change Nat.clog 2 ((fixed q).eval t 0+1) = _
  rw [fixed_eval]

private theorem copyCount_eval (q : Query) (t : Input) (i : ℕ) :
    (copyCount q).eval t i = copies (q.eval t 0) := by
  simp [copyCount,siteCount,bin,Query.eval,Arith.eval,fixed_eval,smallQuery_eval]

private theorem fullSize_eval (q scratch : Query) (t : Input) (i : ℕ) :
    (fullSize q scratch).eval t i = width (q.eval t 0) (scratch.eval t 0) := by
  simp only [fullSize,siteOther,probeRows,siteCount,bin,Query.eval,Arith.eval,
    fixed_eval,smallQuery_eval,copyCount_eval,probeCount_eval,width,copyPrefix,tailWidth,
    sideWidth,resourceWidth_closed]

private theorem field_eval (q : Query) (t : Input) {u : ℕ} (size : q.eval t 0 = u)
    (i : Fin (copies u)) :
    (field q).eval t i.val = (origin u i).elim 0 (fun j => j.val+1) := by
  have bound := (copyCount q).eval_lt t 0
  rw [copyCount_eval,size] at bound
  have fit := i.isLt.trans bound
  rw [field]
  change (positionQuery (copyCount q).outputDegree).eval t i.val % (fixed q).eval t i.val +
    (smallQuery 1).eval t i.val = _
  rw [positionQuery_eval _ _ _ fit,fixed_eval,size,smallQuery_eval]
  rfl

private def coreEmit (q : Query) : Transducer := emitScatter (fixed q) (copyCount q) (field q)

/-- Source-derived fanout of the input word to all exact weight tests.
The second query specifies a padding budget per test. It provides no
gate, control, phase, or resource data. -/
@[no_expose] def emit (q scratch : Query) : Transducer :=
  prefixCircuitEmitter (coreEmit q) (fullSize q scratch)

theorem emit_output (q scratch : Query) (t : Input) {u s : ℕ}
    (size : q.eval t 0 = u) (pad : scratch.eval t 0 = s) :
    (emit q scratch).output t = Input.ofList (encode (numbered u s)).bits := by
  have core : (coreEmit q).output t = Input.ofList (encode (gateProgram u)).bits := by
    exact emitScatter_output _ _ _ _ _
      ((fixed_eval q t 0).trans size) ((copyCount_eval q t 0).trans (congrArg copies size))
      (field_eval q t size)
  exact prefixCircuitEmitter_output (coreEmit q) (fullSize q scratch) t (gateProgram u)
    (Nat.le_add_right (copyPrefix u) (tailWidth u s)) core (by rw [fullSize_eval,size,pad])

theorem emit_read (q scratch : Query) (t : Input) {u s : ℕ}
    (size : q.eval t 0 = u) (pad : scratch.eval t 0 = s) :
    read ((emit q scratch).output t).toList = some ⟨width u s,numbered u s⟩ := by
  rw [emit_output q scratch t size pad,Input.toList_ofList,read_encode_bits]

theorem emit_workspace (q scratch : Query) :
    ∃ C, ∀ n, (emit q scratch).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emit q scratch).workspaceBits_le⟩

@[no_expose] def radixArity (b : Query) : Query :=
  let B : Query := .reindex ShorCountPrepRadix.twoPowAt (fixed b)
  bin .mul (bin .add B (smallQuery 1)) (bin .sub B (smallQuery 1))

theorem radixArity_eval (b : Query) (t : Input) {d : ℕ}
    (shape : b.eval t 0 = d) (fit : 2^d ≤ t.length+2) :
    (radixArity b).eval t 0 = ShorCountPrepRadix.work d := by
  have power : ShorCountPrepRadix.twoPowAt.eval t ((fixed b).eval t 0) = 2^d := by
    rw [fixed_eval,shape,ShorCountPrepRadix.twoPowAt_eval t d fit]
  simp only [radixArity,bin,Query.eval,Arith.eval,power,smallQuery_eval]
  rfl

/-- This actual source stage also covers each growing safe-radix
column arity. Only the source digit size controls its fanout shape. -/
@[no_expose] def emitRadix (b scratch : Query) : Transducer := emit (radixArity b) scratch

theorem emitRadix_read (b scratch : Query) (t : Input) {d s : ℕ}
    (shape : b.eval t 0 = d) (fit : 2^d ≤ t.length+2) (pad : scratch.eval t 0 = s) :
    let u := ShorCountPrepRadix.work d
    read ((emitRadix b scratch).output t).toList = some ⟨width u s,numbered u s⟩ :=
  emit_read (radixArity b) scratch t (radixArity_eval b t shape fit) pad

theorem emitRadix_workspace (b scratch : Query) :
    ∃ C, ∀ n, (emitRadix b scratch).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitRadix b scratch).workspaceBits_le⟩

end DepthReduction.Uniform.ShorWeightFlagInputEmit

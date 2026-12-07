module

public import DepthReduction.Uniform.ShorManySumEmit
public import DepthReduction.Uniform.ShorSourceRemainderEmit

/-! # Source-emitted load of the subtotal into the bounded remainder frame -/

@[expose] public section

namespace DepthReduction.Uniform.ShorSubtotalRemainderBridge

open Circuit CircuitCode ShorUniform ShorManySum
open ShorIntervalSource ShorFrameSerial TerminalSeedSerialize TerminalSource
open Manuscript.Pair (map_rename_rename)
open ShorParityEmit (serialGen serialGen_output)

abbrev sumW (src : Source) := ShorManySum.width (sourceArms src+1) (subtotalWordWidth src)
abbrev remW (src : Source) := ShorRemainderAdd.width src.paddedWidth src.residueWidth

@[no_expose] def sumWidthQuery : Query :=
  .arithAt .add (.arithAt .mul (.arithAt .add (.arithAt .mul (smallQuery 2) subtotalRowsQuery)
    (smallQuery 3)) subtotalWidthQuery) (smallQuery 1)

@[no_expose] def remainderWidthQuery : Query :=
  .arithAt .add (.arithAt .add ShorRemainderAdd.baseWidthQuery ShorRemainderAdd.adderWidthQuery)
    ShorRemainderAdd.resultWidthQuery

theorem sumWidthQuery_eval (src : Source) : sumWidthQuery.eval src.tape 0 = sumW src := by
  simp only [sumWidthQuery,Query.eval,Arith.eval,smallQuery_eval,subtotalRowsQuery_eval,subtotalWidthQuery_eval]
  change (2*(sourceArms src+1)+3)*subtotalWordWidth src+1 =
    ShorManySum.width (sourceArms src+1) (subtotalWordWidth src)
  unfold ShorManySum.width
  ring

theorem remainderWidthQuery_eval (src : Source) : remainderWidthQuery.eval src.tape 0 = remW src := by
  simp only [remainderWidthQuery,Query.eval,Arith.eval,ShorRemainderAdd.baseWidthQuery_eval,
    ShorRemainderAdd.adderWidthQuery_eval,ShorRemainderAdd.resultWidthQuery_eval]

/-- Only the leading subtotal-input ports are written. Padding, dirty output
and every private wire of the remainder circuit are untouched. -/
def loadOrigin (src : Source) (i : Fin (remW src)) : Option (Fin (sumW src)) :=
  if h : i.val < subtotalWordWidth src then
    some (ShorManySum.chart (sourceArms src+1) (subtotalWordWidth src) (ShorManySum.output ⟨i.val,h⟩))
  else none

private def field : Query :=
  let j := positionQuery 6
  let atZero := smallQuery 0
  let rows := Query.reindex subtotalRowsQuery atZero
  let cols := Query.reindex subtotalWidthQuery atZero
  chooseQuery (lessQuery j cols)
    (.arithAt .add (.arithAt .add (.arithAt .mul rows cols) j) (smallQuery 1)) (smallQuery 0)

private theorem remFit (src : Source) : remW src ≤ (src.tape.length+2)^6 := by
  let L := src.tape.length+2
  have t := src.tape_length
  have b : 9 ≤ L := by dsimp [L]; omega
  have w : src.paddedWidth+1 ≤ 2*L := by unfold Source.paddedWidth L; omega
  calc
    remW src ≤ 19*(src.paddedWidth+1)^3 := sourceRemainderProgram_width src
    _ ≤ 19*(2*L)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w _)
    _ = 152*L^3 := by ring
    _ ≤ L^3*L^3 := Nat.mul_le_mul_right _ (by have := Nat.pow_le_pow_left b 3; omega)
    _ = L^6 := by ring

private theorem field_eval (src : Source) (i : Fin (remW src)) :
    field.eval src.tape i.val = (loadOrigin src i).elim 0 (fun j => j.val+1) := by
  have pos := positionQuery_eval 6 src.tape i.val (i.isLt.trans_le (remFit src))
  have b (x : Query) : (lessQuery (positionQuery 6) x).eval src.tape i.val ≤ 1 := by
    rw [lessQuery_eval]
    exact Bool.toNat_le _
  rw [field,chooseQuery_eval _ _ _ _ _ (b _),lessQuery_eval]
  simp only [pos,Query.eval,Arith.eval,smallQuery_eval,subtotalRowsQuery_eval,subtotalWidthQuery_eval]
  by_cases h : i.val < subtotalWordWidth src
  · have c : (chart (sourceArms src+1) (subtotalWordWidth src)
        (ShorManySum.output ⟨i.val,h⟩)).val = (sourceArms src+1)*subtotalWordWidth src+i.val := by
      rfl
    simp [loadOrigin,h,c]
  · simp [loadOrigin,h]

/-- Source-emits the placement between the serial accumulator and the
existing padded remainder. This transfer is an involution. -/
@[no_expose] def emitLoad : Transducer := emitScatter sumWidthQuery remainderWidthQuery field

def loadProgram (src : Source) : Program (Fin (sumW src+remW src)) :=
  [(generatedLayer (loadOrigin src)).rename finSumFinEquiv.toEmbedding]

theorem emitLoad_output (src : Source) :
    emitLoad.output src.tape = Input.ofList (encode (loadProgram src)).bits := by
  exact emitScatter_output _ _ _ _ _ (sumWidthQuery_eval src) (remainderWidthQuery_eval src) (field_eval src)

theorem emitLoad_read (src : Source) :
    read (emitLoad.output src.tape).toList = some ⟨sumW src+remW src,loadProgram src⟩ := by
  rw [emitLoad_output,Input.toList_ofList,read_encode_bits]

theorem emitLoad_workspace : ∃ C, ∀ n, emitLoad.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitLoad.workspaceBits_le⟩

private def sumCode (src : Source) : CircuitCode :=
  parallelCode (code (sourceArms src+1) (subtotalWordWidth src)) ⟨remW src,[]⟩

private noncomputable def remCode (src : Source) : CircuitCode :=
  parallelCode ⟨sumW src,[]⟩ (sourceRemainderCode src)

private def emitSum : Transducer := parallelFrame emitSubtotal (idleFrame remainderWidthQuery)
private def emitRem : Transducer := parallelFrame (idleFrame sumWidthQuery) emitSourceRemainder

private theorem emitSum_output (src : Source) :
    emitSum.output src.tape = Input.ofList (sumCode src).bits := by
  apply parallelFrame_output
  · exact emitSubtotal_output src
  · rw [idleFrame_output,remainderWidthQuery_eval]

private theorem emitRem_output (src : Source) :
    emitRem.output src.tape = Input.ofList (remCode src).bits := by
  apply parallelFrame_output
  · rw [idleFrame_output,sumWidthQuery_eval]
  · exact emitSourceRemainder_output src

@[no_expose] noncomputable def sumStage (src : Source) : Program (Fin (sumW src+remW src)) :=
  (parallel (flatProgram (sourceArms src+1) (subtotalWordWidth src)) ([] : Program (Fin (remW src)))).map
    (Layer.rename finSumFinEquiv.toEmbedding)

@[no_expose] noncomputable def remStage (src : Source) : Program (Fin (sumW src+remW src)) :=
  (parallel ([] : Program (Fin (sumW src))) (sourceRemainderProgram src)).map
    (Layer.rename finSumFinEquiv.toEmbedding)

/-- This complete numbered tail consumes the unsigned wide arms and the
correction row, then reduces their subtotal and uncomputes it. -/
noncomputable def program (src : Source) : Program (Fin (sumW src+remW src)) :=
  sumStage src ++ loadProgram src ++ remStage src ++ loadProgram src ++ sumStage src

@[no_expose] noncomputable def tailCode (src : Source) : CircuitCode :=
  ⟨sumW src+remW src,(sumCode src).clocks ++ (encode (loadProgram src)).clocks ++
    (remCode src).clocks ++ (encode (loadProgram src)).clocks ++ (sumCode src).clocks⟩

/-- Emits the placed serial accumulator, padded bounded remainder, and
the two restoring stages on the original supplied-square tape. -/
@[no_expose] def emit : Transducer :=
  serialGen (serialGen (serialGen (serialGen emitSum emitLoad) emitRem) emitLoad) emitSum

set_option maxHeartbeats 600000 in
theorem emit_output (src : Source) :
    emit.output src.tape = Input.ofList (tailCode src).bits := by
  let S := sumCode src
  let L := encode (loadProgram src)
  let R := remCode src
  have one := serialGen_output emitSum emitLoad src.tape S L rfl (emitSum_output src) (emitLoad_output src)
  have two := serialGen_output (serialGen emitSum emitLoad) emitRem src.tape
    ⟨sumW src+remW src,S.clocks++L.clocks⟩ R rfl one (emitRem_output src)
  have three := serialGen_output (serialGen (serialGen emitSum emitLoad) emitRem) emitLoad src.tape
    ⟨sumW src+remW src,S.clocks++L.clocks++R.clocks⟩ L rfl two (emitLoad_output src)
  exact serialGen_output _ emitSum src.tape
    ⟨sumW src+remW src,S.clocks++L.clocks++R.clocks++L.clocks⟩ S rfl three (emitSum_output src)

set_option maxHeartbeats 600000 in
private theorem tailCode_decode (src : Source) : (tailCode src).decode = some (program src) := by
  let w := sumW src+remW src
  have s := parallelCode_idle_right _ _ (remW src)
    (code_decode (sourceArms src+1) (subtotalWordWidth src))
  have r := parallelCode_idle_left _ _ (sumW src) (sourceRemainderCode_decode src)
  change (sumCode src).clocks.mapM (decodeClock w) = some (sumStage src) at s
  change (remCode src).clocks.mapM (decodeClock w) = some (remStage src) at r
  have l := decode_encode (loadProgram src)
  change (encode (loadProgram src)).clocks.mapM (decodeClock w) = some (loadProgram src) at l
  change (((sumCode src).clocks ++ (encode (loadProgram src)).clocks ++ (remCode src).clocks ++
    (encode (loadProgram src)).clocks ++ (sumCode src).clocks).mapM (decodeClock w)) = _
  rw [List.mapM_append,List.mapM_append,List.mapM_append,List.mapM_append,s,l,r]
  rfl

theorem emit_read (src : Source) :
    read (emit.output src.tape).toList = some ⟨sumW src+remW src,program src⟩ := by
  rw [emit_output,Input.toList_ofList,read_bits,tailCode_decode]
  rfl

theorem emit_workspace : ∃ C, ∀ n, emit.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emit.workspaceBits_le⟩

open NativeBank Exact.DyadicCatalysis Exact.CatalyticQFT
open Exact.VasconcelosWideCircuit (relabel_basis)

abbrev ArmInput (src : Source) := Inputs (sourceArms src+1) (subtotalWordWidth src)

noncomputable def subtotal (src : Source) (x : ArmInput src → Bool) : Fin (subtotalWordWidth src) → Bool :=
  manySumFunction (sourceArms src+1) (subtotalWordWidth src) x

noncomputable def remWord (src : Source) (s : Fin (subtotalWordWidth src) → Bool)
    (out : Fin src.residueWidth → Bool) : Fin (remW src) → Bool :=
  ShorRemainderAdd.stageWord (sourceRemainderBase src s (fun _ => false)) (fun _ => false) out ∘
    (ShorRemainderAdd.chart src.paddedWidth src.residueWidth).symm

private theorem remainderPort_place (src : Source) (j : Fin src.paddedWidth) :
    (ShorRemainderAdd.chart src.paddedWidth src.residueWidth
      (.inl (.inl (ShorRemainderAdd.subtotalPort src.paddedWidth j)))).val = j.val := by
  rfl

private theorem remWord_low (src : Source) (s : Fin (subtotalWordWidth src) → Bool)
    (out : Fin src.residueWidth → Bool) (i : Fin (remW src)) (hi : i.val < subtotalWordWidth src) :
    remWord src s out i = s ⟨i.val,hi⟩ := by
  let j : Fin src.paddedWidth := ⟨i.val,hi.trans_le (sourceRemainderParameters_fit src).2⟩
  let w := ShorRemainderAdd.subtotalPort src.paddedWidth j
  have e : i = ShorRemainderAdd.chart src.paddedWidth src.residueWidth (.inl (.inl w)) :=
    Fin.ext (remainderPort_place src j).symm
  conv_lhs => rw [e]
  simp only [remWord,Function.comp_apply,Equiv.symm_apply_apply]
  change sourceRemainderBase src s (fun _ => false) w = _
  have f := congrFun (sourceRemainderBase_subtotal src s (fun _ => false)) j
  change sourceRemainderBase src s (fun _ => false) w = padIntervalData s j at f
  rw [f,padIntervalData,dite_eq_left hi]

set_option maxHeartbeats 600000 in
private theorem remWord_high (src : Source) (s : Fin (subtotalWordWidth src) → Bool)
    (out : Fin src.residueWidth → Bool) (i : Fin (remW src)) (high : subtotalWordWidth src ≤ i.val) :
    remWord src s out i = remWord src (fun _ => false) out i := by
  obtain ⟨i,rfl⟩ := (ShorRemainderAdd.chart src.paddedWidth src.residueWidth).surjective i
  simp only [remWord,Function.comp_apply,Equiv.symm_apply_apply]
  rcases i with ((b|b)|o)
  · change sourceRemainderBase src s (fun _ => false) b = sourceRemainderBase src (fun _ => false) (fun _ => false) b
    obtain ⟨t,rfl⟩ := (finSumFinEquiv : Fin (frameWidth src.paddedWidth) ⊕ Fin (ShorFlagBroadcast.width (src.paddedWidth+1)) ≃
      Fin (ShorRemainderAdd.baseWidth src.paddedWidth)).surjective b
    simp only [sourceRemainderBase,Function.comp_apply,Equiv.symm_apply_apply]
    rcases t with t|t
    · change coldIntervalWord src (padIntervalData s) (fun _ => false) t =
        coldIntervalWord src (padIntervalData (fun _ : Fin (subtotalWordWidth src) => false)) (fun _ => false) t
      obtain ⟨t,rfl⟩ := (frameChart src.paddedWidth).surjective t
      simp only [coldIntervalWord,Function.comp_apply,Equiv.symm_apply_apply]
      rcases t with t|t
      · change coldRails (padIntervalData s) t = coldRails (padIntervalData (fun _ : Fin (subtotalWordWidth src) => false)) t
        obtain ⟨u,rfl⟩ := (railCellsChart src.paddedWidth).surjective t
        simp only [coldRails,Function.comp_apply,Equiv.symm_apply_apply]
        rcases u with u|u
        · have ord : (ShorRemainderAdd.chart src.paddedWidth src.residueWidth
              (.inl (.inl (finSumFinEquiv (.inl (frameChart src.paddedWidth
                (.inl (railCellsChart src.paddedWidth (.inl u))))))))).val = u.val := by
            change (frameChart src.paddedWidth (.inl (railCellsChart src.paddedWidth (.inl u)))).val = u.val
            rw [frameChart_rail]
            rfl
          rw [ord] at high
          change padIntervalData s u = padIntervalData (fun _ : Fin (subtotalWordWidth src) => false) u
          simp [padIntervalData,show ¬ u.val < subtotalWordWidth src by omega]
        · rfl
      · rfl
    · rfl
  · simp only [ShorRemainderAdd.stageWord,Sum.elim_inl,Sum.elim_inr]
  · simp only [ShorRemainderAdd.stageWord,Sum.elim_inr]

def sumWord (src : Source) (x : ArmInput src → Bool)
    (y : Fin (subtotalWordWidth src) → Bool) : Fin (sumW src) → Bool :=
  state x y (fun _ => false) ∘ (chart (sourceArms src+1) (subtotalWordWidth src)).symm

private theorem loadWord (src : Source) (x : ArmInput src → Bool) (out : Fin src.residueWidth → Bool) :
    Scatter.copyWord (loadOrigin src)
      (Sum.elim (sumWord src x (subtotal src x)) (remWord src (fun _ => false) out)) =
      Sum.elim (sumWord src x (subtotal src x)) (remWord src (subtotal src x) out) := by
  funext j
  rcases j with i|i
  · rfl
  · change xor (remWord src (fun _ => false) out i)
        (((loadOrigin src i).map (sumWord src x (subtotal src x))).getD false) = remWord src (subtotal src x) out i
    by_cases lo : i.val < subtotalWordWidth src
    · rw [remWord_low src (subtotal src x) out i lo,remWord_low src (fun _ => false) out i lo]
      simp only [loadOrigin,dite_eq_left lo,Option.map_some,Option.getD_some,Bool.false_xor,sumWord,Function.comp_apply,
        Equiv.symm_apply_apply]
      rfl
    · rw [remWord_high src (subtotal src x) out i (by omega)]
      simp [loadOrigin,lo]

private theorem load_run_basis (src : Source) (b : Fin (sumW src) ⊕ Fin (remW src) → Bool) :
    run (loadProgram src) (relabel finSumFinEquiv (basis b)) =
      relabel finSumFinEquiv (basis (Scatter.copyWord (loadOrigin src) b)) := by
  rw [loadProgram,← List.map_singleton,rename_run,generatedLayer_action,run_singleton]
  apply congrArg (relabel finSumFinEquiv)
  funext y
  have inv := Scatter.copy_twice (loadOrigin src)
  have hit : Scatter.copyWord (loadOrigin src) y = b ↔ y = Scatter.copyWord (loadOrigin src) b :=
    ⟨fun h => by rw [← h,inv], fun h => by rw [h,inv]⟩
  rw [Scatter.layer_act]
  simp [basis,hit]

private theorem remStage_basis (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (s : Fin (subtotalWordWidth src) → Bool) (d : Fin (sumW src) → Bool)
    (box : (wordValue s).toNat < (sourceArms src+1)*src.modulus.toNat)
    (out : Fin src.residueWidth → Bool) :
    run (remStage src) (relabel finSumFinEquiv (basis (Sum.elim d (remWord src s out)))) =
      relabel finSumFinEquiv (basis (Sum.elim d (remWord src s
        (fun i => xor (out i) (((wordValue s).toNat % src.modulus.toNat).testBit i.val))))) := by
  rw [remStage,rename_run,tensor_basis d (remWord src s out),parallel_run]
  simp only [run_nil]
  have h := sourceRemainderProgram_basis src a valid s box out
  simp only [relabel_basis] at h
  change run (sourceRemainderProgram src) (basis (remWord src s out)) = _ at h
  rw [h,← tensor_basis]
  rfl

private theorem sumStage_basis (src : Source) (x : ArmInput src → Bool)
    (y : Fin (subtotalWordWidth src) → Bool) (out : Fin (remW src) → Bool) :
    run (sumStage src) (relabel finSumFinEquiv (basis (Sum.elim (sumWord src x y) out))) =
      relabel finSumFinEquiv
        (basis (Sum.elim (sumWord src x (fun j => xor (y j) (subtotal src x j))) out)) := by
  have h : run (flatProgram (sourceArms src+1) (subtotalWordWidth src)) (basis (sumWord src x y)) =
      basis (sumWord src x (fun j => xor (y j) (subtotal src x j))) := by
    rw [flatProgram,sumWord,← relabel_basis,rename_run,ShorManySum.program_basis,relabel_basis]
    rfl
  rw [sumStage,rename_run,tensor_basis (sumWord src x y) out,parallel_run,h,run_nil,← tensor_basis]

/-- The placed tail returns the input rows, frees the subtotal and all
scratch, and XORs the reduced result into the arbitrary target word. -/
theorem program_basis (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (x : ArmInput src → Bool) (out : Fin src.residueWidth → Bool)
    (box : (wordValue (subtotal src x)).toNat < (sourceArms src+1)*src.modulus.toNat) :
    let k (y : Fin src.residueWidth → Bool) :=
      relabel finSumFinEquiv (basis
        (Sum.elim (sumWord src x (fun _ => false)) (remWord src (fun _ => false) y)))
    run (program src) (k out) = k (fun i =>
      xor (out i) (((wordValue (subtotal src x)).toNat % src.modulus.toNat).testBit i.val)) := by
  dsimp only
  rw [program,run_append,run_append,run_append,run_append,sumStage_basis]
  simp only [Bool.false_xor]
  rw [load_run_basis,loadWord,remStage_basis src a valid _ _ box,load_run_basis,← loadWord src x,
    Scatter.copy_twice,sumStage_basis]
  simp

abbrev BoundedRows (src : Source) :=
  {x : ArmInput src → Bool // (wordValue (subtotal src x)).toNat < (sourceArms src+1)*src.modulus.toNat}

/-- Arbitrary joint amplitudes over admissible unsigned CRT rows and a dirty
output word. The accumulator, the transferred subtotal and all work start zero. -/
noncomputable def embedded (src : Source)
    (ψ : BoundedRows src × (Fin src.residueWidth → Bool) → ℂ)
    (f : BoundedRows src → (Fin src.residueWidth → Bool) → Fin src.residueWidth → Bool) :
    Ket (Fin (sumW src+remW src)) := by
  classical
  exact ∑ x, ψ x • relabel finSumFinEquiv (basis
    (Sum.elim (sumWord src x.1.val (fun _ => false)) (remWord src (fun _ => false) (f x.1 x.2))))

theorem program_exact (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (ψ : BoundedRows src × (Fin src.residueWidth → Bool) → ℂ) :
    run (program src) (embedded src ψ (fun _ out => out)) =
      embedded src ψ (fun x out i => xor (out i)
        (((wordValue (subtotal src x.val)).toNat % src.modulus.toNat).testBit i.val)) := by
  classical
  simp only [embedded,← linearRun_apply,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro x _
  rw [linearRun_apply,program_basis src a valid x.1.val x.2 x.1.property]

theorem program_depth (src : Source) :
    depth (program src) = 2*(126*(sourceArms src+1)*subtotalWordWidth src+1)+2+
      (160*ShorCountingReadout.height src.paddedWidth+126*src.paddedWidth+321) := by
  have hSum : depth (sumStage src) = 126*(sourceArms src+1)*subtotalWordWidth src+1 := by
    rw [sumStage,depth,List.length_map]
    change depth (parallel (flatProgram (sourceArms src+1) (subtotalWordWidth src))
      ([] : Program (Fin (remW src)))) = _
    rw [parallel_depth]
    simp only [show depth ([] : Program (Fin (remW src))) = 0 from rfl,max_zero]
    change (flatProgram (sourceArms src+1) (subtotalWordWidth src)).length = _
    rw [flatProgram,List.length_map]
    exact ShorManySum.program_depth _ _
  have hRem : depth (remStage src) =
      160*ShorCountingReadout.height src.paddedWidth+126*src.paddedWidth+321 := by
    rw [remStage,depth,List.length_map]
    change depth (parallel ([] : Program (Fin (sumW src))) (sourceRemainderProgram src)) = _
    rw [parallel_depth]
    simp only [show depth ([] : Program (Fin (sumW src))) = 0 from rfl,zero_max]
    exact sourceRemainderProgram_depth src
  have hs : (sumStage src).length = 126*(sourceArms src+1)*subtotalWordWidth src+1 := hSum
  have hr : (remStage src).length =
      160*ShorCountingReadout.height src.paddedWidth+126*src.paddedWidth+321 := hRem
  have hl : (loadProgram src).length = 1 := rfl
  change (program src).length = _
  simp only [program,List.length_append,hs,hr,hl]
  omega

theorem program_width (src : Source) : sumW src+remW src ≤
    (2*src.tape.length+5)^2+1+19*(src.paddedWidth+1)^3 :=
  Nat.add_le_add (sourceManySum_bounds src).2.1 (sourceRemainderProgram_width src)

end DepthReduction.Uniform.ShorSubtotalRemainderBridge

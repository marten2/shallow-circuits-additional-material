module

public import DepthReduction.Uniform.ShorIntervalIncidence
public import DepthReduction.Uniform.ShorParityComposition

/-! # Native source-driven transfer of pivot flags into interval flags -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalSource

open Circuit CircuitCode SerializedScan ShorUniform ShorProductCandidateTape ShorProductCoefficientStream
open ShorWideCorrectionTape TerminalSource TerminalScatterEmit ShorParityEmit

abbrev gatherRows (w : ℕ) := w*2
abbrev gatherWires (w : ℕ) := gatherRows w*(w+1)
abbrev flagWidth (w : ℕ) := clauseRows w+gatherWires w+(w+1)

/-- Occurrences use the row chart (pivot, side) and the column chart
interval index. The lower and upper clause of one interval are adjacent
endpoints. The final padding column is entirely unused. -/
def gatherOrigin (w : ℕ) (u : Fin (gatherWires w)) : Option (Fin (clauseRows w)) :=
  let lane := u.val/(w+1)
  let p := lane/2
  let col := u.val%(w+1)
  let k := col+lane%2
  if h : col < w then some ⟨p+w*k,by
    have small : k < w+1 := by
      have below := Nat.mod_lt lane (by decide : (0 : ℕ) < 2)
      omega
    have laneFit : lane < w*2 :=
      (Nat.div_lt_iff_lt_mul (show 0 < w+1 by omega)).mpr u.isLt
    have pfit : p < w := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr laneFit
    have step := Nat.mul_le_mul_left w (show k+1 ≤ w+1 from small)
    rw [Nat.mul_add,Nat.mul_one] at step
    calc
      p+w*k < w+w*k := Nat.add_lt_add_right pfit _
      _ ≤ w*(w+1) := by omega
      _ = _ := Nat.mul_comm _ _⟩
  else none

private def widthAt : Query := .reindex paddedModulus.lengthQuery (smallConstant 0)
private def columns : Query := .arithAt .add widthAt (smallConstant 1)
private def sources : Query := .arithAt .mul columns widthAt
private def rows : Query := .arithAt .mul widthAt (smallConstant 2)
private def occs : Query := .arithAt .mul rows columns
private def totalWidth : Query := .arithAt .add (.arithAt .add sources occs) columns

private theorem widthAt_eval (src : Source) (i : ℕ) : widthAt.eval src.tape i = src.paddedWidth := by
  have h := congrArg Input.length (paddedModulus_output src)
  change paddedModulus.lengthQuery.eval src.tape 0 = _ at h
  rw [ShorRemainderRows.wordInput_length,List.length_nil,Nat.add_zero] at h
  change paddedModulus.lengthQuery.eval src.tape ((smallConstant 0).eval src.tape i) = _
  rw [smallConstant_eval _ _ _ (by decide),h]

private theorem columns_eval (src : Source) (i : ℕ) : columns.eval src.tape i = src.paddedWidth+1 := by
  change widthAt.eval src.tape i+(smallConstant 1).eval src.tape i = _
  rw [widthAt_eval,smallConstant_eval _ _ _ (by decide)]

private theorem sources_eval (src : Source) (i : ℕ) : sources.eval src.tape i = clauseRows src.paddedWidth := by
  change columns.eval src.tape i*widthAt.eval src.tape i = _
  rw [columns_eval,widthAt_eval]

private theorem rows_eval (src : Source) (i : ℕ) : rows.eval src.tape i = gatherRows src.paddedWidth := by
  change widthAt.eval src.tape i*(smallConstant 2).eval src.tape i = _
  rw [widthAt_eval,smallConstant_eval _ _ _ (by decide)]

private theorem occs_eval (src : Source) (i : ℕ) : occs.eval src.tape i = gatherWires src.paddedWidth := by
  change rows.eval src.tape i*columns.eval src.tape i = _
  rw [rows_eval,columns_eval]

private theorem totalWidth_eval (src : Source) (i : ℕ) : totalWidth.eval src.tape i = flagWidth src.paddedWidth := by
  change sources.eval src.tape i+occs.eval src.tape i+columns.eval src.tape i = _
  rw [sources_eval,occs_eval,columns_eval]

private def address : Query := .counter ⟨0,5,.set 0 .position⟩
private def lane : Query := .arithAt .div address columns
private def endpoint : Query :=
  .arithAt .add (.arithAt .mod address columns) (.arithAt .mod lane (smallConstant 2))

private def originField : Query :=
  .arithAt .mul (.arithAt .less (.arithAt .mod address columns) widthAt)
    (.arithAt .add
      (.arithAt .add (.arithAt .div lane (smallConstant 2)) (.arithAt .mul widthAt endpoint))
      (smallConstant 1))

private theorem address_fit (src : Source) :
    gatherWires src.paddedWidth ≤ (src.tape.length+2)^6 := by
  let B := src.tape.length+2
  have le : src.paddedWidth+1 ≤ 2*B := by
    have len := src.tape_length
    unfold Source.paddedWidth B
    omega
  have b2 : 2 ≤ B := by dsimp [B]; omega
  have w : src.paddedWidth+1 ≤ B^2 := le.trans (by rw [pow_two]; exact Nat.mul_le_mul_right _ b2)
  have wb : src.paddedWidth ≤ B^2 := (Nat.le_succ _).trans w
  have bb : 2 ≤ B^2 := b2.trans (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) B)
  exact (Nat.mul_le_mul (Nat.mul_le_mul wb bb) w).trans_eq
    (show B^2*B^2*B^2 = B^6 by ring)

private theorem originField_eval (src : Source) (u : Fin (gatherWires src.paddedWidth)) :
    originField.eval src.tape u.val = (gatherOrigin src.paddedWidth u).elim 0 (fun a => a.val+1) := by
  let w := src.paddedWidth
  have hAddr : address.eval src.tape u.val = u.val :=
    Nat.mod_eq_of_lt (u.isLt.trans_le (address_fit src))
  have hLane : lane.eval src.tape u.val = u.val/(w+1) := by
    change address.eval src.tape u.val / columns.eval src.tape u.val = _
    rw [hAddr,columns_eval]
  have hK : endpoint.eval src.tape u.val = u.val%(w+1)+(u.val/(w+1))%2 := by
    change address.eval src.tape u.val%columns.eval src.tape u.val+
      lane.eval src.tape u.val%(smallConstant 2).eval src.tape u.val = _
    rw [hAddr,columns_eval,hLane,smallConstant_eval _ _ _ (by decide)]
  let k := u.val%(w+1)+u.val/(w+1)%2
  change (if address.eval src.tape u.val%columns.eval src.tape u.val < widthAt.eval src.tape u.val then 1 else 0)*
    (lane.eval src.tape u.val/(smallConstant 2).eval src.tape u.val+
      widthAt.eval src.tape u.val*endpoint.eval src.tape u.val+(smallConstant 1).eval src.tape u.val) = _
  rw [hK,hLane,hAddr,columns_eval,widthAt_eval,smallConstant_eval _ _ _ (by decide : 1 < 32),
    smallConstant_eval _ _ _ (by decide : 2 < 32)]
  change (if u.val%(w+1) < w then 1 else 0)*(u.val/(w+1)/2+w*k+1) = _
  have compare (h : u.val%(w+1) < w) : u.val%(src.paddedWidth+1) < src.paddedWidth := h
  by_cases valid : u.val%(w+1) < w
  · simp only [gatherOrigin,ite_eq_left valid,dite_eq_left (compare valid),Nat.one_mul,Option.elim_some]
    rfl
  · have off : ¬ u.val%(src.paddedWidth+1) < src.paddedWidth := valid
    simp [gatherOrigin,valid,off]

private def gatherOriginTape : Transducer :=
  (emitUnary sources).append ((emitUnary occs).append (unaryBank occs originField))

private theorem gatherOriginTape_output (src : Source) :
    gatherOriginTape.output src.tape = originTape (clauseRows src.paddedWidth)
      (originRecords (gatherOrigin src.paddedWidth)) := by
  have len : (originRecords (gatherOrigin src.paddedWidth)).length = gatherWires src.paddedWidth := by
    simp [originRecords]
  have scalar : (List.range (gatherWires src.paddedWidth)).map (originField.eval src.tape) =
      originRecords (gatherOrigin src.paddedWidth) := by
    apply List.ext_getElem (by simp [len])
    intro j hleft hright
    have hj : j < gatherWires src.paddedWidth := by simpa using hleft
    simp only [List.getElem_map,List.getElem_range,originRecords,List.getElem_ofFn]
    exact originField_eval src ⟨j,hj⟩
  rw [gatherOriginTape,Transducer.append_output,Transducer.append_output,emitUnary_output,
    emitUnary_output,unaryBank_output,sources_eval,occs_eval,Input.append_ofList,Input.append_ofList]
  simp only [originTape,putList,len]
  rw [← scalar,List.flatMap_map]

private def flagCopyEmitter : Transducer :=
  (emitUnary totalWidth).append ((emitUnary (smallConstant 1)).append (rowSerializer.comp gatherOriginTape))

def flagCopyCode (w : ℕ) : CircuitCode :=
  ⟨flagWidth w,[TerminalCompose.scatterRow (clauseRows w) (originRecords (gatherOrigin w))]⟩

private theorem flagCopyEmitter_output (src : Source) :
    flagCopyEmitter.output src.tape = Input.ofList (flagCopyCode src.paddedWidth).bits := by
  rw [flagCopyEmitter,Transducer.append_output,Transducer.append_output,emitUnary_output,
    emitUnary_output,Transducer.comp_output,gatherOriginTape_output,rowSerializer_output,
    Input.append_ofList,Input.append_ofList,totalWidth_eval,smallConstant_eval _ _ _ (by decide),
    scatterRows_eq_boundary]
  simp [flagCopyCode,CircuitCode.bits,putList]

private def flagParityDims : Transducer :=
  (emitUnary sources).append ((emitUnary rows).append (emitUnary columns))

private def flagParityEmitter : Transducer := ShorParityEmit.emit.comp flagParityDims

private theorem flagParityEmitter_output (src : Source) :
    flagParityEmitter.output src.tape = Input.ofList
      (schedule (clauseRows src.paddedWidth) (gatherRows src.paddedWidth) (src.paddedWidth+1)).bits := by
  rw [flagParityEmitter,Transducer.comp_output,flagParityDims,Transducer.append_output,
    Transducer.append_output,emitUnary_output,emitUnary_output,emitUnary_output,sources_eval,
    rows_eval,columns_eval,Input.append_ofList,Input.append_ofList]
  simpa only [ShorParityEmit.dimensions,List.append_assoc] using
    emit_output (clauseRows src.paddedWidth) (gatherRows src.paddedWidth) (src.paddedWidth+1)

def intervalFlagsCode (w : ℕ) : CircuitCode :=
  ⟨flagWidth w,(flagCopyCode w).clocks ++
    (schedule (clauseRows w) (gatherRows w) (w+1)).clocks ++ (flagCopyCode w).clocks⟩

/-- Load the one or two incidences of each clause, gather column
parities, then unload exactly the same incidence layer. -/
@[no_expose] def emitIntervalFlags : Transducer :=
  serialGen (serialGen flagCopyEmitter flagParityEmitter) flagCopyEmitter

theorem emitIntervalFlags_output (src : Source) :
    emitIntervalFlags.output src.tape = Input.ofList (intervalFlagsCode src.paddedWidth).bits := by
  let w := src.paddedWidth
  let p := flagCopyCode w
  let q := schedule (clauseRows w) (gatherRows w) (w+1)
  have left := serialGen_output flagCopyEmitter flagParityEmitter src.tape p q rfl
    (flagCopyEmitter_output src) (flagParityEmitter_output src)
  exact serialGen_output _ _ _ ⟨p.width,p.clocks++q.clocks⟩ p rfl left (flagCopyEmitter_output src)

theorem emitIntervalFlags_workspace : ∃ C, ∀ n,
    emitIntervalFlags.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitIntervalFlags.workspaceBits_le⟩

open CoherentWrite

private def copyChart (w : ℕ) :
    ((Fin (clauseRows w) ⊕ Fin (gatherWires w)) ⊕ Fin (w+1)) ≃
      SourceWires (clauseRows w) (gatherRows w) (w+1) :=
  (Equiv.sumAssoc _ _ _).trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _))

private def number (w : ℕ) :
    ((Fin (clauseRows w) ⊕ Fin (gatherWires w)) ⊕ Fin (w+1)) ≃ Fin (flagWidth w) :=
  (copyChart w).trans (layout (clauseRows w) (gatherRows w) (w+1))

private def padded {n m : ℕ} : Fin n ↪ Fin (n+m) := Fin.castLEEmb (by omega)

private def copyEmbed (w : ℕ) : (Fin (clauseRows w) ⊕ Fin (gatherWires w)) ↪ Fin (flagWidth w) :=
  finSumFinEquiv.toEmbedding.trans padded

@[no_expose] def flagCopyLayer (w : ℕ) : Layer (Fin (flagWidth w)) :=
  (generatedLayer (gatherOrigin w)).rename (copyEmbed w)

private theorem rename_twice {X Y Z : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (e : X ↪ Y) (f : Y ↪ Z) (g : Gate X) :
    (g.rename e).rename f = g.rename (e.trans f) := by
  cases g <;> simp [Gate.rename,Finset.map_map]

private theorem map_id (g : GateCode) : g.mapWires id = g := by
  cases g <;> simp [GateCode.mapWires]

private theorem flagCopy_decode (w : ℕ) : (flagCopyCode w).decode = some [flagCopyLayer w] := by
  let l := generatedLayer (gatherOrigin w)
  let f := (finSumFinEquiv : Fin (clauseRows w) ⊕ Fin (gatherWires w) ≃ _).toEmbedding
  let K := (l.rename f).gates
  have eq : K.map GateCode.encode = TerminalCompose.scatterRow (clauseRows w)
      (originRecords (gatherOrigin w)) := TerminalCompose.scatterRow_encode (gatherOrigin w)
  have reads (g : Gate (Fin (clauseRows w+gatherWires w))) :
      GateCode.decode (flagWidth w) (GateCode.encode g) = some (g.rename padded) := by
    have d := GateCode.decode_mapWires_encode id
      (padded : Fin (clauseRows w+gatherWires w) ↪ Fin (flagWidth w)) (fun _ => rfl) g
    rwa [map_id] at d
  have gs (gates : List (Gate (Fin (clauseRows w+gatherWires w)))) :
      (gates.map GateCode.encode).mapM (GateCode.decode (flagWidth w)) =
        some (gates.map (Gate.rename padded)) := by
    induction gates with
    | nil => rfl
    | cons g rest ih => simp [reads,ih]
  have act : K.map (Gate.rename padded) = (flagCopyLayer w).gates := by
    change (l.gates.map (Gate.rename f)).map (Gate.rename padded) = _
    simp only [List.map_map,Function.comp_def,rename_twice]
    rfl
  have h : decodeClock (flagWidth w) (K.map GateCode.encode) = some (flagCopyLayer w) := by
    unfold decodeClock
    rw [gs,act]
    change (if disj : _ then some _ else none) = _
    rw [dite_eq_left (flagCopyLayer w).disjoint]
  change [TerminalCompose.scatterRow (clauseRows w)
    (originRecords (gatherOrigin w))].mapM (decodeClock (flagWidth w)) = _
  rw [← eq]
  simp [h]

@[no_expose] noncomputable def intervalFlagsProgram (w : ℕ) : Program (Fin (flagWidth w)) :=
  [flagCopyLayer w] ++ nativeProgram (clauseRows w) (gatherRows w) (w+1) ++ [flagCopyLayer w]

theorem intervalFlagsCode_decode (w : ℕ) :
    (intervalFlagsCode w).decode = some (intervalFlagsProgram w) := by
  have h := flagCopy_decode w
  have g := schedule_decode (clauseRows w) (gatherRows w) (w+1)
  change (flagCopyCode w).clocks.mapM (decodeClock (flagWidth w)) = _ at h
  change (schedule (clauseRows w) (gatherRows w) (w+1)).clocks.mapM (decodeClock (flagWidth w)) = _ at g
  change ((flagCopyCode w).clocks ++ (schedule (clauseRows w) (gatherRows w) (w+1)).clocks ++
    (flagCopyCode w).clocks).mapM (decodeClock (flagWidth w)) = _
  rw [List.mapM_append,List.mapM_append,h,g]
  rfl

theorem emitIntervalFlags_read (src : Source) :
    read (emitIntervalFlags.output src.tape).toList =
      some ⟨flagWidth src.paddedWidth,intervalFlagsProgram src.paddedWidth⟩ := by
  rw [emitIntervalFlags_output,Input.toList_ofList,read_bits,intervalFlagsCode_decode]
  rfl

theorem intervalFlagsProgram_depth (w : ℕ) : depth (intervalFlagsProgram w) = 5 := by
  simp only [intervalFlagsProgram,depth,List.length_append,List.length_singleton]
  exact congrArg (fun d => 1+d+1) (nativeProgram_depth (clauseRows w) (gatherRows w) (w+1))

def copyBad (w : ℕ) (f : Fin (clauseRows w) → Bool) (i : Fin (gatherWires w)) : Bool :=
  ((gatherOrigin w i).map f).getD false

private def copyMove (w : ℕ) (x : Bits (SourceWires (clauseRows w) (gatherRows w) (w+1))) :
    Bits (SourceWires (clauseRows w) (gatherRows w) (w+1)) :=
  Sum.elim (x ∘ Sum.inl) (Sum.elim (x ∘ Sum.inr ∘ Sum.inl)
    (fun i => xor (x (.inr (.inr i))) (copyBad w (x ∘ Sum.inl) i)))

private theorem flagCopyAction (w : ℕ)
    (ψ : Ket (SourceWires (clauseRows w) (gatherRows w) (w+1))) :
    run [flagCopyLayer w] (relabel (layout (clauseRows w) (gatherRows w) (w+1)) ψ) =
      relabel (layout (clauseRows w) (gatherRows w) (w+1)) (ψ ∘ copyMove w) := by
  let chart := copyChart w
  let e := number w
  let l := generatedLayer (gatherOrigin w)
  let prog := parallel [l] ([] : Program (Fin (w+1)))
  let φ := relabel chart.symm ψ
  have action := rename_run e prog φ
  have h : relabel e φ = relabel (layout (clauseRows w) (gatherRows w) (w+1)) ψ := by
    funext v
    change ψ (v ∘ e ∘ chart.symm) = ψ (v ∘ layout (clauseRows w) (gatherRows w) (w+1))
    congr 1
    funext z
    simp [e,number,chart,Function.comp_apply]
  have pe : prog.map (Layer.rename e.toEmbedding) = [flagCopyLayer w] := by
    change [(parallelLayer l idle).rename e.toEmbedding] = _
    apply congrArg (fun x => [x])
    have imgs : Function.Embedding.inl.trans e.toEmbedding = copyEmbed w := by
      ext k
      cases k <;> rfl
    have same : ((parallelLayer l (idle : Layer (Fin (w+1)))).rename e.toEmbedding).gates =
        (flagCopyLayer w).gates := by
      simp [flagCopyLayer,l,parallelLayer,idle,Layer.rename,List.map_map,Function.comp_def,rename_twice,imgs]
    generalize (parallelLayer l (idle : Layer (Fin (w+1)))).rename e.toEmbedding = H at same ⊢
    generalize flagCopyLayer w = J at same ⊢
    cases H
    cases J
    cases same
    rfl
  rw [pe,h] at action
  rw [action]
  funext x
  let y := x ∘ layout (clauseRows w) (gatherRows w) (w+1)
  let z := y ∘ chart
  let a := z ∘ Sum.inl
  let b := z ∘ Sum.inr
  have hsplit : Sum.elim a b = z := by funext j; cases j <;> rfl
  have read := congrFun (Spectator.parallel_slice [l] φ b) a
  change run prog φ (Sum.elim a b) = run [l] (Spectator.slice φ b) a at read
  rw [hsplit] at read
  change run prog φ z = ψ (copyMove w y)
  rw [read,show l = generatedLayer (gatherOrigin w) from rfl,
    generatedLayer_action,run_singleton,Scatter.layer_act]
  change ψ ((Sum.elim (Scatter.copyWord (gatherOrigin w) a) b) ∘ chart.symm) = _
  congr 1
  funext k
  rcases k with i | j | j
  · rfl
  · rfl
  · cases hs : gatherOrigin w j <;>
      simp [copyMove,copyBad,Scatter.copyWord,chart,copyChart,a,z,hs]

theorem gatherOrigin_pair (w : ℕ) (p : Fin w) (side : Fin 2) (j : Fin (w+1)) :
    gatherOrigin w (finProdFinEquiv (finProdFinEquiv (p,side),j)) =
      if h : j.val < w then
        some (finProdFinEquiv (⟨j.val+side.val,by have := side.isLt; omega⟩,p)) else none := by
  let lane : Fin (w*2) := finProdFinEquiv (p,side)
  let u : Fin (gatherWires w) := finProdFinEquiv (lane,j)
  have uEq : u.val = j.val+(w+1)*lane.val := rfl
  have laneEq : lane.val = side.val+2*p.val := rfl
  have row : u.val/(w+1) = lane.val := by
    rw [uEq,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt j.isLt,Nat.zero_add]
  have col : u.val%(w+1) = j.val := by
    rw [uEq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]
  have pivot : lane.val/2 = p.val := by
    rw [laneEq,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt side.isLt,Nat.zero_add]
  have bit : lane.val%2 = side.val := by
    rw [laneEq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt side.isLt]
  change gatherOrigin w u = _
  unfold gatherOrigin
  dsimp only
  by_cases h : j.val < w
  · have h' : u.val%(w+1) < w := col ▸ h
    rw [dite_eq_left h',dite_eq_left h]
    congr 1
    apply Fin.ext
    change u.val/(w+1)/2+w*(u.val%(w+1)+u.val/(w+1)%2) = _
    rw [row,col,pivot,bit]
    rfl
  · have h' : ¬ u.val%(w+1) < w := col ▸ h
    rw [dite_eq_right h',dite_eq_right h]

noncomputable def flagMove (w : ℕ) (x : Bits (Fin (clauseRows w) ⊕ Fin (w+1))) :
    Bits (Fin (clauseRows w) ⊕ Fin (w+1)) :=
  Sum.elim (x ∘ Sum.inl) (fun j => xor (x (.inr j))
    (LinearWriteFast.parityAt (target (gatherRows w) (w+1)) (copyBad w (x ∘ Sum.inl)) j))

/-- Embed the flag and target state with its private incidence slots zero. -/
noncomputable def cleanFlagOccurrences (w : ℕ) (ψ : Ket (Fin (clauseRows w) ⊕ Fin (w+1))) :
    Ket (SourceWires (clauseRows w) (gatherRows w) (w+1)) := fun x =>
  if ∀ i, x (.inr (.inr i)) = false then
    ψ (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl)) else 0

/-- The native emitted transfer is a clean XOR from arbitrary term
flags, with every occurrence wire restored. -/
theorem intervalFlags_clean (w : ℕ) (ψ : Ket (Fin (clauseRows w) ⊕ Fin (w+1))) :
    run (intervalFlagsProgram w)
      (relabel (layout (clauseRows w) (gatherRows w) (w+1)) (cleanFlagOccurrences w ψ)) =
      relabel (layout (clauseRows w) (gatherRows w) (w+1))
        (cleanFlagOccurrences w (ψ ∘ flagMove w)) := by
  let g (x : Bits (SourceWires (clauseRows w) (gatherRows w) (w+1))) :=
    Sum.elim (x ∘ Sum.inl) (LinearWriteFast.faninWord (target (gatherRows w) (w+1)) (x ∘ Sum.inr))
  unfold intervalFlagsProgram
  rw [run_append,run_append,flagCopyAction,nativeProgram_action,flagCopyAction]
  congr 1
  funext x
  let z := copyMove w (g (copyMove w x))
  have restored (i : Fin (gatherWires w)) : z (.inr (.inr i)) = x (.inr (.inr i)) := by
    change xor (xor (x (.inr (.inr i))) (copyBad w (x ∘ Sum.inl) i))
      (copyBad w (x ∘ Sum.inl) i) = _
    cases x (.inr (.inr i)) <;> cases copyBad w (x ∘ Sum.inl) i <;> rfl
  change cleanFlagOccurrences w ψ z = cleanFlagOccurrences w (ψ ∘ flagMove w) x
  by_cases clean : ∀ i, x (.inr (.inr i)) = false
  · simp only [cleanFlagOccurrences,restored,ite_eq_left clean,Function.comp_apply]
    congr 1
    funext j
    cases j with
    | inl i => rfl
    | inr j =>
      change xor (x (.inr (.inl j))) (LinearWriteFast.parityAt (target (gatherRows w) (w+1))
        (fun i => xor (x (.inr (.inr i))) (copyBad w (x ∘ Sum.inl) i)) j) = _
      simp only [clean,Bool.false_xor]
      rfl
  · simp only [cleanFlagOccurrences,restored,ite_eq_right clean]

end DepthReduction.Uniform.ShorIntervalSource

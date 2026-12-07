module

public import DepthReduction.Uniform.ShorParitySource
public import DepthReduction.Uniform.SerializedCompose

/-! # The shared-layout copy, parity gather and cleanup clocks -/

@[expose] public section

namespace DepthReduction.Uniform.ShorParityEmit

open Circuit CircuitCode CoherentWrite ShorUniform ShorFinalEmit ShorWeightedCopy SerializedScan
open ShorProductCandidateTape

abbrev bankSide (src : Source) : ℕ := src.paddedWidth+1

private def sideQuery : Query := .arithAt .add paddedModulus.lengthQuery (smallConstant 1)

private theorem sideQuery_eval (src : Source) : sideQuery.eval src.tape 0 = bankSide src := by
  have len := congrArg Input.length (paddedModulus_output src)
  rw [ShorRemainderRows.wordInput_length,List.length_nil,Nat.add_zero] at len
  change paddedModulus.lengthQuery.eval src.tape 0 = src.paddedWidth at len
  change paddedModulus.lengthQuery.eval src.tape 0 + (smallConstant 1).eval src.tape 0 = _
  rw [len,smallConstant_eval _ _ _ (by decide)]

/-- Prefixing unary ones increases the declared width and preserves all
of the mask gate addresses. The new target bank is at the end. -/
private def extraWires : Transducer := ⟨sideQuery,smallConstant 1⟩

private theorem extraWires_output (src : Source) :
    extraWires.output src.tape = Input.ofList (List.replicate (bankSide src) true) := by
  have len : (extraWires.output src.tape).length = bankSide src := sideQuery_eval src
  apply Input.eq_of_read (len.trans (by simp [Input.ofList]))
  intro i
  by_cases hi : i < bankSide src
  · rw [Input.read,dite_eq_left (by rwa [len]),Input.read,dite_eq_left (by simpa [Input.ofList] using hi)]
    change ((smallConstant 1).eval src.tape i).testBit 0 = _
    rw [smallConstant_eval _ _ _ (by decide)]
    simp [Input.ofList]
  · rw [Input.read,dite_eq_right (by rwa [len]),Input.read,dite_eq_right (by simpa [Input.ofList] using hi)]

private def paddedMask : Transducer := extraWires.append emitSourceMask

/-- The mask is embedded in the first two register banks. -/
def paddedMaskCode (src : Source) : CircuitCode :=
  let bank := sourceIncidence.output src.tape
  layerCode (bank.length+bank.length*1+bankSide src) (rowRecords 1 (occurrenceWeights bank))

private theorem paddedMask_output (src : Source) :
    paddedMask.output src.tape = Input.ofList (paddedMaskCode src).bits := by
  rw [paddedMask,Transducer.append_output,extraWires_output,emitSourceMask,Transducer.comp_output,
    emitMask_output,Input.append_ofList]
  simp only [paddedMaskCode,layerCode,CircuitCode.bits,putNat,List.append_assoc]
  rw [← List.append_assoc (List.replicate (bankSide src) true),← List.replicate_add,
    Nat.add_comm (bankSide src)]

def serialGen (l r : Transducer) : Transducer := serialTransducer.comp (l.append r)

theorem serialGen_output (l r : Transducer) (t : Input) (p q : CircuitCode)
    (width : p.width = q.width)
    (left : l.output t = Input.ofList p.bits) (right : r.output t = Input.ofList q.bits) :
    (serialGen l r).output t = Input.ofList (⟨p.width,p.clocks ++ q.clocks⟩ : CircuitCode).bits := by
  have first : l.compute t.toList = p.bits := by
    simpa only [Transducer.compute,Input.ofList_toList,Input.toList_ofList] using congrArg Input.toList left
  have second : r.compute t.toList = q.bits := by
    simpa only [Transducer.compute,Input.ofList_toList,Input.toList_ofList] using congrArg Input.toList right
  simpa only [serialGen,Transducer.compute,Input.ofList_toList] using
    congrArg Input.ofList (serial_from_generators l r t.toList p q width first second)

private theorem maskWidth (src : Source) :
    (paddedMaskCode src).width = bankSide src*bankSide src+bankSide src*bankSide src+bankSide src := by
  change (sourceIncidence.output src.tape).length+(sourceIncidence.output src.tape).length*1+bankSide src = _
  rw [sourceIncidence_length,pow_two,Nat.mul_one]

/-- Source parity with copy loading and uncomputation. -/
@[no_expose] def emitSourceMaskedParity : Transducer :=
  serialGen (serialGen paddedMask emitSourceParity) paddedMask

/-- The exact five native clock descriptions on one layout. -/
def maskedParityCode (src : Source) : CircuitCode :=
  let p := bankSide src
  ⟨p*p+p*p+p,(paddedMaskCode src).clocks ++ (schedule (p*p) p p).clocks ++ (paddedMaskCode src).clocks⟩

theorem emitSourceMaskedParity_output (src : Source) :
    emitSourceMaskedParity.output src.tape = Input.ofList (maskedParityCode src).bits := by
  let p := bankSide src
  let m := paddedMaskCode src
  let g := schedule (p*p) p p
  have width : m.width = g.width := maskWidth src
  have left := serialGen_output paddedMask emitSourceParity src.tape m g width
    (paddedMask_output src) (emitSourceParity_output src)
  have out := serialGen_output (serialGen paddedMask emitSourceParity) paddedMask src.tape
    ⟨m.width,m.clocks++g.clocks⟩ m rfl left (paddedMask_output src)
  simpa only [emitSourceMaskedParity,maskedParityCode,m,g,p,maskWidth,List.append_assoc] using out

theorem emitSourceMaskedParity_parse (src : Source) :
    parse ((emitSourceMaskedParity.output src.tape).toList) = some (maskedParityCode src) := by
  rw [emitSourceMaskedParity_output,Input.toList_ofList,parse_bits]

theorem emitSourceMaskedParity_workspace : ∃ C, ∀ n,
    emitSourceMaskedParity.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitSourceMaskedParity.workspaceBits_le⟩

theorem maskedParityCode_depth (src : Source) : (maskedParityCode src).clocks.length = 5 := rfl

private def maskOrigin {n : ℕ} (bits : Fin n → Bool) (i : Fin n) : Option (Fin n) :=
  if bits i then some i else none

private theorem mask_targets {n : ℕ} (bits : Fin n → Bool) (i : Fin n) :
    Scatter.targets (maskOrigin bits) i = if bits i then {Sum.inr i} else ∅ := by
  ext q
  cases q with
  | inl q => cases bits i <;> simp [Scatter.targets]
  | inr q =>
    simp only [Scatter.targets,Finset.mem_map,Function.Embedding.inr_apply,Sum.inr.injEq,
      exists_eq_right,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases h : q = i
    · subst q
      cases h : bits i <;> simp [maskOrigin,h]
    · cases h' : bits q <;> cases bits i <;> simp [maskOrigin,h,h']

private def maskChart (r c : ℕ) : ((Fin (r*c) ⊕ Fin (r*c)) ⊕ Fin c) ≃ SourceWires (r*c) r c :=
  (Equiv.sumAssoc (Fin (r*c)) (Fin (r*c)) (Fin c)).trans
    (Equiv.sumCongr (Equiv.refl (Fin (r*c))) (Equiv.sumComm (Fin (r*c)) (Fin c)))

private def maskNumber (r c : ℕ) :
    ((Fin (r*c) ⊕ Fin (r*c)) ⊕ Fin c) ≃ Fin (r*c+r*c+c) :=
  (maskChart r c).trans (layout (r*c) r c)

private def maskEmbed (r c : ℕ) : (Fin (r*c) ⊕ Fin (r*c)) ↪ Fin (r*c+r*c+c) :=
  Function.Embedding.inl.trans (maskNumber r c).toEmbedding

@[no_expose] noncomputable def maskLayer (r c : ℕ) (bits : Fin (r*c) → Bool) :
    Layer (Fin (r*c+r*c+c)) :=
  ((TerminalSource.generatedLayer (maskOrigin bits)).rename (maskEmbed r c))

private theorem gateOfMask_decode (r c : ℕ) (bits : Fin (r*c) → Bool) (i : Fin (r*c)) :
    GateCode.decode (r*c+r*c+c) (gateCode i.val (r*c+i.val) (bits i).toNat) =
      some ((Scatter.gate (maskOrigin bits) i).rename (maskEmbed r c)) := by
  let e := maskEmbed r c
  let ctl := e (.inl i)
  let dst := e (.inr i)
  have cval : ctl.val = i.val := rfl
  have dval : dst.val = r*c+i.val := rfl
  have apart : ctl ≠ dst := e.injective.ne (by simp)
  have fit : r*c+i.val+(bits i).toNat ≤ r*c+r*c+c := by
    have b : (bits i).toNat ≤ 1 := by cases bits i <;> decide
    have := i.isLt
    omega
  have enc := gateCode_decode ctl (r*c+i.val) (bits i).toNat (by rw [cval]; omega) fit
  have sets : targetSet (r*c+r*c+c) (r*c+i.val) (bits i).toNat =
      (Scatter.targets (maskOrigin bits) i).map e := by
    rw [mask_targets]
    cases bits i with
    | false => simp [targetSet]
    | true =>
      simp only [ite_true,Bool.toNat_true,Finset.map_singleton]
      ext q
      simp only [targetSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      rw [← dval]
      constructor
      · intro h
        exact Fin.ext (by omega)
      · rintro rfl
        omega
  change GateCode.decode (r*c+r*c+c) (gateCode ctl.val (r*c+i.val) (bits i).toNat) = _
  rw [enc]
  simp only [Scatter.gate,Gate.rename]
  exact congrArg some (by congr 1)

theorem maskLayer_decode (r c : ℕ) (bits : Fin (r*c) → Bool) :
    (layerCode (r*c+r*c+c) (rowRecords 1 (fun i => (bits i).toNat))).decode = some [maskLayer r c bits] := by
  let m := maskLayer r c bits
  let gs := (rowRecords 1 (fun i => (bits i).toNat)).map WeightRecord.gate
  have g : gs.mapM (GateCode.decode (r*c+r*c+c)) = some m.gates := by
    change ((rowRecords 1 (fun i => (bits i).toNat)).map WeightRecord.gate).mapM _ =
      some (((TerminalSource.generatedLayer (maskOrigin bits)).gates).map (Gate.rename (maskEmbed r c)))
    simp only [rowRecords,List.map_map]
    simp only [TerminalSource.generatedLayer,List.map_map]
    induction List.finRange (r*c) with
    | nil => rfl
    | cons i is ih =>
      simp only [Nat.mul_one] at ih
      simp only [Function.comp_apply,List.map_cons,List.mapM_cons,WeightRecord.gate,
        Nat.mul_one,TerminalSource.generatedGate_eq,gateOfMask_decode,ih]
      rfl
  have valid : decodeClock (r*c+r*c+c) gs = some m := by
    unfold decodeClock
    rw [g]
    change (if h : m.gates.Pairwise (fun u v => Disjoint u.support v.support)
      then some (⟨m.gates,h⟩ : Layer (Fin (r*c+r*c+c))) else none) = some m
    rw [dite_eq_left m.disjoint]
  change [gs].mapM (decodeClock _) = some [m]
  simp [valid]

/-- A mask bit is read from the actual source-derived incidence tape. -/
def sourceMask (src : Source) (i : Fin (bankSide src*bankSide src)) : Bool :=
  (sourceIncidence.output src.tape).read i.val

private theorem paddedMaskCode_eq (src : Source) :
    paddedMaskCode src = layerCode (bankSide src*bankSide src+bankSide src*bankSide src+bankSide src)
      (rowRecords 1 (fun i => (sourceMask src i).toNat)) := by
  have len : (sourceIncidence.output src.tape).length = bankSide src*bankSide src := by
    rw [sourceIncidence_length,pow_two]
  unfold paddedMaskCode sourceMask
  generalize e : sourceIncidence.output src.tape = input at len ⊢
  cases input with
  | mk n data =>
    change n = _ at len
    subst n
    simp only [Nat.mul_one]
    rfl

@[no_expose] noncomputable def paddedNative (src : Source) :
    Program (Fin (bankSide src*bankSide src+bankSide src*bankSide src+bankSide src)) :=
  [maskLayer (bankSide src) (bankSide src) (sourceMask src)] ++
    nativeProgram (bankSide src*bankSide src) (bankSide src) (bankSide src) ++
    [maskLayer (bankSide src) (bankSide src) (sourceMask src)]

theorem maskedParityCode_decode (src : Source) :
    (maskedParityCode src).decode = some (paddedNative src) := by
  let p := bankSide src
  let n := p*p
  let b := sourceMask src
  have m : (layerCode (n+n+p) (rowRecords 1 (fun i => (b i).toNat))).decode =
      some [maskLayer p p b] := maskLayer_decode p p b
  have g := schedule_decode n p p
  simp only [CircuitCode.decode] at m g
  change ((paddedMaskCode src).clocks ++ (schedule n p p).clocks ++
    (paddedMaskCode src).clocks).mapM (decodeClock (n+n+p)) = _
  rw [congrArg CircuitCode.clocks (paddedMaskCode_eq src)]
  change (layerCode (n+n+p) (rowRecords 1 (fun i => (b i).toNat))).clocks.mapM
    (decodeClock (n+n+p)) = _ at m
  change (schedule n p p).clocks.mapM (decodeClock (n+n+p)) = _ at g
  rw [List.mapM_append,List.mapM_append,m,g]
  rfl

private theorem relabel_trans {A B C : Type} (e : A ≃ B) (f : B ≃ C) (ψ : Ket A) :
    relabel (e.trans f) ψ = relabel f (relabel e ψ) := rfl

/-- XOR the selected copies into the private bank, ignoring the targets. -/
def maskMove {r c : ℕ} (bits : Fin (r*c) → Bool) (x : Bits (SourceWires (r*c) r c)) :
    Bits (SourceWires (r*c) r c) :=
  Sum.elim (x ∘ Sum.inl) (Sum.elim (x ∘ Sum.inr ∘ Sum.inl)
    (fun i => xor (x (.inr (.inr i))) (bits i && x (.inl i))))

theorem maskLayer_action (r c : ℕ) (bits : Fin (r*c) → Bool)
    (ψ : Ket (SourceWires (r*c) r c)) :
    run [maskLayer r c bits] (relabel (layout (r*c) r c) ψ) =
      relabel (layout (r*c) r c) (ψ ∘ maskMove bits) := by
  let chart := maskChart r c
  let e := maskNumber r c
  let l := TerminalSource.generatedLayer (maskOrigin bits)
  let program := parallel [l] ([] : Program (Fin c))
  let φ := relabel chart.symm ψ
  have action := rename_run e program φ
  have init : relabel e φ = relabel (layout (r*c) r c) ψ := by
    rw [show e = chart.trans (layout (r*c) r c) from rfl,relabel_trans]
    congr 1
    funext x
    simp [φ,relabel,Function.comp_def]
  have program_eq : program.map (Layer.rename e.toEmbedding) = [maskLayer r c bits] := by
    change [(parallelLayer l idle).rename e.toEmbedding] = _
    apply congrArg (fun x => [x])
    have same :
        ((parallelLayer l (idle : Layer (Fin c))).rename e.toEmbedding).gates =
          (maskLayer r c bits).gates := by
      have ren (g : Gate (Fin (r*c) ⊕ Fin (r*c))) :
          (g.rename (Function.Embedding.inl : (Fin (r*c) ⊕ Fin (r*c)) ↪
            ((Fin (r*c) ⊕ Fin (r*c)) ⊕ Fin c))).rename e.toEmbedding = g.rename (maskEmbed r c) := by
        cases g <;> simp [Gate.rename,Finset.map_map,e,maskEmbed]
      simp [maskLayer,l,parallelLayer,idle,Layer.rename,List.map_map,Function.comp_def,ren]
    generalize (parallelLayer l (idle : Layer (Fin c))).rename e.toEmbedding = H at same ⊢
    generalize maskLayer r c bits = J at same ⊢
    cases H
    cases J
    cases same
    rfl
  rw [program_eq,init,show e = chart.trans (layout (r*c) r c) from rfl,relabel_trans] at action
  rw [action]
  congr 1
  funext x
  let z := x ∘ chart
  let u := z ∘ Sum.inl
  let v := z ∘ Sum.inr
  have zu : Sum.elim u v = z := by
    funext j
    cases j <;> rfl
  change run program φ z = ψ (maskMove bits x)
  have slice := congrFun (Spectator.parallel_slice [l] φ v) u
  change run program φ (Sum.elim u v) = run [l] (Spectator.slice φ v) u at slice
  rw [zu] at slice
  rw [slice,show l = TerminalSource.generatedLayer (maskOrigin bits) from rfl,
    TerminalSource.generatedLayer_action,run_singleton,Scatter.layer_act]
  change ψ ((Sum.elim (Scatter.copyWord (maskOrigin bits) u) v) ∘ chart.symm) = _
  congr 1
  funext i
  rcases i with (a | (j | k))
  · rfl
  · rfl
  · cases h : bits k <;> simp [maskMove,Scatter.copyWord,maskOrigin,chart,maskChart,u,z,h]

/-- Interpret a clean occurrence bank on the physical register chart. -/
noncomputable def cleanOccurrences {r c : ℕ} (ψ : Ket (Fin (r*c) ⊕ Fin c)) :
    Ket (SourceWires (r*c) r c) := fun x =>
  if ∀ i, x (.inr (.inr i)) = false then
    ψ (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl)) else 0

/-- The triangular XOR performed by the clean masked gather. -/
noncomputable def maskedMove {r c : ℕ} (bits : Fin (r*c) → Bool) (x : Bits (Fin (r*c) ⊕ Fin c)) :
    Bits (Fin (r*c) ⊕ Fin c) :=
  Sum.elim (x ∘ Sum.inl) (fun j => xor (x (.inr j))
    (LinearWriteFast.parityAt (target r c) (fun i => bits i && x (.inl i)) j))

/-- On any rectangular incidence chart, load and erase the occurrence
bank around the native column gather. -/
theorem maskedParity_rect_clean (r c : ℕ) (b : Fin (r*c) → Bool) (ψ : Ket (Fin (r*c) ⊕ Fin c)) :
    run ([maskLayer r c b] ++ nativeProgram (r*c) r c ++ [maskLayer r c b])
      (relabel (layout (r*c) r c) (cleanOccurrences ψ)) =
      relabel (layout (r*c) r c) (cleanOccurrences (ψ ∘ maskedMove b)) := by
  let gather (x : Bits (SourceWires (r*c) r c)) : Bits (SourceWires (r*c) r c) :=
    Sum.elim (x ∘ Sum.inl) (LinearWriteFast.faninWord (target r c) (x ∘ Sum.inr))
  change run ([maskLayer r c b] ++ nativeProgram (r*c) r c ++ [maskLayer r c b])
    (relabel (layout (r*c) r c) (cleanOccurrences ψ)) = _
  rw [run_append,run_append,maskLayer_action,nativeProgram_action,maskLayer_action]
  congr 1
  funext x
  let z := maskMove b (gather (maskMove b x))
  have occ (i : Fin (r*c)) : z (.inr (.inr i)) = x (.inr (.inr i)) := by
    change xor (xor (x (.inr (.inr i))) (b i && x (.inl i))) (b i && x (.inl i)) = _
    cases x (.inr (.inr i)) <;> cases (b i && x (.inl i)) <;> rfl
  change cleanOccurrences ψ z = cleanOccurrences (ψ ∘ maskedMove b) x
  by_cases clean : ∀ i, x (.inr (.inr i)) = false
  · simp only [cleanOccurrences,occ,ite_eq_left clean,Function.comp_apply]
    congr 1
    funext j
    cases j with
    | inl i => rfl
    | inr k =>
      change xor (x (.inr (.inl k))) (LinearWriteFast.parityAt (target r c)
        (fun i => xor (x (.inr (.inr i))) (b i && x (.inl i))) k) = _
      simp only [clean,Bool.false_xor]
      rfl
  · simp only [cleanOccurrences,occ,ite_eq_right clean]

/-- All occurrence wires return to zero, while the target bank is
XORed coherently. This holds for arbitrary joint logical amplitudes. -/
theorem maskedParity_clean (src : Source) :
    let p := bankSide src
    let n := p*p
    let b := sourceMask src
    ∀ ψ : Ket (Fin n ⊕ Fin p),
      run (paddedNative src) (relabel (layout n p p) (cleanOccurrences ψ)) =
        relabel (layout n p p) (cleanOccurrences (ψ ∘ maskedMove b)) :=
  maskedParity_rect_clean (bankSide src) (bankSide src) (sourceMask src)

theorem paddedNative_depth (src : Source) : depth (paddedNative src) = 5 := by
  simp only [paddedNative,depth,List.length_append,List.length_singleton]
  have g := nativeProgram_depth (bankSide src*bankSide src) (bankSide src) (bankSide src)
  exact congrArg (fun n => 1+n+1) g

/-- The padded rows have the standard clean ancillary encoding. -/
theorem cleanOccurrences_eq {r c : ℕ} (ψ : Ket (Fin (r*c) ⊕ Fin c)) :
    cleanOccurrences ψ = relabel (Equiv.sumAssoc (Fin (r*c)) (Fin c) (Fin (r*c))) (cleanInput ψ) := by
  funext x
  unfold cleanOccurrences relabel cleanInput
  have same : (x ∘ (Equiv.sumAssoc (Fin (r*c)) (Fin c) (Fin (r*c)))) ∘ Sum.inl =
      Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl) := by
    funext j
    cases j <;> rfl
  rw [same]
  by_cases h : ∀ i, x (.inr (.inr i)) = false <;> simp [Function.comp_apply,h]

/-- Column parity reads precisely its row-major incidence entries. -/
theorem parityAt_column (r c : ℕ) (v : Fin (r*c) → Bool) (j : Fin c) :
    LinearWriteFast.parityAt (target r c) v j =
      Nat.bodd (∑ i : Fin r, (v (finProdFinEquiv (i,j))).toNat) := by
  let e : Fin r ↪ Fin (r*c) := ⟨fun i => finProdFinEquiv (i,j),fun i k h =>
    congrArg Prod.fst ((finProdFinEquiv : Fin r × Fin c ≃ Fin (r*c)).injective h)⟩
  have fiber : (Finset.univ.filter (fun i : Fin (r*c) => target r c i = j)) = Finset.univ.map e := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    let x := (finProdFinEquiv : Fin r × Fin c ≃ Fin (r*c)).symm k
    constructor
    · intro hit
      have eq : x.2 = j := hit
      refine ⟨x.1,?_⟩
      change finProdFinEquiv (x.1,j) = k
      rw [← eq]
      exact (finProdFinEquiv : Fin r × Fin c ≃ Fin (r*c)).apply_symm_apply k
    · rintro ⟨i,rfl⟩
      change ((finProdFinEquiv : Fin r × Fin c ≃ Fin (r*c)).symm (finProdFinEquiv (i,j))).2 = j
      rw [Equiv.symm_apply_apply]
  simp only [LinearWriteFast.parityAt,DepthReduction.Manuscript.Pair.parity_map_eq_bodd,
    Finset.sum_map_toList,fiber,Finset.sum_map]
  rfl

theorem maskedMove_column {r c : ℕ} (bits : Fin (r*c) → Bool)
    (x : Bits (Fin (r*c) ⊕ Fin c)) (j : Fin c) :
    maskedMove bits x (.inr j) = xor (x (.inr j))
      (Nat.bodd (∑ i : Fin r, (bits (finProdFinEquiv (i,j)) &&
        x (.inl (finProdFinEquiv (i,j)))).toNat)) := by
  rw [maskedMove,Sum.elim_inr,parityAt_column]

/-- Reading the actual generated program yields a five-clock clean
masked gather on the shared copy, occurrence and target layout. -/
theorem emitSourceMaskedParity_roundtrip (src : Source) :
    let p := bankSide src
    let n := p*p
    read ((emitSourceMaskedParity.output src.tape).toList) =
      some ⟨n+n+p, paddedNative src⟩ ∧ depth (paddedNative src) = 5 ∧
      ∀ ψ : Ket (Fin n ⊕ Fin p),
        run (paddedNative src) (relabel (layout n p p) (cleanOccurrences ψ)) =
          relabel (layout n p p) (cleanOccurrences (ψ ∘ maskedMove (sourceMask src))) := by
  refine ⟨?_,paddedNative_depth src,maskedParity_clean src⟩
  rw [emitSourceMaskedParity_output,Input.toList_ofList,read_bits,maskedParityCode_decode]
  rfl

end DepthReduction.Uniform.ShorParityEmit

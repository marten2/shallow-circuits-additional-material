module

public import DepthReduction.Uniform.TerminalMergePrepSwapGlobalFamily
public import DepthReduction.Uniform.TerminalMergePrepSwapInnerNative
public import DepthReduction.Uniform.TerminalMergePrepSwapOuterNative
public import DepthReduction.Uniform.TerminalMergeWidthEmit

/-! # Emit the complete manuscript swap on the canonical resource chart -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData CircuitCode TerminalInput
  TerminalCompose TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks SerializedCircuitSerial ShorParityEmit TerminalOrigins Paper.Composition Efficient

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- The two controlled writes reuse the same clean tail. The Bell clocks only
read the original prefix, including the original pair resources. -/
@[no_expose] def rawPrepSwapSchedule (bound : ℕ) (oldWidth : Query) : Transducer :=
  let outer := rawOuterSwapNative bound oldWidth
  let inner := rawInnerSwapNative bound oldWidth
  let w := maximumCircuitWidth outer inner
  let o := prefixCircuitEmitter outer w
  let i := prefixCircuitEmitter inner w
  let b := prefixCircuitEmitter (rawPrepBellSerializer false bound oldWidth) w
  let r := prefixCircuitEmitter (rawPrepBellSerializer true bound oldWidth) w
  serialGen (serialGen (serialGen o b) i) r

private theorem prepBell_rename {c : ActiveChain} {m n : ℕ} (place : Res c ↪ Fin m) (e : Fin m ↪ Fin n)
    (bound stride : ℕ) (inv : Bool) :
    (physicalPrepBell place bound stride inv).map (Layer.rename e) =
      physicalPrepBell (place.trans e) bound stride inv := by
  have row (h : Bool) : (physicalPrepBellLayer place bound stride h).rename e =
      physicalPrepBellLayer (place.trans e) bound stride h := by
    apply layer_eq_of_gates
    simp only [physicalPrepOuterPairLayer,Layer.rename,List.map_map,Function.comp_def]
    apply List.map_congr_left
    rintro ⟨J,τ⟩ _
    cases h <;> rfl
  simp only [physicalPrepBell,List.map_cons,List.map_nil,row]

theorem readWidth_le_length (bs : List Bool) {n : ℕ} (p : Program (Fin n))
    (decoded : read bs = some ⟨n,p⟩) : n ≤ bs.length := by
  cases e : parse bs with
  | none => simp [CircuitCode.read,e] at decoded
  | some c =>
    cases d : c.decode with
    | none => simp [CircuitCode.read,e,d] at decoded
    | some v =>
      have eq : (⟨c.width,v⟩ : Σ n, Program (Fin n)) = ⟨n,p⟩ := by
        simpa [CircuitCode.read,e,d] using decoded
      have wide : c.width = n := congrArg Sigma.fst eq
      rw [← wide,parse_bytes _ _ e]
      change c.width ≤ (putNat c.width ++ _).length
      simp [putNat]

/-- The first preparation's four swap stages are emitted directly from the raw
merge operand. Both native writes return their temporary workspace to zero. -/
theorem rawPrepSwapSchedule_exact (bound : ℕ) (oldWidth : Query) (s : RoundState)
    (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (bounded : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (symbolic : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun x : s.chain.Register => name x.val))))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let rows := factorExpandedBanks h
    let old := fun x : s.chain.Register => name x.val
    let oldInj := inj.comp (Subtype.val_injective (p := fun x => x ∈ s.chain.wires))
    let original : Res s.chain ↪ Fin (CanonicalMergeOldWidth s) :=
      Function.Embedding.inr.trans (alignedPrepAmbient s h rows (factorExpandedBanks_perm h) old oldInj).toEmbedding
    let place := canonicalSwapResources s original
    ∃ (N : ℕ) (P : Program (Fin N)) (fits : CanonicalMergeWidth s ≤ N),
      read ((rawPrepSwapSchedule bound oldWidth).output t).toList = some ⟨N,P⟩ ∧ depth P ≤ 34 ∧
      N < (t.length+2)^(rawPrepSwapSchedule bound oldWidth).lengthQuery.outputDegree ∧
      ∀ φ : ∀ J : Fin (nPairs s.chain), Ket (pairData s.chain J).Res,
        ∀ rest : Ket (Fin (CanonicalMergeWidth s)), IndependentOfPairs s.chain place rest →
        let L := writePrefixLayout (CanonicalMergeWidth s) N fits
        run P (relabel L (cleanInput (cleanPairAmps s.chain place φ rest))) =
          relabel L (cleanInput (cleanPairAmps s.chain place
            (fun J => (pairData s.chain J).onRes (pairData s.chain J).uSwOp (φ J)) rest)) := by
  classical
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let rows := factorExpandedBanks h
  let old : c.Register → ℕ := fun x => name x.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let m := CanonicalMergeWidth s
  let original : Res c ↪ Fin (CanonicalMergeOldWidth s) :=
    Function.Embedding.inr.trans (alignedPrepAmbient s h rows (factorExpandedBanks_perm h) old oldInj).toEmbedding
  let lift := logicalEmbedding (CanonicalMergeOldWidth s)
    (catalystTotalWidth c canonicalSeedWidth + catalystTotalWidth c canonicalWorkWidth)
  let place := canonicalSwapResources s original
  obtain ⟨p,o,_,oRead,oDepth,_,_,oAction⟩ :=
    rawOuterSwapNative_exact bound oldWidth s name inj cuts table hd hro bounded h symbolic oldExact
  obtain ⟨q,i,_,iRead,iDepth,_,_,iAction⟩ :=
    rawInnerSwapNative_exact bound oldWidth s name inj cuts table hd hro bounded h symbolic oldExact
  let u := m+(bankSlots p).length
  let v := m+(bankSlots q).length
  let N := max u v
  have uFit : u ≤ N := le_max_left ..
  have vFit : v ≤ N := le_max_right ..
  have mFit : m ≤ N := (Nat.le_add_right _ _).trans uFit
  have oldFit : CanonicalMergeOldWidth s ≤ N := (Nat.le_add_right _ _).trans mFit
  let outer := rawOuterSwapNative bound oldWidth
  let inner := rawInnerSwapNative bound oldWidth
  let w := maximumCircuitWidth outer inner
  have wide : w.eval t 0 = N := maximumCircuitWidth_eval outer inner t o i oRead iRead 0
  let b := fun inv => physicalPrepBell original bound (t.length+1) inv
  let O := o.map (Layer.rename (Fin.castLEEmb uFit))
  let I := i.map (Layer.rename (Fin.castLEEmb vFit))
  let e := Fin.castLEEmb mFit
  let B := fun inv => (physicalPrepBell place bound (t.length+1) inv).map (Layer.rename e)
  have liftEq : (Fin.castLEEmb oldFit : Fin (CanonicalMergeOldWidth s) ↪ Fin N) = lift.trans e := by
    ext j
    rfl
  have bRead (inv : Bool) : read ((prefixCircuitEmitter (rawPrepBellSerializer inv bound oldWidth) w).output t).toList =
      some ⟨N,B inv⟩ := by
    have bytes := rawPrepBellSerializer_output inv bound oldWidth s name inj cuts table hd hro
      bounded h symbolic oldExact
    have lifted := prefixCircuitEmitter_output (rawPrepBellSerializer inv bound oldWidth) w t (b inv) oldFit bytes wide
    have changeChart : (b inv).map (Layer.rename (Fin.castLEEmb oldFit)) = B inv := by
      rw [liftEq,← Pair.map_rename_rename,prepBell_rename] <;> rfl
    rw [lifted,changeChart,Input.toList_ofList,read_encode_bits]
  let P := ((O ++ B false) ++ I) ++ B true
  have emitted : read ((rawPrepSwapSchedule bound oldWidth).output t).toList = some ⟨N,P⟩ := by
    change read ((serialGen
      (serialGen (serialGen (prefixCircuitEmitter outer w)
        (prefixCircuitEmitter (rawPrepBellSerializer false bound oldWidth) w))
        (prefixCircuitEmitter inner w)) (prefixCircuitEmitter (rawPrepBellSerializer true bound oldWidth) w)).output t).toList = _
    exact serialGen_read _ _ t N _ _ (serialGen_read _ _ t N _ _ (serialGen_read _ _ t N _ _
      (prefixCircuitEmitter_read outer w t o uFit oRead wide) (bRead false))
      (prefixCircuitEmitter_read inner w t i vFit iRead wide)) (bRead true)
  refine ⟨N,P,mFit,emitted,?_,?_,?_⟩
  · change (((O ++ B false) ++ I) ++ B true).length ≤ 34
    have bDepth (inv : Bool) : (B inv).length = 2 := rfl
    simp only [List.length_append,bDepth,O,I,List.length_map]
    change depth o + 2 + depth i + 2 ≤ 34
    omega
  · have size := (rawPrepSwapSchedule bound oldWidth).output_length_lt t
    have widthBound : N ≤ ((rawPrepSwapSchedule bound oldWidth).output t).length := by
      simpa only [Input.toList,List.length_ofFn] using readWidth_le_length _ P emitted
    exact widthBound.trans_lt size
  · intro φ rest independent
    let initial := cleanPairAmps c place φ rest
    let outerResult := initial ∘ globalSwapMove c false place
    let bellResult := run (physicalPrepBell place bound (t.length+1) false) outerResult
    let innerResult := bellResult ∘ globalSwapMove c true place
    let final := run (physicalPrepBell place bound (t.length+1) true) innerResult
    let L := writePrefixLayout m N mFit
    have outerAction : run O (relabel L (cleanInput initial)) = relabel L (cleanInput outerResult) :=
      prefixCircuit_clean uFit (bankNumbering p) o initial outerResult (oAction initial)
    have firstBell : run (B false) (relabel L (cleanInput outerResult)) = relabel L (cleanInput bellResult) :=
      prefixCircuit_logical mFit _ outerResult
    have innerAction : run I (relabel L (cleanInput bellResult)) = relabel L (cleanInput innerResult) :=
      prefixCircuit_clean vFit (bankNumbering q) i bellResult innerResult (iAction bellResult)
    have lastBell : run (B true) (relabel L (cleanInput innerResult)) = relabel L (cleanInput final) :=
      prefixCircuit_logical mFit _ innerResult
    change run (((O ++ B false) ++ I) ++ B true) (relabel L (cleanInput initial)) =
      relabel L (cleanInput (cleanPairAmps c place
        (fun J => (pairData c J).onRes (pairData c J).uSwOp (φ J)) rest))
    rw [run_append,run_append,run_append,outerAction,firstBell,innerAction,lastBell]
    have bellEq := physicalPrepSwap_cleanPairAmps place bound (t.length+1)
      (fun J d => Width.k2_le bounded J.val d)
      (fun J => (allocationBank_fits true c name cuts hd hro J.val).trans (Nat.le_succ _)) φ rest independent
    exact congrArg (fun state => relabel L (cleanInput state)) bellEq

theorem rawPrepSwapSchedule_workspace (bound : ℕ) (oldWidth : Query) :
    ∃ C, ∀ n, (rawPrepSwapSchedule bound oldWidth).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawPrepSwapSchedule bound oldWidth).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver

module

public import DepthReduction.Uniform.TerminalMergeParallelRead
public import DepthReduction.Uniform.TerminalMergeCollectedTransfer
public import DepthReduction.Uniform.InversePaddedNativeDecoded

/-! # Emitting the batched preparation and inverse on a dense ordinary chart -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit CircuitCode Circuit.FamilyPreparation Exact.ParallelKetFamilies
  Manuscript.Pair ShorIntervalSource TerminalSeedSerialize TerminalSerializedChain TerminalNamedCut

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem parallelRenameLayer {A B C D : Type} [DecidableEq A] [DecidableEq B]
    [DecidableEq C] [DecidableEq D] (e : A ≃ C) (f : B ≃ D) (l : Layer A) (r : Layer B) :
    (parallelLayer l r).rename (Equiv.sumCongr e f).toEmbedding =
      parallelLayer (l.rename e.toEmbedding) (r.rename f.toEmbedding) := by
  simp only [parallelLayer, Layer.rename, Layer.mk.injEq, List.map_append, List.map_map]
  congr 1
  all_goals
    apply List.map_congr_left
    intro g _
    simp only [Function.comp_apply,gate_rename_rename]
    rfl

private theorem parallelRename {A B C D : Type} [DecidableEq A] [DecidableEq B]
    [DecidableEq C] [DecidableEq D] (e : A ≃ C) (f : B ≃ D) (p : Program A) (q : Program B) :
    (parallel p q).map (Layer.rename (Equiv.sumCongr e f).toEmbedding) =
      parallel (p.map (Layer.rename e.toEmbedding)) (q.map (Layer.rename f.toEmbedding)) := by
  have idleEq {X Y : Type} [DecidableEq X] [DecidableEq Y] (g : X ↪ Y) :
      (idle : Layer X).rename g = (idle : Layer Y) := rfl
  induction p generalizing q with
  | nil => simp [parallel,List.map_map,Function.comp_def,parallelRenameLayer,idleEq]
  | cons l p ih =>
    cases q with
    | nil => simp [parallel,List.map_map,Function.comp_def,parallelRenameLayer,idleEq]
    | cons r q => simp [parallel,parallelRenameLayer,ih]

private theorem renameRefl {W : Type} [DecidableEq W] (p : Program W) :
    p.map (Layer.rename (Equiv.refl _).toEmbedding) = p := by
  have gates : Gate.rename (Equiv.refl W).toEmbedding = id := by
    funext g
    cases g <;> simp [Gate.rename]
  have layers : Layer.rename (Equiv.refl W).toEmbedding = id := by
    funext l
    cases l
    simp only [Layer.rename,gates,List.map_id_fun,id_eq]
  simp only [layers,List.map_id_fun,id_eq]

private theorem castCircuitSigma {a b : ℕ} (same : a = b) (p : Program (Fin a)) :
    (⟨a,p⟩ : (w : ℕ) × Program (Fin w)) =
      ⟨b,p.map (Layer.rename (finCongr same).toEmbedding)⟩ := by
  subst b
  simp only [finCongr_refl,renameRefl]

section Fold

variable {I : Type} (w : I → ℕ)

/-- Width of consecutive independently emitted blocks, in source order. -/
def prepFoldWidth (is : List I) : ℕ := (is.map w).sum

def prepFoldLayout : (is : List I) → Bundle (fun i => Fin (w i)) is ≃ Fin (prepFoldWidth w is)
  | [] => by
    change Empty ≃ Fin 0
    exact Equiv.equivOfIsEmpty _ _
  | i::is => (Equiv.sumCongr (Equiv.refl _) (prepFoldLayout is)).trans finSumFinEquiv

variable [DecidableEq I]

private theorem prepFoldLayout_val : ∀ (is : List I) (_nd : is.Nodup)
    (x : Bundle (fun i => Fin (w i)) is),
    let i := index (fun i => Fin (w i)) is x
    (prepFoldLayout w is x).val = (is.take (is.idxOf i.1) |>.map w).sum + i.2.val
  | [],_,x => nomatch x
  | i::is,nd,.inl x => by
      change x.val = _
      simp [index]
  | i::is,nd,.inr x => by
      let v := index (fun i => Fin (w i)) is x
      have ne : v.1 ≠ i := fun same => (List.nodup_cons.mp nd).1
        (same ▸ index_mem (fun i => Fin (w i)) is x)
      change w i + (prepFoldLayout w is x).val =
        (((i::is).take ((i::is).idxOf v.1)).map w).sum + v.2.val
      rw [List.idxOf_cons_ne _ ne.symm,List.take_succ_cons,List.map_cons,List.sum_cons]
      rw [prepFoldLayout_val is (List.nodup_cons.mp nd).2 x,Nat.add_assoc]

/-- At a fixed number of rounds, the local decoded byte streams are
placed on consecutive subregisters and zipped, preserving gate order. -/
def prepFoldEmitter (localEmitter : I → Transducer) : List I → Transducer
  | [] => idleFrame (smallQuery 0)
  | i::is => parallelDecodedEmitter (localEmitter i) (prepFoldEmitter localEmitter is)

omit [DecidableEq I] in
theorem prepFoldEmitter_read (p : (i : I) → Program (Fin (w i))) (localEmitter : I → Transducer)
    (t : Input) (is : List I)
    (localRead : ∀ i ∈ is, read ((localEmitter i).output t).toList = some ⟨w i,p i⟩) :
    read ((prepFoldEmitter localEmitter is).output t).toList =
      some ⟨prepFoldWidth w is,(runTogether (fun i => Fin (w i)) p is).map
        (Layer.rename (prepFoldLayout w is).toEmbedding)⟩ := by
  induction is with
  | nil =>
    have zero := idleFrame_output (smallQuery 0) t
    rw [prepFoldEmitter,zero,Input.toList_ofList,read_bits]
    rfl
  | cons i is ih =>
    rw [prepFoldEmitter]
    have right := ih (fun j hj => localRead j (List.mem_cons_of_mem _ hj))
    rw [parallelDecodedEmitter_read _ _ t (p i) _ (localRead i List.mem_cons_self) right]
    congr 2
    change (parallel (p i) ((runTogether (fun i => Fin (w i)) p is).map _)).map _ =
      (parallel (p i) (runTogether (fun i => Fin (w i)) p is)).map _
    have chart := parallelRename (Equiv.refl (Fin (w i))) (prepFoldLayout w is) (p i)
      (runTogether (fun i => Fin (w i)) p is)
    rw [renameRefl] at chart
    rw [← chart,map_rename_rename]
    rfl

end Fold

section FinFamily

variable {k : ℕ} (w : Fin k → ℕ)

private theorem prepFoldWidth_finRange : prepFoldWidth w (List.finRange k) = ∑ i, w i := by
  rw [prepFoldWidth,← List.ofFn_eq_map,List.sum_ofFn]

private theorem take_map_width (i : Fin k) :
    ((List.finRange k).take i.val |>.map w).sum = ∑ j : Fin i.val, w (Fin.castLE i.isLt.le j) := by
  have eq : ((List.finRange k).take i.val).map w =
      (List.finRange i.val).map (fun j => w (Fin.castLE i.isLt.le j)) := by
    apply List.ext_getElem (by simp)
    intro j h h'
    simp [Fin.castLE]
  rw [eq,← List.ofFn_eq_map,List.sum_ofFn]

private theorem prepFoldIndexed {q : (i : Fin k) → Program (Fin (w i))} :
    (runTogether (fun i => Fin (w i)) q (List.finRange k)).map
        (Layer.rename ((prepFoldLayout w (List.finRange k)).trans
            (finCongr (prepFoldWidth_finRange w))).toEmbedding) =
      (orderedFamily (List.finRange k) (List.nodup_finRange _) q).map
        (Layer.rename (finSigmaFinEquiv (n := w)).toEmbedding) := by
  classical
  rw [orderedFamily,FamilyPreparation.program,parallel_nil_eq,map_rename_rename,map_rename_rename]
  apply congrArg (fun e => List.map (Layer.rename e) _)
  ext x
  have chart : FamilyPreparation.layout _ (Function.Embedding.refl _) (List.finRange k)
      (List.nodup_finRange _) (.inl x) =
      index (fun i => Fin (w i)) (List.finRange k) x := by
    exact Manuscript.Pair.layout_inl _ _ _ _ x
  simp only [Function.Embedding.trans_apply,Function.Embedding.inl_apply,Equiv.toEmbedding_apply,
    Equiv.trans_apply,finCongr_apply,Fin.val_cast,chart]
  rw [prepFoldLayout_val w _ (List.nodup_finRange _) x,finSigmaFinEquiv_apply]
  simp only [List.idxOf_finRange,take_map_width]

end FinFamily

section Source

variable {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
  (k : ℕ)

@[no_expose] def ordinaryStagedPreparationEmitter (k : ℕ) : Transducer :=
  parallelDecodedEmitter (idleFrame (logicalWidthQuery))
    (prepFoldEmitter ordinaryRoundPreparation (List.range k))

theorem ordinaryStagedPreparationEmitter_read :
    read ((ordinaryStagedPreparationEmitter k).output (Input.ofList (encode p).bits)).toList =
      some ⟨n + ∑ i, preparationBlockWidth (ordinaryPreparationSet p ord k) i,
        preparationFamilyProgram (ordinaryPreparationSet p ord k) n⟩ := by
  let t := Input.ofList (encode p).bits
  let ops := ordinaryPreparationSet p ord k
  let w := preparationBlockWidth ops
  let q : (i : Fin k) → Program (Fin (w i)) := fun i => (ops i).decoded.program
  have bytes (i : Fin k) (member : i ∈ List.finRange k) :
      read ((ordinaryRoundPreparation i.val).output t).toList = some ⟨w i,q i⟩ := by
    rw [ordinaryRoundPreparation_output p ord i]
    exact (ops i).decoded.readable
  have streams : prepFoldEmitter ordinaryRoundPreparation (List.range k) =
      prepFoldEmitter (fun i : Fin k => ordinaryRoundPreparation i.val) (List.finRange k) := by
    rw [← List.map_coe_finRange_eq_range]
    generalize List.finRange k = l
    induction l with
    | nil => rfl
    | cons i is ih => simp only [List.map_cons,prepFoldEmitter,ih]
  have idle : read ((idleFrame logicalWidthQuery).output t).toList = some ⟨n,([] : Program (Fin n))⟩ := by
    rw [idleFrame_output,show logicalWidthQuery.eval t 0 = n from readFirstUnary _ _,Input.toList_ofList]
    exact read_encode_bits []
  rw [ordinaryStagedPreparationEmitter,streams,
    parallelDecodedEmitter_read _ _ t [] _ idle (prepFoldEmitter_read w q _ t _ bytes)]
  apply congrArg some
  rw [castCircuitSigma (congrArg (n+·) (prepFoldWidth_finRange w)),map_rename_rename]
  congr 1
  let e : Fin (∑ i, w i) ↪ Fin (n + ∑ i, w i) :=
    Function.Embedding.inr.trans finSumFinEquiv.toEmbedding
  have address : Function.Embedding.inr.trans (preparationFamilyLayout ops n).toEmbedding =
      (finSigmaFinEquiv (n := w)).toEmbedding.trans e := by
    ext x
    rfl
  change _ = (parallel ([] : Program (Fin n)) (orderedFamily (List.finRange k)
    (List.nodup_finRange _) q)).map (Layer.rename (preparationFamilyLayout ops n).toEmbedding)
  simp only [nil_parallel_eq,map_rename_rename]
  rw [address]
  conv_rhs => rw [← map_rename_rename,← prepFoldIndexed w (q := q),map_rename_rename]
  apply congrArg (fun emb => List.map (Layer.rename emb) _)
  ext x
  rfl

/-- Preparations act on the original input and local staging prefix;
permanent resources, seed wires and copy wires remain idle. -/
abbrev ordinaryDensePrepPrefix :
    Fin (n + ∑ i, preparationBlockWidth (ordinaryPreparationSet p ord k) i) ↪
      Fin (ordinaryCollectedDenseWidth p ord k) :=
  Fin.castLEEmb ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

def ordinaryDensePrepProgram : Program (Fin (ordinaryCollectedDenseWidth p ord k)) :=
  (preparationFamilyProgram (ordinaryPreparationSet p ord k) n).map
    (Layer.rename (ordinaryDensePrepPrefix p ord k))

@[no_expose] def ordinaryDensePrepEmitter (k : ℕ) : Transducer :=
  prefixCircuitEmitter (ordinaryStagedPreparationEmitter k) (ordinaryDenseWidthQuery k)

theorem ordinaryDensePrepEmitter_read :
    read ((ordinaryDensePrepEmitter k).output (Input.ofList (encode p).bits)).toList =
      some ⟨ordinaryCollectedDenseWidth p ord k,ordinaryDensePrepProgram p ord k⟩ :=
  prefixCircuitEmitter_read _ _ _ _ _ (ordinaryStagedPreparationEmitter_read p ord k)
    (ordinaryDenseWidthQuery_eval p ord k 0)

/-- The same compiler-generated preparation records are read in reverse
order, with exact native phase corrections, on precisely the same wires. -/
@[no_expose] def ordinaryDenseUnprepEmitter (k : ℕ) : Transducer :=
  InversePaddedNative.emit (ordinaryDensePrepEmitter k)
    (declaredCircuitWidth (ordinaryDensePrepEmitter k))

theorem ordinaryDenseUnprepEmitter_read :
    read ((ordinaryDenseUnprepEmitter k).output (Input.ofList (encode p).bits)).toList =
      some ⟨ordinaryCollectedDenseWidth p ord k,
        InversePaddedNative.program (ordinaryDensePrepProgram p ord k)⟩ :=
  InversePaddedNative.emit_read_of_read _ _ _ (ordinaryDensePrepEmitter_read p ord k)

theorem ordinaryDensePrep_depth :
    depth (ordinaryDensePrepProgram p ord k) ≤ 62 + catDepth 12 := by
  change ((preparationFamilyProgram _ n).map (Layer.rename _)).length ≤ _
  rw [List.length_map]
  exact (preparationFamily_exact (ordinaryPreparationSet p ord k) n
    (NativeBank.basis fun _ => false)).1

theorem ordinaryDenseUnprep_depth :
    depth (InversePaddedNative.program (ordinaryDensePrepProgram p ord k)) ≤ 4 * (62 + catDepth 12) := by
  rw [InversePaddedNative.program_depth]
  exact Nat.mul_le_mul_left _ (ordinaryDensePrep_depth p ord k)

theorem ordinaryDensePrep_width :
    ordinaryCollectedDenseWidth p ord k <
      ((encode p).bits.length+2)^(ordinaryDensePrepEmitter k).lengthQuery.outputDegree := by
  let t := Input.ofList (encode p).bits
  let m := ordinaryDensePrepEmitter k
  have raw : ordinaryCollectedDenseWidth p ord k ≤ (m.output t).length := by
    simpa only [Input.toList,List.length_ofFn] using
      readWidth_le_length _ _ (ordinaryDensePrepEmitter_read p ord k)
  exact raw.trans_lt (m.output_length_lt t)

/-- The emitted boundaries are adjoints on the entire dense register.
Unused work and idle wires may carry an arbitrary joint state. -/
theorem ordinaryDensePrep_cancel (ψ : Ket (Fin (ordinaryCollectedDenseWidth p ord k))) :
    run (InversePaddedNative.program (ordinaryDensePrepProgram p ord k))
      (run (ordinaryDensePrepProgram p ord k) ψ) = ψ :=
  InversePaddedNative.program_cancel _ _

/-- Separately eliminate the numerical prefix embedding on the semantic chart.
This preserves the precise stage of the existing routed preparation program. -/
theorem ordinaryDensePrep_chart :
    (ordinaryDensePrepProgram p ord k).map (Layer.rename (ordinaryDenseCollectedChart p ord k)) =
      (preparationFamilyProgram (ordinaryPreparationSet p ord k) n).map
        (Layer.rename ((Fin.castLEEmb (Nat.le_add_right _ _)).trans Function.Embedding.inl)) := by
  unfold ordinaryDensePrepProgram
  rw [map_rename_rename]
  apply congrArg (fun e => List.map (Layer.rename e) _)
  have chart := ordinaryDenseTransferPrefix_chart p ord k
  have lift : ordinaryDensePrepPrefix p ord k =
      (Fin.castLEEmb (Nat.le_add_right _ _)).trans (ordinaryDenseTransferPrefix p ord k) := by
    ext x
    rfl
  change (ordinaryDensePrepPrefix p ord k).trans (ordinaryDenseCollectedChart p ord k) = _
  rw [lift,Function.Embedding.trans_assoc,chart]

theorem ordinaryStagedPreparationEmitter_eq (k : ℕ) :
    ordinaryStagedPreparationEmitter k = parallelDecodedEmitter (idleFrame logicalWidthQuery)
      (prepFoldEmitter ordinaryRoundPreparation (List.range k)) := by
  rw [ordinaryStagedPreparationEmitter]

theorem ordinaryDensePrepEmitter_eq (k : ℕ) :
    ordinaryDensePrepEmitter k =
      prefixCircuitEmitter (ordinaryStagedPreparationEmitter k) (ordinaryDenseWidthQuery k) := by
  rw [ordinaryDensePrepEmitter]

end Source

end

end DepthReduction.Uniform.TerminalMergeReceiver

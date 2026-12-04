module

public import DepthReduction.Exact.CatalyticQFTDecoder
public import DepthReduction.Exact.CatalyticQFTReadout
public import DepthReduction.Exact.ParallelKetFamilies
public import DepthReduction.CircuitInverseCompact

@[expose] public section

namespace DepthReduction.Exact.CatalyticQFT

open Circuit ThresholdLayer

noncomputable section

/-- Use computational one for the plus outcome. Moving the polarity
flip through the final H combines it with the basis phase gates. -/
def plusReadout (y : Bool) : Program Unit :=
  serial (if y then [.S (),.H ()] else [.S (),.S (),.H ()])

theorem plusReadout_action (y plus : Bool) (z : ℂ) :
    run (plusReadout y) (wireInput z) (fun _ => plus) =
      readoutAmplitude y plus z := by
  cases y <;> cases plus <;>
    simp [plusReadout,run_serial,sweep_cons,Gate.act,Slots.H,Slots.phase,wireInput,
      readoutAmplitude,Function.update_self,← mul_assoc,Complex.I_mul_I] <;>
    ring_nf <;> rw [pow_two Slots.scale,Slots.scale_sq] <;> ring

def transcriptLayout (m s : ℕ) : (Σ _ : Transcript m s, Unit) ≃ Transcript m s where
  toFun := Sigma.fst
  invFun i := ⟨i,()⟩
  left_inv := fun ⟨_,()⟩ => rfl
  right_inv _ := rfl

/-- All X/Y basis changes and the plus-result polarity conversion,
placed on the same transcript register as the decoder. -/
def batchReadout (m s : ℕ) : Program (Transcript m s) :=
  (ParallelKetFamilies.family (fun i : Transcript m s => plusReadout i.2.1)).map
    (Circuit.Layer.rename (transcriptLayout m s).toEmbedding)

def sampleInput (m s u : ℕ) : Ket (Transcript m s) :=
  fun x => ∏ i : Transcript m s, wireInput (wirePhase u i.1) (fun _ => x i)

def transcriptAmplitude (m s u : ℕ) : Ket (Transcript m s) :=
  fun x => ∏ i : Transcript m s, readoutAmplitude i.2.1 (x i) (wirePhase u i.1)

theorem batchReadout_depth (m s : ℕ) : depth (batchReadout m s) ≤ 3 := by
  change (List.map _ _).length ≤ 3
  rw [List.length_map]
  apply ParallelKetFamilies.depth_family
  intro i
  cases i.2.1 <;> simp [plusReadout,depth,serial]

theorem batchReadout_action (m s u : ℕ) :
    run (batchReadout m s) (sampleInput m s u) = transcriptAmplitude m s u := by
  let e := transcriptLayout m s
  let φ (i : Transcript m s) := wireInput (wirePhase u i.1)
  have input : sampleInput m s u = relabel e (ParallelKetFamilies.productKet φ) := rfl
  rw [input,batchReadout,rename_run,ParallelKetFamilies.family_exact]
  funext x
  apply Finset.prod_congr rfl
  intro i _
  change run (plusReadout i.2.1) (wireInput (wirePhase u i.1)) (fun _ => x i) = _
  exact plusReadout_action i.2.1 (x i) _

/-- The placed coherent amplitudes have exactly the certified trial weights. -/
theorem transcriptAmplitude_probability (m s u : ℕ) (x : Transcript m s → Bool) :
    ‖transcriptAmplitude m s u x‖^2 =
      ∏ i : Transcript m s, readoutProbability i.2.1 (x i) (wirePhase u i.1) := by
  simp only [transcriptAmplitude,norm_prod,Finset.prod_pow,readoutProbability]

/-- The placed readout followed by the clean decoder retains every
transcript amplitude, with an XOR-written label and all private work zero.
The target can be any ket, including an arbitrary label superposition. -/
theorem coherent_estimator :
    ∃ C E, ∀ m s,
      ∃ (R : Paper.Composition.Register) (p : Program ((Transcript m s ⊕ Fin m) ⊕ R.Wire)),
        depth p ≤ 3+21*(35*Manuscript.depthBound+119) ∧
        Fintype.card R.Wire ≤ decoderIntermediate m s +
          (decoderIntermediate m s+m)*(C*(2*(m+s)+9)^E) ∧
        ∀ u (φ : Ket (Fin m)),
          run p (cleanInput (tensor (sampleInput m s u) φ)) =
            cleanInput ((tensor (transcriptAmplitude m s u) φ) ∘
              writeMove (fun x => decodeTranscript (fun j i => x (j,false,i)) (fun j i => x (j,true,i)))) := by
  obtain ⟨C,E,H⟩ := decoder_oracle
  refine ⟨C,E,fun m s => ?_⟩
  obtain ⟨R,p,d,w,act⟩ := H m s
  let pre := parallel (batchReadout m s) ([] : Program (Fin m))
  let physical := parallel pre ([] : Program R.Wire)
  refine ⟨R,physical ++ p,?_,w,fun u φ => ?_⟩
  · have dp : depth physical ≤ 3 := by
      rw [show depth physical = max (depth pre) 0 from parallel_depth _ _,
        show depth pre = max (depth (batchReadout m s)) 0 from parallel_depth _ _,max_zero,max_zero]
      exact batchReadout_depth m s
    exact (by simpa [depth] using Nat.add_le_add dp d)
  · rw [run_append,show run physical (cleanInput (tensor (sampleInput m s u) φ)) =
      cleanInput (run pre (tensor (sampleInput m s u) φ)) from logical_action _ _]
    rw [show run pre (tensor (sampleInput m s u) φ) =
      tensor (run (batchReadout m s) (sampleInput m s u)) (run ([] : Program (Fin m)) φ)
      from parallel_run _ _ _ _,batchReadout_action,run_nil,act]

/-- The physical inverse restores the whole estimator input on the
decoded image, including its workspace and all coherent amplitudes. -/
theorem coherent_estimator_inverse :
    ∃ C E, ∀ m s,
      ∃ (R : Paper.Composition.Register) (p : Program ((Transcript m s ⊕ Fin m) ⊕ R.Wire)),
        depth p ≤ 3+21*(35*Manuscript.depthBound+119) ∧
        depth (Inverse.compact p) ≤ 4*(3+21*(35*Manuscript.depthBound+119)) ∧
        Fintype.card R.Wire ≤ decoderIntermediate m s +
          (decoderIntermediate m s+m)*(C*(2*(m+s)+9)^E) ∧
        ∀ u (φ : Ket (Fin m)),
          let input := cleanInput (A := R.Wire) (tensor (sampleInput m s u) φ)
          let output := cleanInput (A := R.Wire) ((tensor (transcriptAmplitude m s u) φ) ∘
            writeMove (fun x => decodeTranscript (fun j i => x (j,false,i)) (fun j i => x (j,true,i))))
          run p input = output ∧ run (Inverse.compact p) output = input := by
  obtain ⟨C,E,H⟩ := coherent_estimator
  refine ⟨C,E,fun m s => ?_⟩
  obtain ⟨R,p,d,w,act⟩ := H m s
  refine ⟨R,p,d,(Inverse.compact_depth_le p).trans (Nat.mul_le_mul_left 4 d),w,fun u φ => ?_⟩
  dsimp only
  exact ⟨act u φ,by rw [← act u φ,Inverse.compact_cancel]⟩

end

end DepthReduction.Exact.CatalyticQFT

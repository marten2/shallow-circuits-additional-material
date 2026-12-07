module

public import DepthReduction.Uniform.ShorManySumRadixFlagBank
public import DepthReduction.Uniform.ShorManySumRadixFlagConstants
public import DepthReduction.Uniform.ShorManySumRadixFlagPrefix

/-! # Signed modular translation on the numbered padded seed bank -/

@[expose] public section

namespace DepthReduction.Uniform.ShorManySumRadixFlagTranslation

open Circuit
open Exact.DoubleControlledAddition (Controls Logical action action_inverse)
open Exact.WeightProbe (toWord rowConstant compiledRowWidth compiledRowWidth_mono)
open ShorManySumRadixFlagScatter (Copy layout probes)
open ShorManySumRadixFlagPrefix (width seedWidth onlineWidth)
open ShorManySumRadixFlagConstants
open ShorManySumRadixFlagBank (rowPermutation rowPermutation_on rowPermutation_off)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

abbrev Bits (u : ℕ) (b : Rows u) := Logical (b.1.2.val+1)
abbrev Frame (u : ℕ) := Fin (width u)

def controlSlot : Controls ≃ Fin 2 :=
  (Equiv.sumCongr finOneEquiv.symm finOneEquiv.symm).trans finSumFinEquiv

def controlWire (u : ℕ) (b : Rows u) (c : Controls) : Frame u :=
  finSumFinEquiv (.inl (layout u (.inr (b,controlSlot c))))

def seedWire (u : ℕ) (b : Rows u) (j : Fin (b.1.2.val+1)) : Frame u :=
  finSumFinEquiv (.inr (seedCoord u ⟨b,j⟩))

def address (u : ℕ) : (Σ b : Rows u, Bits u b) → Frame u
  | ⟨b,.inl c⟩ => controlWire u b c
  | ⟨b,.inr j⟩ => seedWire u b j

def ports (u : ℕ) : (Σ b : Rows u, Bits u b) ↪ Frame u where
  toFun := address u
  inj' := by
    rintro ⟨b,c|j⟩ ⟨a,d|k⟩ h
    · have eq := layout u |>.injective (Sum.inl.inj (finSumFinEquiv.injective h))
      have slot : (b,controlSlot c) = (a,controlSlot d) := Sum.inr.inj eq
      exact congrArg (fun x : Copy u => (⟨x.1,.inl (controlSlot.symm x.2)⟩ : Σ b : Rows u,Bits u b)) slot
        |> fun h => by simpa only [Equiv.symm_apply_apply] using h
    · have eq := finSumFinEquiv.injective h
      cases eq
    · have eq := finSumFinEquiv.injective h
      cases eq
    · have eq := seedCoord_injective u (Sum.inr.inj (finSumFinEquiv.injective h))
      exact congrArg (fun x : Σ b : Rows u, Fin (b.1.2.val+1) =>
        (⟨x.1,.inr x.2⟩ : Σ b : Rows u,Bits u b)) eq

theorem controlWire_val (u : ℕ) (b : Rows u) (c : Controls) :
    (controlWire u b c).val = ShorManySumRadixFlagScatter.controls u+2*(rowChart u b).val+(controlSlot c).val := by
  change ShorManySumRadixFlagScatter.controls u+(ShorManySumRadixFlagScatter.copyChart u (b,controlSlot c)).val = _
  rw [copyChart_row,← Nat.add_assoc]

theorem seedWire_val (u : ℕ) (b : Rows u) (j : Fin (b.1.2.val+1)) :
    (seedWire u b j).val = onlineWidth u+(seedCoord u ⟨b,j⟩).val := rfl

def increment {u : ℕ} (b : Rows u) : BitVec (b.1.2.val+1) :=
  toWord _ (rowConstant b.1.1.val (b.1.2,b.2))

/-- The basis acts by adding the signed constant, while amplitudes pull
back by the opposite addition. Both local control ports are preserved. -/
def rowShift {u : ℕ} (b : Rows u) : Equiv.Perm (Bits u b → Bool) where
  toFun := action (-increment b)
  invFun := action (increment b)
  left_inv := by
    have h := action_inverse (-increment b)
    simpa only [neg_neg] using h
  right_inv := action_inverse (increment b)

noncomputable def shift (u : ℕ) : Equiv.Perm (Frame u → Bool) := rowPermutation (ports u) rowShift

theorem shift_active (u : ℕ) (x : Frame u → Bool) (b : Rows u) (j : Bits u b) :
    shift u x (address u ⟨b,j⟩) = rowShift b (fun k => x (address u ⟨b,k⟩)) j :=
  rowPermutation_on (ports u) rowShift x b j

theorem shift_idle (u : ℕ) (x : Frame u → Bool) (j : Frame u) (idle : j ∉ Set.range (ports u)) :
    shift u x j = x j := rowPermutation_off _ _ _ _ idle

theorem shift_control (u : ℕ) (x : Frame u → Bool) (b : Rows u) (j : Controls) :
    shift u x (controlWire u b j) = x (controlWire u b j) :=
  shift_active u x b (.inl j)

theorem shift_word (u : ℕ) (x : Frame u → Bool) (b : Rows u) (word : BitVec (b.1.2.val+1))
    (current : ∀ i, x (seedWire u b i) = word.getLsbD i.val) (i : Fin (b.1.2.val+1)) :
    shift u x (seedWire u b i) =
      let a := x (controlWire u b (.inl ()))
      let c := x (controlWire u b (.inr ()))
      (word + (if a && c then increment b else 0#(b.1.2.val+1))).getLsbD i.val := by
  rw [show shift u x (seedWire u b i) = _ from shift_active u x b (.inr i)]
  have given : (fun k => x (address u ⟨b,k⟩)) =
      Sum.elim (Sum.elim (fun _ : Unit => x (controlWire u b (.inl ())))
        (fun _ : Unit => x (controlWire u b (.inr ())))) (fun j => word.getLsbD j.val) := by
    funext j
    rcases j with (⟨⟩|⟨⟩)|i
    · rfl
    · rfl
    · exact current i
  rw [given]
  have eq := congrFun (Exact.DoubleControlledAddition.action_word (-increment b) word
    (x (controlWire u b (.inl ()))) (x (controlWire u b (.inr ())))) (.inr i)
  simpa only [rowShift,Equiv.coe_fn_mk,Sum.elim_inr,neg_neg] using eq

noncomputable section

def ordered (u : ℕ) : List (Rows u) := (List.finRange (rowSites u)).map (rowChart u).symm

theorem ordered_nodup (u : ℕ) : (ordered u).Nodup :=
  (List.nodup_finRange _).map (rowChart u).symm.injective

theorem ordered_complete (u : ℕ) (b : Rows u) : b ∈ ordered u :=
  List.mem_map.mpr ⟨rowChart u b,List.mem_finRange _,Equiv.symm_apply_apply ..⟩

abbrev Scratch {u : ℕ} (w : Rows u → Paper.Composition.Register) := Σ b,(w b).Wire

def program {u : ℕ} (w : Rows u → Paper.Composition.Register)
    (p : (b : Rows u) → Program (Bits u b ⊕ (w b).Wire)) :
    Program (Frame u ⊕ Scratch w) :=
  ShorManySumRadixFlagBank.program (ports u) (ordered u) (ordered_nodup u) p

theorem program_depth {u : ℕ} (w : Rows u → Paper.Composition.Register)
    (p : (b : Rows u) → Program (Bits u b ⊕ (w b).Wire)) (d : ℕ)
    (bound : ∀ b, depth (p b) ≤ d) : depth (program w p) ≤ d :=
  ShorManySumRadixFlagBank.program_depth _ _ _ _ _ bound

theorem program_clean {u : ℕ} (w : Rows u → Paper.Composition.Register)
    (p : (b : Rows u) → Program (Bits u b ⊕ (w b).Wire))
    (z : Rows u → ℂ) (row : ∀ b ψ, run (p b) (cleanInput ψ) =
      z b • cleanInput (ψ ∘ action (increment b))) (ψ : Ket (Frame u)) :
    run (program w p) (cleanInput ψ) = ((ordered u).map z).prod • cleanInput (ψ ∘ (shift u).symm) :=
  ShorManySumRadixFlagBank.program_clean _ _ _ (ordered_complete u) _ rowShift z row ψ

/-- Existence on the same numbered prefix frame. The construction uses
the existing nonuniform local compression to supply row circuits. -/
theorem compressed_translation (u : ℕ) :
    ∃ (a : Paper.Composition.Register) (p : Program (Frame u ⊕ a.Wire)),
      Clean p (fun ψ => ψ ∘ (shift u).symm) ∧ depth p ≤ Manuscript.depthBound ∧
        Fintype.card a.Wire ≤ rowSites u*compiledRowWidth (probes u) := by
  have localProgram (b : Rows u) := Exact.DoubleControlledAddition.inplace_constant_depth (increment b)
  dsimp only at localProgram
  choose w p spec using localProgram
  have clean (b : Rows u) := (spec b).1
  choose z hz using clean
  let a : Paper.Composition.Register := ⟨Scratch w,inferInstance,inferInstance⟩
  refine ⟨a,program w p,⟨_,?_,program_clean w p z (fun b => (hz b).2)⟩,
    program_depth w p _ (fun b => (spec b).2.1),?_⟩
  · have all : ∀ b ∈ ordered u, ‖z b‖ = 1 := fun b _ => (hz b).1
    generalize ordered u = ls at all ⊢
    induction ls with
    | nil => simp
    | cons hd tl ih =>
      rw [List.map_cons,List.prod_cons,norm_mul,all _ (by simp),ih (fun b hb => all b (by simp [hb])),one_mul]
  · change Fintype.card (Scratch w) ≤ _
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : Rows u, compiledRowWidth (probes u) := by
        apply Finset.sum_le_sum
        intro b _
        have hb : Fintype.card (Bits u b ⊕ (w b).Wire) ≤ compiledRowWidth (b.1.2.val+1) :=
          (spec b).2.2
        rw [Fintype.card_sum] at hb
        exact (Nat.le_add_left _ _).trans (hb.trans (compiledRowWidth_mono b.1.2.isLt))
      _ = _ := by
        have count := Fintype.card_congr (rowChart u)
        rw [Fintype.card_fin] at count
        rw [Finset.sum_const,Finset.card_univ,count]
        rfl

end

end DepthReduction.Uniform.ShorManySumRadixFlagTranslation

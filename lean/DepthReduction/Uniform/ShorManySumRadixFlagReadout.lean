module

public import DepthReduction.Uniform.ShorManySumRadixFlagBank
public import DepthReduction.Uniform.ShorManySumRadixFlagPrefix
public import DepthReduction.Exact.WeightTranslation

/-! # Parallel zero-probe readout on the numbered count frame -/

@[expose] public section

namespace DepthReduction.Uniform.ShorManySumRadixFlagReadout

open Circuit
open Exact.SmallArithmetic (Logical zeroWord zeroTest toggleWord)
open Exact.WeightProbe (compiledReadoutWidth)
open ShorManySumRadixFlagScatter (layout probes)
open ShorManySumRadixFlagPrefix (width seedWidth onlineWidth)
open ShorManySumRadixFlagBank (rowPermutation rowPermutation_on rowPermutation_off)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

abbrev Tests (u : ℕ) := Fin (u+1)
abbrev Frame (u : ℕ) := Fin (width u+(u+1))
abbrev Readout (u : ℕ) := Logical (probes u)

def embedPrefix (u : ℕ) : Fin (width u) ↪ Frame u := Fin.castAddEmb (u+1)

def probeWire (u : ℕ) (j : Tests u) (k : Fin (probes u)) : Frame u :=
  embedPrefix u (finSumFinEquiv (.inl (layout u (.inl (.inr (j,k))))))

def targetWire (u : ℕ) (j : Tests u) : Frame u := finSumFinEquiv (.inr j)

def address (u : ℕ) : (Σ _ : Tests u, Readout u) → Frame u
  | ⟨j,.inl k⟩ => probeWire u j k
  | ⟨j,.inr ()⟩ => targetWire u j

def ports (u : ℕ) : (Σ _ : Tests u, Readout u) ↪ Frame u where
  toFun := address u
  inj' := by
    rintro ⟨j,k|f⟩ ⟨i,l|g⟩ h
    · have eq := layout u |>.injective (Sum.inl.inj (finSumFinEquiv.injective ((embedPrefix u).injective h)))
      have both : (j,k) = (i,l) := Sum.inr.inj (Sum.inl.inj eq)
      exact congrArg (fun z : Tests u × Fin (probes u) =>
        (⟨z.1,.inl z.2⟩ : Σ _ : Tests u, Readout u)) both
    · cases g
      change (finSumFinEquiv : Fin (width u) ⊕ Tests u ≃ Frame u)
        (.inl (finSumFinEquiv (.inl (layout u (.inl (.inr (j,k))))))) = finSumFinEquiv (.inr i) at h
      have eq := (finSumFinEquiv : Fin (width u) ⊕ Tests u ≃ Frame u).injective h
      cases eq
    · cases f
      change (finSumFinEquiv : Fin (width u) ⊕ Tests u ≃ Frame u) (.inr j) =
        finSumFinEquiv (.inl (finSumFinEquiv (.inl (layout u (.inl (.inr (i,l))))))) at h
      have eq := (finSumFinEquiv : Fin (width u) ⊕ Tests u ≃ Frame u).injective h
      cases eq
    · cases f
      cases g
      exact congrArg (fun j : Tests u => (⟨j,.inr ()⟩ : Σ _ : Tests u, Readout u))
        (Sum.inr.inj (finSumFinEquiv.injective h))

theorem probeWire_val (u : ℕ) (j : Tests u) (k : Fin (probes u)) :
    (probeWire u j k).val = u+(j.val*probes u+k.val) :=
  ShorManySumRadixFlagScatter.controlChart_probe u (j,k)

theorem targetWire_val (u : ℕ) (j : Tests u) : (targetWire u j).val = width u+j.val := rfl

def zeroPerm (n : ℕ) : Equiv.Perm (Logical n → Bool) :=
  let inv : Function.Involutive (zeroWord (n := n)) := by
    intro x
    funext j
    by_cases h : ∀ i : Fin n, x (.inl i) = false <;>
      cases j <;> simp [zeroWord,toggleWord,Function.comp_def,h]
  ⟨zeroWord,zeroWord,inv,inv⟩

noncomputable def toggle (u : ℕ) : Equiv.Perm (Frame u → Bool) :=
  rowPermutation (ports u) (fun _ => zeroPerm (probes u))

theorem toggle_probe (u : ℕ) (x : Frame u → Bool) (j : Tests u) (k : Fin (probes u)) :
    toggle u x (probeWire u j k) = x (probeWire u j k) :=
  rowPermutation_on (ports u) _ x j (.inl k)

theorem toggle_target (u : ℕ) (x : Frame u → Bool) (j : Tests u) :
    toggle u x (targetWire u j) =
      xor (x (targetWire u j)) (decide (∀ k, x (probeWire u j k) = false)) :=
  rowPermutation_on (ports u) _ x j (.inr ())

theorem toggle_idle (u : ℕ) (x : Frame u → Bool) (j : Frame u) (idle : j ∉ Set.range (ports u)) :
    toggle u x j = x j := rowPermutation_off (ports u) _ x j idle

theorem toggle_symm (u : ℕ) : (toggle u).symm = toggle u := rfl

noncomputable section

def program {u : ℕ} (a : Paper.Composition.Register)
    (p : Program (Readout u ⊕ a.Wire)) :
    Program (Frame u ⊕ (Σ _ : Tests u,a.Wire)) :=
  ShorManySumRadixFlagBank.program (ports u) (List.finRange (u+1)) (List.nodup_finRange _) (fun _ => p)

theorem program_depth {u : ℕ} (a : Paper.Composition.Register)
    (p : Program (Readout u ⊕ a.Wire)) : depth (program a p) ≤ depth p :=
  ShorManySumRadixFlagBank.program_depth _ _ _ _ _ (fun _ => le_rfl)

theorem program_action {u : ℕ} (a : Paper.Composition.Register) (p : Program (Readout u ⊕ a.Wire))
    (z : ℂ) (localExact : ∀ ψ, run p (cleanInput ψ) = z • cleanInput (zeroTest ψ))
    (ψ : Ket (Frame u)) :
    run (program a p) (cleanInput ψ) =
      ((List.finRange (u+1)).map (fun _ => z)).prod • cleanInput (ψ ∘ toggle u) := by
  rw [← toggle_symm u]
  exact ShorManySumRadixFlagBank.program_clean _ _ _ (fun j => List.mem_finRange j)
    (fun _ => p) (fun _ => zeroPerm (probes u)) (fun _ => z) (fun _ => localExact) ψ

/-- The placed readout preserves arbitrary ambient kets and uses a
single parallel bank of all-zero tests. The local compressor is nonuniform. -/
theorem compressed_readout (u : ℕ) :
    ∃ (a : Paper.Composition.Register) (p : Program (Frame u ⊕ a.Wire)),
      Clean p (fun ψ => ψ ∘ toggle u) ∧ depth p ≤ Manuscript.depthBound ∧
        Fintype.card a.Wire ≤ (u+1)*compiledReadoutWidth (probes u) := by
  obtain ⟨a,p,⟨z,hz,exact_p⟩,dep,wide⟩ := Exact.SmallArithmetic.all_zero_constant_depth (probes u)
  let b : Paper.Composition.Register := ⟨(Σ _ : Tests u,a.Wire),inferInstance,inferInstance⟩
  refine ⟨b,program a p,⟨_,?_,program_action a p z exact_p⟩,(program_depth a p).trans dep,?_⟩
  · have one (l : List (Tests u)) : ‖(l.map fun _ => z).prod‖ = 1 := by
      induction l with
      | nil => simp
      | cons hd tl ih => simp only [List.map_cons,List.prod_cons,norm_mul,hz,ih,one_mul]
    exact one _
  · change Fintype.card (Σ _ : Tests u,a.Wire) ≤ _
    rw [Fintype.card_sigma,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    change Fintype.card (Readout u ⊕ a.Wire) ≤ compiledReadoutWidth (probes u) at wide
    rw [Fintype.card_sum] at wide
    exact Nat.mul_le_mul_left _ ((Nat.le_add_left _ _).trans wide)

end

end DepthReduction.Uniform.ShorManySumRadixFlagReadout

module

public import DepthReduction.Uniform.ShorManySumRadixFlagTranslation

/-! # Compute and erase the translation controls on the physical padded seed frame -/

@[expose] public section

namespace DepthReduction.Uniform.ShorManySumRadixFlagTranslateSandwich

open Circuit
open ShorManySumRadixFlagConstants
open ShorManySumRadixFlagTranslation
open ShorManySumRadixFlagScatter (Control Copy layout layer source layer_action)
open ShorManySumRadixFlagPrefix (onlineWidth seedWidth width place hadLayer)
open Exact.WeightProbe (toWord rowValue rowConstant)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

abbrev Wires (u : ℕ) := (Control u ⊕ Copy u) ⊕ Fin (seedWidth u)

def chart (u : ℕ) : Wires u ≃ Frame u :=
  (Equiv.sumCongr (layout u) (Equiv.refl _)).trans finSumFinEquiv

def fanWord (u : ℕ) (x : Wires u → Bool) : Wires u → Bool :=
  Sum.elim (Scatter.copyWord (fun i => some (source u i)) (x ∘ Sum.inl)) (x ∘ Sum.inr)

theorem fanWord_twice (u : ℕ) : Function.Involutive (fanWord u) := by
  intro x
  funext j
  cases j with
  | inl i => exact congrFun (Scatter.copy_twice (fun i => some (source u i)) (x ∘ Sum.inl)) i
  | inr i => rfl

def fanMove (u : ℕ) (x : Frame u → Bool) : Frame u → Bool :=
  fanWord u (x ∘ chart u) ∘ (chart u).symm

theorem fanMove_chart (u : ℕ) (x : Frame u → Bool) (j : Wires u) :
    fanMove u x (chart u j) = fanWord u (x ∘ chart u) j := by simp [fanMove]

theorem fanMove_control (u : ℕ) (x : Frame u → Bool) (j : Control u) :
    fanMove u x (chart u (.inl (.inl j))) = x (chart u (.inl (.inl j))) := by
  rw [fanMove_chart]
  rfl

theorem fanMove_copy (u : ℕ) (x : Frame u → Bool) (j : Copy u) :
    fanMove u x (chart u (.inl (.inr j))) =
      xor (x (chart u (.inl (.inr j)))) (x (chart u (.inl (.inl (source u j))))) := by
  rw [fanMove_chart]
  rfl

theorem fanMove_seed (u : ℕ) (x : Frame u → Bool) (j : Fin (seedWidth u)) :
    fanMove u x (chart u (.inr j)) = x (chart u (.inr j)) := by
  rw [fanMove_chart]
  rfl

theorem fanMove_twice (u : ℕ) : Function.Involutive (fanMove u) := by
  intro x
  funext q
  obtain ⟨j,rfl⟩ := (chart u).surjective q
  rw [fanMove_chart]
  have eq : fanMove u x ∘ chart u = fanWord u (x ∘ chart u) :=
    funext (fanMove_chart u x)
  rw [eq,fanWord_twice]
  rfl

def fan (u : ℕ) : Program (Frame u) := place [layer u] []

theorem fan_action (u : ℕ) (ψ : Ket (Frame u)) : run (fan u) ψ = ψ ∘ fanMove u := by
  let e := chart u
  let un := relabel e.symm ψ
  have hre : relabel e un = ψ := by
    funext x
    simp [relabel,un,Function.comp_def]
  rw [← hre]
  change run ((parallel [layer u] ([] : Program (Fin (seedWidth u)))).map
    (Layer.rename finSumFinEquiv.toEmbedding))
    (relabel finSumFinEquiv (relabel (Equiv.sumCongr (layout u) (Equiv.refl (Fin (seedWidth u)))) un)) = _
  rw [rename_run]
  funext y
  let η := relabel (Equiv.sumCongr (layout u) (Equiv.refl (Fin (seedWidth u)))) un
  let w := y ∘ finSumFinEquiv
  let l := w ∘ Sum.inr
  have same : Sum.elim (w ∘ Sum.inl) l = w := by
    funext j
    cases j <;> rfl
  change run (parallel [layer u] []) η w = _
  rw [← same]
  have slice := congrFun (Spectator.parallel_slice [layer u] η l) (w ∘ Sum.inl)
  change run (parallel [layer u] []) η (Sum.elim (w ∘ Sum.inl) l) =
    run [layer u] (Spectator.slice η l) (w ∘ Sum.inl) at slice
  rw [slice]
  have loc : Spectator.slice η l = relabel (layout u) (Spectator.slice un l) := by
    funext r
    change un (Sum.elim r l ∘ Equiv.sumCongr (layout u) (Equiv.refl (Fin (seedWidth u)))) =
      un (Sum.elim (r ∘ layout u) l)
    apply congrArg un
    funext j
    cases j <;> rfl
  rw [loc,layer_action]
  change run [Scatter.layer (fun i => some (source u i))] (Spectator.slice un l)
    ((w ∘ Sum.inl) ∘ layout u) = _
  rw [run_singleton,Scatter.layer_act]
  change un (Sum.elim (Scatter.copyWord _ ((w ∘ Sum.inl) ∘ layout u)) l) = un (fanMove u y ∘ chart u)
  rw [show fanMove u y ∘ chart u = fanWord u (y ∘ chart u) from funext (fanMove_chart u y)]
  rfl

private theorem fan_clean {u : ℕ} (a : Paper.Composition.Register) (ψ : Ket (Frame u)) :
    run (parallel (fan u) ([] : Program a.Wire)) (cleanInput ψ) = cleanInput (ψ ∘ fanMove u) := by
  rw [Manuscript.Pair.cleanInput_eq_tensor,parallel_run,run_nil,fan_action,← Manuscript.Pair.cleanInput_eq_tensor]

/-- Load the two controls, apply the chosen physical translation bank,
then erase the copies. All three stages share the checked prefix frame. -/
def sandwich {u : ℕ} (a : Paper.Composition.Register) (p : Program (Frame u ⊕ a.Wire)) :
    Program (Frame u ⊕ a.Wire) :=
  parallel (fan u) [] ++ p ++ parallel (fan u) []

noncomputable def translated (u : ℕ) (x : Frame u → Bool) : Frame u → Bool :=
  fanMove u ((shift u).symm (fanMove u x))

theorem sandwich_clean {u : ℕ} (a : Paper.Composition.Register)
    (p : Program (Frame u ⊕ a.Wire)) (z : ℂ)
    (exact_p : ∀ ψ, run p (cleanInput ψ) = z • cleanInput (ψ ∘ (shift u).symm)) (ψ : Ket (Frame u)) :
    run (sandwich a p) (cleanInput ψ) = z • cleanInput (ψ ∘ translated u) := by
  simp only [sandwich,run_append,fan_clean,exact_p,Manuscript.run_smul]
  rfl

theorem sandwich_depth {u : ℕ} (a : Paper.Composition.Register) (p : Program (Frame u ⊕ a.Wire)) :
    depth (sandwich a p) = depth p+2 := by
  have f : depth (parallel (fan u) ([] : Program a.Wire)) = 1 := by
    rw [parallel_depth]
    rfl
  change (parallel (fan u) ([] : Program a.Wire)).length = 1 at f
  simp only [sandwich,depth,List.length_append,f]
  omega

private theorem inverse_control (u : ℕ) (x : Frame u → Bool) (j : Control u) :
    (shift u).symm x (chart u (.inl (.inl j))) = x (chart u (.inl (.inl j))) := by
  apply ShorManySumRadixFlagBank.rowPermutation_off (ports u)
  rintro ⟨⟨b,k⟩,eq⟩
  cases k with
  | inl c =>
    change chart u (.inl (.inr (b,controlSlot c))) = chart u (.inl (.inl j)) at eq
    have same := (chart u).injective eq
    cases Sum.inl.inj same
  | inr i =>
    change chart u (.inr (seedCoord u ⟨b,i⟩)) = chart u (.inl (.inl j)) at eq
    have same := (chart u).injective eq
    cases same

private theorem inverse_copy (u : ℕ) (x : Frame u → Bool) (k : Copy u) :
    (shift u).symm x (chart u (.inl (.inr k))) = x (chart u (.inl (.inr k))) := by
  rcases k with ⟨b,c⟩
  let d := controlSlot.symm c
  have eq : controlWire u b d = chart u (.inl (.inr (b,c))) := by
    unfold controlWire chart
    change finSumFinEquiv (.inl (layout u (.inr (b,controlSlot d)))) = _
    rw [show controlSlot d = c from controlSlot.apply_symm_apply c]
    rfl
  rw [← eq]
  exact ShorManySumRadixFlagBank.rowPermutation_on (ports u) (fun b => (rowShift b).symm) x b (.inl d)

/-- Saved controls return to their original values even on arbitrary
words. A zero copy bank is therefore restored coherently. -/
theorem translated_copy (u : ℕ) (x : Frame u → Bool) (k : Copy u) :
    translated u x (chart u (.inl (.inr k))) = x (chart u (.inl (.inr k))) := by
  unfold translated
  rw [fanMove_copy,inverse_copy,inverse_control,fanMove_copy,fanMove_control]
  simp

theorem translated_control (u : ℕ) (x : Frame u → Bool) (k : Control u) :
    translated u x (chart u (.inl (.inl k))) = x (chart u (.inl (.inl k))) := by
  unfold translated
  rw [fanMove_control,inverse_control,fanMove_control]

theorem translated_padding (u : ℕ) (x : Frame u → Bool) (j : Fin (seedWidth u))
    (idle : j ∉ Set.range (seedCoord u)) :
    translated u x (chart u (.inr j)) = x (chart u (.inr j)) := by
  have off : chart u (.inr j) ∉ Set.range (ports u) := by
    rintro ⟨⟨b,k⟩,eq⟩
    cases k with
    | inl c =>
      change chart u (.inl (.inr (b,controlSlot c))) = chart u (.inr j) at eq
      have impossible := (chart u).injective eq
      cases impossible
    | inr i =>
      change chart u (.inr (seedCoord u ⟨b,i⟩)) = chart u (.inr j) at eq
      exact idle ⟨⟨b,i⟩,Sum.inr.inj ((chart u).injective eq)⟩
  have mid := ShorManySumRadixFlagBank.rowPermutation_off (ports u) (fun b => (rowShift b).symm)
    (fanMove u x) (chart u (.inr j)) off
  change (shift u).symm (fanMove u x) (chart u (.inr j)) = fanMove u x (chart u (.inr j)) at mid
  unfold translated
  rw [fanMove_seed,mid,fanMove_seed]

/-- Read one test's probes and resource sectors from the common frame.
The target bit is immaterial during translation. -/
def testWord {u : ℕ} (x : Frame u → Bool) (j : Fin (u+1)) : Exact.WeightProbe.Wires u → Bool
  | .inl (.inl k) => x (chart u (.inl (.inl (.inr (j,k)))))
  | .inl (.inr ()) => false
  | .inr (.inl i) => x (chart u (.inl (.inl (.inl i))))
  | .inr (.inr ⟨k,(r,i)⟩) => x (seedWire u ((j,k),r) i)

private theorem row_loaded (u : ℕ) (x : Frame u → Bool)
    (zero : ∀ k : Copy u, x (chart u (.inl (.inr k))) = false) (b : Rows u) :
    (fun p : Bits u b => fanMove u x (address u ⟨b,p⟩)) =
      Exact.WeightProbe.rowLogical (testWord x b.1.1) (b.1.2,b.2) := by
  funext p
  rcases p with (c|c)|i
  · cases c
    change fanMove u x (chart u (.inl (.inr (b,0)))) = _
    rw [fanMove_copy,zero,Bool.false_xor]
    rfl
  · cases c
    change fanMove u x (chart u (.inl (.inr (b,1)))) = _
    rw [fanMove_copy,zero,Bool.false_xor]
    obtain ⟨site,row⟩ := b
    refine Fin.cases ?_ (fun _ => ?_) row <;> rfl
  · change fanMove u x (chart u (.inr (seedCoord u ⟨b,i⟩))) = _
    rw [fanMove_seed]
    rfl

/-- The amplitude pullback of the concrete translation sandwich agrees
with the signed weight test on every test's actual padded-seed slice. -/
theorem translated_testWord (u : ℕ) (x : Frame u → Bool)
    (zero : ∀ k : Copy u, x (chart u (.inl (.inr k))) = false) (j : Fin (u+1)) :
    testWord (translated u x) j = Exact.WeightProbe.translateBack j.val (testWord x j) := by
  funext k
  rcases k with (k|⟨⟩)|(k|⟨k,r,i⟩)
  · exact translated_control u x (.inr (j,k))
  · rfl
  · exact translated_control u x (.inl k)
  · let b : Rows u := ((j,k),r)
    let v := testWord x j
    let w := Exact.WeightProbe.translateBack j.val v
    have restored : Exact.WeightProbe.translate j.val w = v := (Exact.WeightProbe.translation j.val).apply_symm_apply v
    have localAction := Exact.WeightProbe.row_action j.val w (k,r)
    rw [restored] at localAction
    have before : (fun p : Bits u b => fanMove u x (address u ⟨b,p⟩)) =
        Exact.WeightProbe.rowLogical v (k,r) := row_loaded u x zero b
    have middle := ShorManySumRadixFlagBank.rowPermutation_on (ports u) (fun b => (rowShift b).symm)
      (fanMove u x) b (.inr i)
    have same : (fun p : Bits u b => fanMove u x ((ports u) ⟨b,p⟩)) =
        Exact.WeightProbe.rowLogical v (k,r) := before
    rw [same] at middle
    change (shift u).symm (fanMove u x) (seedWire u b i) =
      Exact.DoubleControlledAddition.action (increment b) (Exact.WeightProbe.rowLogical v (k,r)) (.inr i) at middle
    change fanMove u ((shift u).symm (fanMove u x)) (chart u (.inr (seedCoord u ⟨b,i⟩))) = w (.inr (.inr ⟨k,r,i⟩))
    rw [fanMove_seed]
    exact middle.trans (congrFun localAction (.inr i))

/-- Constant-depth same-frame witness using the nonuniform compressed rows. -/
theorem compressed_sandwich (u : ℕ) :
    ∃ (a : Paper.Composition.Register) (p : Program (Frame u ⊕ a.Wire)),
      Clean p (fun ψ => ψ ∘ translated u) ∧ depth p ≤ Manuscript.depthBound+2 ∧
        Fintype.card a.Wire ≤ rowSites u*Exact.WeightProbe.compiledRowWidth (ShorManySumRadixFlagScatter.probes u) := by
  obtain ⟨a,p,⟨z,hz,exact_p⟩,dep,wide⟩ := compressed_translation u
  exact ⟨a,sandwich a p,⟨z,hz,sandwich_clean a p z exact_p⟩,
    (sandwich_depth a p).trans_le (Nat.add_le_add_right dep _),wide⟩

end DepthReduction.Uniform.ShorManySumRadixFlagTranslateSandwich

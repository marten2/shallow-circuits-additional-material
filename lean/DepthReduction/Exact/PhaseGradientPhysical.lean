module

public import DepthReduction.Exact.ContinuousPlacement
public import DepthReduction.Exact.PhaseGradientGadget
public import DepthReduction.Exact.FreshBlocks

/-! # Physical placement of the endpoint-flagged phase gadget -/

@[expose] public section

namespace DepthReduction.Exact.PhaseGradientBlock

open Circuit NativeBank
open Paper.Composition (Register)

noncomputable section

abbrev Workspace (k : ℕ) (R : Type) := Fin k ⊕ (Unit ⊕ R)

def middleLayout (k : ℕ) (R : Type) :
    Active k ⊕ R ≃ Unit ⊕ Workspace k R :=
  (Equiv.sumAssoc (Unit ⊕ Fin k) Unit R).trans (Equiv.sumAssoc Unit (Fin k) (Unit ⊕ R))

def exteriorLayout (k : ℕ) (R : Type) :
    Fin k ⊕ (Unit ⊕ (Unit ⊕ R)) ≃ Unit ⊕ Workspace k R :=
  (Equiv.sumAssoc (Fin k) Unit (Unit ⊕ R)).symm.trans
    ((Equiv.sumCongr (Equiv.sumComm (Fin k) Unit) (Equiv.refl (Unit ⊕ R))).trans
      (Equiv.sumAssoc Unit (Fin k) (Unit ⊕ R)))

private def fullLabel {k : ℕ} {R : Type} (b : Unit → Bool) (x : Fin k → Bool)
    (f : Unit → Bool) (r : R → Bool) : Unit ⊕ Workspace k R → Bool :=
  Sum.elim b (Sum.elim x (Sum.elim f r))

theorem prepare_nativePhase (k : ℕ) (θ : ℝ) : NativePhase (prepare k θ) := by
  intro l hl g hg
  simp only [prepare,List.mem_cons,List.mem_nil_iff,or_false] at hl
  rcases hl with rfl | rfl
  · obtain ⟨G,_,rfl⟩ := List.mem_map.mp hg
    trivial
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    trivial

theorem unprepare_nativePhase (k : ℕ) (θ : ℝ) : NativePhase (unprepare k θ) := by
  intro l hl g hg
  simp only [unprepare,List.mem_cons,List.mem_nil_iff,or_false] at hl
  rcases hl with rfl | rfl
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    trivial
  · obtain ⟨G,_,rfl⟩ := List.mem_map.mp hg
    trivial

/-- Both exterior clocks act on the gradient wires. They preserve the
data, endpoint flag, and all private arithmetic-work slices. -/
def exterior {k : ℕ} {R : Type} [DecidableEq R] (q : CProgram (Fin k)) :
    CProgram (Unit ⊕ Workspace k R) :=
  cplace (Function.Embedding.inl.trans (exteriorLayout k R).toEmbedding) q

private theorem exterior_slice {k : ℕ} {R : Type} [DecidableEq R] [Fintype R]
    (q : CProgram (Fin k)) (ok : NativePhase q) (ψ : Ket (Unit ⊕ Workspace k R))
    (b : Unit → Bool) (x : Fin k → Bool) (f : Unit → Bool) (r : R → Bool) :
    crun (exterior q) ψ (fullLabel b x f r) =
      crun q (fun y => ψ (fullLabel b y f r)) x := by
  have coords (y : Fin k → Bool) :
      Sum.elim y (Sum.elim b (Sum.elim f r)) ∘ (exteriorLayout k R).symm = fullLabel b y f r := by
    funext j
    rcases j with b | (x | (f|r)) <;> rfl
  simpa only [exterior,coords] using
    crun_place_slice_equiv q ok (exteriorLayout k R) ψ x (Sum.elim b (Sum.elim f r))

/-- The placed circuit of the endpoint gadget. The gradient register,
flag and native middle all use one shared physical layout. -/
def physical {k : ℕ} {R : Type} [DecidableEq R] (θ : ℝ)
    (p : Program (Active k ⊕ R)) : CProgram (Unit ⊕ Workspace k R) :=
  exterior (prepare k θ) ++
    ofNative (p.map (Layer.rename (middleLayout k R).toEmbedding)) ++
    exterior (unprepare k θ)

theorem physical_depth {k : ℕ} {R : Type} [DecidableEq R] (θ : ℝ) (p : Program (Active k ⊕ R)) :
    cdepth (physical θ p) = depth p + 4 := by
  simp only [physical,exterior,cdepth,List.length_append,cplace,List.length_map,ofNative,prepare,
    unprepare,List.length_cons,List.length_nil,depth]
  omega

theorem physical_nativePhase {k : ℕ} {R : Type} [DecidableEq R] (θ : ℝ) (p : Program (Active k ⊕ R)) :
    NativePhase (physical θ p) :=
  nativePhase_append (nativePhase_append (nativePhase_place _ (prepare_nativePhase k θ))
    (nativePhase_ofNative (p.map (Layer.rename (middleLayout k R).toEmbedding)))) (nativePhase_place (Function.Embedding.inl.trans (exteriorLayout k R).toEmbedding) (unprepare_nativePhase k θ))

private theorem prep_on_zero {k : ℕ} {R : Type} [DecidableEq R] [Fintype R]
    (θ : ℝ) (ψ : Ket Unit) :
    crun (exterior (prepare k θ)) (cleanInput ψ) =
      relabel (middleLayout k R) (cleanInput (middleInput k θ ψ)) := by
  funext v
  let b := v ∘ Sum.inl
  let x := v ∘ Sum.inr ∘ Sum.inl
  let f := v ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl
  let r := v ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr
  have join : fullLabel b x f r = v := by
    funext j
    rcases j with b | (x | (f|r)) <;> rfl
  rw [← join,exterior_slice _ (prepare_nativePhase _ _)]
  have coords (y : Fin k → Bool) :
      cleanInput ψ (fullLabel b y f r) =
        if (∀ i, f i = false) ∧ (∀ j, r j = false) then
          ψ b * basis (fun _ => false) y else 0 := by
    unfold cleanInput basis
    have hg : (∀ a : Workspace k R, fullLabel b y f r (.inr a) = false) ↔
        y = (fun _ => false) ∧ (∀ i, f i = false) ∧ (∀ j, r j = false) := by
      constructor
      · intro h
        exact ⟨funext (fun i => h (.inl i)),fun i => h (.inr (.inl i)),fun j => h (.inr (.inr j))⟩
      · rintro ⟨hy,hf,hr⟩ (i|(j|j))
        · exact congrFun hy i
        · exact hf j
        · exact hr j
    simp only [hg]
    by_cases hz : (∀ i, f i = false) ∧ (∀ j, r j = false) <;> simp [hz,fullLabel,Function.comp_def,mul_ite]
  simp only [coords]
  by_cases hz : (∀ i, f i = false) ∧ (∀ j, r j = false)
  · simp only [ite_eq_left hz]
    have h := (crunLinear (prepare k θ)).map_smul (ψ b) (basis (fun _ => false))
    simp only [crunLinear_apply] at h
    change crun (prepare k θ) (ψ b • basis (fun _ => false)) x = _
    rw [h]
    have hf := hz.1
    have hr := hz.2
    change ψ b * preparedGradient k θ x =
      cleanInput (middleInput k θ ψ) (Sum.elim (Sum.elim (Sum.elim b x) f) r)
    simp [cleanInput,middleInput,tensor,hf,hr,Function.comp_def]
  · simp only [ite_eq_right hz]
    have h : crun (prepare k θ) (0 : Ket (Fin k)) = 0 := by
      rw [← crunLinear_apply,map_zero]
    change crun (prepare k θ) 0 x = _
    rw [h]
    change 0 = cleanInput (middleInput k θ ψ) (Sum.elim (Sum.elim (Sum.elim b x) f) r)
    by_cases hf : ∀ i, f i = false
    · have hr : ¬ ∀ j, r j = false := fun hr => hz ⟨hf,hr⟩
      simp [cleanInput,hr]
    · simp [cleanInput,middleInput,hf]

/-- Reduces the physical zero-sector entry to the already checked
middle-circuit slice formula. -/
theorem physical_zero_entry {k : ℕ} {R : Type} [DecidableEq R] [Fintype R]
    (θ : ℝ) (p : Program (Active k ⊕ R)) (ψ : Ket Unit) (b : Bool) :
    FreshBlocks.block (crun (physical θ p)) ψ (fun _ => b) =
      crun (unprepare k θ)
        (fun x => run p (cleanInput (middleInput k θ ψ))
          (Sum.elim (zeroFlagWord b x) (fun _ => false))) (fun _ => false) := by
  unfold FreshBlocks.block FreshBlocks.projectZero physical
  rw [crun_append,crun_append,prep_on_zero,crun_ofNative,rename_run]
  have h := exterior_slice (R := R) (unprepare k θ) (unprepare_nativePhase k θ)
    (relabel (middleLayout k R) (run p (cleanInput (middleInput k θ ψ))))
    (fun _ => b) (fun _ => false) (fun _ => false) (fun _ => false)
  have hc (x : Fin k → Bool) :
      fullLabel (fun _ => b) x (fun _ => false) (fun _ => false) ∘ middleLayout k R =
        Sum.elim (zeroFlagWord b x) (fun _ => false) := by
    funext j
    rcases j with ((b|x)|f)|r <;> rfl
  have hz : fullLabel (R := R) (k := k) (fun _ => b) (fun _ => false) (fun _ => false) (fun _ => false) =
      Sum.elim (fun _ => b) (fun _ => false) := by
    funext j
    rcases j with b | (x | (f|r)) <;> rfl
  simpa only [relabel,hc,hz,FreshBlocks.projectZero] using h

/-- The physical endpoint circuit, including its workspace and all
four outer clocks, implements the exact zero block. -/
theorem physical_gadget :
    ∃ C E A B : ℕ, ∀ k : ℕ, ∃ (R : Register) (p : Program (Active k ⊕ R.Wire)),
      Fintype.card (Unit ⊕ Workspace k R.Wire) ≤
        2+k + (k+C*(k+5)^E) + Arithmetic.incrementWidth A B k ∧
      ∀ θ : ℝ, cdepth (physical θ p) ≤ 35*Manuscript.depthBound+123+Arithmetic.incrementDepth ∧
        ∀ ψ b, FreshBlocks.block (crun (physical θ p)) ψ (fun _ => b) =
          (1-((2 : ℂ)^k)⁻¹) * Complex.exp ((θ*(b.toNat : ℝ) : ℝ)*Complex.I) * ψ (fun _ => b) := by
  obtain ⟨C,E,A,B,H⟩ := zero_block_circuit
  refine ⟨C,E,A,B,fun k => ?_⟩
  obtain ⟨R,p,d,w,h⟩ := H k
  refine ⟨R,p,?_,fun θ => ⟨?_,fun ψ b => ?_⟩⟩
  · rw [← Fintype.card_congr (middleLayout k R.Wire)]
    exact w
  · rw [physical_depth]
    omega
  · rw [physical_zero_entry]
    exact h θ b ψ

end
end DepthReduction.Exact.PhaseGradientBlock

module

public import DepthReduction.AdaptiveBlock
public import DepthReduction.PassAmplitude

/-! # Uniform initial Fourier sums on the physical write and terminal ports -/

@[expose] public section
namespace DepthReduction.Circuit
open NativeBank
noncomputable section

/-- A library of disjoint preparation programs preserves every basis sector
of a wire outside its allocated register, including for entangled input. -/
theorem FamilyPreparation.clean_outside {I B : Type} (W : I → Type) [∀ i, DecidableEq (W i)]
    [DecidableEq B] [Fintype B] (addr : ((i : I) × W i) ↪ B) (ids : List I) (nd : ids.Nodup)
    (p : (i : I) → Program (W i)) (q : B) (outside : q ∉ Set.range addr)
    (η : Ket B) (clean : ∀ x, η x ≠ 0 → x q = false) (y : B → Bool)
    (nonzero : run (FamilyPreparation.program W addr ids nd p) η y ≠ 0) : y q = false := by
  classical
  let u : FamilyPreparation.Unused W addr ids nd := ⟨q,fun ⟨i,eq⟩ => outside ⟨_,eq⟩⟩
  let e := FamilyPreparation.layout W addr ids nd
  have span : η = ∑ x, η x • basis x := by funext v; simp [Finset.sum_apply,basis,mul_ite]
  by_contra bad
  apply nonzero
  conv_lhs => rw [←linearRun_apply,span,map_sum]
  simp only [Finset.sum_apply,map_smul,linearRun_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : η x = 0
  · rw [hx,zero_mul]
  · have free : (y ∘ e ∘ Sum.inr) ≠ fun i : FamilyPreparation.Unused W addr ids nd => x i.val := by
      intro same
      have h : y q = x q := congrFun same u
      exact bad (h.trans (clean x hx))
    rw [FamilyPreparation.program_basis W addr ids nd p x]
    change _ * (_ * basis (fun i : FamilyPreparation.Unused W addr ids nd => x i.val) (y ∘ e ∘ Sum.inr)) = _
    simp only [basis,ite_eq_right free,mul_zero]

end
end DepthReduction.Circuit

namespace DepthReduction.Pairing.RoundLayout
open Bank Circuit NativeBank RoundWriteClocks RoundEntrance.Placed
noncomputable section
variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)

def beforeWrite : Ket (Fresh ps cut) :=
  run (blockStage ps cut) (run (probeStage ps cut) (siteState ps cut))

theorem beforeWrite_named_clean (n : Named ps cut) (spare : spareWire n.val = true)
    (off : ¬Preparation.Adaptive.readWire n.val) (y : Fresh ps cut → Bool) (nz : beforeWrite ps cut y ≠ 0) :
    y (.inl n) = false := by
  have notBlock (b : PairIndex ps) (w : BlockBits ps cut b) : block ps cut ⟨b,w⟩ ≠ n := by
    intro eq
    have read : Preparation.Adaptive.readWire (blockName ps cut ⟨b,w⟩) := Preparation.Adaptive.named_read _ _ _ w
    exact off ((congrArg Subtype.val eq : blockName ps cut ⟨b,w⟩ = n.val) ▸ read)
  have outside : Sum.inl n ∉ Set.range (blockRegisters ps cut) := by
    rintro ⟨⟨b,w|t⟩,eq⟩
    · exact notBlock b w (Sum.inl.inj eq)
    · cases eq
  apply FamilyPreparation.clean_outside _ (blockRegisters ps cut) _ _ _ _ outside _ _ y nz
  intro x hx
  have out : Sum.inl n ∉ Set.range (rawBlocks ps cut) := by
    rintro ⟨⟨b,q⟩,eq⟩; exact notBlock b (.inl q) (Sum.inl.inj eq)
  apply FamilyPreparation.clean_outside _ (rawBlocks ps cut) _ _ _ _ out _ _ x hx
  intro x hx
  apply siteStage_clean_spare ps cut n x spare
  rwa [siteStage_exact]

theorem beforeWrite_clean {q : Fresh ps cut} (selected : q ∈ targets ps cut startBit)
    (y : Fresh ps cut → Bool) (nz : beforeWrite ps cut y ≠ 0) : y q = false := by
  rcases q with ⟨n,hn⟩|z
  · have kind : startBit n = true := (Finset.mem_filter.mp selected).2
    apply beforeWrite_named_clean ps cut ⟨n,hn⟩ _ _ y nz <;>
      cases n <;> simp_all [startBit,spareWire,Preparation.Adaptive.readWire]
  · have e := (Finset.mem_filter.mp selected).2
    cases e

private theorem front_ports {g : Gate (Fresh ps cut)} (mem : g ∈ freshHs ps cut) :
    ∃ q : Fresh ps cut, g = .H q ∧ q ∉ targets ps cut startBit := by
  obtain ⟨v,_,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact ⟨_,rfl,fun h => Bool.false_ne_true (Finset.mem_filter.mp h).2⟩

private theorem h_avoids {W : Type} [DecidableEq W] (q : W) (gs : List (Gate W))
    (off : ∀ g ∈ gs, ∃ w, g = .H w ∧ w ≠ q)
    (η : Ket W) (clean : ∀ y, y q = true → η y = 0) (y : W → Bool) (bad : y q = true) : sweep gs η y = 0 := by
  induction gs generalizing η y with
  | nil => exact clean y bad
  | cons g gs ih =>
    obtain ⟨w,rfl,ne⟩ := off g (by simp)
    apply ih (fun h hh => off h (List.mem_cons_of_mem _ hh)) _ _ y bad
    intro x hx
    have z (b : Bool) : η (Function.update x w b) = 0 :=
      clean _ (by simpa [Function.update_of_ne ne.symm] using hx)
    simp [Gate.act,Slots.H,z]

def beforeWriteFront : Ket (Fresh ps cut) := run (frontProbe ps cut) (beforeWrite ps cut)

theorem beforeWriteFront_clean {q : Fresh ps cut} (selected : q ∈ targets ps cut startBit)
    (y : Fresh ps cut → Bool) (nz : beforeWriteFront ps cut y ≠ 0) : y q = false := by
  cases e : y q with
  | false => rfl
  | true =>
    apply False.elim (nz ?_)
    change run (serial (freshHs ps cut)) _ _ = _
    rw [run_serial]
    apply h_avoids q _ _ _ _ _ e
    · intro g hg
      obtain ⟨w,eq,off⟩ := front_ports ps cut hg
      exact ⟨w,eq,fun h => off (h ▸ selected)⟩
    intro z hz
    by_contra nonzero
    have := beforeWrite_clean ps cut selected z nonzero
    simp_all

private theorem move_front (η : Ket (Fresh ps cut)) :
    run (frontProbe ps cut) (run (prepare ps cut) η) = run (prepare ps cut) (run (frontProbe ps cut) η) := by
  change run (serial _) (run [TerminalChain.boundary _] η) = run [TerminalChain.boundary _] (run (serial _) η)
  simp only [run_singleton]
  have swap := ExtractionOrdering.sweep_commute (freshHs ps cut) (TerminalChain.boundary (fun q => decide (q ∈ targets ps cut startBit))).gates
  apply (show ∀ h, _ from fun h => (run_serial _ _).trans ((swap h η).trans (congrArg (sweep _) (run_serial _ _).symm)))
  intro g hg h hh
  obtain ⟨q,rfl,off⟩ := front_ports ps cut hg
  obtain ⟨w,mem,rfl⟩ := List.mem_map.mp hh
  have yes : w ∈ targets ps cut startBit := by simpa using mem
  simp [Gate.support,show q ≠ w from fun h => off (h ▸ yes)]

def cleared (y : Fresh ps cut → Bool) : Fresh ps cut → Bool := fun w => if w ∈ targets ps cut startBit then false else y w

theorem native_plus (η : Ket (Fresh ps cut))
    (clean : ∀ q ∈ targets ps cut startBit, ∀ x, η x ≠ 0 → x q = false) (y : Fresh ps cut → Bool) :
    run (prepare ps cut) η y = (Slots.scale ^ (targets ps cut startBit).card) * η (cleared ps cut y) := by
  classical
  let qs := targets ps cut startBit
  let z := cleared ps cut y
  have expansion : η = ∑ x, η x • basis x := by funext v; simp [Finset.sum_apply,basis,mul_ite]
  have e : run (prepare ps cut) η y = ∑ x, η x * CutKernel.entries qs x y := by
    conv_lhs => rw [← linearRun_apply,expansion,map_sum]
    simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,linearRun_apply,prepare,clock_entry,qs]
  rw [e,Finset.sum_eq_single z]
  · have entry : CutKernel.entries qs z y = Slots.scale ^ qs.card := by
      have prod : CutKernel.entries qs z y = ∏ w : Fresh ps cut, (if w ∈ qs then Slots.scale else 1) := by
        apply Finset.prod_congr rfl; intro w _
        by_cases h : w ∈ qs
        · have hz : z w = false := ite_eq_left h
          simp only [h,ite_true,hz,Bool.false_and,Slots.phase,Bool.false_eq_true,ite_false,mul_one]
        · have hz : z w = y w := ite_eq_right h
          simp only [h,ite_false,hz,ite_true]
      rw [prod]; simp
    rw [entry,mul_comm]
  · intro x _ ne
    by_cases zero : η x = 0
    · simp [zero]
    obtain ⟨w,bad⟩ : ∃ w, x w ≠ z w := by by_contra! all; exact ne (funext all)
    have off : w ∉ qs := by
      intro h
      have hz : z w = false := ite_eq_left h
      exact bad ((clean w h x zero).trans hz.symm)
    have diff : y w ≠ x w := by simpa [z,cleared,show w ∉ targets ps cut startBit from off] using Ne.symm bad
    apply mul_eq_zero_of_right
    exact Finset.prod_eq_zero (Finset.mem_univ w) (by simp [off,diff])
  · simp

end
end DepthReduction.Pairing.RoundLayout

namespace DepthReduction.Paper.Composition.RoundState
open Circuit Pairing RoundLayout RoundWriteClocks NativeBank
noncomputable section
variable (s : RoundState)

/-- Every private and terminal write variable starts with the flat Fourier
weight even when all physical resources and copied selectors are entangled. -/
theorem initialWeight_write (y : s.fresh.Wire → Bool) :
    s.initialWeight y = (Slots.scale ^ (targets s.chain.banks s.chain.cut startBit).card) *
      beforeWriteFront s.chain.banks s.chain.cut (cleared s.chain.banks s.chain.cut y) := by
  change run (RoundEntrance.Placed.frontProbe _ _) (run (preparation _ _) (basis fun _ => false)) y = _
  rw [preparation_action]
  change run (RoundEntrance.Placed.frontProbe _ _) (run (prepare _ _) (beforeWrite _ _)) y = _
  rw [move_front]
  exact native_plus _ _ _ (fun _ => beforeWriteFront_clean _ _) _

end
end DepthReduction.Paper.Composition.RoundState

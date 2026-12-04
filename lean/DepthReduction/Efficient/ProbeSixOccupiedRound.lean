module

public import DepthReduction.Efficient.ProbeSixEntranceBell
public import DepthReduction.Efficient.ProbeSixWriteEntry

/-! # Occupied factory columns and the physical Fourier readout -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix

open Circuit Circuit.ExtractionClifford Circuit.TerminalChain Paper.Composition Pairing RoundLayout
open RoundEntrance.Placed
open Pairing.BlockResidual (BellAxis BellBit bellWire)
open PhysicalMatrix (raw cuts terminalTargets terminalEmbed oldTerminalTargets)
open PhysicalWrites (Vars oldAddress address graphWeight remainder weight)

noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable (s : RoundState)

local notation "P" => s.chain.banks
local notation "D" => s.chain.cut

/-- Exact Fourier kernel after eliminating the initialized write
variables, with the old data word omitted. -/
def resourceGraphKernel (z r : ResourceWord s) : ℂ :=
  graphWeight s (Sum.elim (fun _ => false) z) (Sum.elim (fun _ => false) r)

theorem graph_kernel_eq (y : s.old.Wire → Bool) (z r : ResourceWord s) :
    graphWeight s (Sum.elim y z) (Sum.elim y r) = resourceGraphKernel s z r := by
  classical
  have valuation (x : ResourceWord s) : raw s (Sum.elim y x) = raw s (Sum.elim (fun _ => false) x) := by
    funext w
    unfold raw
    split <;> rfl
  unfold resourceGraphKernel graphWeight
  rw [valuation z,valuation r]
  congr 1
  unfold remainder
  apply Finset.prod_congr rfl
  intro q _
  rcases q with ⟨x|x,_⟩
  · simp [weight,old_off_readout s x]
  · rfl

theorem readout_on_resources (ψ : Ket s.old.Wire)
    (η : Ket (ResourceRegister s (physicalExtra s)).Wire)
    (blank : ∀ z, η z ≠ 0 → ∀ v : Vars s, z (oldResourceOnPhysical s (oldAddress s v)) = false)
    (y : s.old.Wire → Bool) (r : ResourceWord s) :
    run (physicalTerminalRead s) (execute (physicalSteps s)
      (run (physicalEnter s) (tensor ψ η))) (Sum.elim y r) =
    ∑ z : ResourceWord s, run (WriteEntry.bareProgram s) (tensor ψ η) (Sum.elim y z) *
      resourceGraphKernel s z r := by
  classical
  rw [WriteEntry.contracted_resource s ψ η blank]
  let e := Equiv.sumArrowEquivProdArrow s.old.Wire (ResourceRegister s (physicalExtra s)).Wire Bool
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  change (∑ v : s.old.Wire → Bool, ∑ z : ResourceWord s,
    run (WriteEntry.bareProgram s) (tensor ψ η) (Sum.elim v z) * graphWeight s (Sum.elim v z) (Sum.elim y r)) = _
  rw [Finset.sum_eq_single y]
  · apply Finset.sum_congr rfl
    intro z _
    exact congrArg (_ * ·) (graph_kernel_eq s y z r)
  · intro v _ ne
    apply Finset.sum_eq_zero
    intro z _
    have zero : graphWeight s (Sum.elim v z) (Sum.elim y r) = 0 := by
      by_contra nz
      exact ne (PhysicalWrites.old_word_of_nonzero _ _ _ nz)
    rw [zero,mul_zero]
  · simp

/-- The entrance exposes the Pauli words and does nothing to the enlarged
spectator coordinates. -/
theorem bare_entrance_columns (ψ : Ket s.old.Wire)
    (η : Ket (ResourceRegister s (physicalExtra s)).Wire)
    (y : s.old.Wire → Bool) (z : ResourceWord s) :
    run (WriteEntry.bareProgram s) (tensor ψ η) (Sum.elim y z) =
      ∑ c : s.ProbeControls,
        (∑ t : {t : SourceWord s // s.controlsOf t = c},
          run (frontProbe P D) (resourceSlice s η (z ∘ Subtype.val)) t.val *
          s.freshColumn t.val (z ∘ oldResourceOnPhysical s)) * s.entranceWord c ψ y := by
  classical
  let o : OutsideExtraction s → Bool := z ∘ Subtype.val
  let raw := z ∘ oldResourceOnPhysical s
  have lifted := lifted_old_slice s s.entrance ψ η o
  rw [show run s.entrance (tensor ψ (resourceSlice s η o)) = _ from tensor_expansion P D s.entranceData ψ _] at lifted
  have placed := congrFun lifted (Sum.elim y raw)
  have sample : Sum.elim (Sum.elim y raw) o = (Sum.elim y z) ∘ extractionLayout s := by
    funext q
    rcases q with (q|q)|q <;> rfl
  simp only [entrySlice, Spectator.slice,relabel,sample,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,tensor] at placed
  have project : ((Sum.elim y z) ∘ extractionLayout s) ∘ (extractionLayout s).symm = Sum.elim y z := by
    funext q
    simp [Function.comp_def]
  rw [project] at placed
  rw [WriteEntry.bareProgram,placed]
  let f (t : SourceWord s) := run (frontProbe P D) (resourceSlice s η o) t *
    (s.entranceWord (s.controlsOf t) ψ y * s.freshColumn t raw)
  have values : (Sum.elim y raw : (s.old.sum s.fresh).Wire → Bool) ∘ Sum.inl = y ∧
      (Sum.elim y raw : (s.old.sum s.fresh).Wire → Bool) ∘ Sum.inr = raw := ⟨rfl,rfl⟩
  simp only [values.1,values.2]
  have reindex (t : SourceWord s) :
      run (frontProbe P D) (resourceSlice s η o) t *
        (word (axes P D s.entranceData) t ψ y * run (backProbe P D) (NativeBank.basis t) raw) = f t := by
    change run (frontProbe P D) (resourceSlice s η o) t *
      (word s.inputAxes t ψ y * s.freshColumn t raw) = f t
    unfold f
    have eq : s.entranceWord (s.controlsOf t) ψ = word s.inputAxes t ψ := s.entranceWord_native t ψ
    rw [eq]
  simp only [reindex]
  change (∑ t, f t) = _
  rw [← Fintype.sum_fiberwise s.controlsOf f]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  simp only [f,t.property]
  ring

private theorem bell_off_cut (q : BellBit s) (j : ℕ) :
    PhysicalMatrix.cutAt s j (Sum.inr (oldResourceOnPhysical s (bellWire s q))) = false := by
  rcases q with ⟨v,b⟩
  cases b <;> rfl

private theorem bell_off_terminal (q : BellBit s) :
    (Sum.inr (oldResourceOnPhysical s (bellWire s q)) : PhysicalWire s) ∉ terminalTargets s := by
  intro hit
  change terminalEmbed s (bellWire s q) ∈ (oldTerminalTargets s).map (terminalEmbed s) at hit
  obtain ⟨w,member,eq⟩ := Finset.mem_map.mp hit
  obtain rfl := (terminalEmbed s).injective eq
  have h := (RoundWriteClocks.mem_targets _ _ _ _).mp member
  rcases q with ⟨a,b⟩
  cases b <;> cases h

/-- The source/probe outcome of every entrance Bell read has no later
Hadamard or write, so a nonzero complete readout fixes that outcome. -/
theorem bell_record_fixed (z r : ResourceWord s) (nonzero : resourceGraphKernel s z r ≠ 0)
    (q : BellBit s) :
    z (oldResourceOnPhysical s (bellWire s q)) = r (oldResourceOnPhysical s (bellWire s q)) := by
  classical
  let w : PhysicalWire s := Sum.inr (oldResourceOnPhysical s (bellWire s q))
  have off : w ∉ cuts s ∪ terminalTargets s := by
    apply Finset.notMem_union.mpr
    refine ⟨?_,bell_off_terminal s q⟩
    intro hit
    obtain ⟨j,_,_,h⟩ := (Finset.mem_filter.mp hit).2
    exact Bool.false_ne_true ((bell_off_cut s q j).symm.trans h)
  have notWrite : w ∉ Set.range (PhysicalWrites.address s) := by
    rintro ⟨v,eq⟩
    have orig := (oldResourceOnPhysical s).injective (Sum.inr.inj eq)
    have mem : oldAddress s v ∈ RoundWriteClocks.targets P D RoundWriteClocks.startBit := by
      have p : PhysicalWrites.address s v ∈ PhysicalWrites.initialTargets s :=
        Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩
      rw [PhysicalWrites.initial_targets s] at p
      obtain ⟨v',member,e⟩ := Finset.mem_map.mp p
      simpa only [(terminalEmbed s).injective e] using member
    have initial := (RoundWriteClocks.mem_targets _ _ _ _).mp (orig ▸ mem)
    rcases q with ⟨q,b⟩
    cases b <;> cases initial
  let p : PhysicalWrites.offWrite s := ⟨w,notWrite⟩
  have term := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp nonzero).2) p (Finset.mem_univ p)
  change weight s (cuts s ∪ terminalTargets s) (Sum.elim (fun _ => false) z)
    (Sum.elim (fun _ => false) r) w ≠ 0 at term
  simp only [weight,ite_eq_right off] at term
  by_contra ne
  exact term (ite_eq_right (Ne.symm ne))

/-- The only remaining non-Bell factor in an occupied column. -/
def routedColumn (η : Ket (ResourceRegister s (physicalExtra s)).Wire)
    (a : BellAxis s → Bool) (z : ResourceWord s) : ℂ :=
  resourceSlice s η (z ∘ Subtype.val) (clearProbes P D
    (bellInputWord s (z ∘ oldResourceOnPhysical s) (fun _ _ => false) a))

/-- Recover the pre-entrance bits of an occupied column from the bare
entrance output. Only source halves and Pauli probes are reset. -/
def beforeBellWord (a : BellAxis s → Bool) (z : ResourceWord s) : ResourceWord s :=
  Sum.elim (clearProbes P D (bellInputWord s (z ∘ oldResourceOnPhysical s) (fun _ _ => false) a))
    (z ∘ Subtype.val) ∘ (extractionResourceLayout s).symm

theorem routed_column_at (η : Ket (ResourceRegister s (physicalExtra s)).Wire)
    (a : BellAxis s → Bool) (z : ResourceWord s) :
    routedColumn s η a z = η (beforeBellWord s a z) := rfl

theorem before_bell_old (a : BellAxis s → Bool) (z : ResourceWord s) (w : s.fresh.Wire) :
    beforeBellWord s a z (oldResourceOnPhysical s w) =
      clearProbes P D (bellInputWord s (z ∘ oldResourceOnPhysical s) (fun _ _ => false) a) w := by
  change Sum.elim _ _ ((extractionResourceLayout s).symm ((extractionResourceLayout s) (.inl w))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem before_bell_label (a : BellAxis s → Bool) (z : ResourceWord s) (q : BellBit s) :
    beforeBellWord s a z (oldResourceOnPhysical s (bellWire s q)) = inputBits s (fun _ _ => false) a q := by
  rw [before_bell_old]
  rcases q with ⟨v,b⟩
  cases b
  · change clearProbes P D _ (RoundEntrance.probePort P D v) = false
    simp only [clearProbes,probe_member s v,ite_true]
  · change clearProbes P D _ (sourcePort P D v) = a v
    rw [clear_source,completed_source]

theorem before_bell_outside (a : BellAxis s → Bool) (z : ResourceWord s)
    (w : (ResourceRegister s (physicalExtra s)).Wire)
    (off : w ∉ Set.range ((inputBell s).trans (oldResourceOnPhysical s))) :
    beforeBellWord s a z w = z w := by
  obtain ⟨w|w,rfl⟩ := (extractionResourceLayout s).surjective w
  · change beforeBellWord s a z (oldResourceOnPhysical s w) = _
    rw [before_bell_old]
    have notBell : w ∉ Set.range (inputBell s) := by
      rintro ⟨q,h⟩
      exact off ⟨q,congrArg (oldResourceOnPhysical s) h⟩
    have notProbe : w ∉ probePorts P D := by
      intro mem
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp mem
      exact notBell ⟨(q,false),rfl⟩
    rw [clearProbes,ite_eq_right notProbe,bellInputWord,Function.extend_apply' _ _ _ notBell]
    rfl
  · change Sum.elim _ _ ((extractionResourceLayout s).symm ((extractionResourceLayout s) (.inr w))) = _
    rw [Equiv.symm_apply_apply]
    rfl

def routedWeight (η : Ket (ResourceRegister s (physicalExtra s)).Wire)
    (a : BellAxis s → Bool) (r : ResourceWord s) : ℂ :=
  ∑ z : ResourceWord s, routedColumn s η a z * resourceGraphKernel s z r

theorem entrance_bell_factor_of_kernel (z r : ResourceWord s)
    (nz : resourceGraphKernel s z r ≠ 0) (c : s.ProbeControls) (a : BellAxis s → Bool) :
    entranceBellFactor s (z ∘ oldResourceOnPhysical s) c a =
      entranceBellFactor s (r ∘ oldResourceOnPhysical s) c a := by
  unfold entranceBellFactor
  apply Finset.prod_congr rfl
  intro v _
  have probe : probeBits P D v (z ∘ oldResourceOnPhysical s) =
      probeBits P D v (r ∘ oldResourceOnPhysical s) :=
    funext fun i => bell_record_fixed s z r nz (⟨v,i⟩,false)
  have source : sourceBits P D v (z ∘ oldResourceOnPhysical s) =
      sourceBits P D v (r ∘ oldResourceOnPhysical s) :=
    funext fun i => bell_record_fixed s z r nz (⟨v,i⟩,true)
  rw [source,probe]

/-- An occupied catalyst tuple factors the physical entrance Bell halves
from the rest of its readout. The common weight still uses the actual
slotted factory column and all physical readouts. -/
theorem occupied_readout (ψ : Ket s.old.Wire)
    (η : Ket (ResourceRegister s (physicalExtra s)).Wire) (a : BellAxis s → Bool)
    (writes : ∀ z, η z ≠ 0 → ∀ v : Vars s, z (oldResourceOnPhysical s (oldAddress s v)) = false)
    (source : ∀ x, η x ≠ 0 → ∀ v : BellAxis s, x (oldResourceOnPhysical s (sourcePort P D v)) = a v)
    (probe : ∀ x, η x ≠ 0 → ∀ v : BellAxis s, x (oldResourceOnPhysical s (RoundEntrance.probePort P D v)) = false)
    (y : s.old.Wire → Bool) (r : ResourceWord s) :
    run (physicalTerminalRead s) (execute (physicalSteps s)
      (run (physicalEnter s) (tensor ψ η))) (Sum.elim y r) =
      Slots.scale ^ (allAxes P).length * routedWeight s η a r *
        ∑ c : s.ProbeControls, entranceBellFactor s (r ∘ oldResourceOnPhysical s) c a * s.entranceWord c ψ y := by
  classical
  rw [readout_on_resources s ψ η writes]
  calc
    _ = ∑ z : ResourceWord s,
        (Slots.scale ^ (allAxes P).length * routedColumn s η a z * resourceGraphKernel s z r) *
        ∑ c : s.ProbeControls, entranceBellFactor s (r ∘ oldResourceOnPhysical s) c a * s.entranceWord c ψ y := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases nz : resourceGraphKernel s z r = 0
      · simp [nz]
      let o : OutsideExtraction s → Bool := z ∘ Subtype.val
      have seen (x : SourceWord s) : resourceSlice s η o x =
          η (Sum.elim x o ∘ (extractionResourceLayout s).symm) := rfl
      have sampled (x : SourceWord s) (v : s.fresh.Wire) :
          (Sum.elim x o ∘ (extractionResourceLayout s).symm) (oldResourceOnPhysical s v) = x v := by
        change Sum.elim x o ((extractionResourceLayout s).symm ((extractionResourceLayout s) (Sum.inl v))) = _
        rw [Equiv.symm_apply_apply]
        rfl
      have hasSource (x : SourceWord s) (h : resourceSlice s η o x ≠ 0) (v : BellAxis s) :
          x (sourcePort P D v) = a v := by
        rw [seen] at h
        exact (sampled x _).symm.trans (source _ h v)
      have hasProbe (x : SourceWord s) (h : resourceSlice s η o x ≠ 0) (v : BellAxis s) :
          x (RoundEntrance.probePort P D v) = false := by
        rw [seen] at h
        exact (sampled x _).symm.trans (probe _ h v)
      have point (c : s.ProbeControls) :
          (∑ t : {t : SourceWord s // s.controlsOf t = c},
            run (frontProbe P D) (resourceSlice s η o) t.val *
            s.freshColumn t.val (z ∘ oldResourceOnPhysical s)) =
          Slots.scale ^ (allAxes P).length * routedColumn s η a z *
          entranceBellFactor s (r ∘ oldResourceOnPhysical s) c a := by
        rw [occupied_entrance_column s (resourceSlice s η o) a hasSource hasProbe c,
          clear_completed s _ c (fun _ _ => false) a, entrance_bell_factor_of_kernel s z r nz]
        rfl
      rw [bare_entrance_columns]
      let H := Slots.scale ^ (allAxes P).length
      let W := routedColumn s η a z
      let F (c : s.ProbeControls) := entranceBellFactor s (r ∘ oldResourceOnPhysical s) c a * s.entranceWord c ψ y
      have ent :
          (∑ c : s.ProbeControls,
            (∑ t : {t : SourceWord s // s.controlsOf t = c},
              run (frontProbe P D) (resourceSlice s η o) t.val *
                s.freshColumn t.val (z ∘ oldResourceOnPhysical s)) * s.entranceWord c ψ y) =
              (H * W) * ∑ c, F c := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        rw [point c]
        exact mul_assoc ..
      change (_ * resourceGraphKernel s z r) = (H * W * resourceGraphKernel s z r) * ∑ c, F c
      rw [ent]
      exact mul_right_comm ..
    _ = _ := by
      let H := Slots.scale ^ (allAxes P).length
      let F : ℂ := ∑ c : s.ProbeControls,
        entranceBellFactor s (r ∘ oldResourceOnPhysical s) c a * s.entranceWord c ψ y
      let G (z : ResourceWord s) := routedColumn s η a z * resourceGraphKernel s z r
      calc
        _ = (∑ z : ResourceWord s, H * G z) * F := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun z _ => congrArg (· * F) (mul_assoc ..)
        _ = _ := by
          change (∑ z : ResourceWord s, H * G z) * F = (H * ∑ z, G z) * F
          exact congrArg (· * F) (Finset.mul_sum Finset.univ G H).symm

end
end DepthReduction.Efficient.ProbeSix

module

public import DepthReduction.Efficient.ProbeSixPhysicalCoefficients
public import DepthReduction.CoefficientBellTuples

/-! # Fix the native entrance Bell bits in an occupied resource column -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix

open Circuit Circuit.NativeBank Paper.Composition Pairing RoundLayout RoundEntrance.Placed
open Pairing.BlockResidual (BellBit BellAxis bellWire bellInExterior bellWire_mem)
open Circuit.EntranceBell (idleFactor)
open OccurrenceGraph (Site term)

noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable (s : RoundState)

local notation "P" => s.chain.banks
local notation "D" => s.chain.cut

/-- The probe/source pairs occupy independent coordinates of the old
fresh register. -/
def inputBell : BellBit s ↪ s.fresh.Wire where
  toFun := bellWire s
  inj' := fun _ _ eq => (bellInExterior s).injective (Subtype.ext eq)

def inputBits (c : s.ProbeControls) (a : BellAxis s → Bool) : BellBit s → Bool
  | (q,false) => c q.1 q.2
  | (q,true) => a q

/-- Complete the unchanged part of a fresh word with prescribed eigenbit
and Choi input labels. -/
def bellInputWord (z : SourceWord s) (c : s.ProbeControls) (a : BellAxis s → Bool) : SourceWord s :=
  Function.extend (inputBell s) (inputBits s c a) z

theorem bell_input_label (z : SourceWord s) (c : s.ProbeControls) (a : BellAxis s → Bool)
    (q : BellBit s) : bellInputWord s z c a (bellWire s q) = inputBits s c a q :=
  (inputBell s).injective.extend_apply _ _ q

theorem port_range (w : s.fresh.Wire) :
    w ∈ Set.range (inputBell s) ↔ ∃ u ∈ bellPairs P D, w ∈ u.ports := by
  constructor
  · rintro ⟨q,rfl⟩
    have member : q.1 ∈ allAxes P := by
      rcases q with ⟨⟨v,i⟩,b⟩
      simp [allAxes,List.mem_sigma,RoundEntrance.mem_sites]
    exact ⟨pair P D q.1,List.mem_map.mpr ⟨q.1,member,rfl⟩,bellWire_mem s q⟩
  · rintro ⟨u,hu,hw⟩
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hu
    have either : w = RoundEntrance.probePort P D q ∨ w = sourcePort P D q := by
      simpa [Circuit.EntranceBell.Pair.ports,pair] using hw
    rcases either with rfl|rfl
    · exact ⟨(q,false),rfl⟩
    · exact ⟨(q,true),rfl⟩

theorem probe_source_distinct (v w : BellAxis s) :
    RoundEntrance.probePort P D v ≠ sourcePort P D w :=
  fun eq => RoundEntrance.Placed.probe_ne_input (O := s.old.Wire) P D v w (congrArg Sum.inr eq)

theorem clear_source (z : SourceWord s) (w : BellAxis s) :
    clearProbes P D z (sourcePort P D w) = z (sourcePort P D w) := by
  apply ite_eq_right
  rintro hit
  obtain ⟨q,_,eq⟩ := List.mem_map.mp hit
  exact probe_source_distinct s q w eq

theorem all_axes_member (v : BellAxis s) : v ∈ allAxes P := by
  rcases v with ⟨v,i⟩
  simp [allAxes,List.mem_sigma,RoundEntrance.mem_sites]

theorem probe_member (q : BellAxis s) : RoundEntrance.probePort P D q ∈ probePorts P D :=
  List.mem_map.mpr ⟨q, all_axes_member s q, rfl⟩

/-- The front Hadamards create one uniform extraction control per
occurrence. Every other part of the occupied tuple keeps its amplitude. -/
theorem front_probe_value (η : Ket s.fresh.Wire)
    (blank : ∀ x, η x ≠ 0 → ∀ v : BellAxis s, x (RoundEntrance.probePort P D v) = false)
    (z : SourceWord s) :
    run (frontProbe P D) η z = Slots.scale ^ (allAxes P).length * η (clearProbes P D z) := by
  let ws := probePorts P D
  have gates : ws.map Gate.H = freshHs P D := by
    simp only [ws,probePorts,allAxes,List.sigma,List.map_flatMap,List.map_map,Function.comp_def,freshHs]
  have nd : ws.Nodup := (axes_unique P).map
    (fun _ _ eq => RoundEntrance.Placed.probe_injective (O := s.old.Wire) P D (congrArg Sum.inr eq))
  have clean (q) (hq : q ∈ ws) (x : SourceWord s) (bad : x q = true) : η x = 0 := by
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hq
    by_contra nz
    exact Bool.noConfusion (bad.symm.trans (blank x nz v))
  change run (serial _) η z = _
  rw [run_serial, ← gates]
  have eq := clean_controls ws nd η clean z
  simp only [ws,probePorts,List.length_map] at eq
  convert! eq using 1

def axisSource (v : Site P) (a : BellAxis s → Bool) (i : Fin (term P v).length) : Bool :=
  a ⟨v,i⟩

/-- Normalized Bell filters on the original source and Pauli probe ports. -/
def entranceBellFactor (z : SourceWord s) (c : s.ProbeControls) (a : BellAxis s → Bool) : ℂ :=
  ∏ v : Site P,
    let e := RoundState.xorShift (sourceBits P D v z) (axisSource s v a)
    Circuit.OrderedData.walsh (c v) e * Circuit.OrderedData.walsh e (probeBits P D v z)

theorem completed_controls (z : SourceWord s) (c : s.ProbeControls) (a : BellAxis s → Bool) :
    s.controlsOf (bellInputWord s z c a) = c := by
  funext v i
  exact bell_input_label s z c a (⟨v,i⟩,false)

theorem completed_source (z : SourceWord s) (c : s.ProbeControls) (a : BellAxis s → Bool)
    (v : BellAxis s) : bellInputWord s z c a (sourcePort P D v) = a v :=
  bell_input_label s z c a (v,true)

theorem completed_idle (z : SourceWord s) (c : s.ProbeControls) (a : BellAxis s → Bool) :
    idleFactor (bellPairs P D) (bellInputWord s z c a) z = 1 := by
  classical
  unfold idleFactor
  apply ite_eq_left
  intro w notPort
  have unused : w ∉ Set.range (inputBell s) := fun hit => by
    obtain ⟨u,hu,hw⟩ := (port_range s w).mp hit
    exact notPort u hu hw
  exact (Function.extend_apply' _ _ _ unused).symm

theorem completed_bell_column (z : SourceWord s) (c : s.ProbeControls) (a : BellAxis s → Bool) :
    s.freshColumn (bellInputWord s z c a) z = entranceBellFactor s z c a := by
  rw [RoundState.freshColumn,bell_columns,completed_idle,mul_one,bell_characters]
  apply Finset.prod_congr rfl
  intro v _
  have cv : probeBits P D v (bellInputWord s z c a) = c v :=
    congrFun (completed_controls s z c a) v
  have av : sourceBits P D v (bellInputWord s z c a) = axisSource s v a :=
    funext fun i => completed_source s z c a ⟨v,i⟩
  rw [cv,av]
  have xor (μ v : Fin (term P v).length → Bool) :
      Circuit.EntranceBell.signal v μ = RoundState.xorShift μ v := by
    rfl
  exact congrArg (fun e => Circuit.OrderedData.walsh (c v) e * Circuit.OrderedData.walsh e (probeBits P D v z))
    (xor _ _)

/-- Clearing the probes forgets the artificial entrance control word. -/
theorem clear_completed (z : SourceWord s) (c d : s.ProbeControls) (a : BellAxis s → Bool) :
    clearProbes P D (bellInputWord s z c a) = clearProbes P D (bellInputWord s z d a) := by
  funext w
  by_cases hit : w ∈ Set.range (inputBell s)
  · obtain ⟨⟨q,b⟩,rfl⟩ := hit
    cases b
    · change clearProbes P D (bellInputWord s z c a) (RoundEntrance.probePort P D q) =
        clearProbes P D (bellInputWord s z d a) (RoundEntrance.probePort P D q)
      simp only [clearProbes,probe_member s q,ite_true]
    · change clearProbes P D (bellInputWord s z c a) (sourcePort P D q) =
        clearProbes P D (bellInputWord s z d a) (sourcePort P D q)
      rw [clear_source,clear_source,completed_source,completed_source]
  · unfold clearProbes bellInputWord
    rw [Function.extend_apply' _ _ _ hit,Function.extend_apply' _ _ _ hit]

/-- At fixed entrance controls, an occupied Choi column contributes
one Fourier factor per old axis. The other resource coordinates are
left at the values read by the physical matrix. -/
theorem occupied_entrance_column (η : Ket s.fresh.Wire) (a : BellAxis s → Bool)
    (source : ∀ x, η x ≠ 0 → ∀ v : BellAxis s, x (sourcePort P D v) = a v)
    (blank : ∀ x, η x ≠ 0 → ∀ v : BellAxis s, x (RoundEntrance.probePort P D v) = false)
    (c : s.ProbeControls) (z : SourceWord s) :
    (∑ t : {t : SourceWord s // s.controlsOf t = c},
      run (frontProbe P D) η t.val * s.freshColumn t.val z) =
    Slots.scale ^ (allAxes P).length * η (clearProbes P D (bellInputWord s z c a)) *
      entranceBellFactor s z c a := by
  classical
  let t₀ : {t : SourceWord s // s.controlsOf t = c} :=
    ⟨bellInputWord s z c a,completed_controls s z c a⟩
  rw [Finset.sum_eq_single t₀]
  · change run (frontProbe P D) η t₀.val * s.freshColumn t₀.val z = _
    rw [show t₀.val = bellInputWord s z c a from rfl,front_probe_value s η blank,completed_bell_column]
  · intro t _ ne
    by_contra nz
    have both := mul_ne_zero_iff.mp nz
    have raw : η (clearProbes P D t.val) ≠ 0 := by
      rw [front_probe_value s η blank] at both
      exact (mul_ne_zero_iff.mp both.1).2
    have idle := both.2
    rw [RoundState.freshColumn,bell_columns] at idle
    have agree : ∀ w, (∀ u ∈ bellPairs P D, w ∉ u.ports) → z w = t.val w := by
      have idle := (mul_ne_zero_iff.mp idle).2
      unfold idleFactor at idle
      split at idle
      · assumption
      · exact (idle rfl).elim
    apply ne
    apply Subtype.ext
    funext w
    by_cases hit : w ∈ Set.range (inputBell s)
    · obtain ⟨⟨q,b⟩,rfl⟩ := hit
      change t.val (bellWire s (q,b)) = t₀.val (bellWire s (q,b))
      rw [show t₀.val = bellInputWord s z c a from rfl,bell_input_label]
      cases b
      · exact congrFun (congrFun t.property q.1) q.2
      · change t.val (sourcePort P D q) = a q
        rw [← clear_source s t.val q]
        exact source _ raw q
    · have outside (u) (hu : u ∈ bellPairs P D) (mem : w ∈ u.ports) : False :=
        hit ((port_range s w).mpr ⟨u,hu,mem⟩)
      change t.val w = bellInputWord s z c a w
      rw [bellInputWord,Function.extend_apply' _ _ _ hit]
      exact (agree w outside).symm
  · simp

end
end DepthReduction.Efficient.ProbeSix

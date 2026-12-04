module

public import DepthReduction.Efficient.ProbeSixPhysicalWrites

/-! # Move the initial write clock past the old-data entrance -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix.WriteEntry

open Circuit Circuit.TerminalChain Circuit.OverlappingPrograms Paper.Composition
open Pairing Pairing.RoundEntrance Pairing.RoundEntrance.Placed Pairing.RoundWriteClocks
open PhysicalMatrix (terminalEmbed)
open PhysicalWrites (Vars oldAddress initialTargets initialWrite graphWeight)

noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable (s : RoundState)

local notation "P" => s.chain.banks
local notation "D" => s.chain.cut

/-- The old-data extraction and Bell gates alone, embedded on the full
optimized round register. -/
def bareProgram : Program (PhysicalWire s) :=
  s.entrance.map (Layer.rename (oldOnPhysical s))

private theorem old_entrance_avoids {q : s.fresh.Wire} (selected : q ∈ targets P D startBit)
    {l : Layer (s.old.sum s.fresh).Wire} (hl : l ∈ s.entrance)
    {g : Gate (s.old.sum s.fresh).Wire} (hg : g ∈ l.gates) : Sum.inr q ∉ g.support := by
  intro hit
  have chosen := (mem_targets P D startBit q).mp selected
  have noProbe (a : Pairing.RoundLayout.Axis P) : q ≠ probePort P D a := by
    rintro rfl
    cases chosen
  have noSource (a : Pairing.RoundLayout.Axis P) : q ≠ sourcePort P D a := by
    rintro rfl
    cases chosen
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
  obtain rfl := List.mem_singleton.mp hg
  rcases List.mem_append.mp hk with he|hb
  · obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp he
    obtain ⟨i,hp|hd⟩ := extract_support P D s.entranceData v hv hit
    · exact noProbe ⟨v,i⟩ (Sum.inr.inj hp)
    · cases hd
  · obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp hb
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hv
    rcases bell_support P D ⟨v,i⟩ hi hit with hp|hs
    · exact noProbe ⟨v,i⟩ (Sum.inr.inj hp)
    · exact noSource ⟨v,i⟩ (Sum.inr.inj hs)

theorem bare_support : Uses (bareProgram s) (fun q => q ∉ initialTargets s) := by
  intro l hl g hg q hq selected
  obtain ⟨layer,layer_mem,rfl⟩ := List.mem_map.mp hl
  obtain ⟨gate,gate_mem,rfl⟩ := List.mem_map.mp hg
  rw [PhysicalWrites.initial_targets] at selected
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp selected
  rw [Gate.support_rename] at hq
  obtain ⟨w,hw,eq⟩ := Finset.mem_map.mp hq
  have same : w = Sum.inr a := (oldOnPhysical s).injective eq
  exact old_entrance_avoids s ha layer_mem gate_mem (same ▸ hw)

theorem initial_support : Uses (initialWrite s) (fun q => q ∈ initialTargets s) := by
  intro l hl g hg q hq
  let T : Finset s.fresh.Wire := targets P D startBit
  let b := boundary (fun w : s.fresh.Wire => decide (w ∈ T))
  change l ∈ [(parallelLayer (idle : Layer s.old.Wire) b).rename (oldOnPhysical s)] at hl
  obtain rfl := List.mem_singleton.mp hl
  simp only [Layer.rename,parallelLayer,idle,List.map_nil,List.nil_append] at hg
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
  obtain ⟨source,source_mem,rfl⟩ := List.mem_map.mp hf
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp source_mem
  have same : q = terminalEmbed s w := by simpa [Gate.rename,Gate.support] using hq
  subst q
  rw [PhysicalWrites.initial_targets]
  apply Finset.mem_map.mpr
  refine ⟨w,?_,rfl⟩
  simpa [T] using hw

/-- The actual preparation Hadamards can be applied after the bare
entrance, on arbitrary entangled inputs. -/
theorem initial_after_bare (φ : Ket (PhysicalWire s)) :
    run (physicalEnter s) φ = run (initialWrite s) (run (bareProgram s) φ) := by
  rw [PhysicalWrites.enter_decompose,run_append]
  change run (bareProgram s) (run (initialWrite s) φ) = _
  simp only [run_flatten]
  apply ExtractionOrdering.sweep_commute
  intro g hg h hh
  obtain ⟨l,hl,gl⟩ := List.mem_flatMap.mp hg
  obtain ⟨r,hr,hl'⟩ := List.mem_flatMap.mp hh
  exact Finset.disjoint_left.mpr fun q qg qh =>
    bare_support s l hl g gl q qg (initial_support s r hr h hl' q qh)

private theorem sweep_blank {W : Type} [DecidableEq W] (q : W) (gs : List (Gate W))
    (off : ∀ g ∈ gs, q ∉ g.support) (φ : Ket W) (zero : ∀ x, x q = true → φ x = 0) :
    ∀ x, x q = true → sweep gs φ x = 0 := by
  induction gs generalizing φ with
  | nil => exact zero
  | cons g gs ih =>
    rw [sweep_cons]
    apply ih (fun h hg => off h (List.mem_cons_of_mem _ hg)) _
    have miss := off g List.mem_cons_self
    intro x one
    cases g with
    | H w =>
      have ne : q ≠ w := by simpa [Gate.support] using miss
      have eval (b : Bool) : φ (Function.update x w b) = 0 :=
        zero _ (by rw [Function.update_of_ne ne]; exact one)
      simp [Gate.act,Slots.H,eval]
    | S _ | T _ => simp [Gate.act,zero x one]
    | cnot a b h =>
      have away : q ∉ ({b} : Finset W) := fun ht => miss (Finset.mem_insert_of_mem ht)
      exact zero _ (by simp [flipTargets,away,one])
    | fanout a ts h =>
      have away : q ∉ ts := fun ht => miss (Finset.mem_insert_of_mem ht)
      exact zero _ (by simp [flipTargets,away,one])

private theorem run_blank {W : Type} [DecidableEq W] (p : Program W) (q : W)
    (off : Uses p (· ≠ q)) (φ : Ket W) (blank : ∀ x, φ x ≠ 0 → x q = false)
    (y : W → Bool) (nz : run p φ y ≠ 0) : y q = false := by
  rw [run_flatten] at nz
  cases bit : y q
  · rfl
  · exfalso
    apply nz
    apply sweep_blank q _ _ φ _ y bit
    · intro g hg hit
      obtain ⟨l,hl,gl⟩ := List.mem_flatMap.mp hg
      exact off l hl g gl q hit rfl
    · intro x one
      by_contra active
      exact Bool.noConfusion (one.symm.trans (blank x active))

/-- Blank write ports stay blank through the lifted entrance. -/
theorem bare_clean (φ : Ket (PhysicalWire s))
    (input : ∀ x, φ x ≠ 0 → ∀ v : Vars s, x (PhysicalWrites.address s v) = false)
    (x : PhysicalWire s → Bool) (nz : run (bareProgram s) φ x ≠ 0) (v : Vars s) :
    x (PhysicalWrites.address s v) = false := by
  apply run_blank (bareProgram s) _ _ φ (fun y ny => input y ny v) x nz
  have selected : PhysicalWrites.address s v ∈ initialTargets s :=
    Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩
  exact (bare_support s).mono (Q := (· ≠ PhysicalWrites.address s v))
    (fun q off eq => off (eq.symm ▸ selected))

/-- Contract the write variables on the actual schedule given any state
with blank write ports before the physical entrance. -/
theorem contracted_entry (φ : Ket (PhysicalWire s))
    (input : ∀ x, φ x ≠ 0 → ∀ v : Vars s, x (PhysicalWrites.address s v) = false) (out : PhysicalWire s → Bool) :
    run (physicalTerminalRead s) (execute (physicalSteps s) (run (physicalEnter s) φ)) out =
      ∑ x, run (bareProgram s) φ x * graphWeight s x out := by
  rw [initial_after_bare]
  exact PhysicalWrites.clean_amplitude s _ out (bare_clean s φ input)

abbrev ResourceWire := (ResourceRegister s (physicalExtra s)).Wire

/-- A clean resource can enter with any data ket. Only the resource write
ports are required to be blank. -/
theorem contracted_resource (ψ : Ket s.old.Wire) (ρ : Ket (ResourceWire s))
    (blank : ∀ r, ρ r ≠ 0 → ∀ v : Vars s, r (oldResourceOnPhysical s (oldAddress s v)) = false)
    (out : PhysicalWire s → Bool) :
    run (physicalTerminalRead s) (execute (physicalSteps s) (run (physicalEnter s) (tensor ψ ρ))) out =
      ∑ x, run (bareProgram s) (tensor ψ ρ) x * graphWeight s x out := by
  apply contracted_entry s
  intro x nz v
  exact blank (x ∘ Sum.inr) (mul_ne_zero_iff.mp nz).2 v

end
end DepthReduction.Efficient.ProbeSix.WriteEntry

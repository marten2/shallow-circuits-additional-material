module

public import DepthReduction.Efficient.ProbeSixPlacedReadout
public import DepthReduction.Efficient.ProbeSixPlacedClock

/-! # Initialize the four non-eigenbit ports of each placed detector -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix.Placement

open Circuit FamilyPreparation NativeBank

noncomputable section

def innerPorts (p : Ports) : Bool := decide (2 ≤ p.val)

def eigenWord (a b : Bool) (p : Ports) : Bool :=
  if p = 0 then a else if p = 1 then b else false

/-- The four auxiliary graph ports are prepared in one Hadamard clock. -/
def portWarmup : Program Ports := [NativePauli.gates .H innerPorts]

theorem portWarmup_exact (a b : Bool) (y : Ports → Bool) :
    run portWarmup (basis (eigenWord a b)) y =
      if y 0 = a ∧ y 1 = b then Slots.scale^4 else 0 := by
  have plus (w : Bool) : NativePauli.Kind.H.single (NativePauli.localBasis false) w = Slots.scale := by
    simp [NativePauli.Kind.single,Slots.H,NativePauli.localBasis]
  rw [portWarmup,run_singleton,NativePauli.basis_product,NativePauli.layer_product]
  by_cases ha : y 0 = a <;> by_cases hb : y 1 = b <;>
    simp [NativePauli.product,Fin.prod_univ_succ,innerPorts,eigenWord,plus,
      NativePauli.localBasis,ha,hb]
  ring

set_option synthInstance.maxSize 4096

variable {A : Type} [DecidableEq A] (ps : List (Bank.Poly A)) (cut : ℕ → A → Bool)

def localWarmup (j : RoundJob ps cut) : Program (Local ps cut j) :=
  parallel (parallel ([] : Program (Control ps cut j)) portWarmup) []

def localCold (v : Pairing.Wire → Bool) (j : RoundJob ps cut) (a b : Bool) :
    Ket (Local ps cut j) :=
  cleanInput (tensor (basis (v ∘ (selectors ps cut j).get)) (basis (eigenWord a b)))

theorem localWarmup_exact (v : Pairing.Wire → Bool) (j : RoundJob ps cut) (a b : Bool) :
    run (localWarmup ps cut j) (localCold ps cut v j a b) = localInput ps cut v j a b := by
  rw [localWarmup,localCold,logical_action,parallel_run,run_nil,localInput]
  apply congrArg cleanInput
  funext x
  simp [tensor,readoutInput,portWarmup_exact,Function.comp_apply,mul_comm]

def cold (v : Pairing.Wire → Bool) (a b : RoundJob ps cut → Bool) (φ : Ket (Unused ps cut)) :
    Ket (Physical ps cut) :=
  relabel (layout ps cut) (tensor (product (Local ps cut)
    (fun j => localCold ps cut v j (a j) (b j)) (jobs ps cut)) φ)

def warmup : Program (Physical ps cut) :=
  FamilyPreparation.program (Local ps cut) (embed ps cut) (jobs ps cut) (jobs_nodup ps cut)
    (localWarmup ps cut)

theorem warmup_depth : depth (warmup ps cut) ≤ 1 :=
  FamilyPreparation.program_depth _ _ _ _ _ _ (fun _ _ => Nat.le_refl 1)

theorem warmup_exact (v : Pairing.Wire → Bool) (a b : RoundJob ps cut → Bool)
    (φ : Ket (Unused ps cut)) :
    run (warmup ps cut) (cold ps cut v a b φ) = prepared ps cut v a b φ := by
  have h := FamilyPreparation.program_exact (Local ps cut) (embed ps cut) (jobs ps cut)
    (jobs_nodup ps cut) (localWarmup ps cut) (fun j => localCold ps cut v j (a j) (b j)) φ
  simpa only [warmup,cold,prepared,layout,localWarmup_exact] using h

/-- Bell eigenbits, primed coherent selector copies and the spectator
reference enter the placed family. The four inner ports start at zero. -/
theorem warm_readout_column (x : Physical ps cut → Bool) (a b : RoundJob ps cut → Bool)
    (φ : Ket (Unused ps cut)) (sel : SelectorsAgree ps cut x) (zero : ScratchZero ps cut x) :
    run (warmup ps cut ++ readout ps cut) (cold ps cut (value ps cut x) a b φ) x =
      ((jobs ps cut).map fun j => localWeight ps cut j (value ps cut x) (a j) (b j)).prod *
        φ (x ∘ Subtype.val) := by
  rw [run_append,warmup_exact,readout_column ps cut x a b φ sel zero]

theorem warm_readout_depth : depth (warmup ps cut ++ readout ps cut) ≤ 11 := by
  simpa only [depth,List.length_append] using Nat.add_le_add (warmup_depth ps cut) (readout_depth ps cut)

section Clock

open GeneralClifford CubicStage Pivots

theorem warmup_clifford : IsClifford (warmup ps cut) := by
  have fourH : IsClifford portWarmup := by
    intro l hl g hg i
    rw [List.mem_singleton.mp hl] at hg
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hg
    simp [NativePauli.Kind.gate]
  have rows (j : RoundJob ps cut) : IsClifford (localWarmup ps cut j) :=
    clifford_parallel _ [] (clifford_parallel [] _ (fun _ h => (List.not_mem_nil h).elim) fourH)
      (fun _ h => (List.not_mem_nil h).elim)
  have packed := FamilyClocks.together_clifford (Local ps cut) (localWarmup ps cut) (jobs ps cut) rows
  change IsClifford ((parallel _ ([] : Program (Unused ps cut))).map
    (Layer.rename (layout ps cut).toEmbedding))
  exact map_clifford _ (clifford_parallel _ [] packed (fun _ h => (List.not_mem_nil h).elim))

/-- Prepare the four inner ports and read the family at one shared T clock. -/
def preparedClocks : NamedClocks (Physical ps cut) 1 where
  before s := warmup ps cut ++ (placedClocks ps cut).before s
  before_clifford s := clifford_append (warmup_clifford ps cut) ((placedClocks ps cut).before_clifford s)
  clock s := (placedClocks ps cut).clock s
  clock_only_T s := (placedClocks ps cut).clock_only_T s
  after := (placedClocks ps cut).after
  after_clifford := (placedClocks ps cut).after_clifford

theorem preparedClocks_program :
    (preparedClocks ps cut).program = warmup ps cut ++ (placedClocks ps cut).program := by
  simp [preparedClocks,NamedClocks.program,List.append_assoc]

theorem preparedClocks_column (x : Physical ps cut → Bool) (a b : RoundJob ps cut → Bool)
    (φ : Ket (Unused ps cut)) (sel : SelectorsAgree ps cut x) (zero : ScratchZero ps cut x) :
    run (preparedClocks ps cut).program (cold ps cut (value ps cut x) a b φ) x =
      ((jobs ps cut).map fun j => localWeight ps cut j (value ps cut x) (a j) (b j)).prod *
        φ (x ∘ Subtype.val) := by
  rw [preparedClocks_program,run_append,warmup_exact]
  change run (placedClocks ps cut).program
    (relabel (layout ps cut) (tensor (product (Local ps cut)
      (fun j => localInput ps cut (value ps cut x) j (a j) (b j)) (jobs ps cut)) φ)) x = _
  rw [placedClocks_exact]
  exact readout_column ps cut x a b φ sel zero

end Clock

end

end DepthReduction.Efficient.ProbeSix.Placement

module

public import DepthReduction.Efficient.ProbeSixWarmup
public import DepthReduction.Efficient.ClockSequence

/-! # Load the six-qubit readout ports from the physical Bell endpoints -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix.Placement

open Circuit NativeBank FamilyPreparation
open Pairing SiteCompiler RoundLayout ProbeProgram

noncomputable section

set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [DecidableEq A] (ps : List (Bank.Poly A)) (cut : ℕ → A → Bool)

abbrev RoundGroup := (b : PairIndex ps) × Load.Group (rightSites ps b)

abbrev Predicate (g : RoundGroup ps) :=
  GroupIndex (innerCut ps cut g.1) (leftSites ps g.1) (rightSites ps g.1) g.2.1 g.2.2.1

def groupJobs : ((g : RoundGroup ps) × Predicate ps cut g) ≃ RoundJob ps cut where
  toFun | ⟨⟨b,i,m,s⟩,p⟩ => ⟨b,i,m,s,p⟩
  invFun | ⟨b,i,m,s,p⟩ => ⟨⟨b,i,m,s⟩,p⟩
  left_inv := by rintro ⟨⟨b,i,m,s⟩,p⟩; rfl
  right_inv := by rintro ⟨b,i,m,s,p⟩; rfl

/-- The first two ports receive the XX and ZZ eigenbits respectively. -/
def eigenPort (b : Bool) : Ports := if b then 1 else 0

theorem eigenPort_injective : Function.Injective eigenPort := by
  decide

abbrev Inputs (g : RoundGroup ps) := Predicate ps cut g × Bool
abbrev LoadArea (g : RoundGroup ps) := Bool ⊕ Inputs ps cut g

def dataBlock (g : RoundGroup ps) (side : Bool) : Blocks ps cut :=
  ⟨g.1,.inl (Load.groupMap (innerCut ps cut g.1) (leftSites ps g.1) (rightSites ps g.1) g.2 (.inl side))⟩

private theorem data_port_name (g : RoundGroup ps) (b : Bool) :
    blockName ps cut (dataBlock ps cut g b) =
      Load.dataName ((rightSites ps g.1).get g.2.1) g.2.2.1 g.2.2.2 b :=
  Load.placement_name ..

theorem data_block_injective : Function.Injective (fun p : RoundGroup ps × Bool => dataBlock ps cut p.1 p.2) := by
  rintro ⟨⟨b,i,m,sw⟩,a⟩ ⟨⟨c,j,n,uv⟩,z⟩ eq
  have bc : b = c := congrArg Sigma.fst eq
  subst c
  have names := (data_port_name ps cut ⟨b,i,m,sw⟩ a).symm.trans
    ((congrArg (blockName ps cut) eq).trans (data_port_name ps cut ⟨b,j,n,uv⟩ z))
  have sameSite : ((rightSites ps b).get i).id = ((rightSites ps b).get j).id := (Wire.lateBell.inj names).1
  let ids := ((rightSites ps b).map OldSite.id)
  let left : Fin ids.length := ⟨i,by simp [ids]⟩
  let right : Fin ids.length := ⟨j,by simp [ids]⟩
  have hit : ids.get left = ids.get right := by simpa [ids,left,right] using sameSite
  have ij : i = j := Fin.ext (congrArg (fun j : Fin ids.length => j.val)
    ((number_unique (2*b.val+1) (bankAt ps (2*b.val+1))).get_inj_iff.mp hit))
  subst j
  have mn : m = n := Subtype.ext (List.map_injective_iff.mpr Fin.val_injective (Wire.lateBell.inj names).2.1)
  subst n
  have pair := Load.endpoint_injective ((rightSites ps b).get i) m (a₁ := (sw,a)) (a₂ := (uv,z))
    (Wire.lateBell.inj names).2.2
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
  rfl

def loadPort (g : RoundGroup ps) : LoadArea ps cut g → Physical ps cut
  | .inl b => oldWire ps cut (.inl (RoundLayout.block ps cut (dataBlock ps cut g b)))
  | .inr (p,b) => embed ps cut ⟨groupJobs ps cut ⟨g,p⟩,.inl (.inr (eigenPort b))⟩

private theorem different_ports (g h : RoundGroup ps) (p : Inputs ps cut h) (b : Bool) :
    loadPort ps cut g (.inl b) ≠ loadPort ps cut h (.inr p) := by
  obtain ⟨j,side⟩ := p
  intro eq
  rw [loadPort,loadPort,embed_port] at eq
  have names := congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj eq))
  change blockName ps cut (dataBlock ps cut g b) = name ps cut (groupJobs ps cut ⟨h,j⟩) (eigenPort side) at names
  rw [data_port_name] at names
  cases names

private theorem same_data (g h : RoundGroup ps) (a z : Bool)
    (eq : loadPort ps cut g (.inl a) = loadPort ps cut h (.inl z)) : (g,a) = (h,z) := by
  have old : (Sum.inl (RoundLayout.block ps cut (dataBlock ps cut g a)) : RoundLayout.Fresh ps cut) =
      Sum.inl (RoundLayout.block ps cut (dataBlock ps cut h z)) := (oldWire ps cut).injective eq
  have onBlock := (RoundLayout.block ps cut).injective (Sum.inl.inj old)
  exact data_block_injective ps cut (a₁ := (g,a)) (a₂ := (h,z)) onBlock

/-- Every native loader uses the existing pair of `lateBell` wires and
the first two detector ports for each occurrence in that transposition. -/
def loaderEmbedding : ((g : RoundGroup ps) × LoadArea ps cut g) ↪ Physical ps cut where
  toFun z := loadPort ps cut z.1 z.2
  inj' := by
    rintro ⟨g,a|⟨p,b⟩⟩ ⟨h,z|⟨q,c⟩⟩ eq
    · have same := same_data ps cut g h a z eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      rfl
    · exact (different_ports ps cut g h (q,c) a eq).elim
    · exact (different_ports ps cut h g (p,b) z eq.symm).elim
    · change loadPort ps cut g (.inr (p,b)) = loadPort ps cut h (.inr (q,c)) at eq
      rw [loadPort,loadPort,embed_port,embed_port] at eq
      have same := (portWire ps cut).injective (Sum.inl.inj (Sum.inl.inj eq))
      have jobsEq := (groupJobs ps cut).injective (congrArg Prod.fst same)
      have bitsEq := eigenPort_injective (congrArg Prod.snd same)
      cases jobsEq
      cases bitsEq
      rfl

def groups : List (RoundGroup ps) := Finset.univ.toList

omit [DecidableEq A] in
theorem groups_nodup : (groups ps).Nodup := Finset.nodup_toList _

def inputSource (g : RoundGroup ps) : Inputs ps cut g → Option Bool := some ∘ Prod.snd

def localLoader (g : RoundGroup ps) : Program (LoadArea ps cut g) :=
  Load.circuit (inputSource ps cut g)

def loaders : Program (Physical ps cut) :=
  FamilyPreparation.program (LoadArea ps cut) (loaderEmbedding ps cut) (groups ps) (groups_nodup ps)
    (localLoader ps cut)

theorem loaders_depth : depth (loaders ps cut) ≤ 5 :=
  FamilyPreparation.program_depth _ _ _ _ _ _ (fun _ _ => (Load.circuit_depth _).le)

abbrev LoaderUnused := FamilyPreparation.Unused (LoadArea ps cut) (loaderEmbedding ps cut) (groups ps) (groups_nodup ps)

def loaderLayout := FamilyPreparation.layout (LoadArea ps cut) (loaderEmbedding ps cut) (groups ps) (groups_nodup ps)

/-- The native family preserves any spectator register. Each supplied Bell
eigenstate is restored, and all its detector entrances receive both bits. -/
theorem loaders_exact (a b : RoundGroup ps → Bool) (φ : Ket (LoaderUnused ps cut)) :
    let P := LoadArea ps cut
    let e := loaderLayout ps cut
    run (loaders ps cut) (relabel e (tensor (product P (fun g =>
      tensor (Load.bell (a g) (b g)) (basis fun _ => false)) (groups ps)) φ)) =
    relabel e (tensor (product P (fun g => tensor (Load.bell (a g) (b g))
      (basis (Load.bits (a g) (b g) ∘ Prod.snd))) (groups ps)) φ) := by
  dsimp only
  rw [loaders,loaderLayout,FamilyPreparation.program_exact]
  congr 3
  funext g
  rw [localLoader,Load.eigen_exact]
  congr 1
  funext y
  have supported : (fun q => xor (y q) (Load.tapped (inputSource ps cut g) (Load.bits (a g) (b g)) q)) =
      (fun _ => false) ↔ y = Load.bits (a g) (b g) ∘ Prod.snd := by
    rw [funext_iff,funext_iff]
    apply forall_congr'
    intro q
    change xor (y q) (Load.bits (a g) (b g) q.2) = false ↔ y q = Load.bits (a g) (b g) q.2
    cases y q <;> cases Load.bits (a g) (b g) q.2 <;> decide
  simp [basis,supported]

/-- The placement also acts on coherent sums of Bell assignments with
spectator amplitudes that may depend on the whole assignment. -/
theorem loaders_superposition {I : Type} [Fintype I] (weight : I → ℂ)
    (a b : I → RoundGroup ps → Bool) (φ : I → Ket (LoaderUnused ps cut)) :
    let P := LoadArea ps cut
    let e := loaderLayout ps cut
    let initial (i : I) := relabel e (tensor (product P (fun g =>
      tensor (Load.bell (a i g) (b i g)) (basis fun _ => false)) (groups ps)) (φ i))
    let copied (i : I) := relabel e (tensor (product P (fun g =>
      tensor (Load.bell (a i g) (b i g)) (basis (Load.bits (a i g) (b i g) ∘ Prod.snd))) (groups ps)) (φ i))
    run (loaders ps cut) (∑ i, weight i • initial i) = ∑ i, weight i • copied i := by
  dsimp only
  rw [← linearRun_apply,map_sum]
  simp only [map_smul,linearRun_apply,loaders_exact]

section Clock

open GeneralClifford CubicStage Pivots

private theorem bell_serial (gs : List (Gate Bool)) (h : ∀ g ∈ gs, ∀ i, g ≠ .T i) :
    IsClifford (serial gs) := by
  intro l hl g hg
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hl
  have e : g = f := List.mem_singleton.mp hg
  subst g
  exact h f hf

theorem local_loader_clifford (g : RoundGroup ps) : IsClifford (localLoader ps cut g) := by
  have enter : IsClifford Load.enter := bell_serial _ (by simp)
  have leave : IsClifford Load.leave := bell_serial _ (by simp)
  have idleWork : IsClifford ([] : Program (Inputs ps cut g)) := by simp [IsClifford]
  exact clifford_append
    (clifford_append (clifford_parallel _ [] enter idleWork) (scatter_clifford (inputSource ps cut g)))
    (clifford_parallel _ [] leave idleWork)

theorem loaders_clifford : IsClifford (loaders ps cut) := by
  let frame := runTogether (LoadArea ps cut) (localLoader ps cut) (groups ps)
  have h : IsClifford frame := FamilyClocks.together_clifford _ _ _ (local_loader_clifford ps cut)
  change IsClifford ((parallel frame ([] : Program (LoaderUnused ps cut))).map
    (Layer.rename (loaderLayout ps cut).toEmbedding))
  have noop : IsClifford ([] : Program (LoaderUnused ps cut)) := fun _ h => (List.not_mem_nil h).elim
  exact map_clifford _ (clifford_parallel frame [] h noop)

/-- Selectors and copied Bell eigenbits enter a single shared T clock for
all detectors in the numbered round. -/
def loadedReadoutClocks : NamedClocks (Physical ps cut) 1 :=
  (NamedClocks.ofClifford ([copyLayer ps cut] ++ loaders ps cut)
    (clifford_append (scatter_clifford (copySource ps cut)) (loaders_clifford ps cut))).append
      (preparedClocks ps cut)

theorem loaded_readout_program : (loadedReadoutClocks ps cut).program =
    [copyLayer ps cut] ++ loaders ps cut ++ warmup ps cut ++ (placedClocks ps cut).program := by
  rw [loadedReadoutClocks,NamedClocks.append_program,NamedClocks.ofClifford_program,preparedClocks_program]
  simp only [List.append_assoc]

theorem loaded_readout_depth : depth (loadedReadoutClocks ps cut).program ≤ 17 := by
  have before (s : ℕ) : depth ((placedClocks ps cut).before s) ≤ 4 := by
    simp only [placedClocks,depth,List.length_map]
    change depth (runTogether (Local ps cut) (fun j => (localClocks ps cut j).before s) (jobs ps cut)) ≤ 4
    exact runTogether_depth _ _ _ _ (fun _ _ => le_rfl)
  have after : depth (placedClocks ps cut).after ≤ 5 := by
    simp only [placedClocks,depth,List.length_map]
    change depth (runTogether (Local ps cut) (fun j => (localClocks ps cut j).after) (jobs ps cut)) ≤ 5
    exact runTogether_depth _ _ _ _ (fun _ _ => le_rfl)
  have placed : depth (placedClocks ps cut).program ≤ 10 := by
    have b := before 0
    simp [NamedClocks.program,depth] at b after ⊢
    omega
  have enter := loaders_depth ps cut
  have warm := warmup_depth ps cut
  rw [loaded_readout_program]
  simp only [depth,List.length_append,List.length_singleton] at *
  omega

end Clock

end

end DepthReduction.Efficient.ProbeSix.Placement

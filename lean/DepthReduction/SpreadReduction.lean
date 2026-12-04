module

public import DepthReduction.SpreadProgram
public import DepthReduction.StagePass
public import DepthReduction.SourceWidth

/-! # Clean reduction for arbitrary bounded-spread Clifford blocks -/

@[expose] public section
namespace DepthReduction.Seed.Native.Spread.Source
open Circuit NativeBank Paper Paper.Composition Spatial
noncomputable section
variable {n b : ℕ} (s : Source n b)

def clocks := 14*(s.tDepth+1)+76*s.tDepth

def wires := 2*((2*n+1)+(s.tDepth+1)*widthPerClifford n b+s.tDepth*n)

theorem physical_limits :
    let q := s.stage.numbered
    let k := Fintype.card (s.stage.ambient.Wire ⊕ s.stage.ambient.Wire)
    depth s.stage.toPass.prep ≤ GeneralClifford.depthBound ∧ depth q ≤ clocks s ∧ k ≤ wires s ∧
    (∀ l ∈ q.map Seed.ofPhysical, ∀ i, (l.transfer i).length ≤ 2*(b+2)) ∧
    (∀ l ∈ q.map Seed.ofPhysical, ∀ i, (Seed.column l i).length ≤ 2*(b+2)) := by
  obtain ⟨prep,time,width,bound⟩ := resources s
  obtain ⟨hp,hd,hw⟩ := s.stage.pass_resources
  dsimp only
  refine ⟨hp.le.trans prep, hd.le.trans time,?_,?_,?_⟩
  · rw [hw]
    have card : Fintype.card (OrdinaryFlag.Data n) = 2*n+1 := by
      simp [OrdinaryFlag.Data,Paper.Restoration.Flags,Fintype.card_sum]; omega
    rw [card]
    unfold wires; omega
  · intro l hl i
    obtain ⟨actual,hm,rfl⟩ := List.mem_map.mp hl
    exact (seed_rows actual b (s.stage.numbered_support bound _ hm) i).trans (by omega)
  · intro l hl i
    obtain ⟨actual,hm,rfl⟩ := List.mem_map.mp hl
    exact seed_columns actual b (s.stage.numbered_support bound _ hm) i

/-- The only branch hypothesis lies in the pairing rounds of the spatial backend.
The encoder and all data, flag, preparation and routing bounds are derived here. -/
theorem reduction (branches : ∀ j : Fin (FlaggedSeed.rounds s.stage.numbered),
    (RoundState.advance^[j.val] (roundState s.stage.numbered)).BasisBranches) :
    let D := clocks s
    let k := wires s
    let a := 2*(b+2)
    let L := D*(2*k*((1+6*a)*9))+12*k
    ∃ (reg : Composition.Register) (c : Program (Fin n ⊕ reg.Wire)), Clean c (run s.flatten) ∧
      depth c ≤ FlaggedSeed.roundTripDepth + compiledDepthBound 4 ∧
      Fintype.card (Fin n ⊕ reg.Wire) ≤ widthPolynomial k D L * (4096*widthBase*(a+2)^2)^(4*(D+2)^2) := by
  obtain ⟨pr,time,width,rows,cols⟩ := physical_limits s
  have pd : depth s.stage.toPass.prep ≤ GeneralClifford.depthBound := pr
  obtain ⟨reg,c,ok,dep,cap⟩ := spread_encoded_bound OrdinaryFlag.label s.flatten s.stage.numbered
    s.stage.toPass s.stage.pass_cliffords pd _ rows cols branches
  refine ⟨reg,c,ok,dep,cap.trans ?_⟩
  have d : s.stage.numbered.length ≤ clocks s := time
  apply Nat.mul_le_mul
  · dsimp only [widthPolynomial]
    gcongr
  · apply Nat.pow_le_pow_right (Nat.mul_pos (Nat.mul_pos (by decide) widthBase_pos) (by positivity))
    gcongr

end
end DepthReduction.Seed.Native.Spread.Source

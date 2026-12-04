module

public import DepthReduction.WriteSuperposition
public import DepthReduction.WriterSupport

/-! # Native preparation, scheduled middle and terminal readout -/

@[expose] public section
namespace DepthReduction.Pairing.NamedWriteMatrix
open Bank Circuit TerminalChain NativeBank CutKernel Paper.Composition RoundWriteKernel Slots
noncomputable section
variable (s : RoundState)

def selected : Finset s.fresh.Wire := Finset.univ.map (address s)

theorem selected_eq : selected s = RoundWriteClocks.targets s.chain.banks s.chain.cut RoundWriteClocks.startBit := by
  classical
  ext q
  apply Iff.trans _ (RoundWriteClocks.mem_targets s.chain.banks s.chain.cut RoundWriteClocks.startBit q).symm
  constructor
  · intro hit
    obtain ⟨⟨i,t|w⟩,_,rfl⟩ := Finset.mem_map.mp hit
    · have tag := terminal_port (banks s) (address_scope s.chain.cut s.chain.banks) i t
      change RoundWriteClocks.startBit (TerminalWrites.port _ t) = true
      generalize TerminalWrites.port ((banks s).get i).outputs t = q at tag ⊢
      cases q <;> simp_all [terminalTime,RoundWriteClocks.startBit]
    · have tag := private_port (banks s) (address_scope s.chain.cut s.chain.banks) i w
      change RoundWriteClocks.startBit w.val = true
      rcases w with ⟨q,hq⟩; cases q <;> simp_all [privateTime,RoundWriteClocks.startBit]
  · intro start
    rcases q with w|scratch
    · obtain ⟨a,eq⟩ := (start_named_iff s.chain.banks s.chain.cut w.val start).mp w.property
      exact Finset.mem_map.mpr ⟨a,Finset.mem_univ _,congrArg Sum.inl (Subtype.ext eq)⟩
    · cases start

def recover (x : s.fresh.Wire → Bool) : AllChoices s := fun i =>
  (fun t => x (address s ⟨i,.inl t⟩),fun p => x (address s ⟨i,.inr p⟩))

private theorem recover_put (base : s.fresh.Wire → Bool) (a : AllChoices s) :
    recover s (put s base a) = a := by
  funext i
  apply Prod.ext <;> funext t <;> simp [recover,put_at,bits]

theorem prepare_column (base : s.fresh.Wire → Bool) (clean : ∀ v, base (address s v) = false) :
    run (RoundWriteClocks.clock (selected s)) (basis base) =
      ∑ a : AllChoices s, (scale ^ Fintype.card (Vars s)) • basis (put s base a) := by
  classical
  funext y
  rw [RoundWriteClocks.clock_entry]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  let chosen := recover s y
  by_cases same : ∀ q : offWrite s, y q.val = base q.val
  · have eq : y = put s base chosen := by
      funext q; by_cases hit : q ∈ Set.range (address s)
      · obtain ⟨v,rfl⟩ := hit; rw [put_at]; rcases v with ⟨i,t|p⟩ <;> rfl
      · exact (same ⟨q,hit⟩).trans (put_else s base chosen ⟨q,hit⟩).symm
    rw [Finset.sum_eq_single chosen]
    · rw [basis,ite_eq_left eq,mul_one]
      let f (q : s.fresh.Wire) := boundaryWeight s (selected s) base y q
      change (∏ q, f q) = _
      rw [← (complete s).prod_comp f,Fintype.prod_sum_type]
      have take (v : Vars s) : f (complete s (.inl v)) = scale := by
        change boundaryWeight s (selected s) base y (address s v) = _
        have h : address s v ∈ selected s := Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩
        simp [boundaryWeight,h,clean,phase]
      have rest (q : offWrite s) : f (complete s (.inr q)) = 1 := by
        change boundaryWeight s (selected s) base y q.val = _
        have h : q.val ∉ selected s := fun hit => q.property (by simpa [selected] using hit)
        simp [boundaryWeight,h,same q]
      simp [take,rest]
    · intro a _ ne
      have neq : y ≠ put s base a := by
        intro h
        exact ne (recover_put s base a ▸ (congrArg (recover s) h).symm)
      simp [basis,neq]
    · simp
  · obtain ⟨q,ne⟩ : ∃ q : offWrite s, y q.val ≠ base q.val := by simpa using same
    have h : q.val ∉ selected s := fun hit => q.property (by simpa [selected] using hit)
    have zero : entries (selected s) base y = 0 := Finset.prod_eq_zero (Finset.mem_univ q.val) (by simp [h,ne])
    rw [zero,eq_comm]
    apply Finset.sum_eq_zero; intro a _
    have neq : y ≠ put s base a := fun h => ne ((congrFun h q.val).trans (put_else s base a q))
    simp [basis,neq]

def middleLinear : ℕ → List (Step s.advance.chain.Register) → Ket s.fresh.Wire →ₗ[ℂ] Ket s.fresh.Wire
  | _,[] => LinearMap.id
  | j,st::ss => (middleLinear (j+1) ss).comp ((linearSweep (s.freshGates j st)).comp (bankLinear (s.freshBank st)))

theorem middleLinear_apply (j : ℕ) (ss : List (Step s.advance.chain.Register)) (η : Ket s.fresh.Wire) :
    middleLinear s j ss η = s.freshMiddle j ss η := by
  induction ss generalizing j η with
  | nil => rfl
  | cons st ss ih =>
    change middleLinear s (j+1) ss (linearSweep _ (NativeBank.action _ η)) = _
    rw [ih,linearSweep_apply]; rfl

open scoped Classical in
/-- Run the plus clock, actual emitted active/hidden middle and terminal H
clock. Summing the actual write register leaves the graph signs and the
Hadamard/delta kernel on all remaining qubits. -/
theorem native_plus_matrix (base out : s.fresh.Wire → Bool) (clean : ∀ v, base (address s v) = false) :
    let bs := banks s
    let x := raw s (into s base)
    let y := raw s (into s out)
    run (RoundWriteClocks.readTerminal s.chain.banks s.chain.cut) (s.freshMiddle 1 s.advance.chain.steps
      (run (RoundWriteClocks.prepare s.chain.banks s.chain.cut) (basis base))) out =
      (if ∀ i : Clock bs, Supported (bs.get i) (mixed i.val x y) y then
        ∏ i : Clock bs, phase (Junction.Fourier.graph (bs.get i).rows (mixed i.val x y)) else 0) *
        remainder s base out := by
  intro bs x y
  have prep : @run s.fresh.Wire _ (RoundWriteClocks.prepare s.chain.banks s.chain.cut) (basis base) =
      run (RoundWriteClocks.clock (selected s)) (basis base) := by
    rw [selected_eq,RoundWriteClocks.prepare]
    congr 2
  apply Eq.trans (congrArg (fun φ : Ket s.fresh.Wire => run (RoundWriteClocks.readTerminal s.chain.banks s.chain.cut)
    (s.freshMiddle 1 s.advance.chain.steps φ) out) prep)
  let L : Ket s.fresh.Wire →ₗ[ℂ] Ket s.fresh.Wire :=
    (linearRun (RoundWriteClocks.readTerminal s.chain.banks s.chain.cut)).comp (middleLinear s 1 s.advance.chain.steps)
  have value (η : Ket s.fresh.Wire) : L η out = run (RoundWriteClocks.readTerminal s.chain.banks s.chain.cut)
      (s.freshMiddle 1 s.advance.chain.steps η) out := by
    change linearRun (RoundWriteClocks.readTerminal s.chain.banks s.chain.cut)
      (middleLinear s 1 s.advance.chain.steps η) out = _
    exact (congrFun (linearRun_apply _ _) out).trans (congrArg (fun φ : Ket s.fresh.Wire =>
      run (RoundWriteClocks.readTerminal s.chain.banks s.chain.cut) φ out) (middleLinear_apply s _ _ η))
  rw [← plus_matrix s base out,prepare_column s base clean]
  apply Eq.trans (value _).symm
  rw [map_sum]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,value]

end
end DepthReduction.Pairing.NamedWriteMatrix

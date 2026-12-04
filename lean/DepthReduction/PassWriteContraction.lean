module

public import DepthReduction.PreparedWrites
public import DepthReduction.EntranceBellKernel
public import DepthReduction.FixedTranscript

/-! # Executing the private and terminal write sums of a native pairing pass

The physical entrance avoids every write variable. Its joint state can be
expanded first, then each clean fresh column is contracted through the
write clock, generated banks and terminal clock. -/

@[expose] public section
namespace DepthReduction.Pairing.RoundEntrance.Placed
open Bank Circuit RoundLayout RoundWriteClocks
noncomputable section
variable {A O : Type} [DecidableEq A] [DecidableEq O] (ps : List (Poly A)) (cut : ℕ → A → Bool)
noncomputable local instance : DecidableEq (Fresh ps cut) := Classical.typeDecidableEq _

theorem pair_avoids (a : Axis ps) {q : Fresh ps cut} (write : q ∈ targets ps cut startBit) :
    q ∉ (pair ps cut a).ports := by
  intro hit
  rcases (show q = probePort ps cut a ∨ q = sourcePort ps cut a from by simpa [EntranceBell.Pair.ports,pair] using hit) with rfl|rfl <;>
    exact Bool.false_ne_true (Finset.mem_filter.mp write).2

theorem initial_write (loc : Axis ps → O) (φ : Ket (O ⊕ Fresh ps cut)) :
    run (initial ps cut loc) (run (parallel ([] : Program O) (prepare ps cut)) φ) =
      run (parallel ([] : Program O) (prepare ps cut)) (run (initial ps cut loc) φ) := by
  let b := TerminalChain.boundary (fun q : Fresh ps cut => decide (q ∈ targets ps cut startBit))
  have layer (η : Ket (O ⊕ Fresh ps cut)) : run (parallel ([] : Program O) (prepare ps cut)) η =
      sweep (b.gates.map (Gate.rename Function.Embedding.inr)) η := rfl
  rw [layer,layer,initial,run_serial,run_serial]
  apply ExtractionOrdering.sweep_commute
  intro g hg h hh
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hh
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hf
  have write : q ∈ targets ps cut startBit := by simpa using hq
  apply Finset.disjoint_left.mpr
  intro w wg wh
  obtain rfl : w = Sum.inr q := by simpa [Gate.rename,Gate.support] using wh
  have notAt (a : Axis ps) : q ≠ probePort ps cut a ∧ q ≠ sourcePort ps cut a := by
    simpa [EntranceBell.Pair.ports,pair] using pair_avoids ps cut a write
  rcases List.mem_append.mp hg with hi|hb
  · obtain ⟨v,_,hh⟩ := List.mem_flatMap.mp hi
    obtain ⟨i,eq|eq⟩ := extract_support ps cut loc v hh wg
    · exact (notAt ⟨v,i⟩).1 (Sum.inr.inj eq)
    · cases eq
  · obtain ⟨v,_,hh⟩ := List.mem_flatMap.mp hb
    obtain ⟨i,_,hh⟩ := List.mem_flatMap.mp hh
    rcases bell_support (O := O) ps cut ⟨v,i⟩ hh wg with e|e
    · exact (notAt _).1 (Sum.inr.inj e)
    · exact (notAt _).2 (Sum.inr.inj e)

theorem column_clean (t z : Fresh ps cut → Bool) (nz : run (backProbe ps cut) (NativeBank.basis t) z ≠ 0)
    {q : Fresh ps cut} (write : q ∈ targets ps cut startBit) : z q = t q := by
  rw [bell_columns] at nz
  have nonzero := (mul_ne_zero_iff.mp nz).2
  unfold EntranceBell.idleFactor at nonzero
  split at nonzero
  · rename_i eq
    apply eq q; intro u hu
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
    exact pair_avoids ps cut a write
  · contradiction

end
end DepthReduction.Pairing.RoundEntrance.Placed

namespace DepthReduction.Paper.Composition.RoundState
open Circuit ExtractionClifford TerminalChain NativeBank Pairing RoundLayout RoundWriteClocks NamedWriteMatrix
noncomputable section
variable (s : RoundState)

def bareEntrance (x : s.old.Wire → Bool) : Ket (s.old.sum s.fresh).Wire :=
  run s.entrance (tensor (basis x) (beforeWrite s.chain.banks s.chain.cut))

theorem bareExpansion (x : s.old.Wire → Bool) :
    s.bareEntrance x = ∑ t, beforeWriteFront s.chain.banks s.chain.cut t •
      tensor (word s.inputAxes t (basis x)) (s.freshColumn t) :=
  RoundEntrance.Placed.tensor_expansion _ _ _ _ _

theorem bare_clean (x : s.old.Wire → Bool) (z : s.fresh.Wire → Bool) {v : Vars s} (bad : z (address s v) ≠ false) :
    slice (s.bareEntrance x) z = 0 := by
  have write : address s v ∈ targets s.chain.banks s.chain.cut startBit := (selected_eq s) ▸
    (Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩ : address s v ∈ selected s)
  funext y
  change s.bareEntrance x (Sum.elim y z) = 0
  rw [s.bareExpansion]
  simp only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul,tensor]
  apply Finset.sum_eq_zero; intro t _
  by_cases h : beforeWriteFront s.chain.banks s.chain.cut t = 0
  · rw [h,zero_mul]
  have clean := beforeWriteFront_clean _ _ write t h
  have zero : s.freshColumn t z = 0 := by
    by_contra nz
    exact bad ((RoundEntrance.Placed.column_clean _ _ t z nz write).trans clean)
  change _ * (_ * s.freshColumn t z) = _; simp [zero]

open scoped Classical in
def graphWeight (z r : s.fresh.Wire → Bool) :=
  let bs := NamedWriteMatrix.banks s
  let x := raw s (into s z)
  let y := raw s (into s r)
  (if FixedTranscript.supported s r then
      ∏ i : RoundWriteKernel.Clock bs, Slots.phase (FixedTranscript.graph (bs.get i) y x)
    else 0) * remainder s z r

private theorem native_graph (z r : s.fresh.Wire → Bool) (clean : ∀ v, z (address s v) = false) :
    run (readTerminal s.chain.banks s.chain.cut) (s.freshMiddle 1 s.advance.chain.steps (run (clock (selected s)) (basis z))) r =
      s.graphWeight z r := by
  unfold graphWeight
  rw [selected_eq]
  exact FixedTranscript.native_matrix s z r clean

theorem measured_graph (x y : s.old.Wire → Bool) (r : s.fresh.Wire → Bool) :
    s.measuredEntry x (Sum.elim y r) =
      ∑ z, s.bareEntrance x (Sum.elim y z) * s.graphWeight z r := by
  classical
  let write : Program s.fresh.Wire := clock (selected s)
  let applyWrite := parallel ([] : Program s.old.Wire) write
  have moved : s.preparedEntry x = run applyWrite (s.bareEntrance x) := by
    change run s.entrance (tensor (basis x) (run (preparation _ _) _)) = _
    apply (congrArg (fun v : Ket s.fresh.Wire => run s.entrance (tensor (basis x) v)) (preparation_action s.chain.banks s.chain.cut)).trans
    have eq : run applyWrite (tensor (basis x) (beforeWrite s.chain.banks s.chain.cut)) =
        tensor (basis x) (run (prepare s.chain.banks s.chain.cut) (beforeWrite s.chain.banks s.chain.cut)) := by
      apply (parallel_run ([] : Program s.old.Wire) write (basis x) (beforeWrite s.chain.banks s.chain.cut : Ket s.fresh.Wire)).trans
      change tensor (basis x) (run (clock (selected s)) _) = _
      rw [selected_eq]; rfl
    apply (congrArg (run s.entrance) eq.symm).trans
    have order := RoundEntrance.Placed.initial_write s.chain.banks s.chain.cut s.entranceData
      (tensor (basis x) (beforeWrite s.chain.banks s.chain.cut))
    simp only [applyWrite,write,selected_eq,prepare,entrance,bareEntrance] at *
    convert! order using 1
  let η := s.bareEntrance x
  have span : η = ∑ z, tensor (slice η z) (basis z) := by
    funext w
    have eq : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by funext i; cases i <;> rfl
    simp [slice,Finset.sum_apply,tensor,basis,mul_ite,eq]
  let L := (linearRun s.terminalRead).comp ((executeLinear s.scheduledSteps).comp (linearRun applyWrite))
  have start : s.measuredEntry x = L η := by rw [measuredEntry,moved]; simp [L,η,linearRun_apply,executeLinear_apply]
  rw [start,span,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro z _
  let ξ := slice η z
  have tensor_col : L (tensor ξ (basis z)) = tensor ξ (run (readTerminal s.chain.banks s.chain.cut)
      (s.freshMiddle 1 s.advance.chain.steps (run write (basis z)))) := by
    unfold L
    simp only [LinearMap.comp_apply,linearRun_apply,executeLinear_apply,applyWrite,parallel_run,run_nil]
    rw [s.scheduled_tensor]
    exact parallel_run ([] : Program s.old.Wire) (readTerminal s.chain.banks s.chain.cut : Program s.fresh.Wire) _ _
  apply (congrFun tensor_col (Sum.elim y r)).trans
  change ξ y * _ = ξ y * _
  by_cases clean : ∀ v, z (address s v) = false
  · exact congrArg (ξ y * ·) (s.native_graph z r clean)
  · obtain ⟨v,bad⟩ := not_forall.mp clean
    have zero : ξ = 0 := s.bare_clean x z bad
    simp [zero]

open scoped Classical in
theorem measured_supported (x y : s.old.Wire → Bool) (r : s.fresh.Wire → Bool) :
    s.measuredEntry x (Sum.elim y r) = if FixedTranscript.supported s r then
      ∑ z, s.bareEntrance x (Sum.elim y z) *
        ((∏ i : RoundWriteKernel.Clock (NamedWriteMatrix.banks s), Slots.phase (FixedTranscript.graph
          ((NamedWriteMatrix.banks s).get i) (raw s (into s r)) (raw s (into s z)))) * remainder s z r) else 0 := by
  rw [measured_graph]
  by_cases h : FixedTranscript.supported s r <;> simp [graphWeight,h]

end
end DepthReduction.Paper.Composition.RoundState

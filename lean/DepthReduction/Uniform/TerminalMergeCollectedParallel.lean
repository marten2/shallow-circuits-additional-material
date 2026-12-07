module

public import DepthReduction.Uniform.TerminalMergeCollectedOverlap
public import DepthReduction.Efficient.OverlappingPrograms
public import DepthReduction.Uniform.TerminalMergeCompactEntry

/-! # Parallel scheduling on the collected entry layout -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Circuit.OverlappingPrograms Paper.Composition Merge
open TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

noncomputable section

private theorem zipTouches {W : Type} [DecidableEq W] (p q : Program W) (h : Separate p q)
    {w : W} (hw : Relay.Touches (zip p q h) w) : Relay.Touches p w ∨ Relay.Touches q w := by
  induction p generalizing q with
  | nil => exact Or.inr hw
  | cons l p ih =>
    cases q with
    | nil => exact Or.inl hw
    | cons r q =>
      obtain ⟨a,ha,g,hg,hw⟩ := hw
      rcases List.mem_cons.mp ha with rfl | ha
      · rcases List.mem_append.mp hg with hg | hg
        · exact Or.inl ⟨l,List.mem_cons_self,g,hg,hw⟩
        · exact Or.inr ⟨r,List.mem_cons_self,g,hg,hw⟩
      · rcases ih q (separate_tail h) ⟨a,ha,g,hg,hw⟩ with ⟨a,h₁,g,h₂,h₃⟩ | ⟨a,h₁,g,h₂,h₃⟩
        · exact Or.inl ⟨a,List.mem_cons_of_mem _ h₁,g,h₂,h₃⟩
        · exact Or.inr ⟨a,List.mem_cons_of_mem _ h₁,g,h₂,h₃⟩

private theorem zipClifford {W : Type} [DecidableEq W] (p q : Program W) (h : Separate p q)
    (hp : CliffordProgram p) (hq : CliffordProgram q) : CliffordProgram (zip p q h) := by
  induction p generalizing q with
  | nil => exact hq
  | cons l p ih =>
    cases q with
    | nil => exact hp
    | cons r q =>
      intro a ha g hg
      rcases List.mem_cons.mp ha with rfl | ha
      · rcases List.mem_append.mp hg with hg | hg
        · exact hp l List.mem_cons_self g hg
        · exact hq r List.mem_cons_self g hg
      · exact ih _ (separate_tail h) (fun b hb => hp b (List.mem_cons_of_mem _ hb))
          (fun b hb => hq b (List.mem_cons_of_mem _ hb)) a ha g hg

/-- Zipping a list of programs whose physical wires have unique owner labels
preserves the full ordered action and the maximum single-program depth. -/
theorem parallelOwnedEntries {I W : Type} [DecidableEq W] [Fintype W]
    (program : I → Program W) (label : I ↪ ℕ) (owner : W → ℕ) (cap : ℕ)
    (cliff : ∀ i, CliffordProgram (program i))
    (bound : ∀ i, depth (program i) ≤ cap)
    (owned : ∀ i w, Relay.Touches (program i) w → owner w = label i)
    (is : List I) (nd : is.Nodup) :
    ∃ Q : Program W, depth Q ≤ cap ∧ CliffordProgram Q ∧ (∀ w, Relay.Touches Q w → owner w ∈ is.map label) ∧
      ∀ ψ, run Q ψ = run (is.flatMap program) ψ := by
  induction is with
  | nil =>
    exact ⟨[],Nat.zero_le _,fun _ h => False.elim (List.not_mem_nil h),fun _ ⟨_,h,_⟩ => False.elim (List.not_mem_nil h),fun _ => rfl⟩
  | cons i is ih =>
    obtain ⟨q,dq,cq,oq,eq⟩ := ih (List.nodup_cons.mp nd).2
    have sep : Separate (program i) q := by
      intro l hl m hm g hg f hf
      apply Finset.disjoint_left.mpr
      intro w hw hv
      have later := oq w ⟨m,hm,f,hf,hv⟩
      rw [owned i w ⟨l,hl,g,hg,hw⟩] at later
      obtain ⟨j,hj,e⟩ := List.mem_map.mp later
      exact (List.nodup_cons.mp nd).1 (label.injective e ▸ hj)
    refine ⟨zip (program i) q sep,?_,zipClifford _ _ sep (cliff i) cq,?_,?_⟩
    · rw [zip_depth]
      exact max_le (bound i) dq
    · intro w hw
      rcases zipTouches _ _ sep hw with ha | hb
      · exact List.mem_cons.mpr (Or.inl (owned i w ha))
      · exact List.mem_cons_of_mem _ (oq w hb)
    · intro ψ
      rw [zip_run,eq,List.flatMap_cons,run_append]

variable {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
variable (k : ℕ)

local notation "ops" => ordinaryPreparationSet p ord k
local notation "origins" => ordinaryCollectedRoundOrigins p ord k
local notation "ambient" => OrdinaryEntryAmbient p ord k

def ordinaryCompactRoundEntry (i : Fin k) : Program ambient :=
  let a := ops i
  (compactEnter a.state.chain a.state.spectators.Wire a.hadamard a.noReadOnly).map
    (Layer.rename (A := Wl a.state.chain a.state.spectators.Wire) (collectedRoundFrame ops n i (origins i)))

/-- The placed compact exteriors jointly need three clocks on their actual common layout. -/
theorem ordinaryCollectedEntries_three :
    ∃ Q : Program ambient, depth Q ≤ 3 ∧ CliffordProgram Q ∧
      ∀ ψ, run Q ψ = run ((List.finRange k).flatMap (fun i => collectedEntryProgram ops n i (origins i))) ψ := by
  let prog := ordinaryCompactRoundEntry p ord k
  let ref := fun i => collectedEntryProgram ops n i (origins i)
  have d (i : Fin k) : depth (prog i) ≤ 3 := by
    change depth (List.map _ _) ≤ 3
    rw [Relay.depth_rename]
    exact compactEnter_depth _ _ _ _
  have c (i : Fin k) : CliffordProgram (prog i) := (compactEnter_clifford _ _ _ _).rename _
  have owned (i : Fin k) (v : ambient) (touch : Relay.Touches (prog i) v) :
      ordinaryEntryRound p ord k v = i.val := by
    apply ordinaryEntryRound_of_touches
    obtain ⟨w,used,rfl⟩ := Relay.touches_rename _ _ touch
    obtain ⟨l,hl,g,hg,hw⟩ := compactEnter_touches _ _ _ _ used
    let frame : Wl (ops i).state.chain (ops i).state.spectators.Wire ↪ ambient := collectedRoundFrame ops n i (origins i)
    refine ⟨l.rename frame,List.mem_map_of_mem hl,g.rename frame,List.mem_map_of_mem hg,?_⟩
    rw [Gate.support_rename]
    exact Finset.mem_map.mpr ⟨w,hw,rfl⟩
  have act (is : List (Fin k)) (ξ : Ket ambient) : run (is.flatMap prog) ξ = run (is.flatMap ref) ξ := by
    induction is generalizing ξ with
    | nil => rfl
    | cons i is ih =>
      rw [List.flatMap_cons,List.flatMap_cons,run_append,run_append,ih]
      exact congrArg (run (is.flatMap ref)) (renameRun_congr _ _ _ (compactEnter_run _ _ _ _) ξ)
  obtain ⟨Q,dQ,cQ,_,eq⟩ := parallelOwnedEntries prog ⟨Fin.val,Fin.val_injective⟩
    (ordinaryEntryRound p ord k) 3 c d owned (List.finRange k) (List.nodup_finRange k)
  exact ⟨Q,dQ,cQ,fun ψ => (eq ψ).trans (act _ _)⟩

/-- The transfer and every entry have a six-clock realization. Its physical
inverse acts on exactly the same wires and cancels on every ket. -/
theorem ordinaryCollectedTransferEntry_six :
    let tr := batchResourceTransfer ops n
    let raw := collectedEntryProduct ops n origins tr
    ∃ Q : Program ambient, depth Q ≤ 6 ∧ CliffordProgram Q ∧
      (∀ ψ, run Q ψ = run raw ψ) ∧ depth (Inverse.compact Q) ≤ 24 ∧
      ∀ ψ, run (Inverse.compact Q) (run raw ψ) = ψ := by
  intro tr raw
  obtain ⟨P,dP,cP,action⟩ := ordinaryCollectedEntries_three p ord k
  let placed := tr.map (Layer.rename (Function.Embedding.inl : _ ↪ ambient))
  have dt : depth placed = 3 := (Relay.depth_rename _ _).trans (batchResourceTransfer_depth ops n)
  have bound : depth (placed ++ P) ≤ 6 := by
    simp only [depth,List.length_append]
    change placed.length = 3 at dt
    change P.length ≤ 3 at dP
    omega
  have eq (ψ : Ket ambient) : run (placed ++ P) ψ = run raw ψ := by
    have rhs := (collectedEntryProduct_exact ops n origins tr (fun _ => rfl)).2 ψ
    rw [run_append,action]
    exact (by simpa only [run_append] using rhs.symm)
  exact ⟨placed ++ P,bound,((batchResourceTransfer_clifford ops n).rename _).append cP,eq,
    (Inverse.compact_depth_le _).trans (Nat.mul_le_mul_left 4 bound),fun ψ => by
      rw [← eq,Inverse.compact_cancel]⟩

end
end DepthReduction.Uniform.TerminalMergeReceiver

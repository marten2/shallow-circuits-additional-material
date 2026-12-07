module

public import DepthReduction.Uniform.ShorIntervalTreeRootAction
public import DepthReduction.Uniform.ShorIntervalTreeReadoutGlue
public import DepthReduction.Uniform.ShorIntervalTreeFrame

/-! # Clean action of the actual numbered interval tree passes -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalSource

open Circuit NativeBank Exact.PlacedReversibleRows
open Exact.VasconcelosWideCircuit (relabel_basis)
open ShorIntervalTreeClock

/-- Keep the full exterior word intact. The tree work is either the
loaded leaves or the evaluated internal-node data. -/
def frameTreePassWord (raised : Bool) (w : ℕ) (x : FrameAbstract w → Bool) : FrameAbstract w → Bool
  | .inr (.inr (.inl (r,a))) =>
    let t := ShorCountingReadout.tree w
    let y := fun k => x (literalPort w r k)
    let j := (ShorCountingReadout.workChart w).symm a
    if raised then t.raised y j else t.loaded y j
  | j => x j

private theorem familyIndex {I : Type} (V : I → Type) (is : List I) (i : I) (v : V i)
    (mem : i ∈ is) : ∃ q : FamilyPreparation.Bundle V is, FamilyPreparation.index V is q = ⟨i,v⟩ := by
  induction is with
  | nil => simp at mem
  | cons j is ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · subst j
      exact ⟨.inl v,rfl⟩
    · obtain ⟨q,hq⟩ := ih tail
      exact ⟨.inr q,hq⟩

set_option backward.isDefEq.respectTransparency false in
/-- Each native parallel pass updates the numbered work in all clause rows
simultaneously. Every exterior wire is a spectator. -/
theorem frameTreeProgram_basis (up : Bool) (w : ℕ) (x : FrameAbstract w → Bool) :
    run (frameTreeProgram up w (ShorCountingReadout.height w) rfl)
      (relabel (frameChart w) (basis (frameTreePassWord (!up) w x))) =
      relabel (frameChart w) (basis (frameTreePassWord up w x)) := by
  let h := ShorCountingReadout.height w
  let t := shapedTree w h
  let e := frameTreeEmbedding w h rfl
  let is := List.finRange (clauseRows w)
  let nd := List.nodup_finRange (clauseRows w)
  have port (r : Fin (clauseRows w)) (a : t.Wires) : e ⟨r,a⟩ =
      frameChart w (.inr (.inr (.inl (r,ShorCountingReadout.workChart w a)))) := by
    apply Fin.ext
    change (frameTreeEmbedding w h rfl ⟨r,a⟩).val =
      (frameReadoutEmbedding w (.inr (.inl (r,ShorCountingReadout.workChart w a)))).val
    rw [frameTreeEmbedding_index,frameReadoutEmbedding_work]
    rfl
  rw [relabel_basis,relabel_basis,frameTreeProgram_eq]
  apply Exact.PlacedReversibleRows.run_basis
  · intro r
    let y := fun k => x (literalPort w r k)
    have field (b : Bool) : (fun a : t.Wires =>
        (frameTreePassWord b w x ∘ (frameChart w).symm) (e ⟨r,a⟩)) =
        if b then t.raised y else t.loaded y := by
      funext a
      rw [port]
      simp only [Function.comp_apply,Equiv.symm_apply_apply,frameTreePassWord]
      cases b <;> simp [t,h,shapedTree,ShorCountingReadout.tree,y]
    change run (pass up t) (basis (fun a => (frameTreePassWord (!up) w x ∘ (frameChart w).symm) (e ⟨r,a⟩))) =
      basis (fun a => (frameTreePassWord up w x ∘ (frameChart w).symm) (e ⟨r,a⟩))
    rw [field (!up),field up]
    cases up
    · simpa only [pass,Bool.false_eq_true,Bool.not_false,ite_false,ite_true] using AndTree.down_basis y t
    · simpa only [pass,Bool.not_true,ite_true,Bool.false_eq_true,ite_false] using AndTree.up_basis y t
  · rintro ⟨j,off⟩
    obtain ⟨z,rfl⟩ := (frameChart w).surjective j
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    rcases z with (rail|(((i|f)|k)|(⟨r,b⟩|g))) <;> try rfl
    obtain ⟨a,rfl⟩ := (ShorCountingReadout.workChart w).surjective b
    exfalso
    apply off
    obtain ⟨whereRow,occ⟩ := familyIndex (fun _ => (shapedTree w h).Wires) is r a (by simp [is])
    exact ⟨whereRow,(congrArg e occ).trans (port r a)⟩

/-- The input/output section has only tree work zero; the other
banks, including flags and gather slots, are arbitrary here. -/
def frameTreeBlank (w : ℕ) (x : FrameAbstract w → Bool) : FrameAbstract w → Bool
  | .inr (.inr (.inl _)) => false
  | j => x j

private theorem load_frame_blanks (w : ℕ) (x : FrameAbstract w → Bool) :
    frameTreeLoadWord w (frameTreeBlank w x) = frameTreePassWord false w x := by
  funext j
  rcases j with (rail|(((i|f)|k)|(⟨r,a⟩|g))) <;> try rfl
  change xor false (frameTreeLoaded w (frameTreeBlank w x) r a) = frameTreeLoaded w x r a
  rw [Bool.false_xor]
  rfl

private theorem unload_frame_blanks (w : ℕ) (x : FrameAbstract w → Bool) :
    frameTreeLoadWord w (frameTreePassWord false w x) = frameTreeBlank w x := by
  funext j
  rcases j with (rail|(((i|f)|k)|(⟨r,a⟩|g))) <;> try rfl
  change xor (frameTreeLoaded w x r a) (frameTreeLoaded w (frameTreePassWord false w x) r a) = false
  change xor (frameTreeLoaded w x r a) (frameTreeLoaded w x r a) = false
  cases frameTreeLoaded w x r a <;> rfl

/-- Logical full-count XOR on the actual frame, with arbitrary initial clause flags. -/
def frameFullCountWord (w : ℕ) (x : FrameAbstract w → Bool) : FrameAbstract w → Bool
  | .inr (.inl (.inl (.inr r))) => xor (x (frameClausePort w r))
      (decide (∀ j : Fin (w+1), x (literalPort w r j) = true))
  | j => x j

private theorem raised_root_copy (w : ℕ) (x : FrameAbstract w → Bool) :
    frameRootCopyWord w (frameTreePassWord true w x) = frameTreePassWord true w (frameFullCountWord w x) := by
  funext j
  rcases j with (rail|(((i|r)|k)|(⟨r,a⟩|g))) <;> try rfl
  change xor (x (frameClausePort w r))
    ((ShorCountingReadout.tree w).raised (fun j => x (literalPort w r j))
      ((ShorCountingReadout.workChart w).symm (ShorCountingReadout.workChart w (ShorCountingReadout.tree w).root))) = _
  rw [Equiv.symm_apply_apply,AndTree.raised_root,ShorCountingReadout.tree_all]
  rfl

/-- The emitted literal clock, actual numbered tree passes and actual root
copy implement clean full-count XOR on every computational basis input. -/
theorem treeCore_frame_basis (w : ℕ) (x : FrameAbstract w → Bool) :
    run ([treeLoadLayer w] ++ frameTreeProgram true w (ShorCountingReadout.height w) rfl ++
        [rootCopyLayer w] ++ frameTreeProgram false w (ShorCountingReadout.height w) rfl ++ [treeLoadLayer w])
      (relabel (frameChart w) (basis (frameTreeBlank w x))) =
      relabel (frameChart w) (basis (frameTreeBlank w (frameFullCountWord w x))) := by
  rw [run_append,run_append,run_append,run_append,treeLoad_frame_basis,load_frame_blanks]
  have up := frameTreeProgram_basis true w x
  have down := frameTreeProgram_basis false w (frameFullCountWord w x)
  simp only [Bool.not_true] at up
  simp only [Bool.not_false] at down
  rw [up,rootCopy_frame_basis,raised_root_copy,down,treeLoad_frame_basis,unload_frame_blanks]

@[no_expose] noncomputable def nativeTreeReadout (w : ℕ) : Program (Fin (frameWidth w)) :=
  treeReadoutWithLoads w (frameTreeProgram true w (ShorCountingReadout.height w) rfl)
    (frameTreeProgram false w (ShorCountingReadout.height w) rfl)

theorem nativeTreeReadout_def (w : ℕ) : nativeTreeReadout w =
    treeReadoutWithLoads w (frameTreeProgram true w (ShorCountingReadout.height w) rfl)
      (frameTreeProgram false w (ShorCountingReadout.height w) rfl) := by
  rw [nativeTreeReadout]

theorem nativeTreeReadout_basis (w : ℕ) (x : FrameAbstract w → Bool) :
    run (nativeTreeReadout w) (relabel (frameChart w) (basis (frameTreeBlank w x))) =
      relabel (frameChart w) (basis (frameTreeBlank w (frameFullCountWord w x))) := by
  rw [nativeTreeReadout,treeReadoutWithLoads,assembledTreeReadout_def]
  let c := complementFrameProgram w ++ complementFrameProgram w
  let p := frameTreeProgram true w (ShorCountingReadout.height w) rfl
  let q := frameTreeProgram false w (ShorCountingReadout.height w) rfl
  let core := [treeLoadLayer w] ++ p ++ [rootCopyLayer w] ++ q ++ [treeLoadLayer w]
  have shape : c ++ ([treeLoadLayer w] ++ p) ++ [rootCopyLayer w] ++ (q ++ [treeLoadLayer w]) ++ c =
      c ++ core ++ c := by
    simp only [core,List.append_assoc]
  have cancel (ψ : Ket (Fin (frameWidth w))) : run c ψ = ψ := complementFrame_twice w ψ
  rw [shape,run_append (c++core) c,cancel,run_append c core,cancel]
  exact treeCore_frame_basis w x

abbrev FrameCleanData (w : ℕ) := Fin (railWires w) ⊕ ReadoutLogical w

def cleanFrameChart (w : ℕ) : FrameCleanData w ⊕ ReadoutScratch w ≃ Fin (frameWidth w) :=
  (Equiv.sumAssoc (Fin (railWires w)) (ReadoutLogical w) (ReadoutScratch w)).trans (frameChart w)

def frameCleanWord (w : ℕ) (x : FrameCleanData w → Bool) : FrameCleanData w → Bool :=
  Sum.elim (x ∘ Sum.inl) (fullReadoutMove w (x ∘ Sum.inr))

private theorem frameCleanWord_twice (w : ℕ) : Function.Involutive (frameCleanWord w) := by
  intro x
  funext j
  rcases j with r | j
  · rfl
  · change fullReadoutMove w (fullReadoutMove w (x ∘ Sum.inr)) j = x (.inr j)
    rw [fullReadoutMove_involutive]
    rfl

private theorem nativeTreeReadout_clean_basis (w : ℕ) (x : FrameCleanData w → Bool) :
    run (nativeTreeReadout w) (relabel (cleanFrameChart w) (cleanInput (A := ReadoutScratch w) (basis x))) =
      relabel (cleanFrameChart w) (cleanInput (basis (frameCleanWord w x))) := by
  let a := Equiv.sumAssoc (Fin (railWires w)) (ReadoutLogical w) (ReadoutScratch w)
  let x' := zeroExtend (A := ReadoutScratch w) x ∘ a.symm
  have shape (b : FrameCleanData w → Bool) :
      relabel (cleanFrameChart w) (cleanInput (A := ReadoutScratch w) (basis b)) =
        relabel (frameChart w) (basis (zeroExtend (A := ReadoutScratch w) b ∘ a.symm)) := by
    rw [clean_basis,← relabel_basis]
    rfl
  have blank : frameTreeBlank w x' = x' := by
    funext j
    rcases j with (rail|(((i|r)|k)|(a|b))) <;> rfl
  have result : frameTreeBlank w (frameFullCountWord w x') =
      zeroExtend (A := ReadoutScratch w) (frameCleanWord w x) ∘ a.symm := by
    funext j
    rcases j with (rail|(((i|r)|k)|(u|v))) <;> rfl
  rw [shape,shape]
  have h := nativeTreeReadout_basis w x'
  rw [blank,result] at h
  exact h

private theorem relabel_twice {A B : Type} (e : A ≃ B) (φ : Ket A) :
    relabel e.symm (relabel e φ) = φ := by
  funext x
  simp [relabel,Function.comp_def]

/-- Clean full-count action for arbitrary entangled rail and literal states,
including arbitrary clause/interval target contents. -/
theorem nativeTreeReadout_exact (w : ℕ) (ψ : Ket (FrameCleanData w)) :
    run (nativeTreeReadout w) (relabel (cleanFrameChart w) (cleanInput (A := ReadoutScratch w) ψ)) =
      relabel (cleanFrameChart w) (cleanInput (ψ ∘ frameCleanWord w)) := by
  let e := cleanFrameChart w
  let p := nativeTreeReadout w
  have back (x : FrameCleanData w → Bool) :
      run (p.map (Layer.rename e.symm.toEmbedding)) (cleanInput (A := ReadoutScratch w) (basis x)) =
        cleanInput (basis (frameCleanWord w x)) := by
    conv_lhs => rw [← relabel_twice e (cleanInput (A := ReadoutScratch w) (basis x))]
    rw [rename_run]
    rw [nativeTreeReadout_clean_basis,relabel_twice]
  have linear := of_basis (p.map (Layer.rename e.symm.toEmbedding)) (frameCleanWord_twice w).toPerm back ψ
  have h := rename_run e.symm p (relabel e (cleanInput (A := ReadoutScratch w) ψ))
  rw [relabel_twice,linear] at h
  have wanted := congrArg (relabel e) h.symm
  rw [show relabel e (relabel e.symm (run p (relabel e (cleanInput (A := ReadoutScratch w) ψ)))) = _
    from relabel_twice e.symm _] at wanted
  exact wanted

end DepthReduction.Uniform.ShorIntervalSource

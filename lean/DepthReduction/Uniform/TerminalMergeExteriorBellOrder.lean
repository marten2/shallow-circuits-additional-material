module

public import DepthReduction.Manuscript.MergePassAuxT
public import DepthReduction.Uniform.TerminalMergeExteriorGates

/-! # Phase-exact reordering of the emitted Bell sites within a pair -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit Manuscript Merge Manuscript.Pair PairData

noncomputable section

set_option backward.isDefEq.respectTransparency false

section Order

variable {W : Type} [DecidableEq W]

/-- A permutation of site indices preserves the action when the site
programs commute on the full wire register. -/
theorem exteriorRun_perm {A : Type} (p : A → Program W)
    (commute : ∀ a b ψ, run (p a ++ p b) ψ = run (p b ++ p a) ψ)
    {xs ys : List A} (perm : xs.Perm ys) (ψ : Ket W) :
    run (xs.flatMap p) ψ = run (ys.flatMap p) ψ := by
  induction perm generalizing ψ with
  | nil => rfl
  | cons a _ ih => simpa only [List.flatMap_cons,run_append] using ih (run (p a) ψ)
  | swap a b xs =>
    simp only [List.flatMap_cons]
    rw [← List.append_assoc,← List.append_assoc,
      run_append (p b ++ p a),run_append (p a ++ p b),commute b a]
  | trans _ _ left right => exact (left ψ).trans (right ψ)

private theorem bellSupport (u v : W) (h : u ≠ v) {l : Layer W} (hl : l ∈ Teleport.bellMeasure u v h)
    {g : Gate W} (hg : g ∈ l.gates) {w : W} (hw : w ∈ g.support) : w = u ∨ w = v := by
  simp only [Teleport.bellMeasure,List.mem_cons,List.mem_nil_iff,or_false] at hl
  rcases hl with rfl | rfl <;> simp only [List.mem_singleton] at hg <;> subst g
  · simpa [Gate.support] using hw
  · exact Or.inl (by simpa [Gate.support] using hw)

end Order

attribute [local instance] Merge.decRes

private theorem bellData_ne_otherPort {c : ActiveChain} {V : Type} (J : Fin (nPairs c))
    (a b : ActiveY c J) : wl (V := V) (dataPos J a) ≠ wl (portPos J b) := by
  intro eq
  have eq := wl_injective eq
  rcases J with ⟨j,hj⟩
  cases j with
  | zero => simp [dataPos,dataPosN,symHead,portPos,headPos] at eq
  | succ j =>
    simp only [dataPos,dataPosN] at eq
    split at eq
    · simp only [symHead,portPos,headPos,Sum.inr.injEq,Sum.inl.injEq] at eq
      have impossible := congrArg (fun w : PairRes c => w.1.1) eq
      simp at impossible
    · simp [symHead,portPos,headPos] at eq

private theorem bellPort_injective {c : ActiveChain} {V : Type} (J : Fin (nPairs c)) :
    Function.Injective fun (a : ActiveY c J) => wl (V := V) (portPos J a) := by
  intro a b eq
  have eq := wl_injective eq
  simp only [portPos,headPos,Sum.inr.injEq,Sum.inl.injEq,Sigma.mk.injEq,
    heq_eq_eq,Subtype.mk.injEq,PairWire.port.injEq,true_and] at eq
  exact eq

private def exteriorNamedBell (c : ActiveChain) (V : Type) [DecidableEq V]
    (J : Fin (nPairs c)) (a : ActiveY c J) : Program (Wl c V) :=
  Teleport.bellMeasure (wl (dataPos J a)) (wl (portPos J a)) (wl_injective.ne (dataPos_ne_portPos J a))

/-- The order of Bell sites inside one source pair changes neither phase
nor action, including on entangled inputs. Pair order is kept fixed. -/
theorem exteriorBellPair_perm_action (c : ActiveChain) (V : Type) [DecidableEq V] [Fintype V]
    (J : Fin (nPairs c)) (xs ys : List (ActiveY c J)) (perm : xs.Perm ys) (ψ : Ket (Wl c V)) :
    run (xs.flatMap (fun a => Teleport.bellMeasure (wl (dataPos J a)) (wl (portPos J a))
      (wl_injective.ne (dataPos_ne_portPos J a)))) ψ =
    run (ys.flatMap (fun a => Teleport.bellMeasure (wl (dataPos J a)) (wl (portPos J a))
      (wl_injective.ne (dataPos_ne_portPos J a)))) ψ := by
  apply exteriorRun_perm (exteriorNamedBell c V J) _ perm
  intro a b χ
  by_cases eq : a = b
  · subst b
    rfl
  apply run_comm_of_disjoint
  intro l hl m hm g hg g' hg'
  apply Finset.disjoint_left.mpr
  intro w left right
  rcases bellSupport _ _ _ hl hg left with pa | pa <;>
    rcases bellSupport _ _ _ hm hg' right with pb | pb
  · exact eq (dataPosN_inj (V := V) (pa.symm.trans pb))
  · exact bellData_ne_otherPort J a b (pa.symm.trans pb)
  · exact bellData_ne_otherPort J b a (pb.symm.trans pa)
  · exact eq (bellPort_injective J (pa.symm.trans pb))

end

end DepthReduction.Uniform.TerminalMergeReceiver

module

public import DepthReduction.Manuscript.ClassicalTrees
public import DepthReduction.Exact.CleanCompression

/-! # Clean readout of parallel Boolean computation -/

@[expose] public section

namespace DepthReduction.Manuscript.Classical

open Circuit NativeBank BigOperators Exact.FanoutExpansion

noncomputable section

theorem ordinary_inverse {W : Type} [DecidableEq W] (p : Program W) (h : OrdinaryProgram p) :
    OrdinaryProgram (Inverse.program p) := by
  induction p with
  | nil => simp [Inverse.program,OrdinaryProgram]
  | cons l p ih =>
    apply ordinary_append (ih (fun r hr => h r (List.mem_cons_of_mem _ hr)))
    intro r hr g hg
    have correction (b : Bool) (x : Gate W) (hx : x ∈ (Inverse.correctionLayer (Inverse.reversed l) b).gates) :
        IsOrdinary x := by
      obtain ⟨y,_,hy⟩ := List.mem_filterMap.mp hx
      cases y <;> cases b <;> simp [Inverse.corrector] at hy <;>
        subst x <;> trivial
    simp only [Inverse.layer,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · exact correction false g hg
    · exact correction false g hg
    · exact correction true g hg
    · exact h l (List.mem_cons_self ..) g (List.mem_reverse.mp hg)

theorem ordinary_family {I : Type} [Fintype I] {V : I → Type}
    [∀ i, DecidableEq (V i)] [DecidableEq (Σ i,V i)]
    (p : ∀ i, Program (V i)) (h : ∀ i, OrdinaryProgram (p i)) :
    OrdinaryProgram (Exact.ParallelKetFamilies.family p) := by
  classical
  have many (is : List I) : OrdinaryProgram (FamilyPreparation.runTogether V p is) := by
    induction is with
    | nil => simp [FamilyPreparation.runTogether,OrdinaryProgram]
    | cons i is ih => exact ordinary_parallel (p i) _ (h i) ih
  unfold Exact.ParallelKetFamilies.family FamilyPreparation.program
  exact ordinary_rename _ (ordinary_parallel _ _ (many _) (by simp [OrdinaryProgram]))

/-- A parallel family charges the largest per-member path budget. -/
theorem family_path {I : Type} [Fintype I] {V : I → Type}
    [∀ i, DecidableEq (V i)] [DecidableEq (Σ i,V i)]
    (p : ∀ i, Program (V i)) (t : ℕ)
    (h : ∀ i, PathBudget.Bound (p i) (fun _ => 0) (fun _ => t)) :
    PathBudget.Bound (Exact.ParallelKetFamilies.family p) (fun _ => 0) (fun _ => t) := by
  classical
  have many (is : List I) :
      PathBudget.Bound (FamilyPreparation.runTogether V p is) (fun _ => 0) (fun _ => t) := by
    induction is with
    | nil => exact .nil (fun _ => Nat.zero_le _)
    | cons i is ih =>
      change PathBudget.Bound (parallel (p i) (FamilyPreparation.runTogether V p is)) (fun _ => 0) (fun _ => t)
      simpa only [max_self] using PathBudget.parallel_uniform (h i) ih
  let js := (Finset.univ : Finset I).toList
  let nd := Finset.nodup_toList (Finset.univ : Finset I)
  let inc := Function.Embedding.refl (Σ i,V i)
  let e := FamilyPreparation.layout V inc js nd
  let idle := ([] : Program (FamilyPreparation.Unused V inc js nd))
  have bp : PathBudget.Bound (parallel (FamilyPreparation.runTogether V p js) idle)
      (fun _ => 0) (fun _ => t) := by
    have b : PathBudget.Bound idle (fun _ => 0) (fun _ => 0) := .nil (fun _ => le_rfl)
    simpa only [max_zero] using PathBudget.parallel_uniform (many js) b
  exact PathBudget.rename e bp

theorem family_pullback {I : Type} [Fintype I] {V : I → Type}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [DecidableEq (Σ i,V i)]
    (p : ∀ i, Program (V i)) (e : ∀ i, Equiv.Perm (V i → Bool))
    (h : ∀ i ψ, run (p i) ψ = ψ ∘ (e i).symm) (ψ : Ket (Σ i,V i)) :
    run (Exact.ParallelKetFamilies.family p) ψ =
      ψ ∘ (Exact.ParallelKetFamilies.familyPerm e).symm := by
  apply run_pullback_of_basis
  intro v
  have original := Exact.ParallelKetFamilies.basisProduct v (fun _ => id)
  change Exact.ParallelKetFamilies.productKet (fun i => basis (fun j => v ⟨i,j⟩)) = basis v at original
  conv_lhs => rw [← original]
  rw [Exact.ParallelKetFamilies.family_exact,funext (fun i => h i _),
    Exact.ParallelKetFamilies.basisProduct]
  rfl

/-- The gate-level proof of arbitrary-ket readout. A caller can supply
either the ordinary or the native circuit for the copy boundary. -/
theorem clean_readout_path_cost {D S O : Type} [Fintype D] [Fintype S] [Fintype O]
    [DecidableEq D] [DecidableEq S] [DecidableEq O]
    (p : Program (D ⊕ S)) (e : Equiv.Perm (D ⊕ S → Bool)) (src : O → D ⊕ S)
    (read : Program ((D ⊕ S) ⊕ O))
    (hp : ∀ ψ, run p ψ = ψ ∘ e.symm)
    (hr : ∀ ψ, run read ψ = ψ ∘ Scatter.copyWord (some ∘ src))
    (T U : ℕ) (bp : PathBudget.Bound p (fun _ => 0) (fun _ => T))
    (br : PathBudget.Bound read (fun _ => 0) (fun _ => U)) :
    ∃ q : Program ((D ⊕ O) ⊕ S), depth q = 5*depth p+depth read ∧
      gateCount q ≤ 5*gateCount p + gateCount read ∧
      (OrdinaryProgram p → OrdinaryProgram read → OrdinaryProgram q) ∧
      PathBudget.Bound q (fun _ => 0) (fun _ => T+U+T) ∧
      ∀ ψ, run q (cleanInput ψ) =
        cleanInput (ψ ∘ Exact.RadixNode.outputMove e src) := by
  let c := (Equiv.sumAssoc D S O).trans
    ((Equiv.sumCongr (Equiv.refl D) (Equiv.sumComm S O)).trans (Equiv.sumAssoc D O S).symm)
  let χ (ψ : Ket (D ⊕ O)) := relabel c.symm (cleanInput (A := S) ψ)
  let prep := parallel p ([] : Program O)
  let move (x : (D ⊕ S) ⊕ O → Bool) := Sum.elim (e.symm (x ∘ Sum.inl)) (x ∘ Sum.inr)
  let raw := prep ++ read ++ Inverse.program prep
  refine ⟨raw.map (Layer.rename c.toEmbedding),?_,?_,?_,?_,?_⟩
  · have dp : depth prep = depth p :=
      (parallel_depth p ([] : Program O)).trans (max_zero _)
    have di := Inverse.depth_program prep
    simp only [raw,depth,List.length_map,List.length_append] at dp di ⊢
    omega
  · have inv := gateCount_inverse prep
    simp only [prep, gateCount_parallel, gateCount_nil, add_zero] at inv
    simp only [raw, prep, gateCount_rename, gateCount_append, gateCount_parallel, gateCount_nil, add_zero]
    omega
  · intro op or
    have h : OrdinaryProgram prep := ordinary_parallel _ _ op (by simp [OrdinaryProgram])
    exact ordinary_rename _ (ordinary_append (ordinary_append h or) (ordinary_inverse _ h))
  · have pre : PathBudget.Bound prep (fun _ => 0) (fun _ => T) := by
      simpa only [max_zero] using PathBudget.parallel_uniform bp
        (show PathBudget.Bound ([] : Program O) (fun _ => 0) (fun _ => 0) from .nil (fun _ => le_rfl))
    have inv : PathBudget.Bound (Inverse.program prep) (fun _ => 0) (fun _ => T) := by
      simpa only [Nat.sub_self,Nat.sub_zero] using PathBudget.inverse_bound pre T (fun _ => le_rfl)
    exact PathBudget.rename c (PathBudget.append_uniform (PathBudget.append_uniform pre br) inv)
  · intro ψ
    have pack (φ : Ket (D ⊕ O)) : relabel c (χ φ) = cleanInput (A := S) φ := by
      funext v
      simp [χ,relabel,Function.comp_def]
    have prepExact (φ : Ket ((D ⊕ S) ⊕ O)) : run prep φ = φ ∘ move :=
      funext (Exact.ControlledIncrement.parallel_left_word p e.symm hp φ)
    have logic :
        (χ ψ ∘ move) ∘ Scatter.copyWord (some ∘ src) =
          χ (ψ ∘ Exact.RadixNode.outputMove e src) ∘ move := by
      funext v
      let x := v ∘ Sum.inl
      let old := e.symm x
      let d := old ∘ Sum.inl
      have form (y : O → Bool) (φ : Ket (D ⊕ O)) :
          χ φ (Sum.elim old y) = if ∀ s : S, old (.inr s) = false then φ (Sum.elim d y) else 0 := by
        have h : Sum.elim old y ∘ c.symm = Sum.elim (Sum.elim d y) (old ∘ Sum.inr) := by
          funext i
          rcases i with (i|i)|i <;> rfl
        change cleanInput φ (Sum.elim old y ∘ c.symm) = _
        rw [h]
        rfl
      change χ ψ (Sum.elim old (fun j => xor (v (.inr j)) (x (src j)))) =
        χ (ψ ∘ Exact.RadixNode.outputMove e src) (Sum.elim old (v ∘ Sum.inr))
      rw [form,form]
      by_cases good : ∀ s : S, old (.inr s) = false
      · have init : old = Sum.elim d (fun _ => false) := by
          funext i
          rcases i with i|i
          · rfl
          · exact good i
        have computed : x = e (Sum.elim d (fun _ => false)) :=
          (e.apply_symm_apply x).symm.trans (congrArg e init)
        rw [ite_eq_left good,ite_eq_left good]
        apply congrArg ψ
        funext i
        rcases i with i|i
        · rfl
        · exact congrArg (xor (v (.inr i))) (congrFun computed (src i))
      · rw [ite_eq_right good,ite_eq_right good]
    rw [← pack ψ,← pack (ψ ∘ Exact.RadixNode.outputMove e src),rename_run]
    apply congrArg (relabel c)
    simp only [raw,run_append]
    rw [prepExact,hr,logic,← prepExact,Inverse.cancel]

theorem clean_readout_path {D S O : Type} [Fintype D] [Fintype S] [Fintype O]
    [DecidableEq D] [DecidableEq S] [DecidableEq O]
    (p : Program (D ⊕ S)) (e : Equiv.Perm (D ⊕ S → Bool)) (src : O → D ⊕ S)
    (read : Program ((D ⊕ S) ⊕ O))
    (hp : ∀ ψ, run p ψ = ψ ∘ e.symm)
    (hr : ∀ ψ, run read ψ = ψ ∘ Scatter.copyWord (some ∘ src))
    (T U : ℕ) (bp : PathBudget.Bound p (fun _ => 0) (fun _ => T))
    (br : PathBudget.Bound read (fun _ => 0) (fun _ => U)) :
    ∃ q : Program ((D ⊕ O) ⊕ S), depth q = 5*depth p+depth read ∧
      (OrdinaryProgram p → OrdinaryProgram read → OrdinaryProgram q) ∧
      PathBudget.Bound q (fun _ => 0) (fun _ => T+U+T) ∧
      ∀ ψ, run q (cleanInput ψ) =
        cleanInput (ψ ∘ Exact.RadixNode.outputMove e src) := by
  obtain ⟨q, d, _, o, b, act⟩ := clean_readout_path_cost p e src read hp hr T U bp br
  exact ⟨q, d, o, b, act⟩

/-- Clean readout with the original depth and ordinary-gate interface. -/
theorem clean_readout {D S O : Type} [Fintype D] [Fintype S] [Fintype O]
    [DecidableEq D] [DecidableEq S] [DecidableEq O]
    (p : Program (D ⊕ S)) (e : Equiv.Perm (D ⊕ S → Bool)) (src : O → D ⊕ S)
    (read : Program ((D ⊕ S) ⊕ O))
    (hp : ∀ ψ, run p ψ = ψ ∘ e.symm)
    (hr : ∀ ψ, run read ψ = ψ ∘ Scatter.copyWord (some ∘ src)) :
    ∃ q : Program ((D ⊕ O) ⊕ S), depth q = 5*depth p+depth read ∧
      (OrdinaryProgram p → OrdinaryProgram read → OrdinaryProgram q) ∧
      ∀ ψ, run q (cleanInput ψ) =
        cleanInput (ψ ∘ Exact.RadixNode.outputMove e src) := by
  obtain ⟨q,d,o,_,act⟩ := clean_readout_path p e src read hp hr p.length read.length
    (PathBudget.depth_bound p) (PathBudget.depth_bound read)
  exact ⟨q,d,o,act⟩

end

end DepthReduction.Manuscript.Classical

namespace DepthReduction.Manuscript.Classical

open Circuit NativeBank BigOperators Exact.FanoutExpansion

noncomputable section

/-- A scatter whose source map is injective has at most one target per
control. -/
theorem injective_scatter_support {L O : Type} [Fintype L] [Fintype O]
    [DecidableEq L] [DecidableEq O] (src : O ↪ L) :
    ∀ g ∈ (Scatter.layer (some ∘ src)).gates, g.support.card ≤ 2 := by
  intro g h
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp h
  have det : (Finset.univ.filter (fun o => (some ∘ src) o = some q)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    exact src.injective ((Option.some.inj (Finset.mem_filter.mp hx).2).trans
      (Option.some.inj (Finset.mem_filter.mp hy).2).symm)
  simp only [Scatter.gate,Gate.support,Scatter.targets]
  exact (Finset.card_insert_le _ _).trans (by rw [Finset.card_map]; omega)

def forestLeaf {O : Type} (d : ℕ) : (Σ _ : O, Leaves d) ↪ (Σ _ : O, Wires d) where
  toFun x := ⟨x.1,leafWire d x.2⟩
  inj' := by
    rintro ⟨o,j⟩ ⟨i,k⟩ h
    obtain ⟨rfl,h⟩ := Sigma.mk.inj_iff.mp h
    have e : j = k := (leafWire d).injective (eq_of_heq h)
    subst k
    rfl

abbrev ForestScratch (O : Type) (d : ℕ) := {w : Σ _ : O, Wires d // w ∉ Set.range (forestLeaf d)}

instance forestScratchEq (O : Type) (d : ℕ) : DecidableEq (ForestScratch O d) := Classical.decEq _
instance forestScratchFin (O : Type) [Fintype O] (d : ℕ) : Fintype (ForestScratch O d) := Fintype.ofFinite _

def forestLayout (O : Type) (d : ℕ) : (Σ _ : O, Leaves d) ⊕ ForestScratch O d ≃ (Σ _ : O, Wires d) := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective _ (forestLeaf d).injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range (forestLeaf d)))

def forestValue {I O : Type} {d : ℕ} (f : O → Tree I d) (x : (Σ _ : O, Leaves d) → Bool) (o : O) :=
  value (f o) (fun j => x ⟨o,j⟩)

def xorWrite {I O : Type} (f : (I → Bool) → O → Bool) (x : I ⊕ O → Bool) : I ⊕ O → Bool :=
  Sum.elim (x ∘ Sum.inl) fun o => xor (x (.inr o)) (f (x ∘ Sum.inl) o)

/-- Evaluate a forest on its independent leaf words with ordinary gates.
This circuit can be compressed before connecting the shared inputs. -/
theorem forest_oracle_path {I O : Type} [Fintype O] [DecidableEq O] {d : ℕ} (f : O → Tree I d) (T : ℕ) (fit : ∀ o, (f o).andDepth ≤ T) :
    ∃ p : Program (((Σ _ : O, Leaves d) ⊕ O) ⊕ ForestScratch O d),
      depth p ≤ 215*d+5 ∧ OrdinaryProgram p ∧
      PathBudget.Bound p (fun _ => 0) (fun _ => 86*T) ∧
      ∀ ψ, run p (cleanInput ψ) = cleanInput (ψ ∘ xorWrite (forestValue f)) := by
  classical
  choose p E dep ord act val pb using fun o => compute_tree_path (f o)
  let V := Σ _ : O, Wires d
  let L := Σ _ : O, Leaves d
  let S := ForestScratch O d
  let e := forestLayout O d
  let arrow := Equiv.arrowCongr e (Equiv.refl Bool)
  let ep := arrow.trans ((Exact.ParallelKetFamilies.familyPerm E).trans arrow.symm)
  let s := (Exact.ParallelKetFamilies.family p).map (Layer.rename e.symm.toEmbedding)
  have ds : depth s ≤ 43*d :=
    (List.length_map _).le.trans (Exact.ParallelKetFamilies.depth_family p _ dep)
  have os : OrdinaryProgram s := ordinary_rename _ (ordinary_family p ord)
  have es (ψ : Ket (L ⊕ S)) : run s ψ = ψ ∘ ep.symm := by
    have pack : relabel e.symm (relabel e ψ) = ψ := by
      funext v
      simp [relabel,Function.comp_def]
    have move := rename_run e.symm (Exact.ParallelKetFamilies.family p) (relabel e ψ)
    rw [pack,family_pullback p E act] at move
    exact move
  let src : O ↪ L ⊕ S := ⟨fun o => e.symm ⟨o,root d⟩,fun i j h =>
    congrArg Sigma.fst (e.symm.injective h)⟩
  have noT : NoT (Scatter.layer (some ∘ src)) := by
    intro g hg i
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hg
    simp [Scatter.gate]
  obtain ⟨read,dr,orr,readNoT,er⟩ := expand_layer_clifford (Scatter.layer (some ∘ src)) 2
    (injective_scatter_support src) noT
  have copy (ψ : Ket ((L ⊕ S) ⊕ O)) : run read ψ = ψ ∘ Scatter.copyWord (some ∘ src) := by
    rw [er,run_singleton]
    exact funext (Scatter.layer_act _ _)
  have bs : PathBudget.Bound s (fun _ => 0) (fun _ => 43*T) :=
    PathBudget.rename e.symm (family_path p (43*T) (fun o =>
      PathBudget.weaken (pb o) (fun _ => le_rfl) (fun _ => Nat.mul_le_mul_left _ (fit o))))
  obtain ⟨q,dq,oq,bq,eq⟩ := clean_readout_path s ep src read es copy (43*T) 0 bs (PathBudget.noT readNoT)
  refine ⟨q,by rw [dq]; have : depth read ≤ 5 := dr.trans (by decide); omega,oq os orr,?_,fun ψ => ?_⟩
  · exact PathBudget.weaken bq (fun _ => le_rfl) (fun _ => by omega)
  rw [eq]
  apply congrArg cleanInput
  funext x
  apply congrArg ψ
  funext i
  rcases i with i|o
  · rfl
  · have loaded (j : O) : ∀ i : Wires d,
        arrow (Sum.elim (x ∘ Sum.inl) (fun _ => false)) ⟨j,i⟩ =
          load d (fun k => x (.inl ⟨j,k⟩)) i := by
      intro i
      by_cases good : i ∈ Set.range (leafWire d)
      · obtain ⟨k,rfl⟩ := good
        rw [load_leaf]
        have atLeaf : e (.inl ⟨j,k⟩) = ⟨j,leafWire d k⟩ := rfl
        change Sum.elim (x ∘ Sum.inl) (fun _ => false) (e.symm _) = _
        rw [← atLeaf,e.symm_apply_apply]
        rfl
      · have out : (⟨j,i⟩ : V) ∉ Set.range (forestLeaf d) := by
          rintro ⟨⟨k,l⟩,h⟩
          change (⟨k,leafWire d l⟩ : V) = ⟨j,i⟩ at h
          obtain ⟨eIdx,eWire⟩ := Sigma.mk.inj_iff.mp h
          subst j
          exact good ⟨l,eq_of_heq eWire⟩
        rw [load_nonleaf d _ i good]
        have atRest : e (.inr ⟨⟨j,i⟩,out⟩) = ⟨j,i⟩ := rfl
        change Sum.elim (x ∘ Sum.inl) (fun _ => false) (e.symm _) = _
        rw [← atRest,e.symm_apply_apply]
        rfl
    change xor (x (.inr o)) (ep (Sum.elim (x ∘ Sum.inl) (fun _ => false)) (src o)) =
      xor (x (.inr o)) (forestValue f (x ∘ Sum.inl) o)
    apply congrArg (xor (x (.inr o)))
    change Exact.ParallelKetFamilies.familyPerm E
      (arrow (Sum.elim (x ∘ Sum.inl) (fun _ => false))) (e (e.symm ⟨o,root d⟩)) = _
    rw [e.apply_symm_apply]
    change (E o (fun j => arrow (Sum.elim (x ∘ Sum.inl) (fun _ => false)) ⟨o,j⟩)) (root d) = _
    rw [funext (loaded o),val]
    rfl

/-- The ordinary forest oracle also has a separately checked path bound. -/
theorem forest_oracle {I O : Type} [Fintype O] [DecidableEq O] {d : ℕ} (f : O → Tree I d) :
    ∃ p : Program (((Σ _ : O, Leaves d) ⊕ O) ⊕ ForestScratch O d),
      depth p ≤ 215*d+5 ∧ OrdinaryProgram p ∧
      ∀ ψ, run p (cleanInput ψ) = cleanInput (ψ ∘ xorWrite (forestValue f)) := by
  obtain ⟨p,d,o,_,act⟩ := forest_oracle_path f d (fun _ => Tree.andDepth_le_depth _)
  exact ⟨p,d,o,act⟩

end

end DepthReduction.Manuscript.Classical

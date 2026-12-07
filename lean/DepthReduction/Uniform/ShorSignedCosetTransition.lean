module

public import DepthReduction.Uniform.ShorManySumEmit
public import DepthReduction.Uniform.ShorFrameSerial
public import DepthReduction.Uniform.SerializedCircuitRoute
public import DepthReduction.Exact.CatalyticQFTMaskMultiply
public import DepthReduction.Exact.WeightTranslation

/-! # A source-emittable signed-coset subtraction

Two copies of the independent ripple-sum circuit suffice. Complement the
pivot, write the resulting sum into a private word, complement both,
and swap. The second sum erases the old pivot from the private word.
Neither sum calls the signed-coset count. -/

@[expose] public section

namespace DepthReduction.Uniform.ShorSignedCosetTransition

open Circuit NativeBank CircuitCode Exact.DyadicCatalysis Exact.CatalyticQFT
open Exact.PlacedReversibleRows
open Exact.VasconcelosWideCircuit (relabel_basis)
open Manuscript.Pair (placeProg_eq placeProg_run placeEquiv placeEquiv_inl placeEquiv_inr map_rename_rename)
open TerminalSeedSerialize TerminalSource SerializedCircuitRoute

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

abbrev Data (u n : ℕ) := Fin (u+1) × Fin n
abbrev workWidth (u n : ℕ) := n+((u+2)*n+(n+1))
abbrev width (u n : ℕ) := ShorManySum.width (u+1) n
abbrev Raw (u n : ℕ) := ShorManySum.Wires (u+1) n

def workChart (u n : ℕ) : Fin n ⊕ ShorManySum.Scratch (u+1) n ≃ Fin (workWidth u n) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans
    finSumFinEquiv)).trans finSumFinEquiv

def rawLayout (u n : ℕ) : Data u n ⊕ Fin (workWidth u n) ≃ Raw u n :=
  (Equiv.sumCongr (Equiv.refl _) (workChart u n).symm).trans (Equiv.sumAssoc _ _ _).symm

def chart (u n : ℕ) : Data u n ⊕ Fin (workWidth u n) ≃ Fin (width u n) :=
  (rawLayout u n).trans (ShorManySum.chart (u+1) n)

theorem chart_data_val (u n : ℕ) (i : Data u n) :
    (chart u n (.inl i)).val = i.1.val*n+i.2.val := by
  change i.2.val+n*i.1.val = _
  ring

theorem chart_work_val (u n : ℕ) (i : Fin (workWidth u n)) :
    (chart u n (.inr i)).val = (u+1)*n+i.val := by
  obtain ⟨j,rfl⟩ := (workChart u n).surjective i
  change (ShorManySum.chart (u+1) n
    ((Equiv.sumAssoc _ _ _).symm (.inr ((workChart u n).symm (workChart u n j))))).val = _
  rw [Equiv.symm_apply_apply]
  rcases j with j|j
  · rfl
  · change (u+1)*n+n+_ = (u+1)*n+(n+_)
    omega

def twoPorts (u n : ℕ) : (Fin n ⊕ Fin n) ↪ Raw u n where
  toFun
    | .inl j => ShorManySum.input 0 j
    | .inr j => ShorManySum.output j
  inj' := by
    rintro (a|a) (b|b) h <;> simp [ShorManySum.input,ShorManySum.output] at h ⊢ <;> exact h

def pivotPorts (u n : ℕ) : Fin n ↪ Raw u n :=
  Function.Embedding.inl.trans (twoPorts u n)

def bothPorts (u n : ℕ) : Fin (n+n) ↪ Raw u n :=
  finSumFinEquiv.symm.toEmbedding.trans (twoPorts u n)

def xBank (n : ℕ) : Program (Fin n) := NativePauli.program (fun _ => true) (fun _ => false)

def swapLayers (n : ℕ) : Program (Fin n ⊕ Fin n) :=
  let clock := generatedLayer (some : Fin n → Option (Fin n))
  [clock,clock.rename (Equiv.sumComm (Fin n) (Fin n)).toEmbedding,clock]

def rawProgram (u n : ℕ) : Program (Raw u n) :=
  (xBank n).map (Layer.rename (pivotPorts u n)) ++ ShorManySum.program (u+1) n ++
    (xBank (n+n)).map (Layer.rename (bothPorts u n)) ++
    (swapLayers n).map (Layer.rename (twoPorts u n)) ++ ShorManySum.program (u+1) n

def program (u n : ℕ) : Program (Data u n ⊕ Fin (workWidth u n)) :=
  (rawProgram u n).map (Layer.rename (rawLayout u n).symm.toEmbedding)

def numbered (u n : ℕ) : Program (Fin (width u n)) :=
  (rawProgram u n).map (Layer.rename (ShorManySum.chart (u+1) n).toEmbedding)

theorem numbered_depth (u n : ℕ) : depth (numbered u n) = 252*(u+1)*n+17 := by
  simp only [numbered,rawProgram,depth,List.length_map,List.length_append,xBank,
    NativePauli.program,swapLayers,List.length_cons,List.length_nil]
  change 6+(depth (ShorManySum.program (u+1) n))+6+3+
    (depth (ShorManySum.program (u+1) n)) = _
  rw [ShorManySum.program_depth]
  ring

theorem program_depth (u n : ℕ) : depth (program u n) = 252*(u+1)*n+17 := by
  simpa only [numbered,program,depth,List.length_map] using numbered_depth u n

private theorem placed_basis {A B : Type} [DecidableEq A] [DecidableEq B] (e : A ↪ B) (p : Program A)
    (x y : B → Bool) (inner : run p (basis (x ∘ e)) = basis (y ∘ e))
    (outer : ∀ i, i ∉ Set.range e → x i = y i) :
    run (p.map (Layer.rename e)) (basis x) = basis y := by
  classical
  have rejoin (x : B → Bool) :
      relabel (placeEquiv e) (tensor (basis (x ∘ e)) (basis (fun i : Manuscript.Pair.PlaceOut e => x i.val))) =
        basis x := by
    rw [← tensor_basis,relabel_basis]
    congr 1
    funext j
    obtain ⟨j,rfl⟩ := (placeEquiv e).surjective j
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    cases j <;> simp
  rw [← placeProg_eq,← rejoin x,placeProg_run,inner]
  have eq : (fun i : Manuscript.Pair.PlaceOut e => x i.val) = fun i => y i.val :=
    funext fun i => outer i.val i.property
  rw [eq,rejoin]

private theorem xBank_basis (n : ℕ) (x : Fin n → Bool) :
    run (xBank n) (basis x) = basis (fun j => !x j) := by
  rw [xBank,NativePauli.exact_action]
  funext y
  have eq : (fun j => !y j) = x ↔ y = (fun j => !x j) := by
    simp only [funext_iff]
    exact forall_congr' (fun j => by cases y j <;> cases x j <;> decide)
  have move : PauliRigidity.shift (fun _ : Fin n => true) y = (fun j => !y j) := by
    funext j
    exact Bool.xor_true _
  simp [PauliRigidity.pauli,PauliRigidity.weight,Slots.phase,basis,move,eq]

private theorem swapLayers_action (n : ℕ) (ψ : Ket (Fin n ⊕ Fin n)) :
    run (swapLayers n) ψ = ψ ∘ Reversible.swapWord := by
  let e := Equiv.sumComm (Fin n) (Fin n)
  let c := generatedLayer (some : Fin n → Option (Fin n))
  let d := Scatter.layer (some : Fin n → Option (Fin n))
  have edge (χ : Ket (Fin n ⊕ Fin n)) : run [c] χ = run [d] χ :=
    generatedLayer_action _ _
  have mid (χ : Ket (Fin n ⊕ Fin n)) : run [c.rename e.toEmbedding] χ = run [d.rename e.toEmbedding] χ := by
    let χ' := relabel e.symm χ
    have cancel : relabel e χ' = χ := Manuscript.Kernels.relabel_relabel_symm e χ
    rw [← cancel]
    change run ([c].map (Layer.rename e.toEmbedding)) (relabel e χ') =
      run ([d].map (Layer.rename e.toEmbedding)) (relabel e χ')
    rw [rename_run,rename_run,edge]
  change run ([c] ++ [c.rename e.toEmbedding] ++ [c]) ψ = _
  rw [run_append,run_append,edge,mid,edge]
  exact funext (Reversible.swap_action ψ)

private theorem swapLayers_basis (n : ℕ) (x : Fin n ⊕ Fin n → Bool) :
    run (swapLayers n) (basis x) = basis (x ∘ Sum.swap) := by
  rw [swapLayers_action]
  funext y
  have eq : y ∘ Sum.swap = x ↔ y = x ∘ Sum.swap := by
    constructor <;> intro h <;> funext j <;> cases j with
    | inl a => exact congrFun h (.inr a)
    | inr a => exact congrFun h (.inl a)
  simp [Reversible.swapWord,Function.comp_apply,basis,eq]

private noncomputable def rows {u n : ℕ} (a : Fin (u+1) → BitVec n) : Data u n → Bool :=
  fun i => wordEquiv n (a i.1) i.2

private noncomputable def word {u n : ℕ} (a : Fin (u+1) → BitVec n) (y : BitVec n) : Raw u n → Bool :=
  ShorManySum.state (rows a) (wordEquiv n y) (fun _ => false)

private def pivot {u n : ℕ} (a : Fin (u+1) → BitVec n) (p : BitVec n) : Fin (u+1) → BitVec n :=
  Fin.cons p (a ∘ Fin.succ)

private theorem pivotX_basis {u n : ℕ} (a : Fin (u+1) → BitVec n) (y : BitVec n) :
    run ((xBank n).map (Layer.rename (pivotPorts u n))) (basis (word a y)) =
      basis (word (pivot a (~~~(a 0))) y) := by
  apply placed_basis
  · rw [xBank_basis]
    congr 1
    funext j
    simp [word,rows,pivotPorts,twoPorts,ShorManySum.state,ShorManySum.input,pivot,wordEquiv]
  · intro j missing
    rcases j with (d|j)|j
    · obtain ⟨i,j⟩ := d
      refine Fin.cases ?_ (fun _ _ => rfl) i missing
      intro h
      exact (h ⟨j,rfl⟩).elim
    · rfl
    · rfl

private theorem bothX_basis {u n : ℕ} (a : Fin (u+1) → BitVec n) (y : BitVec n) :
    run ((xBank (n+n)).map (Layer.rename (bothPorts u n))) (basis (word a y)) =
      basis (word (pivot a (~~~(a 0))) (~~~y)) := by
  apply placed_basis
  · rw [xBank_basis]
    congr 1
    funext j
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
    change Bool.not (word a y (twoPorts u n (finSumFinEquiv.symm (finSumFinEquiv j)))) =
      word (pivot a (~~~(a 0))) (~~~y) (twoPorts u n (finSumFinEquiv.symm (finSumFinEquiv j)))
    rw [Equiv.symm_apply_apply]
    rcases j with j|j <;>
      simp [word,rows,twoPorts,ShorManySum.state,ShorManySum.input,ShorManySum.output,pivot,wordEquiv]
  · intro j missing
    rcases j with (d|j)|j
    · obtain ⟨i,j⟩ := d
      refine Fin.cases ?_ (fun _ _ => rfl) i missing
      intro h
      exact (h ⟨finSumFinEquiv (.inl j),by simp [bothPorts,twoPorts,ShorManySum.input]⟩).elim
    · apply (missing _).elim
      refine ⟨finSumFinEquiv (.inr j),?_⟩
      change twoPorts u n (finSumFinEquiv.symm (finSumFinEquiv (.inr j))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    · rfl

private theorem swap_basis {u n : ℕ} (a : Fin (u+1) → BitVec n) (y : BitVec n) :
    run ((swapLayers n).map (Layer.rename (twoPorts u n))) (basis (word a y)) =
      basis (word (pivot a y) (a 0)) := by
  apply placed_basis
  · rw [swapLayers_basis]
    congr 1
    funext j
    rcases j with j|j <;> rfl
  · intro j missing
    rcases j with (d|j)|j
    · obtain ⟨i,j⟩ := d
      refine Fin.cases ?_ (fun _ _ => rfl) i missing
      intro h
      exact (h ⟨.inl j,rfl⟩).elim
    · exact (missing ⟨.inr j,rfl⟩).elim
    · rfl

private theorem sum_basis {u n : ℕ} (a : Fin (u+1) → BitVec n) (y : BitVec n) :
    run (ShorManySum.program (u+1) n) (basis (word a y)) =
      basis (word a (y ^^^ ∑ i,a i)) := by
  rw [word,ShorManySum.program_basis,manySumFunction_word,word]
  congr 2
  funext j
  have vals : (fun r : Fin (u+1) => wordValue (fun i => rows a (r,i))) = a :=
    funext fun r => (wordEquiv n).symm_apply_apply (a r)
  rw [vals]
  simp [wordEquiv]

private theorem pivot_pivot {u n : ℕ} (a : Fin (u+1) → BitVec n) (x y : BitVec n) :
    pivot (pivot a x) y = pivot a y := by
  funext j
  exact Fin.cases rfl (fun _ => rfl) j

private theorem subtraction_word {u n : ℕ} (a : Fin (u+1) → BitVec n) :
    run (rawProgram u n) (basis (word a 0)) =
      basis (word (pivot a (a 0 - ∑ i : Fin u,a i.succ)) 0) := by
  simp only [rawProgram,run_append,pivotX_basis,bothX_basis,swap_basis,sum_basis]
  have sum (x : BitVec n) : (∑ i,pivot a x i) = x + ∑ i : Fin u,a i.succ := by
    rw [Fin.sum_univ_succ]
    rfl
  have inv : ~~~(~~~(a 0) + ∑ i : Fin u,a i.succ) = a 0 - ∑ i : Fin u,a i.succ := by
    rw [← BitVec.not_sub_eq_not_add,BitVec.not_not]
  simp only [pivot_pivot,sum,show ∀ x : BitVec n, (0 : BitVec n) ^^^ x = x from fun _ => BitVec.zero_xor,
    show ∀ p : BitVec n, pivot a p 0 = p from fun _ => rfl,BitVec.not_not,inv]
  rw [sub_add_cancel,BitVec.xor_self]
  rfl

private def toWordAdd (n : ℕ) : ZMod (2^n) →+ BitVec n where
  toFun := Exact.WeightProbe.toWord n
  map_zero' := Exact.WeightProbe.toWord_zero n
  map_add' := Exact.WeightProbe.toWord_add n

private theorem toWord_sub_sum (n u : ℕ) (g : Fin (u+1) → ZMod (2^n)) :
    Exact.WeightProbe.toWord n (g 0-∑ i : Fin u,g i.succ) =
      Exact.WeightProbe.toWord n (g 0)-∑ i : Fin u, Exact.WeightProbe.toWord n (g i.succ) := by
  change toWordAdd n _ = toWordAdd n _ - ∑ i : Fin u,toWordAdd n _
  rw [map_sub,map_sum]

private theorem rows_toWord (u n : ℕ) (x : Data u n → Bool) :
    rows (Exact.WeightProbe.toWord n ∘ Exact.SumCoset.words (u+1) n x) = x := by
  funext i
  change (Exact.WeightProbe.toWord n (Exact.SumCoset.words (u+1) n x i.1)).getLsbD i.2.val = x i
  rw [Exact.WeightProbe.toWord_bits]
  exact congrFun ((Catalyst.Encoding.binary n).apply_symm_apply (fun j => x (i.1,j))) i.2

private theorem rows_sub (u n : ℕ) (x : Data u n → Bool) :
    let a := Exact.WeightProbe.toWord n ∘ Exact.SumCoset.words (u+1) n x
    rows (pivot a (a 0-∑ i : Fin u,a i.succ)) = Exact.SumCosetPrep.perm u n x := by
  dsimp only
  let g := Exact.SumCoset.words (u+1) n x
  let h := (Exact.SumCosetPrep.subtractTail u n) g
  have target : Exact.WeightProbe.toWord n ∘ h =
      pivot (Exact.WeightProbe.toWord n ∘ g)
        ((Exact.WeightProbe.toWord n ∘ g) 0-∑ i : Fin u,(Exact.WeightProbe.toWord n ∘ g) i.succ) := by
    funext j
    refine Fin.cases ?_ (fun _ => rfl) j
    exact toWord_sub_sum n u g
  change rows (pivot (Exact.WeightProbe.toWord n ∘ g) _) = _
  rw [← target]
  change rows (Exact.WeightProbe.toWord n ∘ h) = (Exact.SumCoset.words (u+1) n).symm h
  have q := rows_toWord u n ((Exact.SumCoset.words (u+1) n).symm h)
  rwa [Equiv.apply_symm_apply] at q

private theorem rawLayout_basis (u n : ℕ) (a : Fin (u+1) → BitVec n) :
    relabel (rawLayout u n) (cleanInput (basis (rows a))) = basis (word a 0) := by
  rw [clean_basis,relabel_basis]
  congr 1
  funext i
  rcases i with (j|j)|(j|j)
  · rfl
  · simp [word,wordEquiv,ShorManySum.state,rawLayout,zeroExtend]
  · rfl
  · rfl

/-- This implements the full supplied-input coset permutation with
phase one and restores every scratch qubit. -/
theorem program_clean (u n : ℕ) (ψ : Ket (Data u n)) :
    run (program u n) (cleanInput ψ) = cleanInput (ψ ∘ (Exact.SumCosetPrep.perm u n).symm) := by
  apply of_basis _ (Exact.SumCosetPrep.perm u n) _ ψ
  intro x
  let a := Exact.WeightProbe.toWord n ∘ Exact.SumCoset.words (u+1) n x
  have before : rows a = x := rows_toWord u n x
  have after : rows (pivot a (a 0-∑ i : Fin u,a i.succ)) = Exact.SumCosetPrep.perm u n x := rows_sub u n x
  have action := rename_run (rawLayout u n).symm (rawProgram u n) (basis (word a 0))
  rw [subtraction_word,← rawLayout_basis u n a,← rawLayout_basis u n (pivot a (a 0-∑ i : Fin u,a i.succ))] at action
  have cancel (η : Ket (Data u n ⊕ Fin (workWidth u n))) :
      relabel (rawLayout u n).symm (relabel (rawLayout u n) η) = η := by
    simpa only [Equiv.symm_symm] using Manuscript.Kernels.relabel_relabel_symm (rawLayout u n).symm η
  simpa only [program,cancel,before,after] using action

theorem numbered_clean (u n : ℕ) (ψ : Ket (Data u n)) :
    run (numbered u n) (relabel (chart u n) (cleanInput ψ)) =
      relabel (chart u n) (cleanInput (ψ ∘ (Exact.SumCosetPrep.perm u n).symm)) := by
  have same : (program u n).map (Layer.rename (chart u n).toEmbedding) = numbered u n := by
    rw [program,numbered,map_rename_rename]
    congr 2
    ext i
    change ((ShorManySum.chart (u+1) n) (rawLayout u n ((rawLayout u n).symm i))).val = _
    rw [Equiv.apply_symm_apply]
    rfl
  rw [← same,rename_run,program_clean]

end DepthReduction.Uniform.ShorSignedCosetTransition

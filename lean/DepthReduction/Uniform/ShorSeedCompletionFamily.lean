module

public import DepthReduction.Uniform.ShorRecursiveSeedBank
public import DepthReduction.Exact.SuppliedFamilies

/-! # Complete the source-emitted padded seed family with disjoint arithmetic -/

@[expose] public section

namespace DepthReduction.Uniform.ShorSeedCompletionFamily

open Circuit NativeBank ShorCountingSeed Exact Exact.SumCosetPrep Exact.ParallelKetFamilies

noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev Words (u n : ℕ) := Fin (u+1) × Fin n
abbrev Site (copies u K : ℕ) := Fin copies × Terms u K
abbrev Padded (u K work : ℕ) := Words u K ⊕ Fin work

/-- Split the low active word from the deliberate zero padding. -/
def splitWords (u K n : ℕ) (fits : n ≤ K) :
    Words u K ≃ Words u n ⊕ Words u (K-n) :=
  ((Equiv.prodSumDistrib (Fin (u+1)) (Fin n) (Fin (K-n))).symm.trans
    (Equiv.prodCongr (Equiv.refl _) (finSumFinEquiv.trans (finCongr (by omega))))).symm

/-- Order the active data and arithmetic work before both unused parts.
The low active wires have their original little-endian ordinals. -/
def siteLayout (u K W n w : ℕ) (lo : n ≤ K) (fit : w ≤ W) :
    (Words u n ⊕ Fin w) ⊕ (Words u (K-n) ⊕ Fin (W-w)) ≃ Padded u K W :=
  ((Equiv.sumAssoc (Words u n) (Fin w) _).trans
    ((Equiv.sumCongr (Equiv.refl _) ((Equiv.sumAssoc (Fin w) (Words u (K-n)) _).symm.trans
        ((Equiv.sumCongr (Equiv.sumComm (Fin w) (Words u (K-n))) (Equiv.refl _)).trans
          (Equiv.sumAssoc (Words u (K-n)) (Fin w) _)))).trans
      (Equiv.sumAssoc (Words u n) (Words u (K-n)) _).symm)).trans
    (Equiv.sumCongr (splitWords u K n lo).symm
      (finSumFinEquiv.trans (finCongr (by omega))))

/-- Extend a ket by zeros on the high bits of each padded word. -/
def padWord {u K n : ℕ} (lo : n ≤ K) (ψ : Ket (Words u n)) : Ket (Words u K) :=
  fun x =>
    if ∀ (i : Fin (u+1)) (j : Fin K), n ≤ j.val → x (i,j) = false then
      ψ (fun p => x (p.1,Fin.castLE lo p.2))
    else 0

def paddedCoset (u K : ℕ) (k : Fin K) : Ket (Words u K) :=
  padWord (Nat.succ_le_of_lt k.isLt) (SumCoset.signed (u+1) k.val)

theorem paddedSeed_eq (u K : ℕ) (k : Fin K) :
    paddedSeed u K k = padWord (Nat.succ_le_of_lt k.isLt) (signedSeed u k.val) := rfl

private theorem highIndex {K n : ℕ} (lo : n ≤ K) (j : Fin K) (h : n ≤ j.val) :
    ∃ a : Fin (K-n), j.val = n+a.val :=
  ⟨⟨j.val-n,by omega⟩,by simp; omega⟩

private theorem siteLayout_tensor {u K W n w : ℕ} (lo : n ≤ K) (fit : w ≤ W)
    (ψ : Ket (Words u n)) :
    relabel (siteLayout u K W n w lo fit)
        (tensor (cleanInput (A := Fin w) ψ) (basis (fun _ => false))) =
      cleanInput (A := Fin W) (padWord lo ψ) := by
  classical
  let e := siteLayout u K W n w lo fit
  funext x
  have low (p : Words u n) : e (.inl (.inl p)) = .inl (p.1,Fin.castLE lo p.2) := by
    rfl
  have up (p : Words u (K-n)) :
      e (.inr (.inl p)) = .inl (p.1,⟨n+p.2.val,by omega⟩) := by
    rfl
  have work (j : Fin w) : e (.inl (.inr j)) = .inr (Fin.castLE fit j) := by
    rfl
  have rest (j : Fin (W-w)) : e (.inr (.inr j)) = .inr ⟨w+j.val,by omega⟩ := by
    rfl
  have high : (∀ (i : Fin (u+1)) (j : Fin K), n ≤ j.val → x (.inl (i,j)) = false) ↔
      (∀ j : Words u (K-n), x (e (.inr (.inl j))) = false) := by
    constructor
    · intro h p
      rw [up]
      exact h p.1 _ (by simp)
    · intro h i j hj
      obtain ⟨a,ha⟩ := highIndex lo j hj
      simpa only [up,show (⟨n+a.val,by omega⟩ : Fin K) = j from Fin.ext ha.symm] using h (i,a)
  have ws :
      (∀ j : Fin W, x (.inr j) = false) ↔
      (∀ j : Fin w, x (e (.inl (.inr j))) = false) ∧
        (∀ j : Fin (W-w), x (e (.inr (.inr j))) = false) := by
    constructor
    · intro h
      exact ⟨fun j => by rw [work]; exact h _,fun j => by rw [rest]; exact h _⟩
    · rintro ⟨left,right⟩ j
      by_cases good : j.val < w
      · simpa only [work, show Fin.castLE fit (⟨j.val,good⟩ : Fin w) = j from Fin.ext rfl] using
          left ⟨j.val,good⟩
      · obtain ⟨a,ha⟩ := highIndex fit j (by omega)
        simpa only [rest,show (⟨w+a.val,by omega⟩ : Fin W) = j from Fin.ext ha.symm] using right a
  change (cleanInput ψ (fun j => x (e (.inl j)))) *
      basis (fun _ => false) (fun j => x (e (.inr j))) =
    cleanInput (padWord lo ψ) x
  simp only [cleanInput, padWord, Function.comp_def, low]
  unfold basis
  rw [show (fun j : Words u (K-n) ⊕ Fin (W-w) => x (e (.inr j))) = (fun _ => false) ↔
    (∀ j : Words u (K-n), x (e (.inr (.inl j))) = false) ∧
    (∀ j : Fin (W-w), x (e (.inr (.inr j))) = false) from by
      constructor
      · intro h
        exact ⟨fun j => congrFun h (.inl j),fun j => congrFun h (.inr j)⟩
      · rintro ⟨h,h'⟩
        funext j
        cases j with
        | inl j => exact h j
        | inr j => exact h' j
    , ← high]
  simp only [ws]
  by_cases a : ∀ j : Fin w, x (e (.inl (.inr j))) = false <;>
    by_cases b : ∀ j : Fin (W-w), x (e (.inr (.inr j))) = false <;>
    by_cases c : ∀ (i : Fin (u+1)) (j : Fin K), n ≤ j.val → x (.inl (i,j)) = false <;>
    simp [a,b,c]

def finishOne {u K W n w : ℕ} (lo : n ≤ K) (fit : w ≤ W)
    (p : Program (Words u n ⊕ Fin w)) : Program (Padded u K W) :=
  (parallel p ([] : Program (Words u (K-n) ⊕ Fin (W-w)))).map
    (Layer.rename (siteLayout u K W n w lo fit).toEmbedding)

theorem finishOne_depth {u K W n w : ℕ} (lo : n ≤ K) (fit : w ≤ W)
    (p : Program (Words u n ⊕ Fin w)) : depth (finishOne lo fit p) = depth p := by
  unfold finishOne
  rw [show depth (List.map _ _) = depth (parallel p ([] : Program (Words u (K-n) ⊕ Fin (W-w)))) from
    List.length_map _]
  rw [parallel_depth]
  exact max_zero _

theorem finishOne_exact {u K W n w : ℕ} (lo : n ≤ K) (fit : w ≤ W)
    (p : Program (Words u n ⊕ Fin w)) (ψ χ : Ket (Words u n))
    (action : run p (cleanInput ψ) = cleanInput χ) :
    run (finishOne lo fit p) (cleanInput (padWord lo ψ)) = cleanInput (padWord lo χ) := by
  rw [← siteLayout_tensor lo fit ψ,finishOne,rename_run,parallel_run,run_nil,action,siteLayout_tensor]

/-- Realign the original emitted node/probe/data order and the disjoint
arithmetic work with the per-probe padded layout. -/
def seedLayout (copies u K W : ℕ) :
    (Σ _ : Site copies u K, Padded u K W) ≃
      Fin (copies*width u K) ⊕ (Σ _ : Site copies u K, Fin W) :=
  splitFamily.trans (Equiv.sumCongr
    ((Equiv.sigmaEquivProd _ _).trans ((Equiv.prodAssoc _ _ _).trans
      (repeatedChart copies u K))) (Equiv.refl _))

def seedOnFamily (copies u K W : ℕ) : Program (Σ _ : Site copies u K, Padded u K W) :=
  (parallel (repeatedProgram copies u K) ([] : Program (Σ _ : Site copies u K, Fin W))).map
    (Layer.rename (seedLayout copies u K W).symm.toEmbedding)

theorem seedOnFamily_depth (copies u K W : ℕ) : depth (seedOnFamily copies u K W) = 3 := by
  unfold seedOnFamily depth
  rw [List.length_map]
  change depth (parallel (repeatedProgram copies u K) ([] : Program (Σ _ : Site copies u K, Fin W))) = 3
  rw [parallel_depth,repeatedProgram_depth]
  rfl

theorem seedOnFamily_exact (copies u K W : ℕ) :
    run (seedOnFamily copies u K W) (basis (fun _ => false)) =
      productKet (fun i : Site copies u K => cleanInput (paddedSeed u K i.2.2)) := by
  classical
  let e := seedLayout copies u K W
  rw [show (basis (fun _ => false) : Ket (Σ _ : Site copies u K, Padded u K W)) =
    relabel e.symm (tensor (basis (fun _ => false)) (basis (fun _ => false))) from by
      rw [tensor_zero_basis,relabel_zero_basis]]
  unfold seedOnFamily
  rw [rename_run,parallel_run,run_nil]
  have seed := congrFun (repeatedProgram_prepares copies u K)
  funext x
  specialize seed (fun i => x ⟨(i.1,i.2.1),.inl i.2.2⟩)
  change run (repeatedProgram copies u K) (basis (fun _ => false)) (fun j => x (e.symm (.inl j))) *
    basis (fun _ => false) (fun j => x (e.symm (.inr j))) = _
  rw [show run (repeatedProgram copies u K) (basis (fun _ => false))
      (fun j => x (e.symm (.inl j))) = _ from seed]
  rw [← product_zero_basis]
  simp only [productKet, Fintype.prod_prod_type (α₁ := Fin copies) (α₂ := Terms u K)]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro site _
  exact (congrFun (clean_tensor (A := Fin W) (paddedSeed u K site.2))
    (fun j => x ⟨(i,site),j⟩)).symm

/-- Run all probe completions after the original three seed clocks, using
the longest completion as the arithmetic clock budget for the entire level. -/
theorem seedOnFamily_finish (copies u K W D : ℕ)
    (p : Fin K → Program (Padded u K W))
    (dep : ∀ k, depth (p k) ≤ D)
    (exactSite : ∀ k, run (p k) (cleanInput (paddedSeed u K k)) =
      cleanInput (paddedCoset u K k)) :
    let q := seedOnFamily copies u K W ++ family (fun i : Site copies u K => p i.2.2)
    depth q ≤ 3+D ∧ run q (basis (fun _ => false)) =
      productKet (fun i : Site copies u K => cleanInput (paddedCoset u K i.2.2)) := by
  refine ⟨?_,?_⟩
  · have add : depth (seedOnFamily copies u K W ++ family (fun i : Site copies u K => p i.2.2)) =
        depth (seedOnFamily copies u K W) + depth (family (fun i : Site copies u K => p i.2.2)) :=
      by simp [depth]
    rw [add,seedOnFamily_depth]
    exact Nat.add_le_add_left (depth_family (fun i : Site copies u K => p i.2.2) D (fun i => dep i.2.2)) _
  · rw [run_append,seedOnFamily_exact,family_exact]
    simp only [exactSite]

end

end DepthReduction.Uniform.ShorSeedCompletionFamily

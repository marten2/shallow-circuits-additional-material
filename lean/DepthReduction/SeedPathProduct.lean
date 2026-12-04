module

public import DepthReduction.SeedStationPaths

/-! # Product of the literal clock columns along a physical link history -/

@[expose] public section
namespace DepthReduction.Seed.Native.Spatial
open Circuit Circuit.CutKernel NativeBank Slots

private def nextIn (u : Fin N → Word n) (out : Word n) (i : Fin N) : Word n :=
  if h : i.val+1 < N then u ⟨i.val+1,h⟩ else out

private theorem input_next (u : Fin (N+1) → Word n) (out : Word n) :
    input (fun i : Fin N => u i.succ) out = nextIn u out 0 := by
  cases N <;> rfl

private theorem next_succ (u : Fin (N+1) → Word n) (out : Word n) (i : Fin N) :
    nextIn (fun k : Fin N => u k.succ) out i = nextIn u out i.succ := by
  unfold nextIn
  simp only [Fin.val_succ,Nat.add_lt_add_iff_right]; split <;> rfl

variable (p : Program (Fin n))

private theorem path_product_aux (ls : Program (Fin n)) (j : ℕ)
    (source : p.drop j = ls) (len : j + ls.length = p.length)
    (raw : Wire n → Bool) (μ ν d : ℕ → Word n) (u : Fin ls.length → Word n) (out : Word n) :
    pathWeight j (prior p j) raw μ ν d ls u out = ∏ i : Fin ls.length,
      clockColumn ls[i.val] (j+i.val) (prior p (j+i.val)) (μ (j+i.val)) (ν (j+i.val)) (d (j+i.val))
        raw (u i) (nextIn u out i) := by
  induction ls generalizing j with
  | nil => simp only [pathWeight,List.length_nil,Finset.prod_of_isEmpty]
  | cons l ls ih =>
    have hj : j < p.length := by simp only [List.length_cons] at len; omega
    have head : p[j] = l := by
      have h := congrArg (fun xs : Program (Fin n) => xs[0]?) source
      simpa only [List.getElem?_drop,Nat.add_zero,List.getElem?_eq_getElem hj,List.getElem?_cons_zero,Option.some.injEq] using h
    have tail : p.drop (j+1) = ls := by rw [List.drop_add_one_eq_tail_drop,source]; rfl
    have next : frame (ofPhysical l) j = prior p (j+1) := by simp [prior,List.getElem?_eq_getElem hj,head]
    rw [pathWeight,next,ih (j+1) tail (by simp only [List.length_cons] at len; omega)]
    simp only [List.length_cons]
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ,List.getElem_cons_zero,List.getElem_cons_succ,
      input_next,next_succ,show ∀ k : ℕ, j+1+k = j+(k+1) by omega]

theorem path_product (raw : Wire n → Bool) (μ ν d : ℕ → Word n) (a : Link p → Bool)
    (y : Bits (Physical n p.length)) :
    pathWeight 0 (fun _ => []) raw μ ν d p (Function.curry a) (finalWord p y) =
      ∏ j : Fin p.length, clockColumn (p.get j) j (prior p j.val) (μ j) (ν j) (d j)
        raw (fun q => a (j,q)) (nextWord p y a j) := by
  rw [show (fun _ => []) = prior p 0 from rfl,path_product_aux p p 0 List.drop_zero (Nat.zero_add _)]
  simp only [Nat.zero_add]
  apply Finset.prod_congr rfl; intro j _
  congr 1; funext q
  by_cases next : j.val+1 < p.length
  · simp [nextIn,nextWord,next]
  · have pos : p.length ≠ 0 := by have := j.isLt; omega
    have same : j.val = p.length-1 := by have := j.isLt; omega
    simp only [nextIn,next,nextWord,dite_false,finalWord,pos]
    have ix : (⟨p.length-1,by omega⟩ : Fin p.length) = j := Fin.ext same.symm
    change y (.inr (.inl ((⟨p.length-1,_⟩ : Fin p.length),live (p.get _) q))) = _
    rw [ix]

noncomputable def columnEntry (y : Bits (Physical n p.length)) (μ ν d : ℕ → Word n)
    (a : Link p → Bool) (j : Fin p.length) :=
  ∑ v : Word n, (∏ q, routeContraction ((ofPhysical (p.get j)).rotation q)
    (values p y (.write j (q,.X))) (record j q (values p y) false) (record j q (values p y) true)
    (word2 (v q) false) (word2 (nextWord p y a j q) (d j q))) *
    (scale^n * character (fun q => a (j,q)) (ν j) *
      choiState [p.get j] (Sum.elim (fun q => xor (a (j,q)) (μ j q)) v))

/-- Supported records remove all write indicators from the coefficient of
each link history. The remaining product contains the physical source Choi
and signed rail contractions from each clock, with the actual successor
word or final live port providing the output. -/
theorem supported_path (y : Bits (Physical n p.length)) (ok : ∀ j, labelsAgree p y j)
    (μ ν d : ℕ → Word n) (a : Link p → Bool) :
    pathWeight 0 (fun _ => []) (values p y) μ ν d p (Function.curry a) (finalWord p y) =
      ∏ j : Fin p.length, columnEntry p y μ ν d a j := by
  rw [path_product]
  apply Finset.prod_congr rfl; intro j _
  have h : incoming j (values p y) = correctedLabel (ofPhysical (p.get j)) j (values p y) (prior p j) := ok j
  unfold clockColumn support
  rw [ite_eq_left h,one_mul]; rfl



/-- Fubini over all source Choi output halves turns the spatial product
of independent routed columns into the chronological product of the
source-clock kernels. The link Bell normalization is retained exactly. -/
theorem path_spatial_product (y : Bits (Physical n p.length)) (ok : ∀ j, labelsAgree p y j)
    (μ ν d : ℕ → Word n)
    (hm : ∀ (j : Fin p.length) q, μ j q = μAt p y (j,q))
    (hn : ∀ (j : Fin p.length) q, ν j q = νAt p y (j,q))
    (hd : ∀ (j : Fin p.length) q, d j q = auxBit p y j q) (a : Link p → Bool) :
    pathWeight 0 (fun _ => []) (values p y) μ ν d p (Function.curry a) (finalWord p y) =
      (scale^Fintype.card (Link p) * chi a (νAt p y)) *
        ∑ ℓ : Link p → Bool, choiFactors p y a ℓ * ∏ i, routingWeight p y a ℓ i := by
  rw [supported_path p y ok]
  let block (j : Fin p.length) (v : Word n) :=
    (∏ q, routingWeight p y a (fun i => v i.2) (j,q)) *
      choiState [p.get j] (Sum.elim (fun q => xor (μAt p y (j,q)) (a (j,q))) v)
  have each (j : Fin p.length) : columnEntry p y μ ν d a j =
      (scale^n * character (fun q => a (j,q)) (fun q => νAt p y (j,q))) * ∑ v, block j v := by
    rw [Finset.mul_sum]; unfold columnEntry
    apply Finset.sum_congr rfl; intro v _
    simp only [block,routingWeight,hd,hm,show ν j = (fun q => νAt p y (j,q)) from funext (hn j),Bool.xor_comm]
    ring
  simp only [each,Finset.prod_mul_distrib]
  have scal : (∏ _ : Fin p.length, scale^n) = scale^Fintype.card (Link p) := by
    simp [Link,←pow_mul,Nat.mul_comm]
  rw [scal,show (∏ j, character (fun q => a (j,q)) (fun q => νAt p y (j,q))) = chi a (νAt p y) by
    rw [chi,Fintype.prod_prod_type]; rfl,Fintype.prod_sum]
  apply congrArg ((scale ^ Fintype.card (Link p) * chi a (νAt p y)) * ·)
  rw [← (Equiv.curry (Fin p.length) (Fin n) Bool).sum_comp]
  apply Finset.sum_congr rfl; intro ℓ _
  simp only [block,Finset.prod_mul_distrib,choiFactors,Fintype.prod_prod_type,Equiv.curry_apply]
  rw [mul_comm]
  congr 1

end DepthReduction.Seed.Native.Spatial

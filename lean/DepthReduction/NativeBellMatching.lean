module

public import DepthReduction.NativePauli
public import DepthReduction.GraphPhase
public import DepthReduction.PairingSemantics

/-! # Native graph-basis Bell measurement

The odd endpoint receives the input basis change. The graph phase is CZ
on the selected edges, followed by Hadamards on both endpoints. Output
coordinates on the odd and even endpoints give μ and ν respectively.
-/

@[expose] public section
namespace DepthReduction.Circuit.NativeBellMatching
open NativeBank Slots NativePauli

abbrev Endpoints (k : ℕ) := Fin k ⊕ Fin k

def allH (k : ℕ) := gates (n := k) .H (fun _ => true)

noncomputable def program (k : ℕ) : Program (Endpoints k ⊕ Fin k) :=
  parallel (parallel ([] : Program (Fin k)) [allH k]) [] ++
    GraphPhase.compile Sum.inl Sum.inr ++
    parallel (parallel [allH k] [allH k]) []

private theorem allH_product (f : Fin k → Bool → ℂ) :
    run [allH k] (product f) = product (fun j => H (f j)) := by
  simp only [run_singleton,allH,layer_product,ite_true,Kind.single]

private theorem sign_factor (a : Fin k → Bool) (f : Fin k → Bool → ℂ) :
    (fun x => GraphPhase.phase Sum.inl Sum.inr x * tensor (basis a) (product f) x) =
      tensor (basis a) (product (fun i v => phase (a i && v) * f i v)) := by
  funext x
  by_cases h : x ∘ Sum.inl = a
  · have ha (i) : x (.inl i) = a i := congrFun h i
    simp only [tensor,basis,h,ite_true,one_mul,product,GraphPhase.phase,Finset.prod_mul_distrib]
    simp only [Function.comp_apply,ha,Bool.and_comm]
  · simp [tensor,basis,h]

private theorem one (a b μ ν : Bool) :
    H (localBasis a) ν * H (fun v => phase (a && v) * H (localBasis b) v) μ =
      Teleportation.bra μ ν a b := by
  cases a <;> cases b <;> cases μ <;> cases ν <;>
    norm_num [H,localBasis,phase,Teleportation.bra,← mul_assoc,scale_sq] <;> ring

noncomputable def kernel (x y : Endpoints k → Bool) :=
  ∏ i, Teleportation.bra (y (.inr i)) (y (.inl i)) (x (.inl i)) (x (.inr i))

/-- Exact physical matrix column of all disjoint Bell bras. A matched pair
uses the odd raw bit for μ, and the even raw bit for ν. -/
theorem basis_action (x : Endpoints k → Bool) :
    run (program k) (cleanInput (basis x)) = cleanInput (kernel x) := by
  let a := x ∘ Sum.inl
  let b := x ∘ Sum.inr
  have split : basis x = tensor (basis a) (basis b) := by
    rw [← tensor_basis]; congr 1; funext j; cases j <;> rfl
  rw [program,run_append,run_append,logical_action,split,parallel_run,run_nil,basis_product b,
    allH_product,GraphPhase.exact_action,sign_factor,logical_action,parallel_run,basis_product a,
    allH_product,allH_product]
  apply congrArg cleanInput
  funext y
  simp only [tensor,product,kernel,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => one _ _ _ _

theorem exact_action (ψ : Ket (Endpoints k)) :
    run (program k) (cleanInput ψ) = cleanInput (fun y => ∑ x, kernel x y * ψ x) := by
  classical
  have expand : cleanInput (A := Fin k) ψ = ∑ x, ψ x • cleanInput (basis x) := by
    funext v
    by_cases h : ∀ a, v (.inr a) = false <;>
      simp [cleanInput,h,basis,Finset.sum_apply,mul_ite]
  rw [← linearRun_apply,expand,map_sum]
  simp only [map_smul,linearRun_apply,basis_action]
  funext v
  by_cases h : ∀ a, v (.inr a) = false <;>
    simp [Finset.sum_apply,cleanInput,h,mul_comm]

theorem depth_program (k : ℕ) : depth (program k) = 7 := rfl

def pairIndex (k : ℕ) : Endpoints k ≃ Fin k × Bool where
  toFun := Sum.elim (fun i => (i,false)) (fun i => (i,true))
  invFun p := if p.2 then .inr p.1 else .inl p.1
  left_inv j := by cases j <;> rfl
  right_inv p := by rcases p with ⟨i,b⟩; cases b <;> rfl

variable {R : Type} [DecidableEq R] [Fintype R]

def names (π : BellMatching.Matching (Fin k) R) := (pairIndex k).trans π

noncomputable def matched (π : BellMatching.Matching (Fin k) R) : Program (R ⊕ Fin k) :=
  (program k).map (Layer.rename (Equiv.sumCongr (names π) (Equiv.refl _)).toEmbedding)

private theorem clean_rename {I J A : Type} [Fintype A] (e : I ≃ J) (φ : Ket I) :
    relabel (Equiv.sumCongr e (Equiv.refl A)) (cleanInput φ) = cleanInput (relabel e φ) := by
  funext v; rfl

/-- A selected matching on an arbitrary endpoint alphabet. The physical CZ
graph changes with π. The odd-side input Hadamards and the final H on every
wire are identical for permutations of either side of a fixed bipartition. -/
theorem matched_action (π : BellMatching.Matching (Fin k) R) (ψ : Ket R) :
    run (matched π) (cleanInput ψ) = cleanInput (fun y => ∑ x,
      BellMatching.amplitude π (fun i => y (π (i,true))) (fun i => y (π (i,false))) x * ψ x) := by
  let e := names π
  let w := Equiv.arrowCongr e (Equiv.refl Bool)
  let f : Ket (Endpoints k) := relabel e.symm ψ
  have back : relabel e f = ψ := by
    funext x; apply congrArg ψ; funext j; simp [Function.comp_def]
  conv_lhs => arg 2; rw [← back,← clean_rename]
  rw [matched,rename_run,exact_action,clean_rename]
  apply congrArg cleanInput
  funext y
  let g (x : R → Bool) := BellMatching.amplitude π (fun i => y (π (i,true)))
      (fun i => y (π (i,false))) x * ψ x
  change (∑ x, kernel x (y ∘ e) * ψ (x ∘ e.symm)) = ∑ x, g x
  rw [← w.sum_comp g]
  apply Finset.sum_congr rfl; intro x _
  change _ = (∏ i, Teleportation.bra _ _ (x (e.symm (π (i,false)))) (x (e.symm (π (i,true))))) * _
  have even (i : Fin k) : e.symm (π (i,false)) = .inl i := e.symm_apply_eq.mpr rfl
  have odd (i : Fin k) : e.symm (π (i,true)) = .inr i := e.symm_apply_eq.mpr rfl
  simp only [even,odd]
  rfl

/-- A reference may index arbitrary entangled amplitude slices. This is
the product Bell bra, including its normalization and vanishing entries,
on every such slice. -/
theorem with_reference (π : BellMatching.Matching (Fin k) R) (Φ : S → Ket R)
    (s : S) (y : R → Bool) :
    run (matched π) (cleanInput (Φ s)) (Sum.elim y fun _ => false) =
      ∑ x, BellMatching.amplitude π (fun i => y (π (i,true))) (fun i => y (π (i,false))) x * Φ s x := by
  rw [matched_action]
  simp [cleanInput]

omit [Fintype R] in
theorem matched_depth (π : BellMatching.Matching (Fin k) R) : depth (matched π) = 7 := by
  simp only [matched,depth,List.length_map]; rfl

/-- The native graph-basis column contracted in the pairing proof for a
one-hot occupation q. The supplied edge list fixes the even and odd rail
of each physical pair and may be either the default or conjugate matching. -/
theorem one_hot {n : ℕ} (es : List (ℕ × ℕ)) (μ ν : ℕ × ℕ → Bool) (q : ZMod n) :
    let x : Endpoints es.length → Bool := Sum.elim
      (fun i => decide (((es.get i).1 : ZMod n) = q)) (fun i => decide (((es.get i).2 : ZMod n) = q))
    let y : Endpoints es.length → Bool := Sum.elim (ν ∘ es.get) (μ ∘ es.get)
    run (program es.length) (cleanInput (basis x)) (Sum.elim y fun _ => false) =
      SiteCompiler.matchingBra es μ ν q := by
  intro x y
  rw [basis_action]
  simp [cleanInput]
  let f (p : ℕ × ℕ) := Teleportation.bra (μ p) (ν p) (decide ((p.1 : ZMod n) = q)) (decide ((p.2 : ZMod n) = q))
  change (∏ i : Fin es.length, f (es.get i)) = (es.map f).prod
  rw [← List.prod_ofFn,List.ofFn_eq_map]
  exact congrArg List.prod (by simpa only [List.map_map,Function.comp_def] using congrArg (List.map f) (List.map_get_finRange es))

def before (k : ℕ) : Program (Endpoints k) := parallel ([] : Program (Fin k)) [allH k]

def after (k : ℕ) : Program (Endpoints k) := parallel [allH k] [allH k]

noncomputable def phaseFor (σ : Equiv.Perm (Fin k)) : Ket (Endpoints k) :=
  GraphPhase.phase Sum.inl (fun i => Sum.inr (σ i))

noncomputable def permKernel (σ : Equiv.Perm (Fin k)) (x y : Endpoints k → Bool) :=
  ∏ i, Teleportation.bra (y (.inr (σ i))) (y (.inl i)) (x (.inl i)) (x (.inr (σ i)))

private theorem perm_factor (σ : Equiv.Perm (Fin k)) (a : Fin k → Bool) (f : Fin k → Bool → ℂ) :
    (fun x => phaseFor σ x * tensor (basis a) (product f) x) =
      tensor (basis a) (product (fun j v => phase (a (σ.symm j) && v) * f j v)) := by
  funext x
  by_cases h : x ∘ Sum.inl = a
  · have ha (i) : x (.inl i) = a i := congrFun h i
    simp only [tensor,basis,h,ite_true,one_mul,product,phaseFor,GraphPhase.phase,Finset.prod_mul_distrib,ha]
    congr 1
    simpa [Bool.and_comm] using Equiv.prod_comp σ (fun i => phase (a (σ.symm i) && x (.inr i)))
  · simp [tensor,basis,h]

private theorem permuted_basis (σ : Equiv.Perm (Fin k)) (x : Endpoints k → Bool) :
    run (after k) (fun v => phaseFor σ v * run (before k) (basis x) v) = permKernel σ x := by
  let a := x ∘ Sum.inl
  let b := x ∘ Sum.inr
  have split : basis x = tensor (basis a) (basis b) := by
    rw [← tensor_basis]; congr 1; funext j; cases j <;> rfl
  rw [before,after,split,parallel_run,run_nil,basis_product b,allH_product,
    perm_factor,parallel_run,basis_product a,allH_product,allH_product]
  funext y
  let factors (j : Fin k) := H (fun v => phase (a (σ.symm j) && v) * H (localBasis (b j)) v) (y (.inr j))
  change (∏ i, H (localBasis (a i)) (y (.inl i))) * (∏ j, factors j) = _
  rw [← Equiv.prod_comp σ factors,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simpa only [factors,Equiv.symm_apply_apply,a,b,Function.comp_apply] using one (a i) (b (σ i)) (y (.inr (σ i))) (y (.inl i))

private noncomputable def diagonal (m : Ket W) : Ket W →ₗ[ℂ] Ket W where
  toFun ψ y := m y * ψ y
  map_add' φ ψ := by funext y; exact mul_add ..
  map_smul' z ψ := by funext y; exact mul_left_comm ..

/-- The boundary Hadamards on each side are independent of the permutation.
Replacing only the intervening CZ phase selects the corresponding product bra. -/
theorem permuted_exact (σ : Equiv.Perm (Fin k)) (ψ : Ket (Endpoints k)) :
    run (after k) (fun v => phaseFor σ v * run (before k) ψ v) =
      (fun y => ∑ x, permKernel σ x y * ψ x) := by
  classical
  let f := (linearRun (after k)).comp ((diagonal (phaseFor σ)).comp (linearRun (before k)))
  have act (φ) : f φ = run (after k) (fun v => phaseFor σ v * run (before k) φ v) := by
    simp only [f,LinearMap.comp_apply,linearRun_apply]; rfl
  have split : ψ = ∑ x, ψ x • basis x := by funext y; simp [basis,Finset.sum_apply,mul_ite]
  rw [← act]
  conv_lhs => rw [split,map_sum]
  funext y
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl; intro x _
  rw [map_smul,act,permuted_basis]
  exact mul_comm ..

section GeneratedMatching

/-- Modular reflection j ↦ c−j, in the natural representatives used by
the physical site compiler. -/
def reflect (m c : ℕ) (j : Fin (2*m)) : Fin (2*m) :=
  ⟨(2*m+c-j.val)%(2*m),Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

private theorem twice (m c : ℕ) (j : Fin (2*m)) : reflect m c (reflect m c j) = j := by
  have sum (x : Fin (2*m)) : (reflect m c x).val + x.val ≡ (2*m+c) [MOD 2*m] := by
    have h := (Nat.mod_modEq (2*m+c-x.val) (2*m)).add_right x.val
    simpa only [reflect,Nat.sub_add_cancel (show x.val ≤ 2*m+c by omega)] using h
  have h := (sum (reflect m c j)).trans (sum j).symm
  rw [Nat.add_comm (reflect m c j).val j.val] at h
  exact Fin.ext ((Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) h).eq_of_lt_of_lt (Fin.isLt _) j.isLt)

private theorem reflect_mod_two (c : ℕ) (j : Fin (2*m)) :
    (reflect m c j).val % 2 = (c+j.val)%2 := by
  change ((2*m+c-j.val)%(2*m))%2 = _
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m)]
  omega

def partner (m : ℕ) (odd flip : Bool) (j : Fin (2*m)) : Fin (2*m) :=
  let c := if odd then 0 else 2
  if flip then reflect m c (reflect m 1 (reflect m c j)) else reflect m 1 j

private theorem partner_twice (odd flip : Bool) (j : Fin (2*m)) :
    partner m odd flip (partner m odd flip j) = j := by
  cases flip <;> simp [partner,twice]

private theorem partner_parity (odd flip : Bool) (j : Fin (2*m)) :
    (partner m odd flip j).val%2 = 1-j.val%2 := by
  let c := if odd then 0 else 2
  have h₁ := reflect_mod_two c j
  have h₂ := reflect_mod_two 1 (reflect m c j)
  have h₃ := reflect_mod_two c (reflect m 1 (reflect m c j))
  have h₄ := reflect_mod_two 1 j
  have even : c = 0 ∨ c = 2 := by cases odd <;> simp [c]
  cases flip with
  | false => change (reflect m 1 j).val%2 = _; omega
  | true => change (reflect m c (reflect m 1 (reflect m c j))).val%2 = _; omega

def evenWire (i : Fin m) : Fin (2*m) := ⟨2*i.val,by omega⟩

/-- The emitted B or ABA matching partitions the actual physical register
into disjoint pairs. Every odd endpoint is hit exactly once. -/
def siteMatching (m : ℕ) (odd flip : Bool) : BellMatching.Matching (Fin m) (Fin (2*m)) where
  toFun p := if p.2 then partner m odd flip (evenWire p.1) else evenWire p.1
  invFun j := if j.val%2 = 0 then (⟨j.val/2,by omega⟩,false) else
    (⟨(partner m odd flip j).val/2,by have := (partner m odd flip j).isLt; omega⟩,true)
  left_inv := by
    rintro ⟨i,b⟩
    cases b
    · simp [evenWire]
    · have par : (partner m odd flip (evenWire i)).val%2 ≠ 0 := by simp [partner_parity,evenWire]
      simp only [ite_true,ite_eq_right par,partner_twice]; simp [evenWire]
  right_inv := by
    intro j
    dsimp only
    split
    · rename_i h
      apply Fin.ext; change 2*(j.val/2) = _; omega
    · rename_i h
      have h' := partner_parity odd flip j
      have recover : evenWire (m := m) ⟨(partner m odd flip j).val/2,by have := (partner m odd flip j).isLt; omega⟩ =
          partner m odd flip j := by
        apply Fin.ext; change 2*((partner m odd flip j).val/2) = _; omega
      change partner m odd flip _ = j
      rw [recover,partner_twice]

theorem generated_pairs (m : ℕ) (odd flip : Bool) :
    (List.finRange m).map (fun i =>
      (((siteMatching m odd flip) (i,false)).val,((siteMatching m odd flip) (i,true)).val)) =
      SiteCompiler.matching (2*m) odd flip := by
  rw [SiteCompiler.matching]
  simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_map,List.getElem_finRange,List.getElem_range]
    cases flip <;> rfl

end GeneratedMatching
end DepthReduction.Circuit.NativeBellMatching

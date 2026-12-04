module

public import DepthReduction.ExtractionClifford

/-! # The native extraction branch on every input amplitude

The mixed coordinate basis spans the old logical register. This removes
the joint-eigenvector premise in the local branch formula. Each branch
contributes the same original sign and updates the ordered frame word.
-/

@[expose] public section

namespace DepthReduction.Circuit.ExtractionClifford

variable {A R : Type*} [DecidableEq A]

private def axisLinear (u : Axis A R) (r : R → Bool) : Ket A →ₗ[ℂ] Ket A where
  toFun := u.action r
  map_add' _ _ := by funext y; cases h : u.x <;> simp [Axis.action,h,mul_add]
  map_smul' _ _ := by funext y; cases h : u.x <;> simp [Axis.action,h,mul_left_comm]

def wordLinear (us : List (Axis A R)) (r : R → Bool) : Ket A →ₗ[ℂ] Ket A where
  toFun := word us r
  map_add' ψ φ := by
    induction us generalizing ψ φ with
    | nil => rfl
    | cons u us ih =>
      change word us r ((axisLinear u r) (ψ+φ)) = _
      rw [map_add,ih]; rfl
  map_smul' := word_scale us r

def sliceLinear (r : R → Bool) : Ket (A ⊕ R) →ₗ[ℂ] Ket A where
  toFun φ := slice φ r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def tensorLinear (v : Ket R) : Ket A →ₗ[ℂ] Ket (A ⊕ R) where
  toFun ψ := tensor ψ v
  map_add' _ _ := by funext y; simp [tensor,add_mul]
  map_smul' _ _ := by funext y; simp [tensor,mul_assoc]

def phaseLinear {T : Type*} (d : (T → Bool) → ℂ) : Ket T →ₗ[ℂ] Ket T where
  toFun ψ := fun y => d y * ψ y
  map_add' _ _ := by funext y; simp [mul_add]
  map_smul' _ _ := by funext y; simp [mul_left_comm]

noncomputable def readLinear (g : (Fin k → Bool) → Bool) : Ket (A ⊕ Fin k) →ₗ[ℂ] Ket (A ⊕ Fin k) :=
  (linearRun (parallel ([] : Program A) [NativePauli.gates .H (fun _ => true)])).comp
    (phaseLinear (fun x => Slots.phase (g (x ∘ Sum.inr))))

/-- One linear branch on data: initialize fresh probes, extract, insert
the sign, read in X and take the requested transcript slice. -/
noncomputable def probeBranch (q : Fin k → A) (x m : Fin k → Bool) (g : (Fin k → Bool) → Bool) :
    Ket A →ₗ[ℂ] Ket A :=
  (sliceLinear m).comp ((readLinear g).comp ((linearRun (site q x)).comp
    (tensorLinear (NativeBank.basis (fun _ : Fin k => false)))))

theorem probeBranch_apply (q : Fin k → A) (x m : Fin k → Bool) (g : (Fin k → Bool) → Bool) (φ : Ket A) :
    probeBranch q x m g φ = slice (signedRead g (run (site q x)
      (tensor φ (NativeBank.basis (fun _ : Fin k => false))))) m := by
  change slice (readLinear g (linearRun (site q x) (tensor φ (NativeBank.basis (fun _ : Fin k => false))))) m = _
  rw [linearRun_apply,readLinear,LinearMap.comp_apply,linearRun_apply]
  rfl

/-- Conjugate the diagonal sign by the old logical Hadamard mask. -/
noncomputable def bankSign (basis : Fin n → Bool) (q : Fin k → Fin n) (g : (Fin k → Bool) → Bool) :
    Ket (Fin n) →ₗ[ℂ] Ket (Fin n) :=
  let H := linearRun [NativePauli.gates .H basis]
  H.comp ((phaseLinear (fun y => Slots.phase (g (y ∘ q)))).comp H)

private theorem h_basis (b y : Fin n → Bool) :
    linearRun [NativePauli.gates .H b] (NativeBank.basis y) = eigenstate b y := by
  rw [linearRun_apply,run_singleton,NativePauli.basis_product,NativePauli.layer_product]
  rfl

private theorem h_eigen (b y : Fin n → Bool) :
    linearRun [NativePauli.gates .H b] (eigenstate b y) = NativeBank.basis y := by
  rw [linearRun_apply,eigenstate,run_singleton,NativePauli.layer_product,NativePauli.basis_product]
  apply congrArg NativePauli.product
  funext i
  cases b i <;> simp [NativePauli.Kind.single,Slots.H_twice]

theorem bankSign_eigen (b y : Fin n → Bool) (q : Fin k → Fin n) (g : (Fin k → Bool) → Bool) :
    bankSign b q g (eigenstate b y) = Slots.phase (g (y ∘ q)) • eigenstate b y := by
  simp only [bankSign,LinearMap.comp_apply,h_eigen]
  have diagonal : phaseLinear (fun x => Slots.phase (g (x ∘ q))) (NativeBank.basis y) =
      Slots.phase (g (y ∘ q)) • NativeBank.basis y := by
    funext x; by_cases h : x=y <;> simp [phaseLinear,NativeBank.basis,h]
  rw [diagonal,map_smul,h_basis]

/-- For every old input, the branch of the native ordered extraction and
X readout is the original mixed-basis sign followed by the incoming frame
and the newly recorded Paulis, with normalization 2^(-k/2). The inserted
sign may be implemented by either sign-resource construction. -/
theorem branch_operator (b : Fin n → Bool) (q : Fin k → Fin n) (m : Fin k → Bool)
    (us : List (Axis (Fin n) R)) (r : R → Bool) (g : (Fin k → Bool) → Bool) (ψ : Ket (Fin n)) :
    let x := b ∘ q
    let d := fun i => offset (q i) (x i) us r
    slice (signedRead (fun z => g (fun i => xor (z i) (d i)))
      (run (site q x) (tensor (word us r ψ) (NativeBank.basis (fun _ : Fin k => false))))) m =
      Slots.scale^k • word (siteAxes q x (List.finRange k)) m (word us r (bankSign b q g ψ)) := by
  let x := b ∘ q
  let d := fun i => offset (q i) (x i) us r
  let g' := fun z : Fin k → Bool => g (fun i => xor (z i) (d i))
  let u := siteAxes q x (List.finRange k)
  let left := (sliceLinear m).comp ((readLinear (A := Fin n) g').comp
    ((linearRun (site q x)).comp ((tensorLinear (NativeBank.basis (fun _ : Fin k => false))).comp
      (wordLinear us r))))
  let right := Slots.scale^k • (wordLinear u m).comp ((wordLinear us r).comp (bankSign b q g))
  have left_apply (φ : Ket (Fin n)) : left φ = slice (signedRead g'
      (run (site q x) (tensor (word us r φ) (NativeBank.basis (fun _ : Fin k => false))))) m := by
    change slice (readLinear g' (linearRun (site q x) (tensor (word us r φ) (NativeBank.basis (fun _ : Fin k => false))))) m = _
    rw [linearRun_apply,readLinear,LinearMap.comp_apply,linearRun_apply]
    rfl
  have right_apply (φ : Ket (Fin n)) :
      right φ = Slots.scale^k • word u m (word us r (bankSign b q g φ)) := rfl
  have basisEq (y : Fin n → Bool) : left (eigenstate b y) = right (eigenstate b y) := by
    let e := y ∘ q
    let χ := eigenstate b y
    have eig (i) : observable (q i) (x i) χ = Slots.phase (e i) • χ := eigenstate_axis b y (q i)
    have eigF (i) : observable (q i) (x i) (word us r χ) = Slots.phase (xor (d i) (e i)) • word us r χ := by
      rw [commute_word,eig,word_scale,smul_smul]
      change (Slots.phase (d i) * Slots.phase (e i)) • _ = Slots.phase (xor (d i) (e i)) • _
      congr 1; cases d i <;> cases e i <;> norm_num [Slots.phase]
    have lhs := site_branch q x e m χ eig us r g
    change left χ = right χ
    rw [left_apply,right_apply,lhs,show bankSign b q g χ = _ from bankSign_eigen b y q g,word_scale]
    change _ = Slots.scale^k • word (siteAxes q x (List.finRange k)) m (Slots.phase (g e) • word us r χ)
    rw [site_word q x (fun i => xor (d i) (e i)) m (word us r χ) eigF,←List.ofFn_eq_map,List.prod_ofFn,smul_smul]
    congr 1; ring
  obtain ⟨c,span⟩ := eigenstate_span b ψ
  have eq : left ψ = right ψ := by
    rw [span,map_sum,map_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [map_smul,map_smul,basisEq])
  rw [left_apply,right_apply] at eq
  exact eq

end DepthReduction.Circuit.ExtractionClifford

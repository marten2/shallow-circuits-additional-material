module

public import DepthReduction.NativeBank

/-! # Executing a finite family of circuits on disjoint physical registers

Each member can have its own wire type and depth. The unused part of the
shared register is available for a spectator in an arbitrary state.
-/

@[expose] public section

namespace DepthReduction.Circuit.FamilyPreparation
open NativeBank
variable {I : Type} (W : I → Type)

def Bundle : List I → Type
  | [] => Empty
  | i :: is => W i ⊕ Bundle is

instance bundleEq [∀ i, DecidableEq (W i)] : (is : List I) → DecidableEq (Bundle W is)
  | [] => inferInstanceAs (DecidableEq Empty)
  | i :: is => letI := bundleEq is; inferInstanceAs (DecidableEq (W i ⊕ Bundle W is))

/-- Project a chosen occurrence in the enumeration down to its family index. -/
def index : (is : List I) → Bundle W is → (i : I) × W i
  | [], x => nomatch x
  | i :: _, .inl w => ⟨i,w⟩
  | _ :: is, .inr w => index is w

theorem index_mem : ∀ (is : List I) (q : Bundle W is), (index W is q).1 ∈ is
  | [],x => nomatch x
  | _ :: _, .inl _ => List.mem_cons_self ..
  | _ :: _, .inr _ => List.mem_cons_of_mem _ (index_mem ..)

theorem index_injective {is : List I} (h : is.Nodup) : Function.Injective (index W is) := by
  induction is with
  | nil => intro x; exact nomatch x
  | cons i is ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp h
    rintro (x|x) (y|y) eq
    · exact congrArg Sum.inl (sigma_mk_injective eq)
    · have same : i = (index W is y).1 := congrArg Sigma.fst eq
      exact (fresh (same ▸ index_mem W is y)).elim
    · have same : i = (index W is x).1 := (congrArg Sigma.fst eq).symm
      exact (fresh (same ▸ index_mem W is x)).elim
    · exact congrArg Sum.inr (ih nd eq)

variable [∀ i, DecidableEq (W i)]

noncomputable def runTogether (p : (i : I) → Program (W i)) : (is : List I) → Program (Bundle W is)
  | [] => []
  | i :: is => parallel (p i) (runTogether p is)

def product (ψ : (i : I) → Ket (W i)) : (is : List I) → Ket (Bundle W is)
  | [] => fun _ => 1
  | i :: is => tensor (ψ i) (product ψ is)

theorem runTogether_exact (p : (i : I) → Program (W i)) (ψ : (i : I) → Ket (W i)) (is : List I) :
    run (runTogether W p is) (product W ψ is) = product W (fun i => run (p i) (ψ i)) is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change run (parallel (p i) (runTogether W p is)) (tensor (ψ i) (product W ψ is)) = _
    rw [parallel_run,ih]; rfl

theorem runTogether_depth (p : (i : I) → Program (W i)) (is : List I) (d : ℕ)
    (h : ∀ i ∈ is, depth (p i) ≤ d) : depth (runTogether W p is) ≤ d := by
  induction is with
  | nil => exact Nat.zero_le _
  | cons i is ih =>
    change depth (parallel (p i) (runTogether W p is)) ≤ _
    rw [parallel_depth]
    exact max_le (h i (by simp)) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

variable {B : Type} (place : ((i : I) × W i) ↪ B) (is : List I) (nd : is.Nodup)

def embedding : Bundle W is ↪ B := ⟨place ∘ index W is,place.injective.comp (index_injective W nd)⟩

abbrev Unused := {w : B // w ∉ Set.range (embedding W place is nd)}

noncomputable def layout : Bundle W is ⊕ Unused W place is nd ≃ B := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective _ (embedding W place is nd).injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range (embedding W place is nd)))

variable [DecidableEq B]

noncomputable def program (p : (i : I) → Program (W i)) : Program B := by
  classical
  exact (parallel (runTogether W p is) ([] : Program (Unused W place is nd))).map (Layer.rename (layout W place is nd).toEmbedding)

theorem program_exact (p : (i : I) → Program (W i)) (ψ : (i : I) → Ket (W i))
    (φ : Ket (Unused W place is nd)) :
    run (program W place is nd p) (relabel (layout W place is nd) (tensor (product W ψ is) φ)) =
      relabel (layout W place is nd) (tensor (product W (fun i => run (p i) (ψ i)) is) φ) := by
  classical
  rw [program,rename_run,parallel_run,runTogether_exact,run_nil]

theorem program_depth (p : (i : I) → Program (W i)) (d : ℕ) (h : ∀ i ∈ is, depth (p i) ≤ d) :
    depth (program W place is nd p) ≤ d := by
  classical
  unfold program
  change (List.map _ _).length ≤ _
  rw [List.length_map]
  change depth (parallel _ _) ≤ _
  rw [parallel_depth]
  exact max_le (runTogether_depth W p is d h) (Nat.zero_le _)

variable (bits : ((i : I) × W i) → Bool)

omit [∀ i, DecidableEq (W i)] in
theorem product_basis (js : List I) :
    product W (fun i => basis fun j => bits ⟨i,j⟩) js = basis (bits ∘ index W js) := by
  induction js with
  | nil =>
    funext v
    have eq : v = bits ∘ index W [] := funext fun i => nomatch i
    simp [product,basis,eq]
  | cons i js ih =>
    rw [product,ih,← tensor_basis]
    congr 1
    funext x; cases x <;> rfl

omit [DecidableEq B] in
private theorem relabel_basis_of_word {C : Type} (e : C ≃ B) (x : B → Bool) :
    relabel e (basis (x ∘ e)) = basis x := by
  funext y
  have eq : y ∘ e = x ∘ e ↔ y = x := ⟨fun t => funext fun b => by simpa using congrFun t (e.symm b),fun h => h ▸ rfl⟩
  classical
  change (if y ∘ e = x ∘ e then (1 : ℂ) else 0) = if y = x then 1 else 0
  by_cases h : y = x <;> simp only [eq,h,ite_true,ite_false]

/-- All matrix columns on the shared physical register. The unused wires keep
their basis values, even when the input is subsequently extended by linearity. -/
theorem program_basis (p : (i : I) → Program (W i)) (x : B → Bool) :
    run (program W place is nd p) (basis x) =
      relabel (layout W place is nd) (tensor (product W
        (fun i => run (p i) (basis fun w => x (place ⟨i,w⟩))) is)
        (basis (fun q : Unused W place is nd => x q.val))) := by
  have input : relabel (layout W place is nd) (tensor (product W
      (fun i => basis fun w => x (place ⟨i,w⟩)) is)
      (basis (fun q : Unused W place is nd => x q.val))) = basis x := by
    rw [product_basis W (fun z => x (place z)),← tensor_basis]
    convert relabel_basis_of_word (layout W place is nd) x using 3
    funext q; cases q <;> rfl
  rw [← input,program_exact]

omit bits in
/-- Member programs that undo their partners on the placed basis inputs undo
the whole family, leaving every unused wire as it was. -/
theorem program_undo (p q : (i : I) → Program (W i)) (x : B → Bool)
    (h : ∀ i, run (q i) (run (p i) (basis fun w => x (place ⟨i,w⟩))) = basis fun w => x (place ⟨i,w⟩)) :
    run (program W place is nd q) (run (program W place is nd p) (basis x)) = basis x := by
  rw [program_basis,program_exact,funext h,product_basis W (fun z => x (place z)),← tensor_basis]
  convert relabel_basis_of_word (layout W place is nd) x using 3
  funext q; cases q <;> rfl

end DepthReduction.Circuit.FamilyPreparation

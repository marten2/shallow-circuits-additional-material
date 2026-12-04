module

public import DepthReduction.Reversible
public import DepthReduction.SignedCube
public import DepthReduction.CircuitInverse
public import DepthReduction.Spectator

/-! # Reversibly loading a signed resource into its physical basis states

At fixed site arity the binary seed and the one-hot resource occupy bounded
registers. A Boolean truth table implements the injection into the physical
encoding, including erasure of its input. The bounds depend only on the two
register sizes.
-/

@[expose] public section

namespace DepthReduction.Circuit.ResourceEncoding
open Bank CoherentWrite NativeBank

variable {A B : Type} [DecidableEq A] [Fintype A] [DecidableEq B] [Fintype B]

noncomputable def listing (x : Bits A) := (controls (B := A)).map x

omit [DecidableEq A] in
private theorem listing_inj : Function.Injective (listing (A := A)) := by
  intro x y h
  apply funext
  intro a
  exact List.map_inj_left.mp h a (by simp [controls])

noncomputable def rows (f : Bits A → Bits B) (j : B) : Poly A :=
  table controls (fun bs => f (Function.invFun listing bs) j)

omit [DecidableEq A] [DecidableEq B] [Fintype B] in
theorem rows_correct (f : Bits A → Bits B) (x : Bits A) : values (rows f) x = f x := by
  funext i
  rw [values,rows,eval_table]
  change f (Function.invFun listing (listing x)) i = f x i
  rw [Function.leftInverse_invFun listing_inj]

omit [DecidableEq A] [DecidableEq B] [Fintype B] in
theorem rows_degree (f : Bits A → Bits B) (i : B) : degreeLE (rows f i) (Fintype.card A) := by
  simpa [rows,controls] using (degree_table (controls (B := A)) (fun bs => f (Function.invFun listing bs) i))

omit [DecidableEq A] [Fintype A] in
private theorem table_size (as : List A) (f : List Bool → Bool) : (table as f).length ≤ 3^as.length := by
  induction as generalizing f with
  | nil => cases h : f [] <;> simp [table,h]
  | cons a as ih =>
    have h := ih (fun bs => f (false::bs))
    have k := ih (fun bs => f (true::bs))
    simp only [table,select,List.length_append,length_mul,lit,List.length_cons,List.length_nil,
      zero_add,one_mul,pow_succ]
    omega

omit [DecidableEq A] [DecidableEq B] [Fintype B] in
theorem rows_length (f : Bits A → Bits B) (j : B) : (rows f j).length ≤ 3^Fintype.card A := by
  exact (table_size ..).trans_eq (by simp [controls])

def leftMove (f : Bits A → Bits B) (z : Bits (A ⊕ B)) : Bits (A ⊕ B) :=
  Sum.elim (z ∘ Sum.inl) fun b => xor (z (.inr b)) (f (z ∘ Sum.inl) b)

def rightMove (g : Bits B → Bits A) (z : Bits (A ⊕ B)) : Bits (A ⊕ B) :=
  Sum.elim (fun a => xor (z (.inl a)) (g (z ∘ Sum.inr) a)) (z ∘ Sum.inr)

def changeBasis (f : Bits A → Bits B) (g : Bits B → Bits A) : Bits (A ⊕ B) ≃ Bits (A ⊕ B) :=
  let l : Function.Involutive (leftMove f) := by intro z; funext i; cases i <;> simp [leftMove,Function.comp_def]
  let r : Function.Involutive (rightMove g) := by intro z; funext i; cases i <;> simp [rightMove,Function.comp_def]
  (l.toPerm _).trans (r.toPerm _)

variable (f : Bits A ↪ Bits B)
noncomputable def perm := changeBasis f (Function.invFun f)
abbrev inputWord (x : Bits A) : Bits (A ⊕ B) := Sum.elim x (fun _ => false)
abbrev outputWord (y : Bits B) : Bits (A ⊕ B) := Sum.elim (fun _ => false) y

omit [DecidableEq A] [Fintype A] [DecidableEq B] [Fintype B] in
private theorem loaded_by (f : Bits A → Bits B) (g : Bits B → Bits A)
    (hgf : Function.LeftInverse g f) (x : Bits A) : changeBasis f g (inputWord x) = outputWord (f x) := by
  have h : leftMove f (inputWord x) = Sum.elim x (f x) := by
    funext i; cases i <;> simp [leftMove,inputWord,Function.comp_def]
  change rightMove g (leftMove f (inputWord x)) = _
  rw [h]
  funext i; cases i <;> simp [rightMove,outputWord,Function.comp_def]
  exact congrFun (hgf x).symm _

omit [DecidableEq A] [Fintype A] [DecidableEq B] [Fintype B] in
theorem loaded (x : Bits A) : perm f (inputWord x) = outputWord (f x) :=
  loaded_by f (Function.invFun f) (Function.leftInverse_invFun f.injective) x

abbrev Work := Reversible.Work (rows (perm f)) (rows (perm f).symm)
noncomputable instance workEq : DecidableEq (Work f) := by unfold Work; infer_instance
noncomputable instance workFin : Fintype (Work f) := by unfold Work; infer_instance

noncomputable def compile : Program ((A ⊕ B) ⊕ Work f) :=
  Reversible.compile (rows (perm f)) (rows (perm f).symm)

theorem exact_action (φ : Ket (A ⊕ B)) :
    run (compile f) (cleanInput φ) = cleanInput (φ ∘ (perm f).symm) := by
  have h (e : Bits (A ⊕ B) ≃ Bits (A ⊕ B)) : values (rows e) = e := funext (rows_correct e)
  have fw := h (perm f)
  have bw := h (perm f).symm
  rw [compile,Reversible.exact_action _ _ (by rw [fw,bw]; exact (perm f).left_inv)
    (by rw [fw,bw]; exact (perm f).right_inv),bw]

theorem load_basis (x : Bits A) :
    run (compile f) (cleanInput (basis (inputWord (B := B) x))) =
      cleanInput (basis (outputWord (A := A) (f x))) := by
  rw [exact_action,← loaded]
  apply congrArg cleanInput
  funext z
  simp [basis,Equiv.symm_apply_eq]

omit [DecidableEq B] in
private theorem map_loaded_by (f : Bits A → Bits B) (g : Bits B → Bits A)
    (hgf : Function.LeftInverse g f) (ψ : Ket A) :
    (cleanInput (A := B) ψ ∘ (changeBasis f g).symm) =
      ∑ x : Bits A, ψ x • basis (outputWord (A := A) (f x)) := by
  have expand : cleanInput (A := B) ψ = ∑ x : Bits A, ψ x • basis (inputWord (B := B) x) := by
    classical
    funext z
    have eq (x : Bits A) : z = inputWord (B := B) x ↔ z ∘ Sum.inl = x ∧ ∀ j, z (.inr j) = false := by
      constructor
      · rintro rfl; exact ⟨rfl,fun _ => rfl⟩
      · rintro ⟨h₁,h₂⟩; funext i; cases i with
        | inl a => exact congrFun h₁ a
        | inr b => exact h₂ b
    by_cases h : ∀ j, z (.inr j) = false <;> simp [cleanInput,basis,Finset.sum_apply,eq,h,mul_ite]
  rw [expand]
  funext z
  simp only [Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl; intro x _
  rw [← loaded_by f g hgf]
  simp [basis,Equiv.symm_apply_eq]

omit [DecidableEq B] in
private theorem map_loaded (ψ : Ket A) :
    (cleanInput (A := B) ψ ∘ (perm f).symm) =
      ∑ x : Bits A, ψ x • basis (outputWord (A := A) (f x)) :=
  map_loaded_by f (Function.invFun f) (Function.leftInverse_invFun f.injective) ψ

/-- The output is a coherent sum over exactly the supported codewords, with
the source amplitudes intact and all binary seed and scratch wires zero. -/
theorem load_state (ψ : Ket A) :
    run (compile f) (cleanInput (cleanInput (A := B) ψ)) =
      cleanInput (∑ x : Bits A, ψ x • basis (outputWord (A := A) (f x))) := by
  rw [exact_action, map_loaded]

theorem resources :
    let m := Fintype.card A + Fintype.card B
    depth (compile f) ≤ 2*(74*(m+1)+14)+3 ∧
      Fintype.card ((A ⊕ B) ⊕ Work f) ≤ 2*m + 2*(m*3^m*(2*(m+1)+1)) := by
  let W := A ⊕ B
  let m := Fintype.card W
  have scratch (e : Bits W ≃ Bits W) :
      Fintype.card (Reversible.Scratch (rows e)) ≤ m*3^m*(2*(m+1)+1) := by
    have len (i : W) : (rows e i).length ≤ 3^m := by
      exact (table_size ..).trans_eq (by simp [controls,m])
    have h := (CoherentWrite.resources (rows e) m (rows_degree e)).2
    have count (xs : List W) : (xs.map fun i => (rows e i).length).sum ≤ xs.length*3^m := by
      induction xs with
      | nil => simp
      | cons i xs ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
        rw [Nat.add_comm (xs.length*_)]; exact Nat.add_le_add (len _) ih
    apply h.trans (Nat.mul_le_mul_right _ ?_)
    simpa [controls,m] using count controls
  rw [← Fintype.card_sum]
  constructor
  · exact Reversible.depth_bound _ _ m (rows_degree _) (rows_degree _)
  · change Fintype.card (W ⊕ (W ⊕ (Reversible.Scratch _ ⊕ Reversible.Scratch _))) ≤ _
    change Fintype.card (W ⊕ (W ⊕ (Reversible.Scratch _ ⊕ Reversible.Scratch _))) ≤ 2*m + 2*(m*3^m*(2*(m+1)+1))
    simp only [Fintype.card_sum]
    have h := scratch (perm f)
    have k := scratch (perm f).symm
    change m + (m + (_ + _)) ≤ 2*m + 2*(m*3^m*(2*(m+1)+1))
    omega

/-- Loading is two writes whose depth is logarithmic in the register size. -/
theorem depth_tree :
    let m := Fintype.card A + Fintype.card B
    depth (compile f) ≤ 2*(20 * (Nat.clog 2 (m+1) - 1) + 7)+3 := by
  rw [← Fintype.card_sum]
  exact Reversible.depth_tree _ _ _ (rows_degree _) (rows_degree _)

noncomputable def prepare (sign : A) : Program ((A ⊕ B) ⊕ Work f) :=
  parallel (parallel (SignedCube.program sign) ([] : Program B)) [] ++ compile f

theorem prepare_depth (sign : A) :
    depth (prepare f sign) = 3 + depth (compile f) := by
  unfold prepare
  rw [show ∀ (p q : Program ((A ⊕ B) ⊕ Work f)), depth (p++q) = depth p + depth q from fun _ _ => List.length_append]
  rw [parallel_depth,parallel_depth,SignedCube.depth_program]; rfl

theorem prepare_exact (sign : A) :
    run (prepare f sign) (cleanInput (cleanInput (A := B) (basis fun _ : A => false))) =
      cleanInput (∑ x : Bits A, (Slots.scale^Fintype.card A * Slots.phase (x sign)) •
        basis (outputWord (A := A) (f x))) := by
  rw [prepare,run_append,logical_action,logical_action,load_state]
  simp only [SignedCube.exact_action]

omit [DecidableEq A] [Fintype A] [DecidableEq B] [Fintype B] in
private theorem relabel_clean {I X Y : Type} [Fintype X] [Fintype Y] (g : X ≃ Y) (φ : Ket I) :
    relabel (Equiv.sumCongr (Equiv.refl I) g) (cleanInput φ) = cleanInput φ := by
  funext x
  have iff : (∀ a, x (Sum.inr (g a)) = false) ↔ (∀ b, x (Sum.inr b) = false) :=
    ⟨fun h b => by simpa using h (g.symm b),fun h a => h _⟩
  change (if ∀ a, x (Sum.inr (g a)) = false then φ (x ∘ Sum.inl) else 0) =
    if ∀ b, x (Sum.inr b) = false then φ (x ∘ Sum.inl) else 0
  simp only [iff]

/-- The two scratch registers of the loader in the opposite order. -/
def swapScratch : (A ⊕ B) ⊕ Reversible.Work (rows (perm f).symm) (rows (perm f)) ≃ (A ⊕ B) ⊕ Work f :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _))

/-- Unloading is the loader for the inverse permutation on the same wires. -/
noncomputable def uncompile : Program ((A ⊕ B) ⊕ Work f) :=
  (Reversible.compile (rows (perm f).symm) (rows (perm f))).map
    (Layer.rename (swapScratch f).toEmbedding)

theorem uncompile_exact (φ : Ket (A ⊕ B)) :
    run (uncompile f) (cleanInput φ) = cleanInput (φ ∘ perm f) := by
  have h (e : Bits (A ⊕ B) ≃ Bits (A ⊕ B)) : values (rows e) = e := funext (rows_correct e)
  have fw := h (perm f)
  have bw := h (perm f).symm
  have input := relabel_clean (I := A ⊕ B)
    (Equiv.sumCongr (Equiv.refl (A ⊕ B)) (Equiv.sumComm
      (Reversible.Scratch (rows (perm f).symm)) (Reversible.Scratch (rows (perm f))))) φ
  have output := relabel_clean (I := A ⊕ B)
    (Equiv.sumCongr (Equiv.refl (A ⊕ B)) (Equiv.sumComm
      (Reversible.Scratch (rows (perm f).symm)) (Reversible.Scratch (rows (perm f))))) (φ ∘ perm f)
  rw [uncompile]
  conv_lhs => arg 2; rw [← input]
  change run _ (relabel (swapScratch f) _) = _
  rw [rename_run,Reversible.exact_action _ _ (by rw [fw,bw]; exact (perm f).right_inv)
    (by rw [fw,bw]; exact (perm f).left_inv),fw]
  exact output

theorem uncompile_depth :
    let m := Fintype.card A + Fintype.card B
    depth (uncompile f) ≤ 2*(20 * (Nat.clog 2 (m+1) - 1) + 7)+3 := by
  rw [← Fintype.card_sum]
  change ((Reversible.compile (rows (perm f).symm) (rows (perm f))).map _).length ≤ _
  rw [List.length_map]
  exact Reversible.depth_tree _ _ _ (rows_degree _) (rows_degree _)

/-- Unload, then reverse the three clocks of the signed cube. -/
noncomputable def unprepare (sign : A) : Program ((A ⊕ B) ⊕ Work f) :=
  uncompile f ++ Inverse.program
    (parallel (parallel (SignedCube.program sign) ([] : Program B)) ([] : Program (Work f)))

theorem unprepare_exact (sign : A) (φ : Ket (A ⊕ B)) :
    run (unprepare f sign) (run (prepare f sign) (cleanInput φ)) = cleanInput φ := by
  let q := parallel (SignedCube.program sign) ([] : Program B)
  have cancel : (run q φ ∘ (perm f).symm) ∘ perm f = run q φ := by
    funext z; simp [Function.comp_apply]
  have front := logical_action (A := Work f) q φ
  rw [prepare,unprepare,run_append,run_append,front,exact_action,uncompile_exact,cancel,← front,
    Inverse.cancel]

theorem unprepare_depth (sign : A) :
    depth (unprepare f sign) = depth (uncompile f) + 12 := by
  have inv := Inverse.depth_program
    (parallel (parallel (SignedCube.program sign) ([] : Program B)) ([] : Program (Work f)))
  rw [parallel_depth,parallel_depth,SignedCube.depth_program] at inv
  change (uncompile f ++ _).length = _
  rw [List.length_append]
  change depth (uncompile f) + depth (Inverse.program _) = _
  rw [inv]; rfl

/-! ## Separated triangular lookups

The encoder and decoder only read their respective source registers. Compiling
their tables separately avoids expanding functions on the entire joint register
and avoids exchanging that register with a duplicate.
-/

namespace Split

abbrev Scratch (g : Bits A → Bits B) := NativeBank.Work (polynomial (rows g) controls)

noncomputable local instance scratchEq (g : Bits A → Bits B) : DecidableEq (Scratch g) :=
  NativeBank.workEq _

noncomputable local instance scratchFin (g : Bits A → Bits B) : Fintype (Scratch g) :=
  NativeBank.workFin _

private theorem left_exact (g : Bits A → Bits B) (φ : Ket (A ⊕ B)) :
    run (CoherentWrite.compile (rows g)) (cleanInput φ) = cleanInput (φ ∘ leftMove g) := by
  rw [write_exact]
  congr 1
  funext z
  apply congrArg φ
  funext i
  cases i <;> simp [leftMove, move, controls, rows_correct]

noncomputable def reverseWrite (g : Bits B → Bits A) : Program ((A ⊕ B) ⊕ Scratch g) :=
  (CoherentWrite.compile (rows g)).map
    (Layer.rename (Equiv.sumCongr (Equiv.sumComm B A) (Equiv.refl (Scratch g))).toEmbedding)

private theorem right_exact (g : Bits B → Bits A) (φ : Ket (A ⊕ B)) :
    run (reverseWrite g) (cleanInput φ) = cleanInput (φ ∘ rightMove g) := by
  let e := Equiv.sumCongr (Equiv.sumComm B A) (Equiv.refl (Scratch g))
  let χ := relabel (Equiv.sumComm A B) φ
  have rename (v : Ket (B ⊕ A)) : relabel e (cleanInput v) =
      cleanInput (relabel (Equiv.sumComm B A) v) := rfl
  have input : relabel e (cleanInput χ) = cleanInput φ := by
    rw [rename]
    apply congrArg cleanInput
    funext z
    apply congrArg φ
    funext i
    cases i <;> rfl
  rw [← input, reverseWrite, ← show e = _ from rfl, rename_run, left_exact, rename]
  apply congrArg cleanInput
  funext z
  apply congrArg φ
  funext i
  cases i <;> rfl

variable (f : Bits A ↪ Bits B)

abbrev Work := Scratch (f : Bits A → Bits B) ⊕ Scratch (Function.invFun f)

noncomputable instance workEq : DecidableEq (Work f) := by unfold Work; infer_instance
noncomputable instance workFin : Fintype (Work f) := by unfold Work; infer_instance

noncomputable def compile : Program ((A ⊕ B) ⊕ Work f) :=
  onSharedData (CoherentWrite.compile (rows (f : Bits A → Bits B))) (reverseWrite (Function.invFun f))

theorem exact_action (φ : Ket (A ⊕ B)) :
    run (compile f) (cleanInput φ) = cleanInput (φ ∘ (perm f).symm) :=
  onSharedData_exact _ _ _ _ (left_exact (f : Bits A → Bits B)) (right_exact (Function.invFun f)) φ

noncomputable def uncompile : Program ((A ⊕ B) ⊕ Work f) :=
  onSharedDataReverse (CoherentWrite.compile (rows (f : Bits A → Bits B)))
    (reverseWrite (Function.invFun f))

theorem uncompile_exact (φ : Ket (A ⊕ B)) :
    run (uncompile f) (cleanInput φ) = cleanInput (φ ∘ perm f) :=
  onSharedDataReverse_exact _ _ _ _ (left_exact (f : Bits A → Bits B)) (right_exact (Function.invFun f)) φ

theorem compile_depth_eq : depth (uncompile f) = depth (compile f) := by
  rw [uncompile, compile, onSharedDataReverse_depth, onSharedData_depth, Nat.add_comm]

theorem depth_bound :
    depth (compile f) ≤
      (74*(Fintype.card A+1)+14) + (74*(Fintype.card B+1)+14) := by
  rw [compile, onSharedData_depth]
  change depth (CoherentWrite.compile (rows (f : Bits A → Bits B))) +
    (List.map _ _).length ≤ _
  rw [List.length_map, ← depth]
  exact Nat.add_le_add (CoherentWrite.resources _ _ (rows_degree _)).1 (CoherentWrite.resources _ _ (rows_degree _)).1

theorem depth_tree :
    depth (compile f) ≤
      (20*(Nat.clog 2 (Fintype.card A+1)-1)+7) + (20*(Nat.clog 2 (Fintype.card B+1)-1)+7) := by
  rw [compile, onSharedData_depth]
  change depth (CoherentWrite.compile (rows (f : Bits A → Bits B))) +
    (List.map _ _).length ≤ _
  rw [List.length_map, ← depth]
  exact Nat.add_le_add (CoherentWrite.depth_tree _ _ (rows_degree _)) (CoherentWrite.depth_tree _ _ (rows_degree _))

omit [DecidableEq A] [DecidableEq B] in
theorem scratch_bound (g : Bits A → Bits B) :
    Fintype.card (Scratch g) ≤ Fintype.card B * 3^(Fintype.card A) * (2*(Fintype.card A+1)+1) := by
  classical
  have len (i : B) : (rows g i).length ≤ 3^(Fintype.card A) := by
    exact (table_size ..).trans_eq (by simp [controls])
  have h := (CoherentWrite.resources (rows g) _ (rows_degree g)).2
  have count (xs : List B) : (xs.map fun i => (rows g i).length).sum ≤ xs.length*3^(Fintype.card A) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simpa only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm] using
        Nat.add_le_add (len i) ih
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  simpa [controls] using count (controls (B := B))

omit [DecidableEq A] [DecidableEq B] in
theorem width_bound :
    let m := Fintype.card A + Fintype.card B
    Fintype.card ((A ⊕ B) ⊕ Work f) ≤ 2*m + 2*(m*3^m*(2*(m+1)+1)) := by
  let a := Fintype.card A
  let b := Fintype.card B
  let m := a+b
  have ma : a ≤ m := Nat.le_add_right ..
  have mb : b ≤ m := Nat.le_add_left ..
  have sa : Fintype.card (Scratch (f : Bits A → Bits B)) ≤ m*3^m*(2*(m+1)+1) :=
    (scratch_bound _).trans (Nat.mul_le_mul (Nat.mul_le_mul mb (Nat.pow_le_pow_right (by decide) ma)) (by omega))
  have sb : Fintype.card (Scratch (Function.invFun f)) ≤ m*3^m*(2*(m+1)+1) :=
    (scratch_bound _).trans (Nat.mul_le_mul (Nat.mul_le_mul ma (Nat.pow_le_pow_right (by decide) mb)) (by omega))
  simp only [Work, Fintype.card_sum]
  change m + (_ + _) ≤ 2*m + 2*(m*3^m*(2*(m+1)+1))
  omega

noncomputable def prepare (sign : A) : Program ((A ⊕ B) ⊕ Work f) :=
  parallel (parallel (SignedCube.program sign) ([] : Program B)) [] ++ compile f

theorem prepare_depth (sign : A) : depth (prepare f sign) = 3 + depth (compile f) := by
  unfold prepare
  rw [show ∀ (p q : Program ((A ⊕ B) ⊕ Work f)), depth (p++q) = depth p + depth q from fun _ _ => List.length_append]
  rw [parallel_depth,parallel_depth,SignedCube.depth_program]; rfl

theorem prepare_exact (sign : A) :
    run (prepare f sign) (cleanInput (cleanInput (A := B) (basis fun _ : A => false))) =
      cleanInput (∑ x : Bits A, (Slots.scale^Fintype.card A * Slots.phase (x sign)) •
        basis (outputWord (A := A) (f x))) := by
  have same (φ : Ket (A ⊕ B)) : run (compile f) (cleanInput φ) =
      cleanInput (φ ∘ (perm f).symm) := exact_action f φ
  rw [prepare,run_append,logical_action,logical_action, same]
  rw [map_loaded]
  simp only [SignedCube.exact_action]

/-- Two S clocks erase the sign, followed by the reversed Hadamard clock. -/
noncomputable def reverseCube (sign : A) : Program A :=
  serial (zGate sign) ++ [Inverse.reversed SignedCube.uniformLayer]

private theorem cube_cancel (sign : A) (ψ : Ket A) :
    run (reverseCube sign) (run (SignedCube.program sign) ψ) = ψ := by
  have hcancel (qs : List A) (φ : Ket A) :
      sweep (qs.map Gate.H).reverse (sweep (qs.map Gate.H) φ) = φ := by
    induction qs generalizing φ with
    | nil => rfl
    | cons q qs ih =>
      simp only [List.map_cons, List.reverse_cons, sweep_append, sweep_cons, sweep_nil, ih]
      funext z
      simpa [Gate.act, Slots.H, Function.update_idem] using
        congrFun (Slots.H_twice (fun b => φ (Function.update z q b))) (z q)
  have zcancel (φ : Ket A) : sweep (zGate sign) (sweep (zGate sign) φ) = φ := by
    funext x
    rw [zGate_act, zGate_act]
    cases x sign <;> simp [Slots.phase]
  simp only [reverseCube, SignedCube.program, run_append, run_serial, zcancel, run_singleton]
  exact hcancel _ ψ

noncomputable def unprepare (sign : A) : Program ((A ⊕ B) ⊕ Work f) :=
  uncompile f ++ parallel (parallel (reverseCube sign) ([] : Program B)) []

theorem unprepare_exact (sign : A) (φ : Ket (A ⊕ B)) :
    run (unprepare f sign) (run (prepare f sign) (cleanInput φ)) = cleanInput φ := by
  let q := parallel (SignedCube.program sign) ([] : Program B)
  have cancel : (run q φ ∘ (perm f).symm) ∘ perm f = run q φ := by
    funext z; simp [Function.comp_apply]
  rw [prepare,unprepare,run_append,run_append,logical_action,exact_action,uncompile_exact,
    cancel,logical_action]
  apply congrArg cleanInput
  funext z
  suffices h : Spectator.slice (run (parallel (reverseCube sign) ([] : Program B)) (run q φ))
      (z ∘ Sum.inr) (z ∘ Sum.inl) = Spectator.slice φ (z ∘ Sum.inr) (z ∘ Sum.inl) by
    have recover : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by
      funext i; cases i <;> rfl
    simpa only [Spectator.slice, recover] using h
  rw [Spectator.parallel_slice, show q = parallel (SignedCube.program sign) [] from rfl,
    Spectator.parallel_slice, cube_cancel]

private theorem reverseCube_depth (sign : A) : depth (reverseCube sign) = 3 := rfl

theorem unprepare_depth (sign : A) : depth (unprepare f sign) = depth (compile f) + 3 := by
  change (uncompile f ++ _).length = _
  rw [List.length_append]
  change depth (uncompile f) + depth (parallel (parallel (reverseCube sign) ([] : Program B))
    ([] : Program (Work f))) = _
  rw [compile_depth_eq f, parallel_depth, parallel_depth, reverseCube_depth]
  simp only [depth, List.length_nil, Nat.max_zero]

end Split

/-! ## Compressing the input to the inverse lookup

A linear map computes the binary position of each one-hot row into a
small register. The inverse table uses only those binary positions and
the control values. Repeating the linear write then erases its output.
-/

namespace Compressed

variable {C : Type} [DecidableEq C] [Fintype C]

abbrev Scratch (p : B → Poly A) := NativeBank.Work (polynomial p controls)

noncomputable local instance scratchEq (p : B → Poly A) : DecidableEq (Scratch p) :=
  NativeBank.workEq _

noncomputable local instance scratchFin (p : B → Poly A) : Fintype (Scratch p) :=
  NativeBank.workFin _

private theorem write_action (p : B → Poly A) (φ : Ket (A ⊕ B)) :
    run (CoherentWrite.compile p) (cleanInput φ) = cleanInput (φ ∘ leftMove (values p)) := by
  rw [write_exact]
  congr 1
  funext z
  apply congrArg φ
  funext i
  cases i <;> simp [leftMove, move, controls]

/-- Move private workspace past an untouched spectator and then rename the
combined data register. -/
def liftLayout {K S J W : Type} (e : K ⊕ S ≃ J) : (K ⊕ W) ⊕ S ≃ J ⊕ W :=
  ((Equiv.sumAssoc K W S).trans (Equiv.sumCongr (Equiv.refl K) (Equiv.sumComm W S))).trans
    ((Equiv.sumAssoc K S W).symm.trans (Equiv.sumCongr e (Equiv.refl W)))

def lift {K S J W : Type} [DecidableEq K] [DecidableEq S] [DecidableEq J] [DecidableEq W]
    (e : K ⊕ S ≃ J) (p : Program (K ⊕ W)) : Program (J ⊕ W) :=
  (parallel p ([] : Program S)).map (Layer.rename (liftLayout e).toEmbedding)

omit [DecidableEq A] [Fintype A] [DecidableEq B] [Fintype B] in
private theorem lift_action {K S J W : Type} [DecidableEq K] [DecidableEq S]
    [DecidableEq J] [DecidableEq W] [Fintype S] [Fintype W]
    (e : K ⊕ S ≃ J) (p : Program (K ⊕ W)) (M : Bits K → Bits K)
    (hp : ∀ ψ, run p (cleanInput ψ) = cleanInput (ψ ∘ M)) (ψ : Ket J) :
    run (lift e p) (cleanInput ψ) =
      cleanInput (fun z => ψ (Sum.elim (M (z ∘ e ∘ Sum.inl)) (z ∘ e ∘ Sum.inr) ∘ e.symm)) := by
  let E := liftLayout (W := W) e
  let φ := relabel E.symm (cleanInput (A := W) ψ)
  have recover : relabel E φ = cleanInput ψ := by
    funext y
    simp [φ, relabel, Function.comp_def]
  rw [lift, ← recover, rename_run]
  funext y
  let z := y ∘ E
  have slice := congrFun (Spectator.parallel_slice p φ (z ∘ Sum.inr)) (z ∘ Sum.inl)
  have merge : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by
    funext j
    cases j <;> rfl
  change run _ φ (Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr)) = _ at slice
  rw [merge] at slice
  change run _ φ z = _
  rw [slice]
  have sliced : Spectator.slice φ (z ∘ Sum.inr) =
      cleanInput (fun t => ψ (Sum.elim t (z ∘ Sum.inr) ∘ e.symm)) := by
    funext t
    change cleanInput ψ (Sum.elim t (z ∘ Sum.inr) ∘ E.symm) = _
    have work (w : W) : E.symm (.inr w) = .inl (.inr w) := rfl
    have data : (Sum.elim t (z ∘ Sum.inr) ∘ E.symm) ∘ Sum.inl =
        Sum.elim (t ∘ Sum.inl) (z ∘ Sum.inr) ∘ e.symm := by
      funext i
      rcases he : e.symm i with j|j <;> simp [E,liftLayout,Function.comp_def,he]
    simp only [cleanInput,Function.comp_apply,work,data,Sum.elim_inl]
  rw [sliced, hp]
  rfl

def gatherLayout (A B C : Type) : (B ⊕ C) ⊕ A ≃ (A ⊕ B) ⊕ C :=
  (Equiv.sumComm _ _).trans (Equiv.sumAssoc _ _ _).symm

def eraseLayout (A B C : Type) : (C ⊕ A) ⊕ B ≃ (A ⊕ B) ⊕ C :=
  (Equiv.sumAssoc _ _ _).trans (Equiv.sumComm _ _)

def gatherMove (g : C → Poly B) (z : Bits ((A ⊕ B) ⊕ C)) : Bits ((A ⊕ B) ⊕ C) :=
  Sum.elim (z ∘ Sum.inl) (fun c => xor (z (.inr c)) (values g (fun b => z (.inl (.inr b))) c))

def eraseMove (d : A → Poly C) (z : Bits ((A ⊕ B) ⊕ C)) : Bits ((A ⊕ B) ⊕ C) :=
  Sum.elim (Sum.elim (fun a => xor (z (.inl (.inl a))) (values d (z ∘ Sum.inr) a))
    (fun b => z (.inl (.inr b)))) (z ∘ Sum.inr)

noncomputable def gather (g : C → Poly B) : Program (((A ⊕ B) ⊕ C) ⊕ Scratch g) :=
  lift (gatherLayout A B C) (CoherentWrite.compile g)

noncomputable def erase (d : A → Poly C) : Program (((A ⊕ B) ⊕ C) ⊕ Scratch d) :=
  lift (eraseLayout A B C) (CoherentWrite.compile d)

theorem gather_action (g : C → Poly B) (ψ : Ket ((A ⊕ B) ⊕ C)) :
    run (gather g) (cleanInput ψ) = cleanInput (ψ ∘ gatherMove g) := by
  rw [gather, lift_action _ _ _ (write_action g)]
  congr 1
  funext z
  apply congrArg ψ
  funext i
  rcases i with (_|_)|_ <;> rfl

theorem erase_action (d : A → Poly C) (ψ : Ket ((A ⊕ B) ⊕ C)) :
    run (erase d) (cleanInput ψ) = cleanInput (ψ ∘ eraseMove d) := by
  rw [erase, lift_action _ _ _ (write_action d)]
  congr 1
  funext z
  apply congrArg ψ
  funext i
  rcases i with (_|_)|_ <;> rfl

variable (p : B → Poly A) (g : C → Poly B) (d : A → Poly C)

abbrev DecodeWork := C ⊕ (Scratch g ⊕ Scratch d)

noncomputable def decoderCore : Program (((A ⊕ B) ⊕ C) ⊕ (Scratch g ⊕ Scratch d)) :=
  onSharedData (gather g) (erase d) ++ onSharedData (gather g) ([] : Program (((A ⊕ B) ⊕ C) ⊕ Scratch d))

noncomputable def decoder : Program ((A ⊕ B) ⊕ DecodeWork g d) :=
  (decoderCore g d).map (Layer.rename (Equiv.sumAssoc (A ⊕ B) C _).toEmbedding)

theorem decoder_action (ψ : Ket (A ⊕ B)) :
    run (decoder g d) (cleanInput ψ) = cleanInput (ψ ∘ rightMove (values d ∘ values g)) := by
  let G := gatherMove (A := A) g
  let D := eraseMove (B := B) d
  let H := fun z => G (D (G z))
  let idProgram : Program (((A ⊕ B) ⊕ C) ⊕ Scratch d) := []
  have idAction (φ : Ket ((A ⊕ B) ⊕ C)) :
      run idProgram (cleanInput φ) = cleanInput (id φ) := rfl
  have core (φ : Ket ((A ⊕ B) ⊕ C)) :
      run (decoderCore g d) (cleanInput φ) = cleanInput (φ ∘ H) := by
    unfold decoderCore
    rw [run_append, onSharedData_exact _ _ _ _ (gather_action g) (erase_action d)]
    exact onSharedData_exact _ idProgram _ id (gather_action g) idAction _
  have exact_inner : (cleanInput (A := C) ψ ∘ H) =
      cleanInput (ψ ∘ rightMove (values d ∘ values g)) := by
    funext z
    have hC : ∀ c, H z (.inr c) = z (.inr c) := by
      intro c
      simp [H, G, D, gatherMove, eraseMove, Function.comp_def]
    by_cases hz : ∀ c, z (.inr c) = false
    · have data : H z ∘ Sum.inl = rightMove (values d ∘ values g) (z ∘ Sum.inl) := by
        funext i
        rcases i with a | b
        · have gathered : G z ∘ Sum.inr = values g (fun b => z (.inl (.inr b))) := by
            funext c
            simp [G, gatherMove, hz, Function.comp_def]
          change xor (z (.inl (.inl a))) (values d (G z ∘ Sum.inr) a) = _
          rw [gathered]
          rfl
        · rfl
      simp only [Function.comp_apply, cleanInput, hC, hz, data]
    · simp [cleanInput, hC, hz]
  rw [decoder, ← nested_input (A := C) (B := Scratch g ⊕ Scratch d) ψ,
    rename_run, core, exact_inner, nested_input]

theorem decoder_depth :
    depth (decoder g d) = 2 * depth (CoherentWrite.compile g) + depth (CoherentWrite.compile d) := by
  have hg : depth (gather (A := A) g) = depth (CoherentWrite.compile g) := by
    simp only [gather, lift, depth, List.length_map]
    change depth (parallel (CoherentWrite.compile g) ([] : Program A)) = _
    rw [parallel_depth]
    exact Nat.max_zero _
  have hd : depth (erase (B := B) d) = depth (CoherentWrite.compile d) := by
    simp only [erase, lift, depth, List.length_map]
    change depth (parallel (CoherentWrite.compile d) ([] : Program B)) = _
    rw [parallel_depth]
    exact Nat.max_zero _
  change (List.map _ (decoderCore g d)).length = _
  rw [List.length_map]
  change ((onSharedData (gather g) (erase d)) ++
    (onSharedData (gather g) ([] : Program (((A ⊕ B) ⊕ C) ⊕ Scratch d)))).length = _
  rw [List.length_append, ← depth, ← depth, onSharedData_depth, onSharedData_depth, hg, hd]
  simp [depth]
  omega

abbrev Work := Scratch p ⊕ DecodeWork g d

noncomputable instance workEq : DecidableEq (Work p g d) := by
  unfold Work DecodeWork
  infer_instance

noncomputable instance workFin : Fintype (Work p g d) := by
  unfold Work DecodeWork
  infer_instance

noncomputable def compile : Program ((A ⊕ B) ⊕ Work p g d) :=
  onSharedData (CoherentWrite.compile p) (decoder g d)

noncomputable def uncompile : Program ((A ⊕ B) ⊕ Work p g d) :=
  onSharedDataReverse (CoherentWrite.compile p) (decoder g d)

def mapCode := changeBasis (values p) (values d ∘ values g)

theorem exact_action (φ : Ket (A ⊕ B)) :
    run (compile p g d) (cleanInput φ) = cleanInput (φ ∘ (mapCode p g d).symm) :=
  onSharedData_exact _ _ _ _ (write_action p) (decoder_action g d) φ

theorem uncompile_exact (φ : Ket (A ⊕ B)) :
    run (uncompile p g d) (cleanInput φ) = cleanInput (φ ∘ mapCode p g d) :=
  onSharedDataReverse_exact _ _ _ _ (write_action p) (decoder_action g d) φ

noncomputable def prepare (sign : A) : Program ((A ⊕ B) ⊕ Work p g d) :=
  parallel (parallel (SignedCube.program sign) ([] : Program B)) [] ++ compile p g d

noncomputable def unprepare (sign : A) : Program ((A ⊕ B) ⊕ Work p g d) :=
  uncompile p g d ++ parallel (parallel (Split.reverseCube sign) ([] : Program B)) []

theorem prepare_exact (sign : A) (hd : Function.LeftInverse (values d ∘ values g) (values p)) :
    run (prepare p g d sign) (cleanInput (cleanInput (A := B) (basis fun _ : A => false))) =
      cleanInput (∑ x : Bits A, (Slots.scale^Fintype.card A * Slots.phase (x sign)) •
        basis (outputWord (A := A) (values p x))) := by
  rw [prepare, run_append, logical_action, logical_action, exact_action, mapCode, map_loaded_by _ _ hd]
  simp only [SignedCube.exact_action]

theorem unprepare_exact (sign : A) (φ : Ket (A ⊕ B)) :
    run (unprepare p g d sign) (run (prepare p g d sign) (cleanInput φ)) = cleanInput φ := by
  let q := parallel (SignedCube.program sign) ([] : Program B)
  have cancel : (run q φ ∘ (mapCode p g d).symm) ∘ mapCode p g d = run q φ := by
    funext z
    simp [Function.comp_apply]
  rw [prepare, unprepare, run_append, run_append, logical_action, exact_action, uncompile_exact,
    cancel, logical_action]
  apply congrArg cleanInput
  funext z
  suffices h : Spectator.slice (run (parallel (Split.reverseCube sign) ([] : Program B)) (run q φ))
      (z ∘ Sum.inr) (z ∘ Sum.inl) = Spectator.slice φ (z ∘ Sum.inr) (z ∘ Sum.inl) by
    have recover : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by
      funext i
      cases i <;> rfl
    simpa only [Spectator.slice, recover] using h
  rw [Spectator.parallel_slice, show q = parallel (SignedCube.program sign) [] from rfl,
    Spectator.parallel_slice, Split.cube_cancel]

theorem prepare_depth (sign : A) :
    depth (prepare p g d sign) =
      3 + depth (CoherentWrite.compile p) +
        (2 * depth (CoherentWrite.compile g) + depth (CoherentWrite.compile d)) := by
  change (parallel (parallel (SignedCube.program sign) ([] : Program B)) [] ++ compile p g d).length = _
  rw [List.length_append, ← depth, ← depth, parallel_depth, parallel_depth,
    SignedCube.depth_program, compile, onSharedData_depth, decoder_depth]
  simp [depth]
  omega

theorem unprepare_depth (sign : A) :
    depth (unprepare p g d sign) = depth (prepare p g d sign) := by
  change (uncompile p g d ++ parallel (parallel (Split.reverseCube sign) ([] : Program B)) []).length = _
  rw [List.length_append, ← depth, ← depth, parallel_depth, parallel_depth, Split.reverseCube_depth,
    uncompile, onSharedDataReverse_depth, decoder_depth, prepare_depth]
  simp [depth]
  omega

omit [DecidableEq A] [DecidableEq B] in
theorem scratch_bound (q : B → Poly A) (deg len : ℕ)
    (degree : ∀ i, degreeLE (q i) deg) (length : ∀ i, (q i).length ≤ len) :
    Fintype.card (Scratch q) ≤ Fintype.card B * len * (2*(deg+1)+1) := by
  classical
  have h := (CoherentWrite.resources q _ degree).2
  have count (xs : List B) : (xs.map fun i => (q i).length).sum ≤ xs.length * len := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simpa only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm] using
        Nat.add_le_add (length i) ih
  exact h.trans (Nat.mul_le_mul_right _ (by simpa [controls] using count (controls (B := B))))

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem width_bound (hc : Fintype.card C ≤ Fintype.card B)
    (hpD : ∀ j, degreeLE (p j) (Fintype.card A)) (hpL : ∀ j, (p j).length ≤ 3^Fintype.card A)
    (hgD : ∀ j, degreeLE (g j) 1) (hgL : ∀ j, (g j).length ≤ Fintype.card B)
    (hdD : ∀ j, degreeLE (d j) (Fintype.card C)) (hdL : ∀ j, (d j).length ≤ 3^Fintype.card C) :
    let m := Fintype.card A + Fintype.card B
    Fintype.card ((A ⊕ B) ⊕ Work p g d) ≤ 2*m + 2*(m*3^m*(2*(m+1)+1)) := by
  classical
  let a := Fintype.card A
  let b := Fintype.card B
  let c := Fintype.card C
  let m := a+b
  let cap := 3^m * (2*(m+1)+1)
  have ma : a ≤ m := Nat.le_add_right ..
  have mb : b ≤ m := Nat.le_add_left ..
  have mc : c ≤ m := hc.trans mb
  have bound (x : ℕ) (hx : x ≤ m) : 3^x * (2*(x+1)+1) ≤ cap :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hx) (by omega)
  have pBound : Fintype.card (Scratch p) ≤ b * cap :=
    (scratch_bound p _ _ hpD hpL).trans (by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (bound _ ma))
  have dBound : Fintype.card (Scratch d) ≤ a * cap :=
    (scratch_bound d _ _ hdD hdL).trans (by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (bound _ mc))
  have gBound : Fintype.card (Scratch g) ≤ m * cap := by
    apply (scratch_bound g _ _ hgD hgL).trans
    change c * b * 5 ≤ m * cap
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul mc
    by_cases mz : m = 0
    · have bz : b = 0 := by omega
      rw [bz]
      exact Nat.zero_le _
    · have p3 : m ≤ 3^m := Nat.le_trans (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left (by decide) _)
      exact Nat.mul_le_mul (mb.trans p3) (by omega)
  simp only [Work, DecodeWork, Fintype.card_sum]
  change m + (_ + (c + (_ + _))) ≤ 2*m + 2*(m*3^m*(2*(m+1)+1))
  rw [Nat.mul_assoc m (3^m)]
  change m + (_ + (c + (_ + _))) ≤ 2*m + 2*(m*cap)
  have lift : a * cap + b * cap = m * cap := (Nat.add_mul a b cap).symm
  omega

end Compressed

end DepthReduction.Circuit.ResourceEncoding

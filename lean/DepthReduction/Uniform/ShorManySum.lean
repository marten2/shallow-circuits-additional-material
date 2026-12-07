module

public import DepthReduction.Uniform.ShorCleanAdderCode
public import DepthReduction.Uniform.TerminalSource

/-! # Clean modular summation with one reused carry bank -/

@[expose] public section

namespace DepthReduction.Uniform.ShorManySum

open Circuit NativeBank ShorUniform
open Exact.DyadicCatalysis Exact.PlacedReversibleRows Exact.CatalyticQFT
open Exact.VasconcelosWideCircuit (relabel_basis)
open Manuscript.Pair (placeProg_eq placeProg_run placeEquiv placeEquiv_inl placeEquiv_inr map_rename_rename)

abbrev Inputs (r n : ℕ) := Fin r × Fin n
abbrev Data (r n : ℕ) := Inputs r n ⊕ Fin n
abbrev Prefix (r n : ℕ) := Fin (r+1) × Fin n
abbrev Scratch (r n : ℕ) := Prefix r n ⊕ ShorCleanAdder.Work n
abbrev Wires (r n : ℕ) := Data r n ⊕ Scratch r n
abbrev width (r n : ℕ) := r*n+n+((r+1)*n+(n+1))

/-- The order is input rows, dirty answer, prefix rows, shared carries. -/
def chart (r n : ℕ) : Wires r n ≃ Fin (width r n) :=
  (Equiv.sumCongr
    ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv)
    ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv)).trans finSumFinEquiv

def input {r n : ℕ} (i : Fin r) (j : Fin n) : Wires r n := .inl (.inl (i,j))
def output {r n : ℕ} (j : Fin n) : Wires r n := .inl (.inr j)
def prefixPort {r n : ℕ} (i : Fin (r+1)) (j : Fin n) : Wires r n := .inr (.inl (i,j))
def carry {r n : ℕ} (j : Fin (n+1)) : Wires r n := .inr (.inr j)

def ports {r n : ℕ} (j : Fin r) : ShorCleanAdder.Wires n ↪ Wires r n where
  toFun
    | .inl (.inl (.inl i)) => input j i
    | .inl (.inl (.inr i)) => prefixPort j.castSucc i
    | .inl (.inr i) => prefixPort j.succ i
    | .inr i => carry i
  inj' := by
    rintro (((i|i)|i)|i) (((k|k)|k)|k) h
    all_goals simp only [input,prefixPort,carry,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,
      Sum.inr_ne_inl,Prod.mk.injEq,true_and] at h ⊢
    all_goals try first | exact h | contradiction
    · have h' := congrArg Fin.val h.1
      simp only [Fin.val_castSucc,Fin.val_succ] at h'
      omega
    · have h' := congrArg Fin.val h.1
      simp only [Fin.val_castSucc,Fin.val_succ] at h'
      omega

def site {r n : ℕ} (j : Fin r) : Program (Wires r n) :=
  (ShorCleanAdder.program n).map (Layer.rename (ports j))

def answerPorts (r n : ℕ) : Fin n ⊕ Fin n ↪ Wires r n where
  toFun
    | .inl j => prefixPort (Fin.last r) j
    | .inr j => output j
  inj' := by
    rintro (j|j) (k|k) h <;> simp [prefixPort,output] at h ⊢ <;> exact h

/-- Copy the final prefix directly into the dirty answer. -/
def gather (r n : ℕ) : Program (Wires r n) :=
  [TerminalSource.generatedLayer some].map (Layer.rename (answerPorts r n))

def up (r n : ℕ) : (m : ℕ) → m ≤ r → Program (Wires r n)
  | 0, _ => []
  | m+1, h => up r n m (by omega) ++ site ⟨m,by omega⟩

def down (r n : ℕ) : (m : ℕ) → m ≤ r → Program (Wires r n)
  | 0, _ => []
  | m+1, h => site ⟨m,by omega⟩ ++ down r n m (by omega)

def program (r n : ℕ) : Program (Wires r n) :=
  up r n r le_rfl ++ gather r n ++ down r n r le_rfl

def flatProgram (r n : ℕ) : Program (Fin (width r n)) :=
  (program r n).map (Layer.rename (chart r n).toEmbedding)

private theorem depth_append {W : Type*} [DecidableEq W] (p q : Program W) :
    depth (p ++ q) = depth p + depth q :=
  List.length_append

theorem site_depth {r n : ℕ} (j : Fin r) : depth (site (n := n) j) = 63*n := by
  simpa [site,depth] using ShorCleanAdder.program_depth n

theorem up_depth (r n m : ℕ) (h : m ≤ r) : depth (up r n m h) = m*(63*n) := by
  induction m with
  | zero => simp [up,depth]
  | succ m ih => rw [up,depth_append,ih,site_depth,Nat.succ_mul m (63*n)]

theorem down_depth (r n m : ℕ) (h : m ≤ r) : depth (down r n m h) = m*(63*n) := by
  induction m with
  | zero => simp [down,depth]
  | succ m ih => rw [down,depth_append,ih,site_depth,Nat.succ_mul m (63*n),Nat.add_comm]

theorem program_depth (r n : ℕ) : depth (program r n) = 126*r*n+1 := by
  rw [program,depth_append,depth_append,up_depth,down_depth,show depth (gather r n) = 1 from rfl]
  ring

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

noncomputable def rowValue {r n : ℕ} (x : Inputs r n → Bool) (j : Fin r) : BitVec n :=
  wordValue (fun i => x (j,i))

noncomputable def prefixNat {r n : ℕ} (x : Inputs r n → Bool) (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, if h : j < r then (rowValue x ⟨j,h⟩).toNat else 0

noncomputable def prefixWord {r n : ℕ} (x : Inputs r n → Bool) (m : ℕ) : Prefix r n → Bool :=
  fun i => if i.1.val ≤ m then (prefixNat x i.1.val).testBit i.2.val else false

def state {r n : ℕ} (x : Inputs r n → Bool) (y : Fin n → Bool) (a : Prefix r n → Bool) :
    Wires r n → Bool :=
  Sum.elim (Sum.elim x y) (Sum.elim a (fun _ => false))

theorem prefixNat_all {r n : ℕ} (x : Inputs r n → Bool) :
    prefixNat x r = ∑ i : Fin r, (rowValue x i).toNat := by
  unfold prefixNat
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp [i.isLt]

theorem prefixWord_zero {r n : ℕ} (x : Inputs r n → Bool) :
    prefixWord x 0 = fun _ => false := by
  funext i
  simp only [prefixWord,Nat.le_zero]
  split <;> simp_all [prefixNat]

private theorem prefixWord_current {r n : ℕ} (x : Inputs r n → Bool) (j : Fin r) (i : Fin n) :
    prefixWord x j.val (j.castSucc,i) = (BitVec.ofNat n (prefixNat x j.val)).getLsbD i.val := by
  simp only [prefixWord,Fin.val_castSucc,le_refl,ite_true,BitVec.getLsbD_ofNat,i.isLt,decide_true,Bool.true_and]

private theorem prefixWord_next {r n : ℕ} (x : Inputs r n → Bool) (j : Fin r) (i : Fin n) :
    prefixWord x (j.val+1) (j.succ,i) =
      (rowValue x j + BitVec.ofNat n (prefixNat x j.val)).getLsbD i.val := by
  have num : prefixNat x (j.val+1) = prefixNat x j.val + (rowValue x j).toNat := by
    unfold prefixNat
    simp [Finset.sum_range_succ,j.isLt]
  have added : rowValue x j + BitVec.ofNat n (prefixNat x j.val) =
      BitVec.ofNat n (prefixNat x j.val + (rowValue x j).toNat) := by
    rw [Nat.add_comm,BitVec.ofNat_add]
    simp
  rw [prefixWord,Fin.val_succ,ite_eq_left (le_refl _),num,added]
  simp only [BitVec.getLsbD_ofNat,i.isLt,decide_true,Bool.true_and]

private theorem before {r n : ℕ} (x : Inputs r n → Bool) (j : Fin r) (i : Fin n) :
    prefixWord x j.val (j.succ,i) = false := by
  simp [prefixWord]

private theorem unchanged {r n : ℕ} (x : Inputs r n → Bool) (j : Fin r)
    (i : Prefix r n) (h : i.1 ≠ j.succ) :
    prefixWord x j.val i = prefixWord x (j.val+1) i := by
  have neq : i.1.val ≠ j.val+1 := fun e => h (Fin.ext e)
  have cond : i.1.val ≤ j.val ↔ i.1.val ≤ j.val+1 := by omega
  simp [prefixWord,cond]

private theorem word_current {r n : ℕ} (x : Inputs r n → Bool) (y : Fin n → Bool) (j : Fin r) :
    state x y (prefixWord x j.val) ∘ ports j =
      ShorCleanAdder.basisWord (rowValue x j) (BitVec.ofNat n (prefixNat x j.val))
        (fun _ => false) (fun _ => false) := by
  funext i
  rcases i with (((i|i)|i)|i)
  · exact (congrFun ((wordEquiv n).apply_symm_apply (fun k => x (j,k))) i).symm
  · exact prefixWord_current x j i
  · exact before x j i
  · rfl

private theorem word_next {r n : ℕ} (x : Inputs r n → Bool) (y : Fin n → Bool) (j : Fin r) :
    state x y (prefixWord x (j.val+1)) ∘ ports j =
      ShorCleanAdder.basisWord (rowValue x j) (BitVec.ofNat n (prefixNat x j.val))
        (fun i => (rowValue x j + BitVec.ofNat n (prefixNat x j.val)).getLsbD i.val) (fun _ => false) := by
  funext i
  rcases i with (((i|i)|i)|i)
  · exact (congrFun ((wordEquiv n).apply_symm_apply (fun k => x (j,k))) i).symm
  · change prefixWord x (j.val+1) (j.castSucc,i) = _
    rw [← unchanged x j (j.castSucc,i) (by intro eq; have h := congrArg Fin.val eq; simp at h)]
    exact prefixWord_current x j i
  · exact prefixWord_next x j i
  · rfl

private theorem outside {r n : ℕ} (x : Inputs r n → Bool) (y : Fin n → Bool) (j : Fin r) :
    ∀ i, i ∉ Set.range (ports (n := n) j) →
      state x y (prefixWord x j.val) i = state x y (prefixWord x (j.val+1)) i := by
  rintro ((i|i)|(i|i)) h
  · rfl
  · rfl
  · change prefixWord x j.val i = prefixWord x (j.val+1) i
    apply unchanged x j i
    intro eq
    exact h ⟨ShorCleanAdder.out i.2, by change prefixPort j.succ i.2 = _; cases i; cases eq; rfl⟩
  · rfl

theorem site_up_basis {r n : ℕ} (j : Fin r) (x : Inputs r n → Bool) (y : Fin n → Bool) :
    run (site j) (basis (state x y (prefixWord x j.val))) =
      basis (state x y (prefixWord x (j.val+1))) := by
  apply placed_basis
  · rw [word_current,word_next,ShorCleanAdder.program_basis]
    simp only [Bool.false_xor]
  · exact outside x y j

theorem site_down_basis {r n : ℕ} (j : Fin r) (x : Inputs r n → Bool) (y : Fin n → Bool) :
    run (site j) (basis (state x y (prefixWord x (j.val+1)))) =
      basis (state x y (prefixWord x j.val)) := by
  apply placed_basis
  · rw [word_current,word_next,ShorCleanAdder.program_basis]
    simp only [Bool.xor_self]
  · exact fun i h => (outside x y j i h).symm

theorem up_basis {r n : ℕ} (m : ℕ) (h : m ≤ r) (x : Inputs r n → Bool) (y : Fin n → Bool) :
    run (up r n m h) (basis (state x y (fun _ => false))) =
      basis (state x y (prefixWord x m)) := by
  induction m with
  | zero => rw [up,run_nil,prefixWord_zero]
  | succ m ih => rw [up,run_append,ih,site_up_basis]

theorem down_basis {r n : ℕ} (m : ℕ) (h : m ≤ r) (x : Inputs r n → Bool) (y : Fin n → Bool) :
    run (down r n m h) (basis (state x y (prefixWord x m))) =
      basis (state x y (fun _ => false)) := by
  induction m with
  | zero => rw [down,run_nil,prefixWord_zero]
  | succ m ih => rw [down,run_append,site_down_basis,ih]

private theorem generated_basis (n : ℕ) (x : Fin n ⊕ Fin n → Bool) :
    run [TerminalSource.generatedLayer some] (basis x) = basis (Scatter.copyWord some x) := by
  rw [TerminalSource.generatedLayer_action,run_singleton]
  funext y
  have inv := Scatter.copy_twice (some : Fin n → Option (Fin n))
  have hit : Scatter.copyWord some y = x ↔ y = Scatter.copyWord some x :=
    ⟨fun h => by rw [← h, inv], fun h => by rw [h, inv]⟩
  rw [Scatter.layer_act]
  simp [basis,hit]

theorem gather_basis {r n : ℕ} (x : Inputs r n → Bool) (y : Fin n → Bool) (a : Prefix r n → Bool) :
    run (gather r n) (basis (state x y a)) =
      basis (state x (fun j => xor (y j) (a (Fin.last r,j))) a) := by
  apply placed_basis
  · rw [generated_basis]
    congr 1
    funext i
    cases i <;> rfl
  · rintro ((i|i)|(i|i)) h
    · rfl
    · exact (h ⟨.inr i,rfl⟩).elim
    · rfl
    · rfl

/-- Clean sum XOR into a dirty output word on each basis input. -/
theorem program_basis {r n : ℕ} (x : Inputs r n → Bool) (y : Fin n → Bool) :
    run (program r n) (basis (state x y (fun _ => false))) =
      basis (state x (fun j => xor (y j) (manySumFunction r n x j)) (fun _ => false)) := by
  rw [program,run_append,run_append,up_basis,gather_basis,down_basis]
  congr 2
  funext j
  change xor (y j) (if r ≤ r then (prefixNat x r).testBit j.val else false) = _
  rw [ite_eq_left le_rfl,prefixNat_all]
  rfl

noncomputable def move {r n : ℕ} (x : Data r n → Bool) : Data r n → Bool :=
  Sum.elim (x ∘ Sum.inl) (fun j => xor (x (.inr j)) (manySumFunction r n (x ∘ Sum.inl) j))

theorem move_involutive (r n : ℕ) : Function.Involutive (move (r := r) (n := n)) := by
  intro x
  funext j
  rcases j with i|i
  · rfl
  · let bit := manySumFunction r n (x ∘ Sum.inl) i
    change xor (xor (x (.inr i)) bit) bit = x (.inr i)
    rw [Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

/-- Every input row is preserved, the sum is XORed into its target, and
the prefixes and common carry bank are restored to zero. -/
theorem program_clean {r n : ℕ} (ψ : Ket (Data r n)) :
    run (program r n) (cleanInput (A := Scratch r n) ψ) = cleanInput (ψ ∘ move) := by
  refine of_basis (program r n) (move_involutive r n).toPerm (fun x => ?_) ψ
  rw [clean_basis,clean_basis]
  have pack (x : Data r n → Bool) : zeroExtend (A := Scratch r n) x =
      state (x ∘ Sum.inl) (x ∘ Sum.inr) (fun _ => false) := by
    funext j
    rcases j with (i|i)|(i|i) <;> rfl
  rw [pack,pack,program_basis]
  rfl

theorem flatProgram_clean {r n : ℕ} (ψ : Ket (Data r n)) :
    run (flatProgram r n) (relabel (chart r n) (cleanInput (A := Scratch r n) ψ)) =
      relabel (chart r n) (cleanInput (ψ ∘ move)) := by
  rw [flatProgram,rename_run,program_clean]

end DepthReduction.Uniform.ShorManySum

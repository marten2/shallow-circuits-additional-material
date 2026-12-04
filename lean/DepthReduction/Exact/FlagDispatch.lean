module

public import DepthReduction.Exact.IntervalFlags
public import DepthReduction.Exact.SignedIntervalSelect
public import DepthReduction.Manuscript.ClassicalInputs

/-! # Clean interval-controlled dispatch on arbitrary kets -/

@[expose] public section

namespace DepthReduction.Exact.SmallRegister.FlagDispatch

open Circuit

noncomputable section

/-- A slice whose selector is a deterministic function of the retained address. -/
def graphInput {L A B : Type} [Fintype B] (flags : (A → Bool) → (B → Bool))
    (ψ : Ket (L ⊕ A)) : Ket (L ⊕ (A ⊕ B)) :=
  fun x => if x ∘ Sum.inr ∘ Sum.inr = flags (x ∘ Sum.inr ∘ Sum.inl) then
    ψ (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl)) else 0

/-- Apply the selected operator while retaining the address and all flag wires. -/
def applyFlags {L A B : Type}
    (operators : (B → Bool) → (Ket L →ₗ[ℂ] Ket L))
    (ψ : Ket (L ⊕ (A ⊕ B))) : Ket (L ⊕ (A ⊕ B)) :=
  fun x => operators (x ∘ Sum.inr ∘ Sum.inr)
    (Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl)

/-- The selected operator preserves the exact graph of the flag computation.
This also holds for superpositions of addresses and entangled data. -/
theorem applyFlags_graph {L B : Type} [Fintype B] {n : ℕ}
    (flags : (Fin n → Bool) → (B → Bool))
    (operators : (B → Bool) → (Ket L →ₗ[ℂ] Ket L)) (ψ : Ket (L ⊕ Fin n)) :
    applyFlags operators (graphInput flags ψ) =
      graphInput flags (IntervalSelect.dispatch (operators ∘ flags) ψ) := by
  funext x
  by_cases h : x ∘ Sum.inr ∘ Sum.inr = flags (x ∘ Sum.inr ∘ Sum.inl)
  · have hs : Spectator.slice (graphInput flags ψ) (x ∘ Sum.inr) =
        Spectator.slice ψ (x ∘ Sum.inr ∘ Sum.inl) := by
      funext y
      change (if x ∘ Sum.inr ∘ Sum.inr = flags (x ∘ Sum.inr ∘ Sum.inl) then
          ψ (Sum.elim y (x ∘ Sum.inr ∘ Sum.inl)) else 0) = _
      rw [ite_eq_left h]
      rfl
    simp [applyFlags, graphInput, h, hs, IntervalSelect.dispatch]
  · have hs : Spectator.slice (graphInput flags ψ) (x ∘ Sum.inr) = 0 := by
      funext y
      exact ite_eq_right h
    simp [applyFlags, graphInput, h, hs]

/-- An exact selector computation can be reversed after a flag-preserving native
middle. The inverse needs no assumptions about the data or its entanglement. -/
theorem clean_dispatch {L B R : Type} [DecidableEq L] [DecidableEq B]
    [DecidableEq R] [Fintype B] [Fintype R] {n : ℕ}
    (flags : (Fin n → Bool) → (B → Bool))
    (operators : (B → Bool) → (Ket L →ₗ[ℂ] Ket L))
    (prepare middle : Program ((L ⊕ (Fin n ⊕ B)) ⊕ R))
    (input : Ket (L ⊕ Fin n) → Ket ((L ⊕ (Fin n ⊕ B)) ⊕ R))
    (hp : ∀ ψ, run prepare (input ψ) = cleanInput (graphInput flags ψ))
    (hm : ∀ ψ, run middle (cleanInput ψ) = cleanInput (applyFlags operators ψ)) :
    ∃ p : Program ((L ⊕ (Fin n ⊕ B)) ⊕ R),
      depth p ≤ 5 * depth prepare + depth middle ∧
      ∀ ψ, run p (input ψ) = input (IntervalSelect.dispatch (operators ∘ flags) ψ) := by
  refine ⟨prepare ++ middle ++ Inverse.program prepare, ?_, ?_⟩
  · have hi := Inverse.depth_program prepare
    simp only [depth, List.length_append] at hi ⊢
    omega
  · intro ψ
    rw [run_append, run_append, hp, hm, applyFlags_graph, ← hp, Inverse.cancel]

/-- Two exact native banks implement a signed Boolean permutation. The
phase polynomial is evaluated on the input word before the XOR write.
For a Pauli controlled by Boolean flags, the phase polynomial consists
of sign monomials and products of a flag with a data bit. -/
theorem native_signed_write :
    ∃ C E : ℕ, ∀ {A L : Type} [Fintype A] [Fintype L]
      [DecidableEq A] [DecidableEq L]
      (signs : Bank.Poly (A ⊕ L))
      (flips : L → Bank.Poly A) (d : ℕ)
      (_ : Bank.degreeLE signs d)
      (_ : ∀ l, Bank.degreeLE (flips l) d),
      ∃ (R : Paper.Composition.Register) (p : Program ((A ⊕ L) ⊕ R.Wire)),
        depth p ≤ 140 * Manuscript.depthBound + 490 ∧
        Fintype.card R.Wire ≤
          (signs.length +
            (CoherentWrite.polynomial flips CoherentWrite.controls).length) * (C * (d+6)^E) ∧
        ∀ ψ, run p (cleanInput ψ) = cleanInput
          (NativeBank.action signs ψ ∘
            CoherentWrite.move (CoherentWrite.values flips) CoherentWrite.controls) := by
  obtain ⟨C,E,H⟩ := ArithmeticBank.phase_bank
  obtain ⟨D,F,J⟩ := ArithmeticBank.xor_write
  refine ⟨C+D,max E F,?_⟩
  intro A L _ _ _ _ signs flips d hs hf
  obtain ⟨R,p,pd,pw,pe⟩ := H signs d hs
  obtain ⟨S,q,qd,qw,qe⟩ := J flips d hf
  let T : Paper.Composition.Register := ⟨R.Wire ⊕ S.Wire,inferInstance,inferInstance⟩
  refine ⟨T,onSharedData p q,?_,?_,onSharedData_exact p q _ _ pe qe⟩
  · rw [onSharedData_depth]
    omega
  · have e : C * (d+5)^E ≤ (C+D) * (d+6)^(max E F) :=
      Nat.mul_le_mul (Nat.le_add_right C D)
        ((Nat.pow_le_pow_left (by omega) E).trans
          (Nat.pow_le_pow_right (by omega) (le_max_left E F)))
    have f : D * (d+6)^F ≤ (C+D) * (d+6)^(max E F) :=
      Nat.mul_le_mul (Nat.le_add_left D C) (Nat.pow_le_pow_right (by omega) (le_max_right E F))
    simp only [Fintype.card_sum] at pw qw
    change Fintype.card (R.Wire ⊕ S.Wire) ≤ _
    rw [Fintype.card_sum,add_mul]
    exact Nat.add_le_add
      ((Nat.le_of_add_le_add_left pw).trans (Nat.mul_le_mul_left _ e))
      ((Nat.le_of_add_le_add_left qw).trans (Nat.mul_le_mul_left _ f))

/-- Embed a data ket with initially zero flags on a dual-rail address. -/
def zeroFlags {A B L : Type} [Fintype B] (ψ : Ket (A ⊕ L)) : Ket ((A ⊕ B) ⊕ L) :=
  fun x => if x ∘ Sum.inl ∘ Sum.inr = (fun _ => false) then
    ψ (Sum.elim (x ∘ Sum.inl ∘ Sum.inl) (x ∘ Sum.inr)) else 0

/-- Clean native signed writes selected by an interval bank. The address and
data may be entangled. The address has an explicit dual-rail interface. -/
theorem native_interval_signed_write :
    ∃ C E D F : ℕ, ∀ {B L : Type} [Fintype B] [Fintype L]
      [DecidableEq B] [DecidableEq L] (n : ℕ) (lo hi : B → ℕ),
      let A := IntervalFlags.Literal n
      let ps := fun b => IntervalFlags.intervalPoly n (lo b) (hi b)
      ∀ (signs : Bank.Poly ((A ⊕ B) ⊕ L)) (flips : L → Bank.Poly (A ⊕ B))
        (d : ℕ) (_ : Bank.degreeLE signs d) (_ : ∀ l, Bank.degreeLE (flips l) d),
      ∃ (R : Paper.Composition.Register) (p : Program (((A ⊕ B) ⊕ L) ⊕ R.Wire)),
        depth p ≤ 280 * Manuscript.depthBound + 982 ∧
        Fintype.card R.Wire ≤ Fintype.card B * (2*(n+1)) * (C*(n+6)^E) +
          (signs.length + (CoherentWrite.polynomial flips CoherentWrite.controls).length) *
            (D*(d+6)^F) ∧
        ∀ ψ : Ket (A ⊕ L), run p (cleanInput (zeroFlags ψ)) = cleanInput (zeroFlags fun x =>
          let a := x ∘ Sum.inl
          let af := Sum.elim a (CoherentWrite.values ps a)
          let y := CoherentWrite.move (CoherentWrite.values flips) CoherentWrite.controls
            (Sum.elim af (x ∘ Sum.inr))
          Slots.phase (Bank.eval signs y) * ψ (Sum.elim a (y ∘ Sum.inr))) := by
  obtain ⟨C,E,H⟩ := IntervalFlags.native_interval_flags
  obtain ⟨D,F,J⟩ := native_signed_write
  refine ⟨C,E,D,F,?_⟩
  intro B L _ _ _ _ n lo hi A ps signs flips d hs hf
  obtain ⟨R,p,pd,pw,pe,_⟩ := H n lo hi
  obtain ⟨S,q,qd,qw,qe⟩ := J signs flips d hs hf
  let m := CoherentWrite.move (CoherentWrite.values ps) CoherentWrite.controls
  obtain ⟨u,G,ud,ug,uk,ue⟩ := Manuscript.Classical.place_phased
    (Function.Embedding.inl : A ⊕ B ↪ (A ⊕ B) ⊕ L) p m 1 (by simpa using pe)
  have eu (ψ : Ket ((A ⊕ B) ⊕ L)) : run u (cleanInput ψ) = cleanInput (ψ ∘ G) := by
    simpa using ue ψ
  let T : Paper.Composition.Register := ⟨R.Wire ⊕ S.Wire,inferInstance,inferInstance⟩
  let first := onSharedData u q
  let last := onSharedData u ([] : Program (((A ⊕ B) ⊕ L) ⊕ S.Wire))
  refine ⟨T,first ++ last,?_,?_,?_⟩
  · rw [show depth (first ++ last) = depth first + depth last from List.length_append,
      onSharedData_depth,onSharedData_depth,ud]
    change depth p + depth q + (depth p + 0) ≤ _
    omega
  · change Fintype.card (R.Wire ⊕ S.Wire) ≤ _
    rw [Fintype.card_sum]
    simp only [Fintype.card_sum] at pw
    exact Nat.add_le_add (Nat.le_of_add_le_add_left pw) qw
  · intro ψ
    rw [run_append,onSharedData_exact _ _ _ _ eu qe,
      onSharedData_exact _ _ _ id eu (fun _ => run_nil _)]
    apply congrArg cleanInput
    funext x
    have left (v : ((A ⊕ B) ⊕ L) → Bool) : G v ∘ Sum.inl = m (v ∘ Sum.inl) := ug v
    have right (v : ((A ⊕ B) ⊕ L) → Bool) : G v ∘ Sum.inr = v ∘ Sum.inr := by
      funext l
      exact uk v (.inr l) (by rintro ⟨j,h⟩; cases h)
    let flip := CoherentWrite.move (CoherentWrite.values flips) CoherentWrite.controls
    have fl (v : ((A ⊕ B) ⊕ L) → Bool) : flip v ∘ Sum.inl = v ∘ Sum.inl := rfl
    have twice (v : A ⊕ B → Bool) : m (m v) = v := by
      funext j
      cases j with
      | inl a => rfl
      | inr b =>
        let t := if b ∈ CoherentWrite.controls then CoherentWrite.values ps (v ∘ Sum.inl) b
          else false
        change xor (xor (v (.inr b)) t) t = v (.inr b)
        cases v (.inr b) <;> cases t <;> rfl
    have config : G (flip (G x)) ∘ Sum.inl = x ∘ Sum.inl := by
      rw [left,fl,left,twice]
    have data : G (flip (G x)) ∘ Sum.inr = flip (G x) ∘ Sum.inr := right _
    change Slots.phase (Bank.eval signs (flip (G x))) * zeroFlags ψ (G (flip (G x))) = _
    simp only [zeroFlags,← Function.comp_assoc,config,data]
    by_cases hz : (x ∘ Sum.inl) ∘ Sum.inr = (fun _ => false)
    · have hG : G x = Sum.elim (Sum.elim (x ∘ Sum.inl ∘ Sum.inl)
          (CoherentWrite.values ps (x ∘ Sum.inl ∘ Sum.inl))) (x ∘ Sum.inr) := by
        funext j
        rcases j with (a|b)|l
        · exact congrFun (left x) (.inl a)
        · have hb := congrFun (left x) (.inr b)
          have z : x (.inl (.inr b)) = false := congrFun hz b
          simpa [m,CoherentWrite.move,CoherentWrite.controls,Function.comp_def,z] using hb
        · exact congrFun (right x) l
      rw [ite_eq_left hz,ite_eq_left hz,hG]
      rfl
    · rw [ite_eq_right hz,ite_eq_right hz,mul_zero]

/-- Gate each branch polynomial by its own flag and add the rows over
the Boolean field. This representation uses occurrences of flags,
without any dependence on the lengths of the associated intervals. -/
def maskedBank {B W : Type} (flag : B → W) (rows : B → Bank.Poly W)
    (indices : List B) : Bank.Poly W :=
  Bank.sum (indices.map fun b => Bank.mul (Bank.lit (flag b)) (rows b))

theorem maskedBank_length {B W : Type} (flag : B → W) (rows : B → Bank.Poly W)
    (indices : List B) (k : ℕ) (size : ∀ b, (rows b).length ≤ k) :
    (maskedBank flag rows indices).length ≤ indices.length*k := by
  induction indices with
  | nil => simp [maskedBank,Bank.sum]
  | cons b bs ih =>
    change (Bank.mul (Bank.lit (flag b)) (rows b) ++ maskedBank flag rows bs).length ≤ _
    simp only [List.length_append,List.length_cons,Nat.succ_mul]
    have eq : (Bank.mul (Bank.lit (flag b)) (rows b)).length = (rows b).length := by
      simp [Bank.mul,Bank.lit]
    rw [eq,add_comm]
    exact Nat.add_le_add ih (size b)

theorem maskedBank_degree {B W : Type} (flag : B → W) (rows : B → Bank.Poly W)
    (indices : List B) (d : ℕ) (degree : ∀ b, Bank.degreeLE (rows b) d) :
    Bank.degreeLE (maskedBank flag rows indices) (1+d) := by
  apply Bank.degree_sum
  intro p hp
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hp
  exact Bank.degree_mul (Bank.degree_lit _) (degree b)

theorem maskedBank_one_hot {B W : Type} (flag : B → W) (rows : B → Bank.Poly W)
    (indices : List B) (x : W → Bool) (chosen : B) (nd : indices.Nodup)
    (active : ∀ b ∈ indices, x (flag b) = true ↔ b = chosen) (mem : chosen ∈ indices) :
    Bank.eval (maskedBank flag rows indices) x = Bank.eval (rows chosen) x := by
  induction indices with
  | nil => simp at mem
  | cons b bs ih =>
    change Bank.eval
      (Bank.mul (Bank.lit (flag b)) (rows b) ++ maskedBank flag rows bs) x = _
    rw [Bank.eval_add,Bank.eval_mul,Bank.eval_lit]
    have head := active b (by simp)
    have tail : ∀ j ∈ bs, x (flag j) = true ↔ j = chosen :=
      fun j hj => active j (List.mem_cons_of_mem _ hj)
    rcases List.nodup_cons.mp nd with ⟨notmem,nd⟩
    by_cases h : b = chosen
    · subst b
      rw [head.mpr rfl]
      have off : ∀ j ∈ bs, x (flag j) = false := by
        intro j hj
        cases e : x (flag j)
        · rfl
        · exact False.elim (notmem ((tail j hj).mp e ▸ hj))
      have all_off {cs : List B} (ho : ∀ j ∈ cs, x (flag j) = false) :
          Bank.eval (maskedBank flag rows cs) x = false := by
        induction cs with
        | nil => rfl
        | cons j cs hj =>
          change Bank.eval
            (Bank.mul (Bank.lit (flag j)) (rows j) ++ maskedBank flag rows cs) x = _
          rw [Bank.eval_add,Bank.eval_mul,Bank.eval_lit,ho j (by simp),
            hj (fun k hk => ho k (List.mem_cons_of_mem _ hk))]
          rfl
      rw [all_off off]
      simp
    · have off : x (flag b) = false := by
        cases e : x (flag b)
        · rfl
        · exact False.elim (h (head.mp e))
      rw [off,ih nd tail ((List.mem_cons.mp mem).resolve_left (Ne.symm h))]
      simp

/-- A real signed Pauli applies its sign and Z mask before its X mask. -/
structure RealPauli (L : Type) where
  negative : Bool
  xMask : L → Bool
  zMask : L → Bool

def RealPauli.signRow {L W : Type} [Fintype L] (P : RealPauli L) (wire : L → W) :
    Bank.Poly W :=
  (if P.negative then [[]] else []) ++
    ((Finset.univ.toList.filter P.zMask).map fun l => [wire l])

theorem RealPauli.signRow_length {L W : Type} [Fintype L] (P : RealPauli L) (wire : L → W) :
    (P.signRow wire).length ≤ 1 + Fintype.card L := by
  have h := List.length_filter_le P.zMask (Finset.univ.toList : List L)
  simp only [Finset.length_toList,Finset.card_univ] at h
  simp only [RealPauli.signRow,List.length_append,List.length_map]
  cases P.negative <;> simp <;> omega

theorem RealPauli.signRow_degree {L W : Type} [Fintype L] (P : RealPauli L) (wire : L → W) :
    Bank.degreeLE (P.signRow wire) 1 := by
  apply Bank.degree_add
  · cases P.negative <;> simp [Bank.degreeLE]
  · intro t h
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp h
    simp

/-- On one-hot flags, the masked banks implement the selected Pauli's
shift and diagonal sign. The row counts depend on the number of
intervals and data bits. -/
theorem signed_pauli_banks {A B L : Type} [Fintype L] [DecidableEq L]
    (P : B → RealPauli L) (indices : List B) (nd : indices.Nodup) :
    let signs := maskedBank (fun b => Sum.inl (Sum.inr b))
      (fun b => (P b).signRow (W := (A ⊕ B) ⊕ L) Sum.inr) indices
    let flips := fun l => maskedBank (Sum.inr : B → A ⊕ B)
      (fun b => if (P b).xMask l then [[]] else []) indices
    Bank.degreeLE signs 2 ∧ (∀ l, Bank.degreeLE (flips l) 1) ∧
    signs.length ≤ indices.length*(1+Fintype.card L) ∧
    (∀ l, (flips l).length ≤ indices.length) ∧
    ∀ (af : A ⊕ B → Bool) (out : L → Bool) (b : B), b ∈ indices →
      (∀ j ∈ indices, af (.inr j) = true ↔ j = b) →
      let y := CoherentWrite.move (CoherentWrite.values flips) CoherentWrite.controls
        (Sum.elim af out)
      (y ∘ Sum.inr = fun l => xor (out l) ((P b).xMask l)) ∧
      Bank.eval signs y = Bank.eval ((P b).signRow Sum.inr) y := by
  intro signs flips
  have fdeg (l : L) (b : B) :
      Bank.degreeLE (if (P b).xMask l then ([[]] : Bank.Poly (A ⊕ B)) else []) 0 := by
    cases (P b).xMask l <;> simp [Bank.degreeLE]
  refine ⟨maskedBank_degree _ _ _ 1 (fun b => (P b).signRow_degree _),
    fun l => maskedBank_degree _ _ _ 0 (fdeg l),
    maskedBank_length _ _ _ _ (fun b => (P b).signRow_length _),?_,?_⟩
  · intro l
    simpa using maskedBank_length (Sum.inr : B → A ⊕ B)
      (fun b => if (P b).xMask l then [[]] else []) indices 1
      (fun b => by cases (P b).xMask l <;> simp)
  intro af out b mem active y
  have flag (j : B) : y (.inl (.inr j)) = af (.inr j) := rfl
  refine ⟨?_,maskedBank_one_hot _ _ _ y b nd (fun j hj => by rw [flag]; exact active j hj) mem⟩
  funext l
  have f := maskedBank_one_hot (Sum.inr : B → A ⊕ B)
    (fun j => if (P j).xMask l then [[]] else []) indices af b nd active mem
  have h : Bank.eval (flips l) af = (P b).xMask l := by
    rw [show Bank.eval (flips l) af = _ from f]
    cases (P b).xMask l <;> simp [Bank.eval]
  simp [y,CoherentWrite.move,CoherentWrite.values,CoherentWrite.controls,h]

end
end DepthReduction.Exact.SmallRegister.FlagDispatch

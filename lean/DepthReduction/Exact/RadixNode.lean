module

public import DepthReduction.Exact.SuppliedCircuit

/-! # Exact native XOR write for a scheduled radix-loop node -/

@[expose] public section

namespace DepthReduction.Exact.RadixNode

open Circuit

noncomputable section

set_option synthInstance.maxSize 512

open RadixColumn SumCosetPrep WeightProbe BigOperators

abbrev Digits (b r : ℕ) := Fin r × Fin (2^b) × Fin b
abbrev Output (b r : ℕ) := Fin r × Fin b
abbrev Scratch (b r : ℕ) := (Fin (r+1) × Fin b) ⊕ Output b r
abbrev Core (b r : ℕ) := Digits b r ⊕ Scratch b r

def carryWire {b r : ℕ} (i : Fin (r+1)) (j : Fin b) : Core b r := .inr (.inl (i,j))
def resultWire {b r : ℕ} (i : Fin r) (j : Fin b) : Core b r := .inr (.inr (i,j))

def splitOutput (b : ℕ) : Out b ≃ Fin b ⊕ Fin b :=
  (finCongr (by omega : 2*b = b+b)).trans finSumFinEquiv.symm

def inputPort {b r : ℕ} (i : Fin r) (j : ColumnInput b) : Core b r :=
  Fin.cases (carryWire i.castSucc j.2) (fun k => .inl (i,k,j.2)) j.1

def outputPort {b r : ℕ} (i : Fin r) (j : Out b) : Core b r :=
  Sum.elim (resultWire i) (carryWire i.succ) (splitOutput b j)

def port {b r : ℕ} (i : Fin r) : StateWire b → Core b r :=
  Sum.elim (inputPort i) (outputPort i)

private def decodePort {b r : ℕ} (i : Fin r) : Core b r → StateWire b
  | .inl (_,k,j) => .inl (k.succ,j)
  | .inr (.inl (k,j)) =>
    if k = i.castSucc then .inl (0,j) else .inr ((splitOutput b).symm (.inr j))
  | .inr (.inr (_,j)) => .inr ((splitOutput b).symm (.inl j))

private theorem succ_ne_castSucc {r : ℕ} (i : Fin r) : i.succ ≠ i.castSucc := by
  intro h
  have eq := congrArg Fin.val h
  simp at eq

theorem port_injective {b r : ℕ} (i : Fin r) : Function.Injective (port (b := b) i) := by
  have undo : Function.LeftInverse (decodePort i) (port (b := b) i) := by
    intro w
    rcases w with ⟨k,j⟩ | j
    · refine Fin.cases ?_ (fun k => ?_) k
      · simp [port, inputPort, carryWire, decodePort]
      · rfl
    · generalize eq : splitOutput b j = w
      have back := (congrArg (splitOutput b).symm eq).symm
      rw [Equiv.symm_apply_apply] at back
      rcases w with k | k
      · simpa [port, outputPort, resultWire, decodePort, eq] using back
      · simpa [port, outputPort, carryWire, decodePort, eq, succ_ne_castSucc] using back
  exact undo.injective

def localMove {b : ℕ} (x : StateWire b → Bool) : StateWire b → Bool :=
  Sum.elim (x ∘ Sum.inl) fun j =>
    xor (x (.inr j)) ((weight (duplicate (x ∘ Sum.inl))).testBit j.val)

theorem localMove_involutive (b : ℕ) : Function.Involutive (localMove (b := b)) := by
  intro x
  funext j
  cases j with
  | inl j => rfl
  | inr j =>
    change xor (xor (x (.inr j)) _) _ = _
    have h : localMove x ∘ Sum.inl = x ∘ Sum.inl := rfl
    rw [h]
    simp

def stepCount {b r : ℕ} (i : Fin r) (x : Core b r → Bool) : ℕ :=
  weight (duplicate (x ∘ inputPort i))

/-- An embedded step leaves exactly the other coordinates alone and
adds the selected column count into its low and high scratch digits. -/
def IsStep {b r : ℕ} (i : Fin r) (g : Equiv.Perm (Core b r → Bool)) : Prop :=
  (∀ x, g x ∘ port i = localMove (x ∘ port i)) ∧
  ∀ x j, j ∉ Set.range (port i) → g x j = x j

theorem placed_step {b r : ℕ} (i : Fin r) (w : ColumnWork b)
    (p : Program (StateWire b ⊕ Resource w))
    (hp : ∀ ψ, run p (tensor ψ (resource w)) = tensor (result ψ) (resource w)) :
    ∃ (q : Program (Core b r ⊕ Resource w)) (g : Equiv.Perm (Core b r → Bool)),
      depth q = depth p ∧ IsStep i g ∧
      ∀ ψ, run q (tensor ψ (resource w)) = tensor (ψ ∘ g.symm) (resource w) := by
  let e : StateWire b ↪ Core b r := ⟨port i, port_injective i⟩
  obtain ⟨q, g, d, hg, other, eq⟩ := place e p localMove (resource w) hp
  have invol : Function.Involutive g := by
    intro x
    funext j
    by_cases h : j ∈ Set.range e
    · obtain ⟨k, rfl⟩ := h
      have hh : g (g x) ∘ e = x ∘ e := by rw [hg, hg, localMove_involutive]
      exact congrFun hh k
    · rw [other _ _ h, other _ _ h]
  exact ⟨q, ⟨g, g, invol, invol⟩, d, ⟨hg, other⟩, eq⟩

private theorem low_index (b : ℕ) (j : Fin b) : ((splitOutput b).symm (.inl j)).val = j.val := by
  simp [splitOutput, finSumFinEquiv_apply_left]

private theorem high_index (b : ℕ) (j : Fin b) :
    ((splitOutput b).symm (.inr j)).val = b + j.val := by
  simp [splitOutput, finSumFinEquiv_apply_right, Nat.add_comm]

theorem IsStep.input_fixed {b r : ℕ} {i : Fin r} {g : Equiv.Perm (Core b r → Bool)}
    (h : IsStep i g) (x : Core b r → Bool) (k : Digits b r) : g x (.inl k) = x (.inl k) := by
  obtain ⟨t,v,j⟩ := k
  by_cases eq : t = i
  · subst t
    exact congrFun (h.1 x) (.inl (v.succ,j))
  · apply h.2
    rintro ⟨s, hs⟩
    rcases s with ⟨k,q⟩ | q
    · revert hs
      refine Fin.cases ?_ (fun l => ?_) k
      · simp [port, inputPort, carryWire]
      · simp [port, inputPort, Ne.symm eq]
    · unfold port outputPort at hs
      cases he : splitOutput b q <;> simp [he, resultWire, carryWire] at hs

theorem IsStep.low {b r : ℕ} {i : Fin r} {g : Equiv.Perm (Core b r → Bool)}
    (h : IsStep i g) (x : Core b r → Bool) (j : Fin b) :
    g x (resultWire i j) = xor (x (resultWire i j)) ((stepCount i x).testBit j.val) := by
  have a := congrFun (h.1 x) (.inr ((splitOutput b).symm (.inl j)))
  simpa [port, outputPort, localMove, stepCount, Function.comp_def, low_index] using a

theorem IsStep.high {b r : ℕ} {i : Fin r} {g : Equiv.Perm (Core b r → Bool)}
    (h : IsStep i g) (x : Core b r → Bool) (j : Fin b) :
    g x (carryWire i.succ j) = xor (x (carryWire i.succ j)) ((stepCount i x).testBit (b+j.val)) := by
  have a := congrFun (h.1 x) (.inr ((splitOutput b).symm (.inr j)))
  simpa [port, outputPort, localMove, stepCount, Function.comp_def, high_index] using a

theorem IsStep.low_fixed {b r : ℕ} {i t : Fin r} {g : Equiv.Perm (Core b r → Bool)}
    (h : IsStep i g) (ne : t ≠ i) (x : Core b r → Bool) (j : Fin b) :
    g x (resultWire t j) = x (resultWire t j) := by
  apply h.2
  rintro ⟨s, hs⟩
  rcases s with ⟨k,q⟩ | q
  · revert hs
    refine Fin.cases ?_ (fun l => ?_) k <;> simp [port, inputPort, resultWire, carryWire]
  · unfold port outputPort at hs
    cases he : splitOutput b q <;> simp [he, resultWire, carryWire, Ne.symm ne] at hs

theorem IsStep.carry_fixed {b r : ℕ} {i : Fin r} {t : Fin (r+1)}
    {g : Equiv.Perm (Core b r → Bool)}
    (h : IsStep i g) (ne : t ≠ i.succ) (x : Core b r → Bool) (j : Fin b) :
    g x (carryWire t j) = x (carryWire t j) := by
  by_cases eq : t = i.castSucc
  · subst t
    exact congrFun (h.1 x) (.inl (0,j))
  · apply h.2
    rintro ⟨s, hs⟩
    rcases s with ⟨k,q⟩ | q
    · revert hs
      refine Fin.cases ?_ (fun l => ?_) k <;> simp [port, inputPort, carryWire, Ne.symm eq]
    · unfold port outputPort at hs
      cases he : splitOutput b q <;> simp [he, resultWire, carryWire, Ne.symm ne] at hs


def prefixPerm {b r : ℕ} (g : Fin r → Equiv.Perm (Core b r → Bool)) :
    ℕ → Equiv.Perm (Core b r → Bool)
  | 0 => Equiv.refl _
  | n+1 => if h : n < r then (prefixPerm g n).trans (g ⟨n,h⟩) else prefixPerm g n

def prefixProgram {r : ℕ}
    (X : Type) [DecidableEq X] (p : Fin r → Program X) : ℕ → Program X
  | 0 => []
  | n+1 => if h : n < r then prefixProgram X p n ++ p ⟨n,h⟩
      else prefixProgram X p n

theorem prefix_exact {b r : ℕ} {A : Type} [DecidableEq A]
    (p : Fin r → Program (Core b r ⊕ A)) (g : Fin r → Equiv.Perm (Core b r → Bool))
    (ρ : Ket A) (hp : ∀ i ψ, run (p i) (tensor ψ ρ) = tensor (ψ ∘ (g i).symm) ρ)
    (n : ℕ) (ψ : Ket (Core b r)) :
    run (prefixProgram (Core b r ⊕ A) p n) (tensor ψ ρ) =
      tensor (ψ ∘ (prefixPerm g n).symm) ρ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : n < r
    · rw [prefixProgram, prefixPerm, dite_eq_left h, dite_eq_left h, run_append, ih, hp]
      rfl
    · rw [prefixProgram, prefixPerm, dite_eq_right h, dite_eq_right h, ih]

theorem prefix_depth {r : ℕ} {X : Type} [DecidableEq X] (p : Fin r → Program X)
    (D : ℕ) (h : ∀ i, depth (p i) ≤ D) (n : ℕ) :
    depth (prefixProgram X p n) ≤ n*D := by
  induction n with
  | zero => simp [prefixProgram, depth]
  | succ n ih =>
    by_cases lt : n < r
    · rw [prefixProgram, dite_eq_left lt]
      have step := h ⟨n,lt⟩
      simp only [depth, List.length_append, Nat.succ_mul] at ih step ⊢
      omega
    · rw [prefixProgram, dite_eq_right lt, Nat.succ_mul]
      exact ih.trans (Nat.le_add_right _ _)

/-- Assemble one placed column per digit, reuse the supplied resource,
then copy the low digits and reverse the full schedule. -/
theorem scheduled_with {b : ℕ} (r : ℕ) (w : ColumnWork b)
    (p : Program (StateWire b ⊕ Resource w))
    (db : depth p ≤ 30 * Manuscript.depthBound + 119)
    (exactP : ∀ ψ, run p (tensor ψ (resource w)) = tensor (result ψ) (resource w)) :
    ∃ (p : Program ((Digits b r ⊕ Output b r) ⊕ (Scratch b r ⊕ Resource w)))
      (g : Fin r → Equiv.Perm (Core b r → Bool)),
      (∀ i, IsStep i (g i)) ∧ depth p ≤ 5 * (r * (30 * Manuscript.depthBound + 119)) + 1 ∧
      ∀ ψ : Ket (Digits b r ⊕ Output b r),
        run p (tensor ψ (tensor (NativeBank.basis (fun _ => false)) (resource w))) =
          tensor (ψ ∘ outputMove (prefixPerm g r) (fun j => resultWire j.1 j.2))
            (tensor (NativeBank.basis (fun _ => false)) (resource w)) := by
  have each (i : Fin r) := placed_step i w p exactP
  choose ps g exactStep using each
  let prep := prefixProgram (Core b r ⊕ Resource w) ps r
  have dep := prefix_depth ps (30 * Manuscript.depthBound + 119) (fun i => ((exactStep i).1).le.trans db) r
  obtain ⟨q, d, hq⟩ := xor_from_compute prep (prefixPerm g r) (fun j : Output b r => resultWire j.1 j.2)
    (resource w) (prefix_exact ps g _ (fun i => (exactStep i).2.2) r)
  exact ⟨q, g, fun i => (exactStep i).2.1, d.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ dep) _), hq⟩


/-- Assemble one placed column per digit, reuse the supplied resource,
then copy the low digits and reverse the full schedule. -/
theorem scheduled_xor (b r : ℕ) :
    ∃ (w : ColumnWork b) (p : Program ((Digits b r ⊕ Output b r) ⊕ (Scratch b r ⊕ Resource w)))
      (g : Fin r → Equiv.Perm (Core b r → Bool)),
      (∀ i, IsStep i (g i)) ∧ depth p ≤ 5 * (r * (30 * Manuscript.depthBound + 119)) + 1 ∧
      ∀ ψ : Ket (Digits b r ⊕ Output b r),
        run p (tensor ψ (tensor (NativeBank.basis (fun _ => false)) (resource w))) =
          tensor (ψ ∘ outputMove (prefixPerm g r) (fun j => resultWire j.1 j.2))
            (tensor (NativeBank.basis (fun _ => false)) (resource w)) := by
  obtain ⟨w, p, d, eq⟩ := tensor_circuit b
  obtain ⟨q,g,step,dep,act⟩ := scheduled_with r w p d eq
  exact ⟨w,q,g,step,dep,act⟩

abbrev DigitTable (b r : ℕ) := Fin r → Fin (2^b) → Fin (2^b)

def encodeDigits {b r : ℕ} (d : DigitTable b r) (i : Digits b r) : Bool :=
  (d i.1 i.2.1).val.testBit i.2.2.val

def columnSum {b r : ℕ} (d : DigitTable b r) (n : ℕ) : ℕ :=
  if h : n < r then ∑ k, (d ⟨n,h⟩ k).val else 0

def carryFrom {b r : ℕ} (d : DigitTable b r) (c : ℕ) : ℕ → ℕ
  | 0 => c
  | n+1 => (columnSum d n + carryFrom d c n) / 2^b

abbrev carryChain {b r : ℕ} (d : DigitTable b r) := carryFrom d 0

def digitCount {b r : ℕ} (d : DigitTable b r) (n : ℕ) : ℕ :=
  columnSum d n + carryChain d n

theorem carryChain_lt {b r : ℕ} (d : DigitTable b r) (n : ℕ) :
    carryChain d n < 2^b := by
  induction n with
  | zero => exact Nat.two_pow_pos b
  | succ n ih =>
    change (columnSum d n + carryChain d n) / 2^b < 2^b
    by_cases h : n < r
    · have hStep := radix_step (2^b) (Nat.two_pow_pos b)
        (fun k => (d ⟨n,h⟩ k).val) (carryChain d n) ih
      rw [columnSum, dite_eq_left h]
      simpa only [
        Nat.mod_eq_of_lt (Fin.isLt (d ⟨n,h⟩ _))] using hStep.1
    · rw [columnSum, dite_eq_right h, zero_add, Nat.div_eq_of_lt ih]
      exact Nat.two_pow_pos b

def Trace {b r : ℕ} (d : DigitTable b r) (n : ℕ) (x : Core b r → Bool) : Prop :=
  (∀ j : Digits b r, x (.inl j) = encodeDigits d j) ∧
  (∀ (i : Fin (r+1)) (j : Fin b), x (carryWire i j) =
    if i.val ≤ n then (carryChain d i.val).testBit j.val else false) ∧
  (∀ (i : Fin r) (j : Fin b), x (resultWire i j) =
    if i.val < n then (digitCount d i.val).testBit j.val else false)

private theorem countTrace {b r : ℕ} (d : DigitTable b r) (i : Fin r)
    (x : Core b r → Bool) (h : Trace d i.val x) :
    stepCount i x = digitCount d i.val := by
  let a : Fin (2^b+1) → Fin (2^b) :=
    Fin.cons ⟨carryChain d i.val, carryChain_lt d _⟩ (d i)
  have coords : (x ∘ inputPort i) = fun j => (a j.1).val.testBit j.2.val := by
    funext j
    obtain ⟨k,l⟩ := j
    refine Fin.cases ?_ (fun k => ?_) k
    · change x (carryWire i.castSucc l) = (a 0).val.testBit l.val
      rw [h.2.1]
      simp [a]
    · exact h.1 (i,k,l)
  unfold stepCount digitCount columnSum
  rw [coords, count_of_digits, dite_eq_left i.isLt, Fin.sum_univ_succ]
  simp [a, Nat.add_comm]

private theorem traceStep {b r : ℕ} (d : DigitTable b r) (i : Fin r)
    (g : Equiv.Perm (Core b r → Bool)) (hg : IsStep i g)
    (x : Core b r → Bool) (tr : Trace d i.val x) : Trace d (i.val+1) (g x) := by
  have cnt := countTrace d i x tr
  refine ⟨fun j => (hg.input_fixed x j).trans (tr.1 j), ?_, ?_⟩
  · intro j l
    by_cases h : j = i.succ
    · subst j
      rw [hg.high, cnt, tr.2.1]
      have nle : ¬i.succ.val ≤ i.val := by simp
      have le : i.succ.val ≤ i.val+1 := by simp
      rw [ite_eq_right nle, ite_eq_left le, Bool.false_xor]
      exact (split_count_bits b (digitCount d i.val) l).2.symm
    · rw [hg.carry_fixed h, tr.2.1]
      have neq : j.val ≠ i.val+1 := fun eq => h (Fin.ext eq)
      by_cases le : j.val ≤ i.val
      · simp [le, show j.val ≤ i.val+1 by omega]
      · simp [le, show ¬j.val ≤ i.val+1 by omega]
  · intro j l
    by_cases h : j = i
    · subst j
      rw [hg.low, cnt, tr.2.2]
      simp
    · rw [hg.low_fixed h, tr.2.2]
      have neq : j.val ≠ i.val := fun eq => h (Fin.ext eq)
      by_cases lt : j.val < i.val
      · simp [lt, show j.val < i.val+1 by omega]
      · simp [lt, show ¬j.val < i.val+1 by omega]

/-- At every boundary the finished low digits and the current carry have
their arithmetic values, and all future digit buffers are still zero. -/
theorem tracePrefix {b r : ℕ} (d : DigitTable b r) (g : Fin r → Equiv.Perm (Core b r → Bool))
    (h : ∀ i, IsStep i (g i)) (n : ℕ) (hn : n ≤ r) :
    Trace d n (prefixPerm g n (Sum.elim (encodeDigits d) (fun _ => false))) := by
  induction n with
  | zero =>
    refine ⟨fun _ => rfl, ?_, fun i j => by simp [prefixPerm, resultWire]⟩
    intro i j
    by_cases h : i.val ≤ 0
    · have q : i.val = 0 := by omega
      simp [prefixPerm, carryFrom, carryWire, q]
    · simp [prefixPerm, carryWire, h]
  | succ n ih =>
    have lt : n < r := by omega
    rw [prefixPerm, dite_eq_left lt]
    exact traceStep d ⟨n,lt⟩ _ (h _) _ (ih (by omega))


/-- Read a little-endian operand from its radix digits. -/
def operand {b : ℕ} : {r : ℕ} → DigitTable b r → Fin (2^b) → ℕ
  | 0, _, _ => 0
  | _+1, d, j => (d 0 j).val + 2^b * operand (fun i => d i.succ) j

private theorem operand_low {b r : ℕ} (d : DigitTable b (r+1)) (j : Fin (2^b)) :
    operand d j % 2^b = (d 0 j).val := by
  rw [operand, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (d 0 j).isLt]

private theorem operand_high {b r : ℕ} (d : DigitTable b (r+1)) (j : Fin (2^b)) :
    operand d j / 2^b = operand (fun i => d i.succ) j := by
  rw [operand, Nat.add_mul_div_left _ _ (Nat.two_pow_pos b), Nat.div_eq_of_lt (d 0 j).isLt, zero_add]

private theorem sum_shift {b r : ℕ} (d : DigitTable b (r+1)) (n : ℕ) :
    columnSum d (n+1) = columnSum (fun i : Fin r => d i.succ) n := by
  by_cases h : n < r
  · rw [columnSum, columnSum, dite_eq_left (by omega : n+1 < r+1), dite_eq_left h]
    rfl
  · rw [columnSum, columnSum, dite_eq_right (by omega : ¬n+1 < r+1), dite_eq_right h]

private theorem carry_shift {b r : ℕ} (d : DigitTable b (r+1)) (c n : ℕ) :
    carryFrom d c (n+1) =
      carryFrom (fun i : Fin r => d i.succ) ((columnSum d 0+c)/2^b) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (columnSum d (n+1) + carryFrom d c (n+1)) / 2^b =
      (columnSum (fun i : Fin r => d i.succ) n +
        carryFrom (fun i : Fin r => d i.succ) ((columnSum d 0+c)/2^b) n) / 2^b
    rw [sum_shift, ih]

private theorem bit_tail (b a z n : ℕ) (l : Fin b) (ha : a < 2^b) :
    (a + 2^b*z).testBit (b*(n+1)+l.val) = z.testBit (b*n+l.val) := by
  have h : (a + 2^b*z) / 2^b = z := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos b), Nat.div_eq_of_lt ha, zero_add]
  rw [show b*(n+1)+l.val = b+(b*n+l.val) by ring, ← Nat.testBit_shiftRight,
    Nat.shiftRight_eq_div_pow, h]

private theorem bit_first (b a z : ℕ) (l : Fin b) :
    (a + 2^b*z).testBit l.val = a.testBit l.val := by
  have hl (t : ℕ) : (t % 2^b).testBit l.val = t.testBit l.val := by
    simp [Nat.testBit_mod_two_pow, l.isLt]
  rw [← hl (a + 2^b*z), Nat.add_mul_mod_self_left, hl]

/-- Identify each bit of the column trace with the native radix-loop
arithmetic, including the truncated last carry. -/
theorem radixLoop_bit {b r : ℕ} (d : DigitTable b r) (c : ℕ) (i : Fin r) (l : Fin b) :
    (radixLoop (2^b) r (operand d) c).testBit (b*i.val+l.val) =
      (columnSum d i.val + carryFrom d c i.val).testBit l.val := by
  induction r generalizing c with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    let tail : DigitTable b r := fun i => d i.succ
    let low := columnSum d 0 + c
    have cols : (∑ j, operand d j % 2^b) + c = low := by
      simp only [operand_low, low, columnSum, dite_eq_left (Nat.zero_lt_succ r)]
      rfl
    have words : (fun j => operand d j / 2^b) = operand tail := funext (operand_high d)
    rw [radixLoop, cols, words]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add, carryFrom]
      rw [bit_first]
      exact (split_count_bits b low l).1
    · change (low % 2^b + 2^b * radixLoop (2^b) r (operand tail) (low / 2^b)).testBit
        (b*(j.val+1)+l.val) = _
      rw [bit_tail b _ _ j.val l (Nat.mod_lt _ (Nat.two_pow_pos b)), ih tail _ j]
      rw [show j.succ.val = j.val+1 from rfl, sum_shift, carry_shift]


def decodeDigits {b r : ℕ} (x : Digits b r → Bool) : DigitTable b r := fun i j =>
  let z := (Catalyst.Encoding.binary b).symm (fun l => x (i,j,l))
  ⟨z.val, ZMod.val_lt z⟩

theorem encode_decode {b r : ℕ} (x : Digits b r → Bool) : encodeDigits (decodeDigits x) = x := by
  funext i
  obtain ⟨d,j,l⟩ := i
  let z := (Catalyst.Encoding.binary b).symm (fun v => x (d,j,v))
  change z.val.testBit l.val = x (d,j,l)
  rw [← WeightProbe.toWord_val b z, BitVec.testBit_toNat, WeightProbe.toWord_bits,
    show Catalyst.Encoding.binary b z = (fun v => x (d,j,v)) from Equiv.apply_symm_apply _ _]

/-- XOR the low `r` radix digits of the sum into the target. -/
def radixMove {b r : ℕ} (x : Digits b r ⊕ Output b r → Bool) :
    Digits b r ⊕ Output b r → Bool :=
  Sum.elim (x ∘ Sum.inl) fun j => xor (x (.inr j))
    ((radixLoop (2^b) r (operand (decodeDigits (x ∘ Sum.inl))) 0).testBit (b*j.1.val+j.2.val))

theorem schedule_result {b r : ℕ} (g : Fin r → Equiv.Perm (Core b r → Bool))
    (h : ∀ i, IsStep i (g i)) : outputMove (prefixPerm g r) (fun j : Output b r => resultWire j.1 j.2) =
      radixMove := by
  funext x i
  rcases i with i | ⟨n,l⟩
  · rfl
  · let d := decodeDigits (x ∘ Sum.inl)
    have eq : encodeDigits d = x ∘ Sum.inl := encode_decode _
    have tr := (tracePrefix d g h r le_rfl).2.2 n l
    rw [eq, ite_eq_left n.isLt] at tr
    change xor (x (.inr (n,l))) (prefixPerm g r
      (Sum.elim (x ∘ Sum.inl) (fun _ => false)) (resultWire n l)) =
      xor (x (.inr (n,l))) ((radixLoop (2^b) r (operand d) 0).testBit (b*n.val+l.val))
    rw [tr, radixLoop_bit]
    rfl

/-- A clean native XOR write of one complete radix-loop node. The carry
and result buffers end at zero and the supplied column resource can
be reused by every digit, even on arbitrary superpositions. -/
theorem circuit (b r : ℕ) :
    ∃ (w : ColumnWork b) (p : Program ((Digits b r ⊕ Output b r) ⊕ (Scratch b r ⊕ Resource w))),
      depth p ≤ 5 * (r * (30 * Manuscript.depthBound + 119)) + 1 ∧
      ∀ ψ : Ket (Digits b r ⊕ Output b r),
        run p (tensor ψ (tensor (NativeBank.basis (fun _ => false)) (resource w))) =
          tensor (ψ ∘ radixMove) (tensor (NativeBank.basis (fun _ => false)) (resource w)) := by
  obtain ⟨w, p, g, step, dep, eq⟩ := scheduled_xor b r
  exact ⟨w, p, dep, fun ψ => by rw [eq, schedule_result g step]⟩

/-- The resource is reused across all columns, so its width bound
is independent of the number of digits in the node. -/
theorem circuit_polynomial :
    ∃ C E : ℕ, ∀ b r,
      ∃ (w : ColumnWork b) (p : Program ((Digits b r ⊕ Output b r) ⊕ (Scratch b r ⊕ Resource w))),
        depth p ≤ 5 * (r * (30 * Manuscript.depthBound + 119)) + 1 ∧
        Fintype.card (Resource w) ≤ C * (2^b+4)^E ∧
        ∀ ψ : Ket (Digits b r ⊕ Output b r),
          run p (tensor ψ (tensor (NativeBank.basis (fun _ => false)) (resource w))) =
            tensor (ψ ∘ radixMove) (tensor (NativeBank.basis (fun _ => false)) (resource w)) := by
  obtain ⟨C,E,h⟩ := tensor_circuit_polynomial
  refine ⟨C,E,fun b r => ?_⟩
  obtain ⟨w,p,dp,width,ep⟩ := h b
  obtain ⟨q,g,step,dq,eq⟩ := scheduled_with r w p dp ep
  exact ⟨w,q,dq,width,fun ψ => by rw [eq, schedule_result g step]⟩

/-- The word read by the node is the ordinary sum reduced modulo the
word size. -/
theorem radixMove_sum {b r : ℕ} (x : Digits b r ⊕ Output b r → Bool) (j : Output b r) :
    radixMove x (.inr j) = xor (x (.inr j))
      (((∑ k, operand (decodeDigits (x ∘ Sum.inl)) k) % (2^b)^r).testBit (b*j.1.val+j.2.val)) := by
  unfold radixMove
  rw [radixLoop_correct (2^b) r (Nat.two_pow_pos b) _ 0 (Nat.two_pow_pos b), Nat.add_zero]
  rfl


theorem operand_lt {b r : ℕ} (d : DigitTable b r) (j : Fin (2^b)) :
    operand d j < (2^b)^r := by
  induction r with
  | zero => simp [operand]
  | succ r ih =>
    rw [operand, pow_succ']
    have hl := (d 0 j).isLt
    have hh := ih (fun i => d i.succ)
    have le := Nat.mul_le_mul_left (2^b) hh
    rw [Nat.mul_succ] at le
    omega

theorem operand_bit {b r : ℕ} (d : DigitTable b r) (j : Fin (2^b)) (i : Fin r) (l : Fin b) :
    (operand d j).testBit (b*i.val+l.val) = (d i j).val.testBit l.val := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    rw [operand]
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add]
      exact bit_first b _ _ l
    · change ((d 0 j).val + 2^b * operand (fun i => d i.succ) j).testBit
        (b*(k.val+1)+l.val) = _
      rw [bit_tail b _ _ k.val l (d 0 j).isLt, ih (fun i => d i.succ) k]

/-- Read the natural value of a single little-endian radix word. -/
def wordValue {b r : ℕ} (x : Output b r → Bool) : ℕ :=
  operand (decodeDigits (fun i => x (i.1,i.2.2))) 0

theorem wordValue_lt {b r : ℕ} (x : Output b r → Bool) : wordValue x < (2^b)^r :=
  operand_lt _ _

theorem wordValue_bit {b r : ℕ} (x : Output b r → Bool) (i : Output b r) :
    (wordValue x).testBit (b*i.1.val+i.2.val) = x i := by
  obtain ⟨j,l⟩ := i
  unfold wordValue
  rw [operand_bit]
  exact congrFun (encode_decode (fun i : Digits b r => x (i.1,i.2.2))) (j,0,l)

theorem operand_wordValue {b r : ℕ} (x : Digits b r → Bool) (j : Fin (2^b)) :
    operand (decodeDigits x) j = wordValue (fun i => x (i.1,j,i.2)) := by
  unfold wordValue
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [operand, operand]
    congr 1
    exact congrArg (fun n : ℕ => 2^b*n) (ih (fun i => x (i.1.succ,i.2)))

private theorem word_bits_ext {b r n m : ℕ} (hn : n < (2^b)^r) (hm : m < (2^b)^r)
    (same : ∀ i : Output b r, n.testBit (b*i.1.val+i.2.val) = m.testBit (b*i.1.val+i.2.val)) :
    n = m := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases inside : j < b*r
  · have pos : 0 < b := by cases b <;> simp_all
    let i : Fin r := ⟨j/b, (Nat.div_lt_iff_lt_mul pos).mpr (by simpa [Nat.mul_comm] using inside)⟩
    let l : Fin b := ⟨j%b, Nat.mod_lt _ pos⟩
    have eq : b*i.val+l.val = j := by
      change b * (j/b) + j%b = j
      rw [Nat.add_comm, Nat.mod_add_div]
    have h := same (i,l)
    rw [eq] at h
    exact h
  · have le : (2^b)^r ≤ 2^j := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (hn.trans_le le), Nat.testBit_lt_two_pow (hm.trans_le le)]

def outputWord {b r : ℕ} (x : Digits b r → Bool) : Output b r → Bool :=
  fun j => radixMove (Sum.elim x (fun _ => false)) (.inr j)

theorem outputWord_value {b r : ℕ} (x : Digits b r → Bool) :
    wordValue (outputWord x) = (∑ j, wordValue (fun i => x (i.1,j,i.2))) % (2^b)^r := by
  apply word_bits_ext (wordValue_lt _) (Nat.mod_lt _ (by positivity))
  intro i
  rw [wordValue_bit]
  unfold outputWord
  rw [radixMove_sum]
  simp only [Sum.elim_inr, Bool.false_xor]
  change (((∑ j, operand (decodeDigits x) j) % (2^b)^r).testBit (b*i.1.val+i.2.val)) =
    (((∑ j, wordValue (fun v => x (v.1,j,v.2))) % (2^b)^r).testBit (b*i.1.val+i.2.val))
  simp only [operand_wordValue]

end
end DepthReduction.Exact.RadixNode

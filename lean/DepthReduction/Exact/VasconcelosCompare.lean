module

public import DepthReduction.Manuscript.ClassicalReadout

/-! # Linear-size reversible value comparison for single-qubit synthesis

The two summary bits of a block are equality and less-than. The parent
uses equality on the high block to decide whether the low block matters.
The evaluator visits the binary tree once in each direction.
-/

@[expose] public section

namespace DepthReduction.Exact.VasconcelosCompare

open Circuit Manuscript.Classical FanoutExpansion
open NativeBank (basis)

noncomputable section

def Scratch : ℕ → Type
  | 0 => Bool
  | d+1 => (Scratch d ⊕ Scratch d) ⊕ Bool

instance scratchDec : (d : ℕ) → DecidableEq (Scratch d)
  | 0 => inferInstanceAs (DecidableEq Bool)
  | d+1 =>
    have : DecidableEq (Scratch d) := scratchDec d
    inferInstanceAs (DecidableEq ((Scratch d ⊕ Scratch d) ⊕ Bool))

instance scratchFin : (d : ℕ) → Fintype (Scratch d)
  | 0 => inferInstanceAs (Fintype Bool)
  | d+1 =>
    have : Fintype (Scratch d) := scratchFin d
    inferInstanceAs (Fintype ((Scratch d ⊕ Scratch d) ⊕ Bool))

abbrev Arena (d : ℕ) := Leaves d ⊕ Scratch d

def summary (d : ℕ) (b : Bool) : Arena d :=
  match d with
  | 0 => .inr b
  | _+1 => .inr (.inr b)

def layout (d : ℕ) : ((Arena d ⊕ Arena d) ⊕ Bool) ≃ Arena (d+1) where
  toFun
    | .inl (.inl (.inl i)) => .inl (.inl i)
    | .inl (.inr (.inl i)) => .inl (.inr i)
    | .inl (.inl (.inr i)) => .inr (.inl (.inl i))
    | .inl (.inr (.inr i)) => .inr (.inl (.inr i))
    | .inr i => .inr (.inr i)
  invFun
    | .inl (.inl i) => .inl (.inl (.inl i))
    | .inl (.inr i) => .inl (.inr (.inl i))
    | .inr (.inl (.inl i)) => .inl (.inl (.inr i))
    | .inr (.inl (.inr i)) => .inl (.inr (.inr i))
    | .inr (.inr i) => .inr i
  left_inv := by rintro (((i|i)|(i|i))|i) <;> rfl
  right_inv := by rintro ((i|i)|((i|i)|i)) <;> rfl

theorem scratch_card (d : ℕ) : Fintype.card (Scratch d) + 2 = 4*2^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    change Fintype.card ((Scratch d ⊕ Scratch d) ⊕ Bool) + 2 = _
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_bool, pow_succ]
    omega

/-- The left child contains the low-order half of the word. -/
def value : (d : ℕ) → (Leaves d → Bool) → ℕ
  | 0, x => (x ()).toNat
  | d+1, x => value d (x ∘ Sum.inl) + 2^(2^d)*value d (x ∘ Sum.inr)

def loadZero {d : ℕ} (x : Leaves d → Bool) : Arena d → Bool :=
  Sum.elim x (fun _ => false)

theorem value_lt (d : ℕ) (x : Leaves d → Bool) : value d x < 2^(2^d) := by
  induction d with
  | zero => cases h : x () <;> simp [value, h]
  | succ d ih =>
    have hi := ih (x ∘ Sum.inr)
    have lo := ih (x ∘ Sum.inl)
    rw [value, pow_succ 2 d, Nat.mul_two, pow_add]
    calc
      _ < 2^(2^d)*(value d (x ∘ Sum.inr)+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

private theorem pair_compare (B a b c e : ℕ) (ha : a < B) (hb : b < B) :
    (a+B*c = b+B*e ↔ a = b ∧ c = e) ∧
    (a+B*c < b+B*e ↔ c < e ∨ (c = e ∧ a < b)) := by
  have low (h : c < e) : a+B*c < b+B*e := by
    have h' := Nat.mul_le_mul_left B (show c+1 ≤ e from h)
    rw [Nat.mul_add, Nat.mul_one] at h'
    omega
  have high (h : e < c) : b+B*e < a+B*c := by
    have h' := Nat.mul_le_mul_left B (show e+1 ≤ c from h)
    rw [Nat.mul_add, Nat.mul_one] at h'
    omega
  rcases lt_trichotomy c e with h | rfl | h
  · have := low h
    omega
  · omega
  · have := high h
    omega

private def bitPerm {W : Type} [DecidableEq W] (a b t : W) (at' : a ≠ t) (bt : b ≠ t)
    (f : Bool → Bool → Bool) : Equiv.Perm (W → Bool) :=
  (writeBit_twice a b t at' bt f).toPerm _

private theorem bitCircuit {W : Type} [DecidableEq W] (a b t : W)
    (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t) (f : Bool → Bool → Bool) :
    ∃ p : Program W, depth p ≤ 43 ∧ gateCount p ≤ 43 ∧ OrdinaryProgram p ∧
      ∀ ψ, run p ψ = ψ ∘ (bitPerm a b t at' bt f).symm := by
  obtain ⟨p, d, c, o, _, act⟩ := binary_gate_path_cost a b t ab at' bt f
  exact ⟨p, d, c.trans_le d, o, act⟩

private def chart {W V : Type} (e : W ≃ V) : (W → Bool) ≃ (V → Bool) where
  toFun x := x ∘ e.symm
  invFun x := x ∘ e
  left_inv x := by funext j; simp
  right_inv x := by funext j; simp

private theorem rename_perm {W V : Type} [DecidableEq W] [DecidableEq V]
    (e : W ≃ V) (p : Program W) (f : Equiv.Perm (W → Bool))
    (act : ∀ ψ, run p ψ = ψ ∘ f.symm) (ψ : Ket V) :
    run (p.map (Layer.rename e.toEmbedding)) ψ = ψ ∘ ((chart e).symm.trans (f.trans (chart e))).symm := by
  have h : relabel e (relabel e.symm ψ) = ψ := by
    funext x
    apply congrArg ψ
    funext j
    simp [Function.comp_def]
  conv_lhs => rw [← h]
  rw [rename_run, act]
  rfl

private theorem base (m : Leaves 0 → Bool) :
    ∃ (p : Program (Arena 0)) (e : Equiv.Perm (Arena 0 → Bool)),
      depth p ≤ 129 ∧ gateCount p + 129 ≤ 258 ∧ OrdinaryProgram p ∧
      (∀ ψ, run p ψ = ψ ∘ e.symm) ∧
      ∀ x, e (loadZero x) (summary 0 true) = decide (value 0 x = value 0 m) ∧
        e (loadZero x) (summary 0 false) = decide (value 0 x < value 0 m) := by
  let a : Arena 0 := .inl ()
  let t := summary 0 true
  let u := summary 0 false
  have at' : a ≠ t := by decide
  have au : a ≠ u := by decide
  have tu : t ≠ u := by decide
  let eq : Bool → Bool → Bool := fun bit _ => decide (bit = m ())
  let lt : Bool → Bool → Bool := fun bit _ => !bit && m ()
  obtain ⟨p, dp, cp, op, hp⟩ := bitCircuit a u t au at' tu.symm eq
  obtain ⟨q, dq, cq, oq, hq⟩ := bitCircuit a t u at' au tu lt
  let e := bitPerm a u t at' tu.symm eq
  let f := bitPerm a t u au tu lt
  refine ⟨p++q, e.trans f, ?_, ?_, ordinary_append op oq, ?_, ?_⟩
  · have h : depth (p++q) = depth p+depth q := List.length_append
    omega
  · rw [gateCount_append]; omega
  · intro ψ
    rw [run_append, hp, hq]; rfl
  · intro x
    change (writeBit a t u lt (writeBit a u t eq (loadZero x)) t = _) ∧
      (writeBit a t u lt (writeBit a u t eq (loadZero x)) u = _)
    simp only [writeBit, Function.update_of_ne tu, Function.update_of_ne tu.symm,
      Function.update_of_ne at', Function.update_self]
    change (xor false (decide (x () = m ())) = decide ((x ()).toNat = (m ()).toNat)) ∧
      (xor false (!x () && m ()) = decide ((x ()).toNat < (m ()).toNat))
    cases x () <;> cases m () <;> decide

/-- A merge consumes two disjoint summaries. The two output bits are XORed
into their own targets, which can be reversed to clear the tree. -/
private theorem merge (d : ℕ) :
    let V := (Arena d ⊕ Arena d) ⊕ Bool
    ∃ (p : Program V) (e : Equiv.Perm (V → Bool)),
      depth p ≤ 129 ∧ gateCount p ≤ 129 ∧ OrdinaryProgram p ∧
      (∀ ψ, run p ψ = ψ ∘ e.symm) ∧
      ∀ x, e x (.inr true) =
        xor (x (.inr true)) (x (.inl (.inr (summary d true))) && x (.inl (.inl (summary d true)))) ∧
      e x (.inr false) = xor (xor (x (.inr false)) (x (.inl (.inr (summary d false)))))
        (x (.inl (.inr (summary d true))) && x (.inl (.inl (summary d false)))) := by
  let V := (Arena d ⊕ Arena d) ⊕ Bool
  let h : V := .inl (.inr (summary d true))
  let j : V := .inl (.inr (summary d false))
  let l : V := .inl (.inl (summary d true))
  let k : V := .inl (.inl (summary d false))
  let t : V := .inr true
  let u : V := .inr false
  have ht : h ≠ t := by simp [h,t,V]
  have hu : h ≠ u := by simp [h,u,V]
  have ju : j ≠ u := by simp [j,u,V]
  have lt' : l ≠ t := by simp [l,t,V]
  have ku : k ≠ u := by simp [k,u,V]
  have hl : h ≠ l := by simp [h,l,V]
  have hk : h ≠ k := by simp [h,k,V]
  have jk : j ≠ k := by simp [j,k,V]
  obtain ⟨p, dp, cp, op, hp⟩ := bitCircuit h l t hl ht lt' (· && ·)
  obtain ⟨q, dq, cq, oq, hq⟩ := bitCircuit j k u jk ju ku (fun x _ => x)
  obtain ⟨r, dr, cr, or, hr⟩ := bitCircuit h k u hk hu ku (· && ·)
  let e := bitPerm h l t ht lt' (· && ·)
  let f := bitPerm j k u ju ku (fun x _ => x)
  let g := bitPerm h k u hu ku (· && ·)
  refine ⟨p++q++r, (e.trans f).trans g, ?_, ?_, ordinary_append (ordinary_append op oq) or, ?_, ?_⟩
  · simp only [depth, List.length_append] at *; omega
  · simp only [gateCount_append]; omega
  · intro ψ; rw [run_append, run_append, hp, hq, hr]; rfl
  · intro x
    change (writeBit h k u (· && ·) (writeBit j k u (fun z _ => z) (writeBit h l t (· && ·) x)) t = _) ∧
      (writeBit h k u (· && ·) (writeBit j k u (fun z _ => z) (writeBit h l t (· && ·) x)) u = _)
    simp [writeBit, Function.update_of_ne, h, j, l, k, t, u, V]

/-- Compute equality and less-than at the root with linear size in the
number of leaves. The action is a phase-one permutation on all kets. -/
theorem compute (d : ℕ) (m : Leaves d → Bool) :
    ∃ (p : Program (Arena d)) (e : Equiv.Perm (Arena d → Bool)),
      depth p ≤ 129*(d+1) ∧ gateCount p + 129 ≤ 258*2^d ∧ OrdinaryProgram p ∧
      (∀ ψ, run p ψ = ψ ∘ e.symm) ∧
      ∀ x, e (loadZero x) (summary d true) = decide (value d x = value d m) ∧
        e (loadZero x) (summary d false) = decide (value d x < value d m) := by
  induction d with
  | zero => exact base m
  | succ d ih =>
    obtain ⟨p, e, dp, cp, op, ap, vp⟩ := ih (m ∘ Sum.inl)
    obtain ⟨q, f, dq, cq, oq, aq, vq⟩ := ih (m ∘ Sum.inr)
    obtain ⟨r, g, dr, cr, org, ar, vr⟩ := merge d
    let pre := parallel (parallel p q) ([] : Program Bool)
    let E := sumWord (sumWord e f) (Equiv.refl (Bool → Bool))
    let z := layout d
    let out := (pre++r).map (Layer.rename z.toEmbedding)
    let action := (chart z).symm.trans ((E.trans g).trans (chart z))
    refine ⟨out, action, ?_, ?_, ?_, ?_, ?_⟩
    · have dep : depth pre ≤ 129*(d+1) := by
        change depth (parallel (parallel p q) ([] : Program Bool)) ≤ _
        rw [parallel_depth, parallel_depth]
        exact max_le (max_le dp dq) (Nat.zero_le _)
      simp only [out, depth, List.length_map, List.length_append] at dep dr ⊢
      omega
    · simp only [out, pre, gateCount_rename, gateCount_append, gateCount_parallel, gateCount_nil,
        add_zero, pow_succ]
      omega
    · exact ordinary_rename _ (ordinary_append
        (ordinary_parallel _ _ (ordinary_parallel p q op oq) (by simp [OrdinaryProgram])) org)
    · apply rename_perm
      intro ψ
      have h : run pre ψ = ψ ∘ E.symm :=
        parallel_pullback _ _ _ _ (parallel_pullback p q e f ap aq) (fun _ => rfl) ψ
      rw [run_append, h, ar]; rfl
    · intro x
      have init : loadZero x ∘ z =
          Sum.elim (Sum.elim (loadZero (x ∘ Sum.inl)) (loadZero (x ∘ Sum.inr))) (fun _ => false) := by
        funext i
        rcases i with (((i|i)|(i|i))|i) <;> rfl
      change (g (E (loadZero x ∘ z)) (.inr true) = _) ∧
        (g (E (loadZero x ∘ z)) (.inr false) = _)
      rw [init, (vr _).1, (vr _).2]
      have hlo := vp (x ∘ Sum.inl)
      have hhi := vq (x ∘ Sum.inr)
      obtain ⟨same, less⟩ := pair_compare (2^(2^d)) (value d (x ∘ Sum.inl))
        (value d (m ∘ Sum.inl)) (value d (x ∘ Sum.inr)) (value d (m ∘ Sum.inr))
        (value_lt _ _) (value_lt _ _)
      change (xor false (f (loadZero (x ∘ Sum.inr)) (summary d true) &&
          e (loadZero (x ∘ Sum.inl)) (summary d true)) = _) ∧
        (xor (xor false (f (loadZero (x ∘ Sum.inr)) (summary d false)))
          (f (loadZero (x ∘ Sum.inr)) (summary d true) &&
            e (loadZero (x ∘ Sum.inl)) (summary d false)) = _)
      simp only [Bool.false_xor]
      rw [hlo.1, hlo.2, hhi.1, hhi.2]
      have sameBool : decide (value (d+1) x = value (d+1) m) =
          decide (value d (x ∘ Sum.inl) = value d (m ∘ Sum.inl) ∧
            value d (x ∘ Sum.inr) = value d (m ∘ Sum.inr)) := decide_eq_decide.mpr same
      have lessBool : decide (value (d+1) x < value (d+1) m) =
          decide (value d (x ∘ Sum.inr) < value d (m ∘ Sum.inr) ∨
            (value d (x ∘ Sum.inr) = value d (m ∘ Sum.inr) ∧
              value d (x ∘ Sum.inl) < value d (m ∘ Sum.inl))) := decide_eq_decide.mpr less
      constructor
      · rw [sameBool, Bool.decide_and, Bool.and_comm]
      · rw [lessBool, Bool.decide_or, Bool.decide_and]
        by_cases he : value d (x ∘ Sum.inr) = value d (m ∘ Sum.inr)
        · simp [he]
        · simp [he]

/-- A reversible XOR comparison on arbitrary address and target kets. -/
theorem less_than_clean (d : ℕ) (m : Leaves d → Bool) :
    ∃ q : Program ((Leaves d ⊕ Unit) ⊕ Scratch d),
      OrdinaryProgram q ∧ depth q ≤ 645*(d+1)+1 ∧ gateCount q ≤ 1290*2^d+1 ∧
      ∀ ψ, run q (cleanInput ψ) =
        cleanInput (ψ ∘ xorWrite (fun (x : Leaves d → Bool) (_ : Unit) => decide (value d x < value d m))) := by
  obtain ⟨p, e, dp, cp, op, ap, vp⟩ := compute d m
  let src : Unit → Arena d := fun _ => summary d false
  let a : Arena d ⊕ Unit := .inl (src ())
  let b : Arena d ⊕ Unit := .inr ()
  let read := serial [Gate.cnot a b (by simp [a,b])]
  have act (ψ : Ket (Arena d ⊕ Unit)) : run read ψ = ψ ∘ Scatter.copyWord (some ∘ src) := by
    funext x
    rw [show read = _ from rfl, run_serial, sweep_cons, sweep_nil]
    change ψ (cnotWord a b x) = _
    apply congrArg ψ
    funext i
    rcases i with i | ⟨⟩
    · rw [cnotWord_off (by simp [b])]
      rfl
    · rw [show (Sum.inr () : Arena d ⊕ Unit) = b from rfl, cnotWord_at]
      rfl
  have ord : OrdinaryProgram read := by
    intro l hl g hg
    obtain rfl : l = ⟨[Gate.cnot a b (by simp [a,b])], by simp⟩ := by simpa [read, serial] using hl
    obtain rfl := List.mem_singleton.mp hg
    trivial
  obtain ⟨q, dq, cq, oq, _, aq⟩ := clean_readout_path_cost p e src read ap act
    (depth p) (depth read) (Manuscript.PathBudget.depth_bound p) (Manuscript.PathBudget.depth_bound read)
  have dr : depth read = 1 := rfl
  have cr : gateCount read = 1 := rfl
  refine ⟨q, oq op ord, by omega, by omega, fun ψ => ?_⟩
  rw [aq]
  apply congrArg cleanInput
  funext x
  apply congrArg ψ
  funext i
  rcases i with i | ⟨⟩
  · rfl
  · exact congrArg (xor (x (.inr ()))) (vp (x ∘ Sum.inl)).2

theorem value_surjective_below (d n : ℕ) (hn : n < 2^(2^d)) :
    ∃ w : Leaves d → Bool, value d w = n := by
  induction d generalizing n with
  | zero =>
    have h : n < 2 := hn
    refine ⟨fun _ => decide (n = 1), ?_⟩
    interval_cases n <;> rfl
  | succ d ih =>
    let B := 2^(2^d)
    have pos : 0 < B := by positivity
    have size : n < B*B := by
      simpa only [pow_succ 2 d, Nat.mul_two, pow_add, B] using hn
    obtain ⟨lo, hl⟩ := ih (n%B) (Nat.mod_lt _ pos)
    obtain ⟨hi, hh⟩ := ih (n/B) ((Nat.div_lt_iff_lt_mul pos).mpr size)
    refine ⟨Sum.elim lo hi, ?_⟩
    change value d lo + B*value d hi = n
    rw [hl, hh, Nat.mod_add_div]

theorem value_injective (d : ℕ) : Function.Injective (value d) := by
  induction d with
  | zero =>
    intro a b h
    funext i
    cases i
    change (a ()).toNat = (b ()).toNat at h
    cases ha : a () <;> cases hb : b () <;> simp_all
  | succ d ih =>
    intro a b h
    have hh := (pair_compare (2^(2^d)) (value d (a ∘ Sum.inl)) (value d (b ∘ Sum.inl))
      (value d (a ∘ Sum.inr)) (value d (b ∘ Sum.inr)) (value_lt _ _) (value_lt _ _)).1.mp h
    funext i
    rcases i with i | i
    · exact congrFun (ih hh.1) i
    · exact congrFun (ih hh.2) i

/-- Dyadic intervals over the address tree have the same cardinalities
as intervals in its integer label space. -/
def valueEquiv (d : ℕ) : (Leaves d → Bool) ≃ Fin (2^(2^d)) :=
  Equiv.ofBijective (fun x => ⟨value d x, value_lt d x⟩)
    ⟨fun _ _ h => value_injective d (congrArg Fin.val h), fun i => by
      obtain ⟨w, h⟩ := value_surjective_below d i.val i.isLt
      exact ⟨w, Fin.ext h⟩⟩

/-- Integer cutoffs include both endpoints of the address interval. -/
theorem less_than_cutoff (d M : ℕ) :
    ∃ q : Program ((Leaves d ⊕ Unit) ⊕ Scratch d),
      OrdinaryProgram q ∧ depth q ≤ 645*(d+1)+1 ∧ gateCount q ≤ 1290*2^d+1 ∧
      ∀ ψ, run q (cleanInput ψ) =
        cleanInput (ψ ∘ xorWrite (fun (x : Leaves d → Bool) (_ : Unit) => decide (value d x < M))) := by
  by_cases h : M < 2^(2^d)
  · obtain ⟨m, hm⟩ := value_surjective_below d M h
    simpa only [hm] using less_than_clean d m
  · let t : (Leaves d ⊕ Unit) ⊕ Scratch d := .inl (.inr ())
    let p := serial (xGate t)
    have dp : depth p = 4 := rfl
    have cp : gateCount p = 4 := rfl
    have hp : 1 ≤ 2^d := Nat.one_le_pow _ _ (by decide)
    refine ⟨p, ?_, by omega, by omega, ?_⟩
    · intro l hl g hg
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl
      obtain rfl := List.mem_singleton.mp hg
      simp [xGate, zGate] at ha
      rcases ha with rfl | rfl | rfl <;> trivial
    · intro ψ
      funext x
      change run (serial (xGate t)) (cleanInput ψ) x = _
      rw [run_serial, xGate_act]
      have work : ∀ j : Scratch d, Function.update x t (!x t) (.inr j) = x (.inr j) :=
        fun j => Function.update_of_ne (by simp [t]) ..
      simp only [cleanInput, work]
      congr 1
      apply congrArg ψ
      funext i
      rcases i with i | ⟨⟩
      · exact Function.update_of_ne (by simp [t]) ..
      · have good := (value_lt d (x ∘ Sum.inl ∘ Sum.inl)).trans_le (Nat.le_of_not_gt h)
        change Function.update x t (!x t) t =
          xor (x t) (decide (value d (x ∘ Sum.inl ∘ Sum.inl) < M))
        rw [Function.update_self, decide_eq_true good]
        cases x t <;> rfl

/-- A padded address with a clean high bank has value zero exactly
when every one of its bits is zero. -/
theorem value_eq_zero (d : ℕ) (x : Leaves d → Bool) :
    value d x = 0 ↔ ∀ i, x i = false := by
  induction d with
  | zero =>
    have hz : (∀ i : Leaves 0, x i = false) ↔ x () = false :=
      ⟨fun h => h (), fun h i => by cases i; exact h⟩
    rw [hz]
    cases h : x () <;> simp [value, h]
  | succ d ih =>
    have pos : 0 < (2 : ℕ)^(2^d) := by positivity
    change value d (x ∘ Sum.inl) + 2^(2^d)*value d (x ∘ Sum.inr) = 0 ↔
      ∀ i : Leaves d ⊕ Leaves d, x i = false
    rw [Nat.add_eq_zero_iff, Nat.mul_eq_zero, or_iff_right (ne_of_gt pos), ih, ih]
    exact ⟨fun h i => Sum.rec h.1 h.2 i, fun h => ⟨fun i => h (.inl i), fun i => h (.inr i)⟩⟩

private def padLayout {A P L : Type} (e : A ⊕ P ≃ L) : (A ⊕ Unit) ⊕ P ≃ L ⊕ Unit :=
  ((Equiv.sumAssoc A Unit P).trans
    ((Equiv.sumCongr (Equiv.refl A) (Equiv.sumComm Unit P)).trans
      (Equiv.sumAssoc A P Unit).symm)).trans (Equiv.sumCongr e (Equiv.refl Unit))

/-- Transport the cutoff-one comparator to any finite input register,
using fewer than twice as many input slots and cleaning the padded bank. -/
theorem zero_comparator {A : Type} [Fintype A] [DecidableEq A] :
    ∃ (R : Paper.Composition.Register) (q : Program ((A ⊕ Unit) ⊕ R.Wire)),
      OrdinaryProgram q ∧ depth q ≤ 645*(Nat.clog 2 (Fintype.card A+1)+1)+1 ∧
      gateCount q ≤ 2580*(Fintype.card A+1)+1 ∧ Fintype.card R.Wire ≤ 10*(Fintype.card A+1) ∧
      ∀ ψ, run q (cleanInput ψ) =
        cleanInput (ψ ∘ xorWrite (fun (x : A → Bool) (_ : Unit) => decide (∀ j, x j = false))) := by
  let n := Fintype.card A
  let d := Nat.clog 2 (n+1)
  let P := Fin (2^d - n)
  have hfit : n+1 ≤ 2^d := Nat.le_pow_clog (by decide : 1 < 2) _
  have hsize : 2^d ≤ 2*(n+1) := by
    by_cases hn : n = 0
    · simp [d, hn]
    · have hd : 0 < d := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by simp; omega)
      have hh := Nat.pow_pred_clog_lt_self (b := 2) (show 1 < n+1 by omega)
      rw [show 2^d = 2^(d-1)*2 from by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]]
      change 2^(d-1) < n+1 at hh
      omega
  let e : A ⊕ P ≃ Leaves d := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin, leaves_card]
    change n+(2^d-n) = 2^d
    omega)
  let s := padLayout e
  let layout := (Equiv.sumCongr s.symm (Equiv.refl (Scratch d))).trans
    (Equiv.sumAssoc (A ⊕ Unit) P (Scratch d))
  let R : Paper.Composition.Register := ⟨P ⊕ Scratch d, inferInstance, inferInstance⟩
  obtain ⟨p, op, dp, cp, ap⟩ := less_than_cutoff d 1
  let q := p.map (Layer.rename layout.toEmbedding)
  refine ⟨R, q, ordinary_rename _ op, ?_, ?_, ?_, ?_⟩
  · simpa only [q, depth, List.length_map] using dp
  · rw [show q = _ from rfl, gateCount_rename]
    omega
  · have hs := scratch_card d
    change Fintype.card (P ⊕ Scratch d) ≤ _
    rw [Fintype.card_sum, Fintype.card_fin]
    change (2^d-n) + Fintype.card (Scratch d) ≤ 10*(n+1)
    omega
  · intro ψ
    have pack (φ : Ket (A ⊕ Unit)) :
        relabel layout (cleanInput (A := Scratch d) (relabel s (cleanInput (A := P) φ))) =
          cleanInput (A := R.Wire) φ := by
      change relabel (Equiv.sumAssoc (A ⊕ Unit) P (Scratch d))
        (relabel (Equiv.sumCongr s.symm (Equiv.refl (Scratch d)))
          (cleanInput (relabel s (cleanInput φ)))) = _
      rw [← nested_input (A := P) (B := Scratch d)]
      apply congrArg (relabel (Equiv.sumAssoc (A ⊕ Unit) P (Scratch d)))
      funext x
      simp [cleanInput, relabel, Function.comp_def]
    rw [← pack ψ, show q = _ from rfl, rename_run, ap, ← pack]
    apply congrArg (relabel layout)
    apply congrArg cleanInput
    funext w
    let x := w ∘ s
    have pad (y : Leaves d ⊕ Unit → Bool) :
        (xorWrite (fun (a : Leaves d → Bool) (_ : Unit) => decide (value d a < 1)) y ∘ s) ∘ Sum.inr =
          (y ∘ s) ∘ Sum.inr := rfl
    have test (i : P) :
        xorWrite (fun (a : Leaves d → Bool) (_ : Unit) => decide (value d a < 1))
          w (s (.inr i)) = w (s (.inr i)) := congrFun (pad w) i
    simp only [relabel, Function.comp_apply, cleanInput, test]
    by_cases good : ∀ i : P, w (s (.inr i)) = false
    · rw [ite_eq_left good, ite_eq_left good]
      apply congrArg ψ
      funext i
      rcases i with i | ⟨⟩
      · rfl
      · change xor (x (.inl (.inr ()))) (decide (value d (w ∘ Sum.inl) < 1)) =
          xor (x (.inl (.inr ()))) (decide (∀ j : A, x (.inl (.inl j)) = false))
        apply congrArg (xor (x (.inl (.inr ()))))
        apply decide_eq_decide.mpr
        rw [Nat.lt_one_iff, value_eq_zero]
        constructor
        · intro all j
          exact all (e (.inl j))
        · intro all j
          obtain ⟨u, rfl⟩ := e.surjective j
          rcases u with i | i
          · exact all i
          · exact good i
    · rw [ite_eq_right good, ite_eq_right good]

end
end DepthReduction.Exact.VasconcelosCompare

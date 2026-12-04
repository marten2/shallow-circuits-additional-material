module

public import DepthReduction.Exact.CatalyticQFTEstimator
public import DepthReduction.Exact.ThresholdEval

@[expose] public section

namespace DepthReduction.Exact.CatalyticQFT

open Circuit ThresholdLayer

noncomputable section

/-- A clean XOR evaluation with separately tracked native depth and work width. -/
def DecoderOracle {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (f : (I → Bool) → O → Bool) (d w : ℕ) : Prop :=
  ∃ (R : Paper.Composition.Register) (p : Program ((I ⊕ O) ⊕ R.Wire)),
    depth p ≤ d ∧ Fintype.card R.Wire ≤ w ∧
    ∀ ψ, run p (cleanInput ψ) = cleanInput (ψ ∘ writeMove f)

theorem DecoderOracle.comp {I M O : Type}
    [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
    {f : (I → Bool) → M → Bool} {g : (M → Bool) → O → Bool} {d e a b : ℕ}
    (hf : DecoderOracle f d a) (hg : DecoderOracle g e b) :
    DecoderOracle (g ∘ f) (2*d+e) (Fintype.card M+a+b) := by
  obtain ⟨A,p,dp,wp,hp⟩ := hf
  obtain ⟨B,q,dq,wq,hq⟩ := hg
  obtain ⟨R,r,dr,wr,act⟩ := compose_write A B p q f g hp hq
  exact ⟨R,r,dr ▸ (by omega),wr ▸ (by omega),act⟩

abbrev Transcript (m s : ℕ) := Fin m × Bool × Fin s
abbrev SignedTrial (m s : ℕ) := Fin m × Fin 4 × Bool × Fin s
abbrev Comparison (m : ℕ) := Fin m × Fin 4 × Fin 4

def quarterBasis (l : Fin 4) : Bool := l = 1 || l = 3

def quarterSign (l : Fin 4) : Bool := l < 2

def signedTrials (m s : ℕ) : Layer (Transcript m s) (SignedTrial m s) where
  arity _ := 1
  source o _ := (o.1,quarterBasis o.2.1,o.2.2.2)
  cutoff _ := 1
  negate o := xor (!quarterSign o.2.1) o.2.2.1

theorem signedTrials_value (m s : ℕ) (x : Transcript m s → Bool) (j : Fin m)
    (l : Fin 4) (neg : Bool) (i : Fin s) :
    (signedTrials m s).value x (j,l,neg,i) =
      xor neg (decide (x (j,quarterBasis l,i) = quarterSign l)) := by
  have h (b : Bool) : decide (1 ≤ WeightProbe.weight (fun _ : Fin 1 => b)) = b := by
    cases b <;> simp [WeightProbe.weight]
  change xor (xor (!quarterSign l) neg)
    (decide (1 ≤ WeightProbe.weight (fun _ : Fin 1 => x (j,quarterBasis l,i)))) = _
  rw [h]
  cases neg <;> cases quarterSign l <;> cases x (j,quarterBasis l,i) <;> decide

def countComparisons (m s : ℕ) : Layer (SignedTrial m s) (Comparison m) where
  arity _ := s+s
  source o i := Sum.elim (fun a : Fin s => (o.1,o.2.1,false,a))
    (fun a : Fin s => (o.1,o.2.2,true,a)) (finSumFinEquiv.symm i)
  cutoff o := s + if o.2.2 < o.2.1 then 1 else 0
  negate _ := false

theorem quarterCounts_sum_signed {s : ℕ} (X Y : Fin s → Bool) (l : Fin 4) :
    quarterCounts X Y l =
      ∑ i, (decide ((if quarterBasis l then Y i else X i) = quarterSign l)).toNat := by
  have h (f : Fin s → Bool) (b : Bool) :
      ((Finset.univ : Finset (Fin s)).filter (fun i => f i = b)).card = ∑ i, (decide (f i = b)).toNat := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    cases f i <;> cases b <;> decide
  fin_cases l <;> simp [quarterCounts,quarterBasis,quarterSign,h]

theorem countComparisons_value (m s : ℕ) (x : Transcript m s → Bool)
    (j : Fin m) (l k : Fin 4) :
    let count := quarterCounts (fun i => x (j,false,i)) (fun i => x (j,true,i))
    (countComparisons m s).value ((signedTrials m s).value x) (j,l,k) =
      decide (count k + (if k < l then 1 else 0) ≤ count l) := by
  dsimp only
  let c := quarterCounts (fun i => x (j,false,i)) (fun i => x (j,true,i))
  change xor false (decide (s + (if k < l then 1 else 0) ≤
    ∑ i : Fin (s+s), ((signedTrials m s).value x
      (Sum.elim (fun a => (j,l,false,a)) (fun a => (j,k,true,a))
        (finSumFinEquiv.symm i))).toNat)) = _
  rw [Bool.false_xor,← Equiv.sum_comp finSumFinEquiv,Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,signedTrials_value,
    Bool.false_xor,Bool.true_xor]
  have rail (a : Fin 4) : c a =
      ∑ i : Fin s, (decide (x (j,quarterBasis a,i) = quarterSign a)).toNat := by
    dsimp only [c]
    rw [quarterCounts_sum_signed]
    congr 1
    funext i
    cases quarterBasis a <;> rfl
  have complement : (∑ i : Fin s,
      (!(decide (x (j,quarterBasis k,i) = quarterSign k))).toNat) + c k = s := by
    rw [rail,← Finset.sum_add_distrib]
    trans ∑ _ : Fin s, (1 : ℕ)
    · apply Finset.sum_congr rfl
      intro i _
      cases decide (x (j,quarterBasis k,i) = quarterSign k) <;> rfl
    · simp
  rw [← rail]
  apply decide_eq_decide.mpr
  change s + (if k < l then 1 else 0) ≤ c l + _ ↔ c k + (if k < l then 1 else 0) ≤ c l
  omega


theorem allTrials {n : ℕ} (x : Fin n → Bool) :
    n ≤ WeightProbe.weight x ↔ ∀ i, x i = true := by
  constructor
  · intro h i
    by_contra bad
    have lt : ∑ j : Fin n, (x j).toNat < ∑ _ : Fin n, (1 : ℕ) := by
      apply Finset.sum_lt_sum
      · intro j _
        cases x j <;> decide
      · refine ⟨i,Finset.mem_univ _,?_⟩
        cases hh : x i <;> simp_all
    simp at lt
    exact (not_lt_of_ge h) lt
  · intro h
    simp [WeightProbe.weight,h]

abbrev QuarterFlag (m : ℕ) := Fin m × Fin 4 × Bool

def quarterFlags (m : ℕ) : Layer (Comparison m) (QuarterFlag m) where
  arity _ := 4
  source o k := (o.1,o.2.1,k)
  cutoff _ := 4
  negate o := o.2.2

theorem winningQuarter_iff (c : Fin 4 → ℕ) (l : Fin 4) :
    winningQuarter c = l ↔ ∀ k : Fin 4, c k + (if k < l then 1 else 0) ≤ c l := by
  have check (p : Fin 4 → Prop) : (∀ k, p k) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 := by
    constructor
    · exact fun h => ⟨h 0,h 1,h 2,h 3⟩
    · intro h k
      fin_cases k
      exacts [h.1,h.2.1,h.2.2.1,h.2.2.2]
  rw [check]
  fin_cases l <;> simp only [winningQuarter] <;> split_ifs <;> simp_all <;> omega

theorem quarterFlags_value (m s : ℕ) (x : Transcript m s → Bool)
    (j : Fin m) (l : Fin 4) (neg : Bool) :
    let q := winningQuarter (quarterCounts (fun i => x (j,false,i)) (fun i => x (j,true,i)))
    (quarterFlags m).value ((countComparisons m s).value ((signedTrials m s).value x)) (j,l,neg) =
      xor neg (decide (q = l)) := by
  dsimp only
  change xor neg (decide (4 ≤ WeightProbe.weight (fun k : Fin 4 =>
    (countComparisons m s).value ((signedTrials m s).value x) (j,l,k)))) = _
  simp only [allTrials,countComparisons_value,decide_eq_true_eq,← winningQuarter_iff]


def winners (m s : ℕ) (x : Transcript m s → Bool) (j : Fin m) : Fin 4 :=
  winningQuarter (quarterCounts (fun i => x (j,false,i)) (fun i => x (j,true,i)))

/-- Parallel signed trials, count comparisons, and tie-broken winner flags.
The two polarities are both available to downstream Boolean stages. -/
theorem winner_oracle :
    ∃ C E, ∀ m s,
      DecoderOracle (fun (x : Transcript m s → Bool) (o : QuarterFlag m) =>
        xor o.2.2 (decide (winners m s x o.1 = o.2.1)))
        (7*(35*Manuscript.depthBound+119))
        (Fintype.card (SignedTrial m s) + Fintype.card (Comparison m) +
          (Fintype.card (SignedTrial m s) + Fintype.card (Comparison m) +
            Fintype.card (QuarterFlag m))*(C*(2*s+9)^E)) := by
  obtain ⟨C,E,H⟩ := parallel_threshold
  refine ⟨C,E,fun m s => ?_⟩
  let D := 35*Manuscript.depthBound+119
  let W := C*(2*s+9)^E
  have build {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
      (l : Layer I O) (f : ∀ o, l.arity o ≤ 2*s+4) :
      DecoderOracle l.value D (Fintype.card O*W) := by
    obtain ⟨R,p,d,w,act⟩ := H l (2*s+4) f
    refine ⟨R,p,d,?_,act⟩
    simp only [Fintype.card_sum] at w
    dsimp [W]
    have eq : 2*s+4+5 = 2*s+9 := by omega
    rw [eq] at w
    omega
  have a := build (signedTrials m s) (fun _ => by dsimp [signedTrials]; omega)
  have b := build (countComparisons m s) (fun _ => by dsimp [countComparisons]; omega)
  have c := build (quarterFlags m) (fun _ => by dsimp [quarterFlags]; omega)
  obtain ⟨R,p,d,w,act⟩ := (a.comp b).comp c
  refine ⟨R,p,?_,?_,?_⟩
  · change depth p ≤ 7*D
    exact d.trans_eq (by ring)
  · exact w.trans_eq (by dsimp only [W]; ring)
  · intro ψ
    rw [act]
    have eq : ((quarterFlags m).value ∘ (countComparisons m s).value ∘
        (signedTrials m s).value) = (fun (x : Transcript m s → Bool) (o : QuarterFlag m) =>
          xor o.2.2 (decide (winners m s x o.1 = o.2.1))) := by
      funext x o
      rcases o with ⟨j,l,n⟩
      exact quarterFlags_value m s x j l n
    rw [← eq]


abbrev Contributor (m : ℕ) := Fin m × Fin m × Bool

/-- For each output and each position, test flip or set-one in separate
rows. Both tests also forbid a later set-zero or set-one. -/
def contributorLayer (m : ℕ) : Layer (QuarterFlag m) (Contributor m) where
  arity _ := (m+m)+1
  source o i :=
    let b := o.1
    let j := o.2.1
    let self : QuarterFlag m := (j,if o.2.2 then 3 else 2,false)
    Sum.elim (Sum.elim
      (fun l : Fin m => if j < l ∧ l ≤ b then (l,1,true) else self)
      (fun l : Fin m => if j < l ∧ l ≤ b then (l,3,true) else self))
      (fun _ : Fin 1 => self) (finSumFinEquiv.symm i |> Sum.map finSumFinEquiv.symm id)
  cutoff o := (m+m)+1 + if o.2.1 ≤ o.1 then 0 else 1
  negate _ := false

theorem contributorLayer_value (m : ℕ) (q : Fin m → Fin 4)
    (b j : Fin m) (set : Bool) :
    (contributorLayer m).value (fun (o : QuarterFlag m) =>
      xor o.2.2 (decide (q o.1 = o.2.1))) (b,j,set) =
      decide (j ≤ b ∧ q j = (if set then 3 else 2) ∧
        ∀ l : Fin m, j < l → l ≤ b → q l ≠ 1 ∧ q l ≠ 3) := by
  let x (o : QuarterFlag m) := xor o.2.2 (decide (q o.1 = o.2.1))
  let t (i : Fin ((m+m)+1)) := x ((contributorLayer m).source (b,j,set) i)
  change xor false (decide ((m+m)+1 + (if j ≤ b then 0 else 1) ≤ WeightProbe.weight t)) = _
  rw [Bool.false_xor]
  by_cases jb : j ≤ b
  · simp only [jb,ite_true,Nat.add_zero,true_and,decide_eq_decide,allTrials]
    constructor
    · intro h
      have self := h (finSumFinEquiv (.inr 0))
      simp only [t,contributorLayer,Equiv.symm_apply_apply,Sum.map_inr,Sum.elim_inr,x] at self
      refine ⟨by simpa using self,fun l jl lb => ⟨?_,?_⟩⟩
      · have row := h (finSumFinEquiv (.inl (finSumFinEquiv (.inl l))))
        simp only [t,contributorLayer,Equiv.symm_apply_apply,Sum.map_inl,Sum.elim_inl] at row
        simpa [x,jl,lb] using row
      · have row := h (finSumFinEquiv (.inl (finSumFinEquiv (.inr l))))
        simp only [t,contributorLayer,Equiv.symm_apply_apply,Sum.map_inl,Sum.elim_inl,Sum.elim_inr] at row
        simpa [x,jl,lb] using row
    · rintro ⟨sj,tail⟩ i
      obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
      rcases i with i|i
      · obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
        simp only [t,contributorLayer,Equiv.symm_apply_apply,Sum.map_inl,Sum.elim_inl]
        rcases i with l|l <;> by_cases h : j < l ∧ l ≤ b
        · simpa [x,h] using (tail l h.1 h.2).1
        · simp [x,h,sj]
        · simpa [x,h] using (tail l h.1 h.2).2
        · simp [x,h,sj]
      · simp only [t,contributorLayer,Equiv.symm_apply_apply,Sum.map_inr,Sum.elim_inr]
        simp [x,sj]
  · have le := WeightProbe.weight_le t
    simp [jb,show ¬ (m+m+1+1 ≤ WeightProbe.weight t) by omega]


abbrev UnaryCount (m n : ℕ) := Fin m × Fin (n+1) × Bool

/-- Each bucket has tests for weight at least its label and for weight
strictly below the next label. -/
def unaryCountLayer (m n : ℕ) {I : Type} (e : Fin n ≃ I) :
    Layer (Fin m × I) (UnaryCount m n) where
  arity _ := n
  source o i := (o.1,e i)
  cutoff o := o.2.1.val + o.2.2.toNat
  negate o := o.2.2

def oddBucketLayer (m n : ℕ) : Layer (UnaryCount m n) (Fin m × Fin (n+1)) where
  arity _ := 2
  source o i := (o.1,o.2,i = 1)
  cutoff o := if Odd o.2.val then 2 else 3
  negate _ := false

def parityOutputLayer (m n : ℕ) : Layer (Fin m × Fin (n+1)) (Fin m) where
  arity _ := n+1
  source j k := (j,k)
  cutoff _ := 1
  negate _ := false

theorem oddBucketLayer_value (m n : ℕ) {I : Type} (e : Fin n ≃ I)
    (x : Fin m × I → Bool) (j : Fin m) (k : Fin (n+1)) :
    (oddBucketLayer m n).value ((unaryCountLayer m n e).value x) (j,k) =
      decide (Odd k.val ∧ k.val = WeightProbe.weight (fun i => x (j,e i))) := by
  let w := WeightProbe.weight (fun i => x (j,e i))
  let t (i : Fin 2) : Bool := ((unaryCountLayer m n e).value x) (j,k,i = 1)
  change xor false (decide ((if Odd k.val then 2 else 3) ≤ WeightProbe.weight t)) = _
  rw [Bool.false_xor]
  by_cases hk : Odd k.val
  · simp only [hk,ite_true,true_and,decide_eq_decide,allTrials]
    have first : t 0 = decide (k.val ≤ w) := by simp [t,unaryCountLayer,Layer.value,w,Function.comp_def]
    have last : t 1 = !(decide (k.val+1 ≤ w)) := by
      simp [t,unaryCountLayer,Layer.value,w,Function.comp_def]
    constructor
    · intro h
      have a : k.val ≤ w := by simpa [first] using h 0
      have b : ¬ k.val+1 ≤ w := by simpa [last] using h 1
      omega
    · intro h i
      change k.val = w at h
      fin_cases i
      · change t 0 = true
        simp [first,h]
      · change t 1 = true
        simp [last,h]
  · have le := WeightProbe.weight_le t
    simp [hk,show ¬ 3 ≤ WeightProbe.weight t by omega]

theorem parityOutputLayer_value (m n : ℕ) {I : Type} (e : Fin n ≃ I)
    (x : Fin m × I → Bool) (j : Fin m) :
    (parityOutputLayer m n).value ((oddBucketLayer m n).value ((unaryCountLayer m n e).value x)) j =
      decide (Odd (WeightProbe.weight (fun i => x (j,e i)))) := by
  let w := WeightProbe.weight (fun i => x (j,e i))
  change xor false (decide (1 ≤ ∑ k : Fin (n+1),
    ((oddBucketLayer m n).value ((unaryCountLayer m n e).value x) (j,k)).toNat)) = _
  simp only [Bool.false_xor,oddBucketLayer_value]
  apply decide_eq_decide.mpr
  constructor
  · intro h
    by_contra bad
    have z (k : Fin (n+1)) : (decide (Odd k.val ∧ k.val = w)).toNat = 0 := by
      change ¬ Odd w at bad
      by_cases eq : k.val = w <;> simp [eq,bad]
    change 1 ≤ ∑ k : Fin (n+1), (decide (Odd k.val ∧ k.val = w)).toNat at h
    simp only [z,Finset.sum_const_zero] at h
    omega
  · intro h
    let k : Fin (n+1) := ⟨w,Nat.lt_succ_of_le (WeightProbe.weight_le _)⟩
    change 1 ≤ ∑ k : Fin (n+1), (decide (Odd k.val ∧ k.val = w)).toNat
    change Odd w at h
    apply (show 1 ≤ (decide (Odd k.val ∧ k.val = w)).toNat by simp [k,h]).trans
    exact Finset.single_le_sum (f := fun i : Fin (n+1) => (decide (Odd i.val ∧ i.val = w)).toNat)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ k)


def contributorOrder (m : ℕ) : Fin (m+m) ≃ Fin m × Bool :=
  finSumFinEquiv.symm.trans
    { toFun := Sum.elim (fun x => (x,false)) (fun x => (x,true))
      invFun := fun x => if x.2 then .inr x.1 else .inl x.1
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with ⟨i,b⟩; cases b <;> rfl }

def transcriptQuarter (m s : ℕ) (x : Transcript m s → Bool) (k : ℕ) : Fin 4 :=
  if h : k < m then winners m s x ⟨k,h⟩ else 0

theorem contributorWeight (m : ℕ) (q : Fin m → Fin 4) (qNat : ℕ → Fin 4)
    (hq : ∀ j : Fin m, q j = qNat j) (b : Fin m) :
    WeightProbe.weight (fun i =>
      contributorLayer m |>.value (fun (o : QuarterFlag m) =>
        xor o.2.2 (decide (q o.1 = o.2.1))) (b,contributorOrder m i)) =
      (prefixContributors qNat b).card := by
  let row (j : Fin m) (t : Bool) :=
    ((contributorLayer m).value (fun (o : QuarterFlag m) =>
      xor o.2.2 (decide (q o.1 = o.2.1))) (b,j,t)).toNat
  change (∑ i, row (contributorOrder m i).1 (contributorOrder m i).2) = _
  rw [(contributorOrder m).sum_comp (fun i => row i.1 i.2),Fintype.sum_prod_type]
  have point (j : Fin m) : (∑ t : Bool, row j t) =
      if j.val ∈ prefixContributors qNat b then 1 else 0 := by
    have pq : ∀ l : Fin m, (q l ≠ 1 ∧ q l ≠ 3) ↔ qNat l = 0 ∨ qNat l = 2 := by
      intro l
      rw [hq]
      generalize qNat l = k
      fin_cases k <;> decide
    have pred : (∀ l : Fin m, j < l → l ≤ b → q l ≠ 1 ∧ q l ≠ 3) ↔
        ∀ l ∈ Finset.Ioc j.val b.val, qNat l = 0 ∨ qNat l = 2 := by
      constructor
      · intro dir l hl
        obtain ⟨a,c⟩ := Finset.mem_Ioc.mp hl
        let z : Fin m := ⟨l,c.trans_lt b.isLt⟩
        exact (pq z).mp (dir z a c)
      · intro dir l a c
        exact (pq l).mpr (dir l.val (Finset.mem_Ioc.mpr ⟨a,c⟩))
    simp only [Fintype.sum_bool,row]
    rw [contributorLayer_value m q b j true,contributorLayer_value m q b j false]
    simp only [pred]
    simp only [hq,prefixContributors,
      Finset.mem_filter,Finset.mem_range]
    by_cases h : j ≤ b
    · have h' : j.val < b.val+1 := by exact Nat.lt_succ_of_le h
      by_cases noOverwrite : ∀ l ∈ Finset.Ioc j.val b.val, qNat l = 0 ∨ qNat l = 2
      · simp only [eq_true noOverwrite]
        generalize qNat j.val = k
        fin_cases k <;> simp [h,h']
      · simp only [eq_false noOverwrite]
        simp [h,h']
    · have h' : ¬ j.val < b.val+1 := fun hh => h (Nat.le_of_lt_succ hh)
      simp [h,h']
  simp_rw [point]
  rw [← Finset.card_filter]
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    exact (Finset.mem_filter.mp hi).2
  · intro i _ j _ eq
    exact Fin.ext eq
  · intro j hj
    have jl : j < m := (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)).trans_lt b.isLt
    exact ⟨⟨j,jl⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,rfl⟩


/-- Total intermediate wires before the final XOR target. -/
def decoderIntermediate (m s : ℕ) : ℕ :=
  Fintype.card (SignedTrial m s) + Fintype.card (Comparison m) + Fintype.card (QuarterFlag m) +
    Fintype.card (Contributor m) + Fintype.card (UnaryCount m (m+m)) +
    Fintype.card (Fin m × Fin (m+m+1))

/-- The entire decoder is a phase-one clean XOR oracle on arbitrary input
and target kets. The width counts all temporary registers of seven
heterogeneous threshold stages. -/
theorem decoder_oracle :
    ∃ C E, ∀ m s,
      DecoderOracle (fun (x : Transcript m s → Bool) =>
        decodeTranscript (fun j i => x (j,false,i)) (fun j i => x (j,true,i)))
        (21*(35*Manuscript.depthBound+119))
        (decoderIntermediate m s +
          (decoderIntermediate m s + m)*(C*(2*(m+s)+9)^E)) := by
  obtain ⟨A,F,win⟩ := winner_oracle
  obtain ⟨B,G,H⟩ := parallel_threshold
  refine ⟨A+B,F+G,fun m s => ?_⟩
  let D := 35*Manuscript.depthBound+119
  let U := 2*(m+s)+9
  let W := (A+B)*U^(F+G)
  let V := 2*(m+s)+4
  have monotone (a b e f u v : ℕ) (hu : 1 ≤ u) (ab : a ≤ b) (ef : e ≤ f) (uv : u ≤ v) :
      a*u^e ≤ b*v^f :=
    Nat.mul_le_mul ab ((Nat.pow_le_pow_right hu ef).trans (Nat.pow_le_pow_left uv _))
  have aw : A*(2*s+9)^F ≤ W := by
    apply monotone <;> (try dsimp [W,U]) <;> omega
  have bw : B*(V+5)^G ≤ W := by
    apply monotone <;> (try dsimp [W,U,V]) <;> omega
  have build {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
      (l : Layer I O) (f : ∀ o, l.arity o ≤ V) :
      DecoderOracle l.value D (Fintype.card O*W) := by
    obtain ⟨R,p,d,w,act⟩ := H l V f
    refine ⟨R,p,d,?_,act⟩
    simp only [Fintype.card_sum] at w
    have hw : Fintype.card R.Wire ≤ Fintype.card O*(B*(V+5)^G) := by omega
    exact hw.trans (Nat.mul_le_mul_left _ bw)
  have a := win m s
  have b := build (contributorLayer m) (fun _ => by dsimp [contributorLayer,V]; omega)
  have c := build (unaryCountLayer m (m+m) (contributorOrder m))
    (fun _ => by dsimp [unaryCountLayer,V]; omega)
  have e := build (oddBucketLayer m (m+m)) (fun _ => by dsimp [oddBucketLayer,V]; omega)
  have f := build (parityOutputLayer m (m+m)) (fun _ => by dsimp [parityOutputLayer,V]; omega)
  obtain ⟨R,p,d,w,act⟩ := a.comp (b.comp (c.comp (e.comp f)))
  refine ⟨R,p,?_,?_,?_⟩
  · change depth p ≤ 21*D
    exact d.trans_eq (by ring)
  · apply w.trans
    have fw := Nat.mul_le_mul_left
      (Fintype.card (SignedTrial m s) + Fintype.card (Comparison m) + Fintype.card (QuarterFlag m)) aw
    refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_left fw _) _) _).trans_eq ?_
    simp only [decoderIntermediate,Fintype.card_fin]
    change _ = _ + (_ + m)*W
    ring
  · intro ψ
    rw [act]
    congr 1
    have formula (x : Transcript m s → Bool) (j : Fin m) :
        (parityOutputLayer m (m+m)).value
          ((oddBucketLayer m (m+m)).value
            ((unaryCountLayer m (m+m) (contributorOrder m)).value
              ((contributorLayer m).value (fun o => xor o.2.2
                (decide (winners m s x o.1 = o.2.1)))))) j =
          decodeTranscript (fun k i => x (k,false,i)) (fun k i => x (k,true,i)) j := by
      rw [parityOutputLayer_value,contributorWeight m (winners m s x) (transcriptQuarter m s x)
        (fun k => by simp [transcriptQuarter,k.isLt]),← decodeBits_parallel]
      rfl
    simp only [writeMove,Function.comp_def,formula]

end

end DepthReduction.Exact.CatalyticQFT

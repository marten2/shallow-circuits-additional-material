module

public import DepthReduction.Exact.SumCosetSeed
public import DepthReduction.Uniform.CircuitEncoding

/-! # A numbered, no-advice signed seed bank for exact counting

A rectangular chart indexes the test, probe, word, and binary digit.
All probe words are padded to the maximum width. Every wire has one
unit gate per clock. On inactive wires those gates are phases fixing
the zero state, so there is no need to choose a variable-size layout.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountingSeed

open Circuit
open DepthReduction.Exact SumCosetPrep

abbrev Terms (u K : ℕ) := Fin (u+1) × Fin K
abbrev Wires (u K : ℕ) := Terms u K × Terms u K

def side (u K : ℕ) : ℕ := (u+1)*K

def width (u K : ℕ) : ℕ := side u K * side u K

/-- Test and probe precede word and bit in row-major order. -/
def chart (u K : ℕ) : Wires u K ≃ Fin (width u K) :=
  (Equiv.prodCongr finProdFinEquiv finProdFinEquiv).trans finProdFinEquiv

/-- Low bits of the pivot word are zero. Every nonpivot word uses
the probe's low `k+1` bits, and all higher padding remains zero. -/
def chooseHad {u K : ℕ} (tick : Fin 3) (w : Wires u K) : Bool :=
  if w.2.1 = 0 then (decide (tick.val = 0) && decide (w.2.2 = w.1.2))
  else decide (w.2.2 ≤ w.1.2)

def gate (u K : ℕ) (t : Fin 3) (i : Fin (width u K)) : Gate (Fin (width u K)) :=
  if chooseHad t ((chart u K).symm i) then .H i else .S i

private theorem gate_support (u K : ℕ) (t : Fin 3) (i : Fin (width u K)) :
    (gate u K t i).support = {i} := by
  unfold gate
  split <;> rfl

def clock (u K : ℕ) (t : Fin 3) : Layer (Fin (width u K)) :=
  ⟨(List.finRange (width u K)).map (gate u K t),
    List.Pairwise.map _ (fun i j h => by rw [gate_support,gate_support]; simpa using h)
      (List.nodup_finRange _)⟩

/-- An actual native program, with computable wire positions and
gate order, independent of any compiler witness. -/
def program (u K : ℕ) : Program (Fin (width u K)) :=
  [clock u K 0,clock u K 1,clock u K 2]

theorem program_depth (u K : ℕ) : depth (program u K) = 3 := rfl

theorem program_gate_count (u K : ℕ) :
    ((program u K).map (fun l => l.gates.length)).sum = 3*width u K := by
  simp [program,clock]
  omega

theorem program_alphabet (u K : ℕ) (l : Layer (Fin (width u K))) (hl : l ∈ program u K)
    (g : Gate (Fin (width u K))) (hg : g ∈ l.gates) :
    ∃ i : Fin (width u K), g = .H i ∨ g = .S i := by
  have occurs : ∃ t : Fin 3, l = clock u K t := by
    simp only [program,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with h | h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  obtain ⟨t,rfl⟩ := occurs
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
  exact ⟨i,by unfold gate; split <;> simp⟩

private noncomputable def factorized {W : Type} [Fintype W] (f : W → Bool → ℂ) : Ket W :=
  fun x => ∏ i, f i (x i)

private noncomputable def zeroBit : Bool → ℂ := fun b => if b then 0 else 1

private theorem factorized_zero {W : Type} [Fintype W] :
    factorized (fun _ : W => zeroBit) = NativeBank.basis (fun _ => false) := by
  classical
  funext x
  by_cases h : x = (fun _ => false)
  · rw [h]
    simp [factorized,zeroBit,NativeBank.basis]
  · simp only [NativeBank.basis,ite_eq_right h,factorized]
    have yes : ∃ i, x i = true := by
      by_contra none
      apply h
      funext i
      cases y : x i
      · rfl
      · exact (none ⟨i,y⟩).elim
    obtain ⟨i,hi⟩ := yes
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zeroBit,hi])

private noncomputable def sOp (f : Bool → ℂ) (b : Bool) : ℂ :=
  (if b then Complex.I else 1)*f b

private noncomputable def bitOp (h : Bool) (f : Bool → ℂ) : Bool → ℂ :=
  if h then Slots.H f else sOp f

private def bitGate {W : Type} [DecidableEq W] (h : Bool) (q : W) : Gate W :=
  if h then .H q else .S q

private theorem gate_factorized {W : Type} [Fintype W] [DecidableEq W] (f : W → Bool → ℂ)
    (q : W) (h : Bool) :
    (bitGate h q).act (factorized f) = factorized (Function.update f q (bitOp h (f q))) := by
  funext x
  let R := ∏ j ∈ (Finset.univ : Finset W).erase q, f j (x j)
  have original : factorized f x = f q (x q)*R :=
    (Finset.mul_prod_erase _ (fun j => f j (x j)) (Finset.mem_univ q)).symm
  have replace (b : Bool) : factorized f (Function.update x q b) = f q b*R := by
    unfold factorized
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q),Function.update_self]
    congr 1
    exact Finset.prod_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  have rhs : factorized (Function.update f q (bitOp h (f q))) x = bitOp h (f q) (x q)*R := by
    unfold factorized
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q),Function.update_self]
    congr 1
    exact Finset.prod_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  rw [rhs]
  cases h with
  | false =>
    change (if x q then Complex.I else 1)*factorized f x = ((if x q then Complex.I else 1)*f q (x q))*R
    rw [original,mul_assoc]
  | true =>
    change Slots.H (fun b => factorized f (Function.update x q b)) (x q) =
      Slots.H (f q) (x q)*R
    rw [Slots.H,Slots.H,replace false,replace true]
    ring

private theorem sweep_factorized {W : Type} [Fintype W] [DecidableEq W] (s : W → Bool)
    (qs : List W) (nd : qs.Nodup) (f : W → Bool → ℂ) :
    sweep (qs.map (fun i => bitGate (s i) i)) (factorized f) =
      factorized (fun j => if j ∈ qs then bitOp (s j) (f j) else f j) := by
  induction qs generalizing f with
  | nil => simp [sweep_nil]
  | cons q qs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,sweep_cons,gate_factorized,ih tail]
    congr 1
    funext j
    by_cases eq : j = q
    · subst j
      simp [fresh]
    · simp [eq]

private theorem clock_factorized (u K : ℕ) (t : Fin 3) (f : Fin (width u K) → Bool → ℂ) :
    run [clock u K t] (factorized f) =
      factorized (fun i => bitOp (chooseHad t ((chart u K).symm i)) (f i)) := by
  rw [run_singleton]
  change sweep ((List.finRange _).map
    (fun i => bitGate (chooseHad t ((chart u K).symm i)) i)) (factorized f) = _
  rw [sweep_factorized _ _ (List.nodup_finRange _)]
  simp only [List.mem_finRange,ite_true]

/-- Each member's active bits are uniform with a sign on its pivot.
Inactive columns carry an exact computational zero. -/
private noncomputable def wireFactor {u K : ℕ} (w : Wires u K) (b : Bool) : ℂ :=
  if w.2.1 = 0 then
    if w.2.2 = w.1.2 then Slots.scale*Slots.phase b else zeroBit b
  else if w.2.2 ≤ w.1.2 then Slots.scale else zeroBit b

private theorem wire_run {u K : ℕ} (w : Wires u K) :
    bitOp (chooseHad 2 w) (bitOp (chooseHad 1 w) (bitOp (chooseHad 0 w) zeroBit)) =
      wireFactor w := by
  have hzero : Slots.H zeroBit = fun _ => Slots.scale := by
    funext b
    simp [Slots.H,zeroBit]
  have szero : sOp zeroBit = zeroBit := by
    funext b
    cases b <;> simp [sOp,zeroBit]
  funext j
  by_cases row : w.2.1 = 0
  · by_cases b : w.2.2 = w.1.2
    · cases j <;> simp [chooseHad,row,b,bitOp,wireFactor,hzero,sOp,Slots.phase,← mul_assoc,Complex.I_mul_I]
    · simp [chooseHad,row,b,bitOp,wireFactor,szero]
  · by_cases b : w.2.2 ≤ w.1.2
    · simp [chooseHad,row,b,bitOp,wireFactor,Slots.H_twice,hzero]
    · simp [chooseHad,row,b,bitOp,wireFactor,szero]

private theorem program_factors (u K : ℕ) :
    run (program u K) (NativeBank.basis (fun _ => false)) =
      factorized (fun i => wireFactor ((chart u K).symm i)) := by
  rw [← factorized_zero]
  change run ([clock u K 0] ++ [clock u K 1] ++ [clock u K 2]) _ = _
  simp only [run_append,clock_factorized,wire_run]

private theorem fin_prefix_prod {m K : ℕ} (h : m ≤ K) (f : Fin K → ℂ) :
    (∏ j, f j) = (∏ j : Fin m, f (Fin.castLE h j))*
      (∏ j ∈ Finset.univ.filter (fun j : Fin K => m ≤ j.val), f j) := by
  let e : Fin m ↪ Fin K := ⟨Fin.castLE h,Fin.castLE_injective h⟩
  have front : (Finset.univ.filter (fun i : Fin K => i.val < m)) = Finset.univ.map e := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · intro hi
      exact ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
    · rintro ⟨j,rfl⟩
      exact j.isLt
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin K => i.val < m),
    front,Finset.prod_map]
  simp only [not_lt]
  rfl

/-- The intended seed in each bank member, with ordinary clean padding
on all digits above its selected probe width. -/
noncomputable def paddedSeed (u K : ℕ) (k : Fin K) (x : Terms u K → Bool) : ℂ :=
  if ∀ i : Fin (u+1), ∀ j : Fin K, k.val < j.val → x (i,j) = false then
    signedSeed u k.val (fun p => x (p.1,Fin.castLE (Nat.succ_le_of_lt k.isLt) p.2))
  else 0

private theorem seed_low_prod (u K : ℕ) (j : Fin (u+1)) (k : Fin K) (x : Terms u K → Bool) :
    let h := Nat.succ_le_of_lt k.isLt
    (∏ i : Fin (u+1), ∏ b : Fin (k.val+1),
      wireFactor ((j,k),(i,Fin.castLE h b)) (x (i,Fin.castLE h b))) =
      signedSeed u k.val (fun p => x (p.1,Fin.castLE h p.2)) := by
  let h := Nat.succ_le_of_lt k.isLt
  let word := fun p : Fin (u+1) × Fin (k.val+1) => x (p.1,Fin.castLE h p.2)
  change (∏ i : Fin (u+1), ∏ b : Fin (k.val+1),
    wireFactor ((j,k),(i,Fin.castLE h b)) (x (i,Fin.castLE h b))) = signedSeed u k.val word
  rw [Fin.prod_univ_succ,signedSeed_coord]
  have tail (i : Fin u) (b : Fin (k.val+1)) :
      wireFactor ((j,k),(i.succ,Fin.castLE h b)) (x (i.succ,Fin.castLE h b)) = Slots.scale := by
    have small : (Fin.castLE h b) ≤ k := by
      change b.val ≤ k.val
      have hb := b.isLt
      omega
    simp [wireFactor,small]
  have low (b : Fin k.val) :
      wireFactor ((j,k),(0,Fin.castLE h b.castSucc)) (x (0,Fin.castLE h b.castSucc)) =
        zeroBit (word (0,b.castSucc)) := by
    have neq : Fin.castLE h b.castSucc ≠ k := fun eq => Nat.ne_of_lt b.isLt (congrArg Fin.val eq)
    rw [wireFactor,ite_eq_left rfl,ite_eq_right neq]
  have high :
      wireFactor ((j,k),(0,Fin.castLE h (Fin.last k.val))) (x (0,Fin.castLE h (Fin.last k.val))) =
        Slots.scale*Slots.phase (word (0,Fin.last k.val)) := by
    have eq : Fin.castLE h (Fin.last k.val) = k := Fin.ext rfl
    simp [wireFactor,eq,word]
  rw [Fin.prod_univ_castSucc]
  simp only [tail,low,high,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul]
  have zeros : (∏ b : Fin k.val, zeroBit (word (0,b.castSucc))) =
      if ∀ b : Fin k.val, word (0,b.castSucc) = false then 1 else 0 := by
    simpa only [factorized,NativeBank.basis,funext_iff] using
      congrFun (factorized_zero (W := Fin k.val)) (fun b => word (0,b.castSucc))
  rw [zeros]
  by_cases clear : ∀ b : Fin k.val, word (0,b.castSucc) = false
  · simp [clear,pow_succ]; ring
  · simp [clear]

private theorem seed_member (u K : ℕ) (site : Terms u K) (x : Terms u K → Bool) :
    (∏ p : Terms u K, wireFactor (site,p) (x p)) = paddedSeed u K site.2 x := by
  rcases site with ⟨j,k⟩
  let h := Nat.succ_le_of_lt k.isLt
  let F := fun i : Fin (u+1) => fun b : Fin K => wireFactor ((j,k),(i,b)) (x (i,b))
  let L := fun i : Fin (u+1) => ∏ b : Fin (k.val+1), F i (Fin.castLE h b)
  let H := fun i : Fin (u+1) => ∏ b ∈ Finset.univ.filter (fun b : Fin K => k.val+1 ≤ b.val), F i b
  rw [Fintype.prod_prod_type]
  have eq (i : Fin (u+1)) : (∏ b, F i b) = L i * H i := fin_prefix_prod h (F i)
  change (∏ i, ∏ b, F i b) = _
  simp only [eq,Finset.prod_mul_distrib]
  have front : (∏ i, L i) = signedSeed u k.val (fun p => x (p.1,Fin.castLE h p.2)) :=
    seed_low_prod u K j k x
  have unused (i : Fin (u+1)) (b : Fin K) (hb : k.val < b.val) : F i b = zeroBit (x (i,b)) := by
    have ne : b ≠ k := fun z => Nat.ne_of_gt hb (congrArg Fin.val z)
    have no : ¬ b ≤ k := not_le.mpr hb
    by_cases row : i = 0 <;> simp [F,wireFactor,row,ne,no]
  rw [front,paddedSeed]
  by_cases clean : ∀ i : Fin (u+1), ∀ b : Fin K, k.val < b.val → x (i,b) = false
  · rw [ite_eq_left clean]
    have out (i : Fin (u+1)) : H i = 1 := by
      apply Finset.prod_eq_one
      intro b hb
      have hb' : k.val < b.val := (Finset.mem_filter.mp hb).2
      rw [unused i b hb',clean i b hb']
      rfl
    simp [out]
  · rw [ite_eq_right clean]
    obtain ⟨i,b,hb,bad⟩ : ∃ i : Fin (u+1), ∃ b : Fin K, k.val < b.val ∧ x (i,b) ≠ false := by
      push Not at clean
      exact clean
    have hb' : b ∈ Finset.univ.filter (fun b : Fin K => k.val+1 ≤ b.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.succ_le_of_lt hb⟩
    have hi : H i = 0 := Finset.prod_eq_zero hb' (by rw [unused i b hb]; simp [zeroBit,bad])
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi,mul_zero]

/-- The explicit three-clock bank starts from zero and prepares every
signed seed with the stated clean padding. No phase is left implicit. -/
theorem program_prepares (u K : ℕ) :
    relabel (chart u K).symm (run (program u K) (NativeBank.basis (fun _ => false))) =
      fun x => ∏ site : Terms u K, paddedSeed u K site.2 (fun d => x (site,d)) := by
  rw [program_factors]
  funext x
  let F := fun w : Wires u K => wireFactor w (x w)
  change (∏ i : Fin (width u K), F ((chart u K).symm i)) = _
  rw [(chart u K).symm.prod_comp F,Fintype.prod_prod_type]
  exact Finset.prod_congr rfl (fun site _ => seed_member u K site (fun d => x (site,d)))

theorem counting_seed_width (u : ℕ) : width u (Nat.clog 2 (u+1)) ≤ (u+1)^4 := by
  have k : Nat.clog 2 (u+1) ≤ u+1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have h : side u (Nat.clog 2 (u+1)) ≤ (u+1)^2 := by
    rw [side,pow_two]
    exact Nat.mul_le_mul_left _ k
  calc
    _ ≤ ((u+1)^2)^2 := by rw [pow_two]; exact Nat.mul_le_mul h h
    _ = _ := by rw [← pow_mul]

/-- Independent copies of the seed bank, one for each internal node of
a parent radix tree. The first coordinate counts nodes. -/
def repeatedChart (copies u K : ℕ) :
    Fin copies × Wires u K ≃ Fin (copies * width u K) :=
  (Equiv.prodCongr (Equiv.refl _) (chart u K)).trans finProdFinEquiv

theorem repeatedChart_val (copies u K : ℕ) (node : Fin copies)
    (test : Fin (u+1)) (probe : Fin K) (word : Fin (u+1)) (bit : Fin K) :
    (repeatedChart copies u K (node,((test,probe),(word,bit)))).val =
      node.val*width u K + (test.val*K+probe.val)*side u K + (word.val*K+bit.val) := by
  change (bit.val+K*word.val + side u K*(probe.val+K*test.val)) + width u K*node.val = _
  ring

def repeatedGate (copies u K : ℕ) (tick : Fin 3) (i : Fin (copies * width u K)) :
    Gate (Fin (copies * width u K)) :=
  if chooseHad tick ((repeatedChart copies u K).symm i).2 then .H i else .S i

private theorem repeatedGate_support (copies u K : ℕ) (tick : Fin 3)
    (i : Fin (copies * width u K)) : (repeatedGate copies u K tick i).support = {i} := by
  unfold repeatedGate
  split <;> rfl

def repeatedClock (copies u K : ℕ) (tick : Fin 3) : Layer (Fin (copies * width u K)) :=
  ⟨(List.finRange _).map (repeatedGate copies u K tick), List.Pairwise.map _
    (fun i j h => by rw [repeatedGate_support,repeatedGate_support]; simpa using h)
    (List.nodup_finRange _)⟩

def repeatedProgram (copies u K : ℕ) : Program (Fin (copies * width u K)) :=
  [repeatedClock copies u K 0,repeatedClock copies u K 1,repeatedClock copies u K 2]

theorem repeatedProgram_depth (copies u K : ℕ) : depth (repeatedProgram copies u K) = 3 := rfl

theorem repeatedChart_local (copies u K : ℕ) (i : Fin (copies*width u K)) :
    ((repeatedChart copies u K).symm i).2 =
      (chart u K).symm ⟨i.val % width u K, Nat.mod_lt _ (by have := i.isLt; by_contra! h; simp [show width u K = 0 by omega] at *)⟩ := by
  rfl

theorem repeatedGate_code (copies u K : ℕ) (tick : Fin 3)
    (i : Fin (copies * width u K)) :
    GateCode.encode (repeatedGate copies u K tick i) =
      if chooseHad tick ((repeatedChart copies u K).symm i).2 then .H i.val else .S i.val := by
  unfold repeatedGate
  split <;> rfl

private theorem repeatedClock_factorized (copies u K : ℕ) (tick : Fin 3)
    (f : Fin (copies*width u K) → Bool → ℂ) :
    run [repeatedClock copies u K tick] (factorized f) =
      factorized (fun i => bitOp (chooseHad tick ((repeatedChart copies u K).symm i).2) (f i)) := by
  rw [run_singleton]
  change sweep ((List.finRange _).map (fun i => bitGate (chooseHad tick ((repeatedChart copies u K).symm i).2) i)) _ = _
  rw [sweep_factorized _ _ (List.nodup_finRange _)]
  simp

/-- All the generated seeds are prepared in parallel, with zero padding
on every child probe. -/
theorem repeatedProgram_prepares (copies u K : ℕ) :
    relabel (repeatedChart copies u K).symm
      (run (repeatedProgram copies u K) (NativeBank.basis (fun _ => false))) =
      fun x => ∏ n : Fin copies, ∏ site : Terms u K,
        paddedSeed u K site.2 (fun d => x (n,(site,d))) := by
  rw [← factorized_zero]
  change relabel _ (run ([repeatedClock copies u K 0] ++ [repeatedClock copies u K 1] ++
    [repeatedClock copies u K 2]) _) = _
  simp only [run_append,repeatedClock_factorized,wire_run]
  funext x
  let f : Fin copies × Wires u K → ℂ := fun z => wireFactor z.2 (x z)
  change (∏ i : Fin (copies*width u K), f ((repeatedChart copies u K).symm i)) = _
  rw [(repeatedChart copies u K).symm.prod_comp f,Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun site _ => seed_member u K site (fun d => x (i,(site,d)))

end DepthReduction.Uniform.ShorCountingSeed

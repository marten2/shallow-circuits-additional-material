module

public import DepthReduction.Uniform.TerminalMergeCompactBounds
public import DepthReduction.Manuscript.Envelopes

/-! # The width-scale recurrence for ordinary serialized sources

The per-level site and incidence bounds transport through the actual
successor banks. Compact names price each tape independently of the
arithmetic tags used while emitting a single round.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Manuscript Manuscript.Merge Manuscript.Compression
open TerminalMergeRecords TerminalOrdinaryElimination SerializedSeedNames TerminalSourceOrdinaryFrame

noncomputable section

set_option maxHeartbeats 650000

/-- The factor-expanded and read-only-eliminated successor used by the raw
emitter. Choosing a witness for the emission fixes the occurrence order. -/
def EmittedMergeStep (c d : ActiveChain) : Prop :=
  ∃ (bs : List (Poly (Sym c))) (h : List.Forall₂ List.Perm bs (symBanks c)),
    d = Elim.elimChain (factorChildChain (factorExpandedBanks h))

/-- The numeric invariants needed at every source-emitted merge boundary. -/
def EmittedMergeRun (chain : ℕ → ActiveChain) (rounds : ℕ) : Prop :=
  ∀ i < rounds, IsHD (chain i) ∧ NoReadOnly (chain i) ∧ DegreeLE (chain i) 12 ∧
    EmittedMergeStep (chain i) (chain (i+1))

/-- At every emitted step use the manuscript's incidence and site recurrences
on the exact parsed banks. The count is held fixed after the last requested
step so the existing recurrence theorem applies to a finite run. -/
def emittedCounts {chain : ℕ → ActiveChain} {J : ℕ} (run : EmittedMergeRun chain J) :
    Counts (bigK 12) where
  incidence i := incidence (chain (min i J))
  sites i := (chain (min i J)).sites
  pair_incidence i := by
    by_cases active : i < J
    · obtain ⟨hd,hro,degree,bs,h,eq⟩ := run i active
      rw [min_eq_left active.le,min_eq_left (Nat.succ_le_of_lt active),eq]
      exact (rawSuccessor_recurrence h hd hro degree).2.1
    · have done : J ≤ i := by omega
      rw [min_eq_right done,min_eq_right (by omega : J ≤ i+1)]
      have pos := one_le_incidence (chain J)
      have grow : incidence (chain J) ≤ incidence (chain J)^4 := by
        simpa only [pow_one] using Nat.pow_le_pow_right pos (by decide : 1 ≤ 4)
      exact grow.trans (Nat.le_mul_of_pos_left _ (one_le_bigK 12))
  pair_sites i := by
    by_cases active : i < J
    · obtain ⟨hd,hro,degree,bs,h,eq⟩ := run i active
      rw [min_eq_left active.le,min_eq_left (Nat.succ_le_of_lt active),eq]
      exact (rawSuccessor_recurrence h hd hro degree).2.2
    · have done : J ≤ i := by omega
      rw [min_eq_right done,min_eq_right (by omega : J ≤ i+1)]
      exact (Nat.le_mul_of_pos_left _ (one_le_bigK 12)).trans
        (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (one_le_incidence (chain J))))

/-- The tape-derived merge count reaches the four-bank base after precisely
`passes` rounds. This statement counts banks of the factor-coded successor. -/
theorem emittedRun_final {chain : ℕ → ActiveChain} (run : EmittedMergeRun chain (passes (chain 0).banks.length)) :
    (chain (passes (chain 0).banks.length)).banks.length ≤ 4 := by
  let J := passes (chain 0).banks.length
  have atStep (i : ℕ) (fit : i ≤ J) : (chain i).banks.length = pairCount^[i] (chain 0).banks.length := by
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨_,_,_,bs,h,eq⟩ := run i (by omega)
      rw [eq,(rawSuccessor_counts h).2.2,ih (by omega),Function.iterate_succ_apply']
  rw [atStep J le_rfl]
  exact final_banks _

/-- Every intermediate emitted tape lies within the same site envelope,
with exponent quadratic in the original bank count. -/
theorem emittedRun_sites {chain : ℕ → ActiveChain} {J : ℕ} (run : EmittedMergeRun chain J)
    (limit : J ≤ passes (chain 0).banks.length) {i : ℕ} (fit : i ≤ J) :
    (chain i).sites ≤ (chain 0).sites *
      (bigK 12 * (incidence (chain 0) + 1))^(2 * ((chain 0).banks.length+1)^2) := by
  let C := emittedCounts run
  let B := bigK 12 * (incidence (chain 0)+1)
  have charge := (C.envelopes (one_le_bigK 12) i).2
  have first : (chain i).sites ≤ (chain 0).sites * B^(2*(4^i-1)) := by
    simpa only [C,emittedCounts,min_eq_left fit,Nat.zero_min,B] using charge
  have power : 4^i ≤ ((chain 0).banks.length+1)^2 :=
    (Nat.pow_le_pow_right (by decide) (fit.trans limit)).trans (passes_square _)
  exact first.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (Nat.mul_pos (one_le_bigK 12) (by omega)) (by omega)))

private theorem ordinaryStart_measures {n : ℕ} (p : Circuit.Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let c := (ordinaryBodyState p).chain
    c.banks.length = p.length+1 ∧ c.sites ≤ 450*n*(p.length+1) ∧
      incidence c ≤ 8*(108*4+2)+1 := by
  let original := relayChain (ofOrdinary p)
  have perm : List.Forall₂ (fun xs ys => xs.Perm (ys.map (List.map (Equiv.refl _ : Seed.Wire n ≃ _))))
      (orderedRelayChain p).banks original.banks := by
    have rel := tapeRelayBanks_perm p ord
    have idWire : ((Equiv.refl (Seed.Wire n)) : Seed.Wire n → Seed.Wire n) = id := rfl
    apply rel.imp
    intro xs ys pr
    change xs.Perm (ys.map (List.map (Equiv.refl (Seed.Wire n))))
    rw [idWire,List.map_id_fun,List.map_id]
    exact pr
  have counts := counts_of_bank_permutation (c := original) (d := orderedRelayChain p) (Equiv.refl _)
    (fun _ _ => rfl) perm
  have size := relayed_sites (ofOrdinary p) 4 (ofOrdinary_sparse p ord)
  have inc := relayed_incidence (ofOrdinary p) 4 (ofOrdinary_sparse p ord)
  have depth := ofOrdinary_tDepth p
  change (Elim.elimChain (orderedRelayChain p)).banks.length = _ ∧
    (Elim.elimChain (orderedRelayChain p)).sites ≤ _ ∧
      incidence (Elim.elimChain (orderedRelayChain p)) ≤ _
  rw [Elim.elim_length,Elim.elim_sites,Elim.elim_incidence,counts.1,counts.2.1,counts.2.2]
  rw [show original.banks.length = p.length+1 from (relayed_blocks (ofOrdinary p)).trans (congrArg (·+1) depth)]
  rw [depth] at size
  exact ⟨rfl,size.trans (by ring_nf; omega),inc⟩

private theorem pow_reorder (b K l : ℕ) : (2^b)^(8*(K*l)) = (2^l)^(8*b*K) := by
  rw [← pow_mul,← pow_mul]
  congr 1
  ring

/-- All compact merge operands after the ordinary relay pass have polynomial
length under the discrete shallow premise of `cor:shallow(i)`. The proof
works with the actual factor-expanded monomial counts and repeated cut entries. -/
theorem ordinaryEmittedRun_tape_polynomial (K : ℕ) :
    ∃ C E : ℕ, ∀ {n : ℕ} (p : Circuit.Program (Fin n))
      (_ : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
      (_ : (p.length+1)^2 ≤ K*(n+2).log2)
      (chain : ℕ → ActiveChain) (J i : ℕ)
      (_ : chain 0 = (ordinaryBodyState p).chain)
      (_ : EmittedMergeRun chain J) (_ : J ≤ passes (chain 0).banks.length) (_ : i ≤ J)
      (name : (chain i).Name → ℕ) (_ : DegreeLE (chain i) 12)
      (_ : ∀ w : (chain i).Register, name w.val < Fintype.card (chain i).Register),
      (mergeTape (encodedCuts (chain i) name) (encodedBanks (chain i) name)).length+2 ≤ C*(n+2)^E := by
  let A := bigK 12 * ((8*(108*4+2)+1)+1)
  let b := Nat.clog 2 A
  let e := 2+8*b*K
  let F := 450*K
  refine ⟨(K+13*F+18)^4,4*e,?_⟩
  intro n p ord shallow chain J i base run limit fit name arity compact
  obtain ⟨m0,L0,a0⟩ := ordinaryStart_measures p ord
  have M : (chain 0).banks.length = p.length+1 := base.symm ▸ m0
  have L : (chain 0).sites ≤ 450*n*(p.length+1) := base.symm ▸ L0
  have a : incidence (chain 0) ≤ 8*(108*4+2)+1 := base.symm ▸ a0
  have lengthAt (k : ℕ) (kf : k ≤ J) : (chain k).banks.length ≤ p.length+1 := by
    induction k with
    | zero => exact M.le
    | succ k ih =>
      obtain ⟨_,_,_,bs,h,eq⟩ := run k (by omega)
      rw [eq,(rawSuccessor_counts h).2.2]
      have hi := ih (by omega)
      have nonterminal : 4 < p.length+1 := by
        by_contra! h
        have stop := (passes_eq_zero_iff (p.length+1)).mpr h
        rw [M,stop] at limit
        omega
      unfold pairCount
      omega
  have length := lengthAt i fit
  have depth : p.length+1 ≤ K*(n+2) :=
    (by nlinarith : p.length+1 ≤ (p.length+1)^2) |>.trans
      (shallow.trans (Nat.mul_le_mul_left _ (Nat.log2_le_self _)))
  have exponent : 2*((chain 0).banks.length+1)^2 ≤ 8*(K*(n+2).log2) := by
    rw [M]
    have sq := Nat.pow_le_pow_left (by omega : p.length+1+1 ≤ 2*(p.length+1)) 2
    rw [mul_pow] at sq
    norm_num at sq
    omega
  have sites : (chain i).sites ≤ F*(n+2)^e := by
    have H := emittedRun_sites run limit fit
    have aA : bigK 12 * (incidence (chain 0)+1) ≤ A := Nat.mul_le_mul_left _ (Nat.succ_le_succ a)
    have ap : A ≤ 2^b := Nat.le_pow_clog (by decide) _
    have lg : 2^(n+2).log2 ≤ n+2 := Nat.log2_self_le (by omega)
    have widthPow : A^(2*((chain 0).banks.length+1)^2) ≤ (n+2)^(8*b*K) := by
      calc
        _ ≤ (2^b)^(2*((chain 0).banks.length+1)^2) := Nat.pow_le_pow_left ap _
        _ ≤ (2^b)^(8*(K*(n+2).log2)) := Nat.pow_le_pow_right (by positivity) exponent
        _ = (2^(n+2).log2)^(8*b*K) := pow_reorder b K (n+2).log2
        _ ≤ _ := Nat.pow_le_pow_left lg _
    have Lin : 450*n*(p.length+1) ≤ F*(n+2)^2 := by
      have prod := Nat.mul_le_mul (show n ≤ n+2 by omega) depth
      calc
        _ = 450*(n*(p.length+1)) := by ring
        _ ≤ 450*((n+2)*(K*(n+2))) := Nat.mul_le_mul_left _ prod
        _ = _ := by dsimp [F]; ring
    calc
      _ ≤ (chain 0).sites * (bigK 12 * (incidence (chain 0)+1))^(2*((chain 0).banks.length+1)^2) := H
      _ ≤ (450*n*(p.length+1)) * A^(2*((chain 0).banks.length+1)^2) :=
        Nat.mul_le_mul L (Nat.pow_le_pow_left aA _)
      _ ≤ F*(n+2)^2 * (n+2)^(8*b*K) := Nat.mul_le_mul Lin widthPow
      _ = _ := by rw [Nat.mul_assoc,← pow_add]
  have wide : n+2 ≤ (n+2)^e := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < n+2) (by dsimp [e]; omega : 1 ≤ e)
  have mBound := length.trans (depth.trans (Nat.mul_le_mul_left K wide))
  have fitScale : mergeTapeScale (chain i).banks.length 12 (chain i).sites + 2 ≤
      (K+13*F+18)*(n+2)^e := by
    have triv : 18 ≤ 18*(n+2)^e := Nat.le_mul_of_pos_right _ (by positivity)
    have cost := Nat.mul_le_mul_left 13 sites
    unfold mergeTapeScale
    simp only [Nat.add_mul,Nat.mul_assoc]
    omega
  exact (compactMergeTape_length name arity compact).trans
    ((Nat.pow_le_pow_left fitScale 4).trans_eq (by rw [mul_pow,← pow_mul,Nat.mul_comm e 4]))

/-- The sum of the emitted clock-stream lengths is polynomial when a fixed
local encoder is run at each shallow stage on its own compact operand.
In particular, read circuit widths are bounded by this sum, since the width
word is unary. This estimate does not charge a global-width word per
level of an evaluator's live stack. -/
theorem ordinaryEmittedRun_total_output_polynomial (K : ℕ) (m : Transducer) :
    ∃ C E : ℕ, ∀ {n : ℕ} (p : Circuit.Program (Fin n))
      (_ : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
      (_ : (p.length+1)^2 ≤ K*(n+2).log2)
      (chain : ℕ → ActiveChain) (J : ℕ)
      (_ : chain 0 = (ordinaryBodyState p).chain)
      (_ : EmittedMergeRun chain J) (_ : J ≤ passes (chain 0).banks.length)
      (name : (i : ℕ) → (chain i).Name → ℕ)
      (_ : ∀ i ≤ J, DegreeLE (chain i) 12)
      (_ : ∀ i ≤ J, ∀ w : (chain i).Register, name i w.val < Fintype.card (chain i).Register),
      (∑ i ∈ Finset.range (J+1), (m.output (mergeTape (encodedCuts (chain i) (name i))
        (encodedBanks (chain i) (name i)))).length) ≤ C*(n+2)^E := by
  obtain ⟨C,E,tape⟩ := ordinaryEmittedRun_tape_polynomial K
  let d := m.lengthQuery.outputDegree
  refine ⟨(K+1)*C^d,E*d+1,?_⟩
  intro n p ord shallow chain J base run limit name arity compact
  obtain ⟨m0,_,_⟩ := ordinaryStart_measures p ord
  have M : (chain 0).banks.length = p.length+1 := base.symm ▸ m0
  let length (i : ℕ) := (m.output (mergeTape (encodedCuts (chain i) (name i))
    (encodedBanks (chain i) (name i)))).length
  have localBound (i : ℕ) (hi : i ∈ Finset.range (J+1)) : length i ≤ C^d*(n+2)^(E*d) := by
    have fit : i ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    let t := mergeTape (encodedCuts (chain i) (name i)) (encodedBanks (chain i) (name i))
    have h := tape p ord shallow chain J i base run limit fit (name i) (arity i fit) (compact i fit)
    calc
      length i ≤ (t.length+2)^d := (m.output_length_lt t).le
      _ ≤ (C*(n+2)^E)^d := Nat.pow_le_pow_left h _
      _ = _ := by rw [mul_pow,← pow_mul]
  have charge := Finset.sum_le_card_nsmul (Finset.range (J+1)) length _ localBound
  simp only [Finset.card_range,nsmul_eq_mul] at charge
  have Jm : J ≤ p.length+1 := by
    have power := passes_power (chain 0).banks.length
    have compares : 2^J ≤ 2^passes (chain 0).banks.length := Nat.pow_le_pow_right (by decide) limit
    have lo := (Nat.lt_two_pow_self (n := J)).le.trans (compares.trans power)
    rw [M] at lo
    omega
  have depth : p.length+1 ≤ K*(n+2) :=
    (by nlinarith : p.length+1 ≤ (p.length+1)^2) |>.trans
      (shallow.trans (Nat.mul_le_mul_left _ (Nat.log2_le_self _)))
  have rounds : J+1 ≤ (K+1)*(n+2) := by rw [Nat.add_mul,Nat.one_mul]; omega
  calc
    _ ≤ (J+1)*(C^d*(n+2)^(E*d)) := charge
    _ ≤ ((K+1)*(n+2))*(C^d*(n+2)^(E*d)) := Nat.mul_le_mul_right _ rounds
    _ = _ := by rw [pow_succ]; ac_rfl

end

end DepthReduction.Uniform.TerminalMergeReceiver

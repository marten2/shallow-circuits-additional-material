module

public import DepthReduction.Uniform.ShorProductPrimePool
public import DepthReduction.Uniform.ShorArithmeticTape
public import DepthReduction.Uniform.CounterLayout

/-! # Bounded tail-prime selection

A unary cutoff is followed by deterministic padding up to the
polynomial prime-supply bound. A fixed program masks the cutoff
prefix and reuses trial division and the verified rank selector.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductPrimeQuery

open CircuitCode SerializedScan ShorProductPrimePool ShorCRTBankRank ShorCRTBankQuery
open ShorArithmeticTape DepthReduction.Exact.ShorModExp

def poolTape (lower count : ℕ) : Input :=
  Input.ofList (putNat lower ++ List.replicate (primePoolBound lower count-(lower+1)) false)

private theorem lower_fits (lower count : ℕ) : lower+1 ≤ primePoolBound lower count := by
  let t := lower+count+2
  calc
    _ ≤ t := by dsimp [t]; omega
    _ ≤ t*t := Nat.le_mul_of_pos_right _ (by dsimp [t]; omega)
    _ ≤ _ := by
      change t*t ≤ 4*t^2
      rw [pow_two]
      omega

theorem poolTape_length (lower count : ℕ) : (poolTape lower count).length = primePoolBound lower count := by
  have bound := lower_fits lower count
  simp only [poolTape, Input.ofList, List.length_append, putNat, List.length_replicate,
    List.length_singleton]
  omega

def primeRegisters : Fin 2 ↪ Fin 4 := Fin.castLEEmb (by decide)

def tailMaskQuery : Query :=
  .counter ⟨3,1,.seq (unary 2 3)
    (.branch (.arith .less (.reg 3) .position) (oddPrimeCode.place primeRegisters) .skip)⟩

theorem tailMaskQuery_eval (lower count p : ℕ) (fits : p ≤ primePoolBound lower count) :
    tailMaskQuery.eval (poolTape lower count) p =
      (decide (lower < p ∧ p.Prime ∧ p ≠ 2)).toNat := by
  let input := poolTape lower count
  let cap := (input.length+2)^2
  have len : input.length = primePoolBound lower count := poolTape_length lower count
  have space : input.length+2 < cap := by dsimp [cap]; nlinarith
  have hcap : 1 < cap := by omega
  let positive : 0 < cap := by omega
  let z : Fin 4 → Fin cap := fun _ => ⟨0,positive⟩
  let u := (unary 2 3).run positive input p z
  obtain ⟨_,cut,frame⟩ := unary_correct input p hcap z 2 3 (by decide)
    [] _ lower (by rfl) (by omega) rfl
  have original : u ∘ primeRegisters = fun _ => ⟨0,positive⟩ := by
    funext i
    fin_cases i <;> exact frame _ (by decide) (by decide)
  have state0 : (u 0).val = 0 := congrArg Fin.val (show u 0 = z 0 from frame 0 (by decide) (by decide))
  have u3 : (u 3).val = lower := cut
  have candidate : p < cap := by omega
  have test : ((.arith .less (.reg 3) .position : Expr 4).eval positive input p u).val =
      if lower < p then 1 else 0 := by
    by_cases above : lower < p <;>
      simp [Expr.eval, Arith.eval, u3, above, Nat.mod_eq_of_lt candidate, Nat.mod_eq_of_lt hcap]
  change ((Code.branch (.arith .less (.reg 3) .position) (oddPrimeCode.place primeRegisters)
    .skip).run positive input p u 0).val = _
  simp only [Code.run, test]
  by_cases above : lower < p
  · simp only [above, ite_true, Nat.one_ne_zero, ite_false, true_and]
    have state := (Code.run_place primeRegisters positive input p u oddPrimeCode).1
    have out := congrFun state (0 : Fin 2)
    change (Code.run positive input p (oddPrimeCode.place primeRegisters) u 0) =
      Code.run positive input p oddPrimeCode (u ∘ primeRegisters) 0 at out
    rw [out, original]
    exact oddPrimeQuery_eval input p (by omega)
  · simp [above, state0]

def tailMask (t : Input) : Input :=
  ⟨maskLength.eval t 0, fun j => (tailMaskQuery.eval t j.val).testBit 0⟩

theorem tailMask_read (lower count p : ℕ) :
    (tailMask (poolTape lower count)).read p =
      decide (lower < p ∧ p ∈ oddPrimes (primePoolBound lower count)) := by
  have len : (tailMask (poolTape lower count)).length = primePoolBound lower count+1 := by
    rw [show (tailMask (poolTape lower count)).length = maskLength.eval (poolTape lower count) 0 from rfl,
      maskLength_eval, poolTape_length]
  by_cases fits : p ≤ primePoolBound lower count
  · rw [Input.read, dite_eq_left (by omega : p < (tailMask (poolTape lower count)).length)]
    change (tailMaskQuery.eval _ p).testBit 0 = _
    rw [tailMaskQuery_eval lower count p fits]
    have eq : (lower < p ∧ p.Prime ∧ p ≠ 2) ↔
        (lower < p ∧ p ∈ oddPrimes (primePoolBound lower count)) := by
      simp [oddPrimes, Nat.mem_primesLE, fits, and_comm]
    by_cases h : lower < p ∧ p.Prime ∧ p ≠ 2
    · simp [h,eq.mp h]
    · have absent : ¬ (lower < p ∧ p ∈ oddPrimes (primePoolBound lower count)) := h ∘ eq.mpr
      rw [decide_eq_false h, decide_eq_false absent]
      rfl
  · have absent : p ∉ oddPrimes (primePoolBound lower count) := fun h =>
      fits (Nat.mem_primesLE.mp (Finset.mem_erase.mp h).2).1
    simp [Input.read, len, show ¬ p < primePoolBound lower count+1 from by omega, absent]

def auxiliaryPrimeQuery : Query := .pullback selectOuter maskLength tailMaskQuery

theorem auxiliaryPrimeQuery_eval (lower count : ℕ) (i : Fin count) :
    auxiliaryPrimeQuery.eval (poolTape lower count) i.val = auxiliaryPrime lower count i := by
  let bound := primePoolBound lower count
  let p := auxiliaryPrime lower count i
  let t := tailMask (poolTape lower count)
  have hp := auxiliaryPrime_bounds lower count i
  have length : t.length = bound+1 := by
    change maskLength.eval (poolTape lower count) 0 = _
    rw [maskLength_eval, poolTape_length]
  have pMem : p ∈ oddPrimes bound := (sortedBank bound (auxiliaryRank lower count i)).property
  have hit : t.read p = true := by
    change (tailMask (poolTape lower count)).read p = true
    rw [tailMask_read, decide_eq_true_eq]
    exact ⟨hp.1,pMem⟩
  have selected := selectOuter_eval t p (by omega) hit
  have before : hits (mask (padding bound)) p = oddBankSize lower+i.val :=
    sortedPrime_hits bound (auxiliaryRank lower count i)
  let all := (Finset.range p).filter (fun j => (mask (padding bound)).read j)
  have remove : (Finset.range p).filter (fun j => t.read j) = all \ oddPrimes lower := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, t, tailMask_read, decide_eq_true_eq,
      Finset.mem_sdiff, all, mask_read, Finset.mem_erase, Nat.mem_primesLE, oddPrimes]
    constructor
    · rintro ⟨jp, high, odd, jBound, prime⟩
      exact ⟨⟨jp, odd, jBound, prime⟩, fun h => (not_le_of_gt high) h.2.1⟩
    · rintro ⟨⟨jp, odd, jBound, prime⟩, absent⟩
      exact ⟨jp, Nat.lt_of_not_ge (fun low => absent ⟨odd, low, prime⟩), odd, jBound, prime⟩
  have included : oddPrimes lower ⊆ all := by
    intro j mem
    have facts : j ≠ 2 ∧ j ≤ lower ∧ j.Prime := by
      simpa only [oddPrimes, Finset.mem_erase, Nat.mem_primesLE] using mem
    obtain ⟨odd, below, prime⟩ := facts
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (below.trans_lt hp.1), ?_⟩
    rw [mask_read, decide_eq_true_eq]
    exact Finset.mem_erase.mpr ⟨odd, Nat.mem_primesLE.mpr ⟨below.trans hp.1.le |>.trans hp.2.1, prime⟩⟩
  have countBefore : hits t p = i.val := by
    rw [hits, remove, Finset.card_sdiff_of_subset included]
    change hits (mask (padding bound)) p - (oddPrimes lower).card = i.val
    rw [before]
    have width : (oddPrimes lower).card = oddBankSize lower := (Fintype.card_coe _).symm
    rw [width]
    omega
  change selectOuter.eval t i.val = p
  rw [← countBefore]
  exact selected

theorem auxiliaryPrimeQuery_workspace :
    ∃ C : ℕ, ∀ n, auxiliaryPrimeQuery.workspaceBits n ≤ C * Nat.clog 2 (n+2) :=
  ⟨_, auxiliaryPrimeQuery.workspaceBits_le⟩

def poolHeader (lower count : ℕ) : Input := Input.ofList (putNat lower ++ putNat count)

def poolPadding : Transducer :=
  ⟨.counter ⟨0,2,.set 0 (.arith .mul (.const 4) (.arith .mul .length .length))⟩,
   .counter ⟨1,2,.seq (unary 0 1) (.set 0 (.arith .less .position (.reg 1)))⟩⟩

theorem poolPadding_output (lower count : ℕ) :
    poolPadding.output (poolHeader lower count) = poolTape lower count := by
  let input := poolHeader lower count
  let total := primePoolBound lower count
  let cap := (input.length+2)^3
  have len : input.length = lower+count+2 := by
    change (poolHeader lower count).length = _
    simp [poolHeader,Input.ofList,putNat]
    omega
  have header : 2 ≤ input.length := by omega
  have formula : total = 4*(input.length*input.length) := by
    rw [len]
    simp only [total,primePoolBound,pow_two]
  have square : input.length*input.length < (input.length+2)^2 := by nlinarith
  have capFit : total < cap := by
    rw [formula]
    change 4*(input.length*input.length) < (input.length+2)^3
    rw [pow_succ]
    exact (Nat.mul_lt_mul_of_pos_left square (by decide)).trans_le
      (by rw [Nat.mul_comm 4]; exact Nat.mul_le_mul_left _ (by omega))
  have space : input.length+4 < cap := by dsimp [cap]; nlinarith
  have outLen : (poolPadding.output input).length = total := by
    change (4%cap*((input.length%cap)*(input.length%cap)%cap))%cap = total
    rw [Nat.mod_eq_of_lt (by omega : 4 < cap), Nat.mod_eq_of_lt (by omega : input.length < cap),
      Nat.mod_eq_of_lt (by rw [formula] at capFit; omega : input.length*input.length < cap),
      ← formula, Nat.mod_eq_of_lt capFit]
  apply Input.eq_of_read (outLen.trans (poolTape_length lower count).symm)
  intro p
  by_cases hp : p < total
  · have hOutput : p < (poolPadding.output input).length := by omega
    have hTape : p < (poolTape lower count).length := by simpa only [poolTape_length] using hp
    rw [Input.read, dite_eq_left hOutput, Input.read, dite_eq_left hTape]
    change (poolPadding.bitQuery.eval input p).testBit 0 = _
    let positive : 0 < cap := by omega
    let z : Fin 2 → Fin cap := fun _ => ⟨0,positive⟩
    let u := (unary 0 1).run positive input p z
    obtain ⟨_,cut,_⟩ := unary_correct input p (by omega : 1 < cap) z 0 1 (by decide)
      [] (putNat count) lower (by rfl) (by omega) rfl
    have u1 : (u 1).val = lower := cut
    change ((if p%cap < (u 1).val then 1 else 0 : ℕ)%cap).testBit 0 = _
    rw [u1,Nat.mod_eq_of_lt (hp.trans capFit)]
    have hList : p < (putNat lower ++ List.replicate (total-(lower+1)) false).length := hTape
    have field : ((putNat lower ++ List.replicate (total-(lower+1)) false)[p]'hList) =
        decide (p < lower) := by
      by_cases pre : p < (putNat lower).length
      · rw [List.getElem_append_left pre]
        by_cases low : p < lower
        · have repeated : p < (List.replicate lower true).length := by simpa using low
          simp [putNat, List.getElem_append_left repeated, low]
        · have eq : p = lower := by
            have plen : (putNat lower).length = lower+1 := by simp [putNat]
            omega
          subst p
          simp [putNat]
      · rw [List.getElem_append_right (Nat.le_of_not_gt pre),List.getElem_replicate]
        have non : ¬ p < lower := by
          have plen : (putNat lower).length = lower+1 := by simp [putNat]
          omega
        simp [non]
    change _ = ((putNat lower ++ List.replicate (total-(lower+1)) false)[p]'hList)
    rw [field]
    by_cases h : p < lower <;> simp [h, Nat.mod_eq_of_lt (by omega : 1 < cap)]
  · rw [Input.read, dite_eq_right (by omega), Input.read,
      dite_eq_right (by simpa only [poolTape_length] using hp)]

def auxiliaryPrimeFromHeader : Query :=
  .pullback auxiliaryPrimeQuery poolPadding.lengthQuery poolPadding.bitQuery

theorem auxiliaryPrimeFromHeader_eval (lower count : ℕ) (i : Fin count) :
    auxiliaryPrimeFromHeader.eval (poolHeader lower count) i.val = auxiliaryPrime lower count i := by
  change auxiliaryPrimeQuery.eval (poolPadding.output (poolHeader lower count)) i.val = _
  rw [poolPadding_output, auxiliaryPrimeQuery_eval]

theorem auxiliaryPrimeFromHeader_workspace :
    ∃ C : ℕ, ∀ n, auxiliaryPrimeFromHeader.workspaceBits n ≤ C * Nat.clog 2 (n+2) :=
  ⟨_, auxiliaryPrimeFromHeader.workspaceBits_le⟩

end DepthReduction.Uniform.ShorProductPrimeQuery

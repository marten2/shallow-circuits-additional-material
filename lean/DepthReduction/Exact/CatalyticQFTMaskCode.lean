module

public import DepthReduction.Exact.CatalyticQFTDecoder
public import DepthReduction.Exact.CatalyticQFTWordKickback

@[expose] public section

namespace DepthReduction.Exact.CatalyticQFT

open Circuit ThresholdLayer DyadicCatalysis
open Paper.Composition (Register)

noncomputable section

abbrev maskRegister (I : Type) [Fintype I] [DecidableEq I] : Register :=
  ⟨I,inferInstance,inferInstance⟩

/-- Layered threshold data with exact input and output types. Intermediate
registers must be written by gates, including constant and copy wires. -/
inductive MaskThresholdCode : Register → Register → Type 1
  | last {I O : Register} : Layer I.Wire O.Wire → MaskThresholdCode I O
  | cons {I M O : Register} :
      Layer I.Wire M.Wire → MaskThresholdCode M O → MaskThresholdCode I O

def MaskThresholdCode.eval {I O : Register} (c : MaskThresholdCode I O) :
    (I.Wire → Bool) → O.Wire → Bool :=
  match c with
  | .last l => l.value
  | .cons l tail => tail.eval ∘ l.value

def MaskThresholdCode.clocks {I O : Register} : MaskThresholdCode I O → ℕ
  | .last _ => 1
  | .cons _ t => 1+t.clocks

def MaskThresholdCode.sites {I O : Register} : MaskThresholdCode I O → ℕ
  | .last _ => Fintype.card O.Wire
  | .cons (M := M) _ t => Fintype.card M.Wire+t.sites

def MaskThresholdCode.fanin {I O : Register} : MaskThresholdCode I O → ℕ → Prop
  | .last l, m => ∀ o, l.arity o ≤ m
  | .cons l t, m => (∀ o, l.arity o ≤ m) ∧ t.fanin m

/-- Compile every gate in each source layer in parallel. Each intermediate
layer is replayed after its consumer, so all source work is restored. -/
theorem maskThreshold_compile :
    ∃ C E, ∀ {I O : Register} (c : MaskThresholdCode I O) (m : ℕ), c.fanin m →
      DecoderOracle c.eval (2*c.clocks*(35*Manuscript.depthBound+119))
        (c.sites*(1+C*(m+5)^E)) := by
  obtain ⟨C,E,H⟩ := parallel_threshold
  refine ⟨C,E,fun {I O} c m => ?_⟩
  let D := 35*Manuscript.depthBound+119
  let W := C*(m+5)^E
  have layer {J K : Register} (l : Layer J.Wire K.Wire) (h : ∀ o, l.arity o ≤ m) :
      DecoderOracle l.value D (Fintype.card K.Wire*W) := by
    obtain ⟨R,p,d,w,act⟩ := H l m h
    refine ⟨R,p,d,?_,act⟩
    simp only [Fintype.card_sum] at w
    change Fintype.card R.Wire ≤ Fintype.card K.Wire*(C*(m+5)^E)
    omega
  induction c with
  | last l =>
    intro h
    obtain ⟨R,p,d,w,act⟩ := layer l h
    refine ⟨R,p,d.trans ?_,w.trans ?_,act⟩
    · change D ≤ 2*1*D
      omega
    · change _ ≤ _*(1+W)
      exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  | @cons J M K l t ih =>
    rintro ⟨hl,ht⟩
    obtain ⟨R,p,d,w,act⟩ := (layer l hl).comp (ih ht)
    refine ⟨R,p,d.trans_eq ?_,w.trans_eq ?_,act⟩
    · change 2*D+2*t.clocks*D = 2*(1+t.clocks)*D
      ring
    · change Fintype.card M.Wire+Fintype.card M.Wire*W+t.sites*(1+W) =
        (Fintype.card M.Wire+t.sites)*(1+W)
      ring

/-- Exact finite threshold-network certificate. Total gate sites and
input occurrences per gate are bounded by the same polynomial. -/
def MaskCodeFamily {P : Type} (I O : P → Register) (scale : P → ℕ)
    (f : (p : P) → ((I p).Wire → Bool) → (O p).Wire → Bool) : Prop :=
  ∃ D C E : ℕ, ∀ p, ∃ code : MaskThresholdCode (I p) (O p),
    code.clocks ≤ D ∧ code.sites ≤ C*(scale p+2)^E ∧
    code.fanin (C*(scale p+2)^E) ∧ code.eval = f p

theorem MaskCodeFamily.compile {P : Type} {I O : P → Register} {scale : P → ℕ}
    {f : (p : P) → ((I p).Wire → Bool) → (O p).Wire → Bool}
    (h : MaskCodeFamily I O scale f) :
    ∃ D C E A B : ℕ, ∀ p, DecoderOracle (f p) D
      (C*(scale p+2)^E*(1+A*(C*(scale p+2)^E+5)^B)) := by
  obtain ⟨D,C,E,h⟩ := h
  obtain ⟨A,B,H⟩ := maskThreshold_compile
  refine ⟨2*D*(35*Manuscript.depthBound+119),C,E,A,B,fun p => ?_⟩
  obtain ⟨code,dep,size,fan,eq⟩ := h p
  obtain ⟨R,q,d,w,act⟩ := H code _ fan
  exact ⟨R,q,d.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ dep)),
    w.trans (Nat.mul_le_mul_right _ size),by rw [← eq]; exact act⟩


abbrev MaskSamples (n L : ℕ) := Fin n ⊕ (Fin L × Fin n)
abbrev QuotientInput (n : ℕ) := Fin n ⊕ Fin n
abbrev QuotientOutput (n : ℕ) := Fin n ⊕ Unit

def sampleExponent (n L : ℕ) (x : MaskSamples n L → Bool) : Fin n → Bool :=
  wordEquiv n ((wordValue (x ∘ Sum.inl)) *
    (∑ j : Fin L, wordValue (fun i => x (.inr (j,i)))))

/-- The guarded quotient toggles the reject flag for even divisors.
Its word part is zero on that branch. On the odd branch it uses
the truncated geometric inverse, reduced in the output word. -/
def guardedMaskQuotient (n : ℕ) (x : QuotientInput n → Bool) : QuotientOutput n → Bool :=
  let b := wordValue (x ∘ Sum.inl)
  let c := wordValue (x ∘ Sum.inr)
  let odd := b.getLsbD 0
  let inverse := ∑ j ∈ Finset.range n, (1-b)^j
  Sum.elim (fun i => odd && wordEquiv n (c*inverse) i) (fun _ => !odd)

def MaskSampleThreshold : Prop :=
  MaskCodeFamily (fun (p : ℕ × ℕ) => maskRegister (MaskSamples p.1 p.2))
    (fun p => maskRegister (Fin p.1)) (fun p => p.1*(p.2+1))
    (fun p => sampleExponent p.1 p.2)

def MaskQuotientThreshold : Prop :=
  MaskCodeFamily (fun n => maskRegister (QuotientInput n))
    (fun n => maskRegister (QuotientOutput n)) id guardedMaskQuotient

/-- One exponent compiler serves both sample batches. The same word
can supply a phase against the dyadic gradient or an output character. -/
theorem mask_sample_write (h : MaskSampleThreshold) :
    ∃ D C E A B : ℕ, ∀ n L, DecoderOracle (sampleExponent n L) D
      (C*(n*(L+1)+2)^E*(1+A*(C*(n*(L+1)+2)^E+5)^B)) := by
  obtain ⟨D,C,E,A,B,e⟩ := h.compile
  exact ⟨D,C,E,A,B,fun n L => e (n,L)⟩

theorem mask_quotient_write (h : MaskQuotientThreshold) :
    ∃ D C E A B : ℕ, ∀ n, DecoderOracle (guardedMaskQuotient n) D
      (C*(n+2)^E*(1+A*(C*(n+2)^E+5)^B)) :=
  h.compile


theorem mask_wordResidue_mul {n : ℕ} (a b : BitVec n) :
    wordResidue (a*b) = wordResidue a*wordResidue b := by
  simp [wordResidue,BitVec.toNat_mul,ZMod.natCast_mod]

theorem mask_wordResidue_one (n : ℕ) : wordResidue (1 : BitVec n) = 1 := by
  change (((1 % 2^n : ℕ)) : ZMod (2^n)) = 1
  simp [ZMod.natCast_mod]

theorem mask_wordResidue_sum {n : ℕ} {I : Type} (s : Finset I) (a : I → BitVec n) :
    wordResidue (∑ i ∈ s, a i) = ∑ i ∈ s, wordResidue (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wordResidue]
  | insert i s hi ih => simp [Finset.sum_insert,hi,wordResidue_add,ih]

theorem sampleExponent_residue (n L : ℕ) (x : MaskSamples n L → Bool) :
    wordResidue (wordValue (sampleExponent n L x)) =
      wordResidue (wordValue (x ∘ Sum.inl)) *
      ∑ j : Fin L, wordResidue (wordValue (fun i => x (.inr (j,i)))) := by
  simp only [sampleExponent,wordValue,Equiv.symm_apply_apply]
  rw [mask_wordResidue_mul,mask_wordResidue_sum]

theorem geometricInverse_residue {n : ℕ} (b : BitVec n) :
    wordResidue (∑ j ∈ Finset.range n, (1-b)^j) =
      ∑ j ∈ Finset.range n, (1-wordResidue b)^j := by
  rw [mask_wordResidue_sum]
  have power (j : ℕ) : wordResidue ((1-b)^j) = (1-wordResidue b)^j := by
    induction j with
    | zero => simpa only [pow_zero] using mask_wordResidue_one n
    | succ j ih => rw [pow_succ,pow_succ,mask_wordResidue_mul,ih,wordResidue_sub,mask_wordResidue_one]
  simp only [power]

theorem guardedMaskQuotient_odd (n : ℕ) (x : QuotientInput n → Bool)
    (odd : (wordValue (x ∘ Sum.inl)).getLsbD 0 = true) :
    guardedMaskQuotient n x (.inr ()) = false ∧
      ∀ z : ZMod (2^n),
        wordResidue (wordValue (guardedMaskQuotient n x ∘ Sum.inl)) = z ↔
          wordResidue (wordValue (x ∘ Sum.inr)) = wordResidue (wordValue (x ∘ Sum.inl))*z := by
  let b := wordValue (x ∘ Sum.inl)
  let c := wordValue (x ∘ Sum.inr)
  let inverse : BitVec n := ∑ j ∈ Finset.range n, (1-b)^j
  have hb : Odd (b.toNat : ℤ) := by
    change b.toNat.testBit 0 = true at odd
    have h : b.toNat % 2 = 1 := by
      simpa [Nat.testBit_eq_decide_div_mod_eq] using odd
    exact_mod_cast (Nat.odd_iff.mpr h)
  have binv : wordResidue b * wordResidue inverse = 1 := by
    dsimp only [inverse]
    rw [geometricInverse_residue]
    simpa [wordResidue] using odd_modular_inverse n (b.toNat : ℤ) hb
  have bits : guardedMaskQuotient n x ∘ Sum.inl = wordEquiv n (c*inverse) := by
    funext j
    simp [guardedMaskQuotient,odd,b,c,inverse]
  refine ⟨by simp [guardedMaskQuotient,odd],fun z => ?_⟩
  rw [bits,show wordValue (wordEquiv n (c*inverse)) = c*inverse from
    (wordEquiv n).symm_apply_apply _,mask_wordResidue_mul]
  change wordResidue c * wordResidue inverse = z ↔ wordResidue c = wordResidue b*z
  constructor
  · intro h
    calc
      wordResidue c = wordResidue c * (wordResidue b * wordResidue inverse) := by rw [binv,mul_one]
      _ = wordResidue b*z := by rw [← h]; ring
  · intro h
    rw [h,show (wordResidue b*z)*wordResidue inverse = z*(wordResidue b*wordResidue inverse) by ring,
      binv,mul_one]

theorem guardedMaskQuotient_even (n : ℕ) (x : QuotientInput n → Bool)
    (even : (wordValue (x ∘ Sum.inl)).getLsbD 0 = false) :
    guardedMaskQuotient n x (.inr ()) = true ∧
      guardedMaskQuotient n x ∘ Sum.inl = (fun _ => false) := by
  simp [guardedMaskQuotient,even]

end

end DepthReduction.Exact.CatalyticQFT

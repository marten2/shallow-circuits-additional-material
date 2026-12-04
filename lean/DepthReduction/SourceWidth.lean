module

public import DepthReduction.OrdinaryFlagPass

/-! # Total width after flagged restoration

These bounds count all wires of the clean native circuit, including flag scratch,
the spatial seed, every retained pairing register, terminal scratch, and
both compiled exterior Cliffords. The arity bound in each pairing round
is fixed at twelve.
-/

@[expose] public section
namespace DepthReduction.Paper
open Circuit Seed.Native.Spatial DepthReduction.Paper.Composition
noncomputable section

private theorem passes_le (m : ℕ) : passes m ≤ m := by
  induction m using passes.induct with
  | case1 m h => simp [passes,h]
  | case2 m h ih =>
    rw [passes,ite_eq_right h]
    have less : pairCount m < m := by unfold pairCount; omega
    omega

/-- A polynomial in the encoded width, encoded depth and initial site count.
The pairing-layout constant is evaluated at the fixed arity twelve. -/
def widthPolynomial (k D L : ℕ) : ℕ :=
  let M := 12*L + (15*k*D + 3*k) + (D+1)*L*Pairing.RoundLayout.roundWidthConstant 12
  205*M + 258*M^2 + 25*L

private theorem polynomial_mono {k k' d d' l l' : ℕ} (hk : k ≤ k') (hd : d ≤ d') (hl : l ≤ l') :
    widthPolynomial k d l ≤ widthPolynomial k' d' l' := by
  dsimp [widthPolynomial]; gcongr

private theorem total_le (k D L B sites fresh pairings : ℕ) (hb : 1 ≤ B)
    (count : sites ≤ L*B) (initial : k + fresh = 15*k*D + 3*k)
    (work : pairings ≤ passes (D+1) * (L * Pairing.RoundLayout.roundWidthConstant 12 * B)) :
    let m := 12*sites + k + fresh + pairings
    205*m + 258*m^2 + 25*sites ≤ widthPolynomial k D L * B^2 := by
  let C := Pairing.RoundLayout.roundWidthConstant 12
  let P := 12*L + (15*k*D + 3*k) + (D+1)*L*C
  let m := 12*sites + k + fresh + pairings
  have cap : passes (D+1) ≤ D+1 := passes_le _
  have w : pairings ≤ (D+1) * (L*C*B) := work.trans (Nat.mul_le_mul_right _ cap)
  have constants : 15*k*D + 3*k ≤ (15*k*D + 3*k)*B := by simpa using Nat.mul_le_mul_left (15*k*D+3*k) hb
  have limit : m ≤ P*B := by dsimp [m,P]; nlinarith only [w,count,initial,constants]
  have b₂ : B ≤ B^2 := by simpa [sq] using Nat.mul_le_mul_left B hb
  have limit₂ := limit.trans (Nat.mul_le_mul_left P b₂)
  have sites₂ := count.trans (Nat.mul_le_mul_left L b₂)
  have sqr := Nat.pow_le_pow_left limit 2
  change 205*m+258*m^2+25*sites ≤ (205*P+258*P^2+25*L)*B^2
  nlinarith only [limit₂,sqr,sites₂]

private theorem seed_card (k D : ℕ) : k + Fintype.card (Fresh k D) = 15*k*D + 3*k := by
  simpa only [Physical,Fintype.card_sum,Fintype.card_fin] using register_width k D

/-- The explicit (D^2)-exponent after flagging, composition and scratch
restoration. Only the physical pairing branch identities remain as premises. -/
theorem ordinary_source_bound (p : Program (Fin n)) (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (branches : ∀ j : Fin (FlaggedSeed.rounds (OrdinaryFlag.program p)),
      (RoundState.advance^[j.val] (roundState (OrdinaryFlag.program p))).BasisBranches) :
    let k := 3*n+1
    let D := 76*p.length
    let L := D*(234*k)+12*k
    ∃ (a : Composition.Register) (q : Program (Fin n ⊕ a.Wire)), Clean q (run p) ∧
      depth q ≤ FlaggedSeed.roundTripDepth + compiledDepthBound 4 ∧
      Fintype.card (Fin n ⊕ a.Wire) ≤ widthPolynomial k D L * (widthBase*3746)^(4*(D+2)^2) := by
  let src := OrdinaryFlag.program p
  let k := Fintype.card (OrdinaryFlag.Ambient n)
  let l := src.length*(234*k)+12*k
  let b := widthBase*3746
  let w := b^(2*(src.length+2)^2)
  have pos : 0 < b := Nat.mul_pos widthBase_pos (by decide)
  have qord := OrdinaryFlag.program_ordinary p ordinary
  obtain ⟨a,c,ok,dep,wid⟩ := OrdinaryFlagPass.reduction p branches
  refine ⟨a,c,ok,dep,wid.trans ?_⟩
  have small := total_le k src.length l w (ActiveChain.generated src).sites (Fintype.card (Fresh k src.length))
    (pairingSpace (roundState src).chain) (Nat.one_le_pow _ _ pos) (ordinary_sites src qord)
    (seed_card ..) (ordinary_pairingSpace src qord)
  apply small.trans
  have d : src.length ≤ 76*p.length := OrdinaryFlag.program_depth p
  have kw : k = 3*n+1 := OrdinaryFlag.ambient_width n
  have leaves : l ≤ 76*p.length*(234*(3*n+1))+12*(3*n+1) := by unfold l; rw [kw]; gcongr
  apply Nat.mul_le_mul (polynomial_mono kw.le d leaves)
  rw [show w^2 = b^(4*(src.length+2)^2) by simp only [w,←pow_mul]; congr 1; ring]
  apply Nat.pow_le_pow_right pos; gcongr



/-- The width of the clean simulator for an encoded physical source whose
Clifford transfer rows and columns have weight at most `b`. -/
theorem spread_encoded_bound {L F : Type} [DecidableEq L] [Fintype L] [DecidableEq F] [Fintype F]
    (label : L → Restoration.Flags F) (p : Program L) (src : Program (Fin k))
    (encoded : Composition.Pass (flagged label p) (source src)) (he : encoded.cliffords)
    (prep : depth encoded.prep ≤ GeneralClifford.depthBound)
    (b : ℕ) (rows : ∀ l ∈ src.map Seed.ofPhysical, ∀ i, (l.transfer i).length ≤ b)
    (cols : ∀ l ∈ src.map Seed.ofPhysical, ∀ i, (Seed.column l i).length ≤ b)
    (branches : ∀ j : Fin (FlaggedSeed.rounds src),
      (RoundState.advance^[j.val] (roundState src)).BasisBranches) :
    let D := src.length
    let sites := D*(2*k*((1+6*b)*9))+12*k
    ∃ (a : Composition.Register) (c : Program (L ⊕ a.Wire)), Clean c (run p) ∧
      depth c ≤ FlaggedSeed.roundTripDepth + compiledDepthBound 4 ∧
      Fintype.card (L ⊕ a.Wire) ≤ widthPolynomial k D sites * (4096*widthBase*(b+2)^2)^(4*(D+2)^2) := by
  obtain ⟨a,c,ok,dep,wid⟩ := FlaggedSeed.from_encoded label p src encoded he prep branches
  refine ⟨a,c,ok,dep,wid.trans ?_⟩
  let A := 8*max 12 (2*(1+2*b)*((1+6*b)*9))+2
  let M := widthBase*A
  let w := M^(2*(src.length+2)^2)
  let l := src.length*(2*k*((1+6*b)*9))+12*k
  have hs : ActiveChain.generated src = reducedChain (src.map Seed.ofPhysical) := by
    unfold ActiveChain.generated Seed.fromCircuit reducedChain
    cases Seed.reduce (src.map Seed.ofPhysical) <;> rfl
  have count : (ActiveChain.generated src).sites ≤ l*w := by
    rw [hs]; simpa only [List.length_map,l,w,M,A] using spread_sites _ b rows cols
  have pairs : pairingSpace (roundState src).chain ≤ passes (src.length+1) *
      (l * Pairing.RoundLayout.roundWidthConstant 12 * w) := by
    change pairingSpace (sourceChain (src.map Seed.ofPhysical)) ≤ _
    simpa only [List.length_map,l,w,M,A] using spread_pairingSpace _ b rows cols
  have pos : 0 < M := Nat.mul_pos widthBase_pos (by dsimp [A]; omega)
  have bound := total_le k src.length l w _ _ _ (Nat.one_le_pow _ _ pos) count (seed_card ..) pairs
  apply bound.trans
  apply Nat.mul_le_mul_left
  rw [show w^2 = M^(4*(src.length+2)^2) by simp only [w,←pow_mul]; congr 1; ring]
  apply Nat.pow_le_pow_left
  have ar : A ≤ 4096*(b+2)^2 := by
    dsimp [A]; rcases le_total 12 (2*(1+2*b)*((1+6*b)*9)) with h|h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  calc M ≤ widthBase * (4096*(b+2)^2) := Nat.mul_le_mul_left _ ar
       _ = _ := by ring

end
end DepthReduction.Paper

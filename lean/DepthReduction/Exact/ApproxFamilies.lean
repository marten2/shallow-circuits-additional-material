module

public import DepthReduction.Exact.LocalNormalization
public import DepthReduction.Manuscript.SynthesisWidth

/-! # Uniform resource bounds for the approximate manuscript consequences -/

@[expose] public section

namespace DepthReduction.Exact.ApproxFamilies

open Circuit Manuscript ObliviousAA ChannelComparison
open Assembly (ordinaryPolynomial ordinaryExponent widthConstant mainPolynomial)
open Paper.Composition (Register)
open scoped Nat

noncomputable section

/-- Identify the retained logical and reference coordinates and the
discarded workspace in a clean-input circuit. -/
def cleanOutputLayout (L A ρ : Type) :
    (((L → Bool) × ρ) × (A → Bool)) ≃ (((L ⊕ A) → Bool) × ρ) :=
  ⟨fun x => (Sum.elim x.1.1 x.2, x.1.2),
    fun y => ((y.1 ∘ Sum.inl,y.2),y.1 ∘ Sum.inr),
    by intro x; simp,
    by
      intro y
      refine Prod.ext (funext fun i => ?_) rfl
      cases i <;> rfl⟩

/-- The diamond estimate is expressed on arbitrary input operators and
uniformly over every finite reference dimension. The two inequalities
test the encoded joint output and the reduced logical output. -/
def CleanChannelApprox {L A : Type} [Fintype L] [Fintype A]
    [DecidableEq L] [DecidableEq A] (p : Program (L ⊕ A))
    (U : RegisterKet L →ₗᵢ[ℂ] RegisterKet L) (ε : ℝ) : Prop :=
  ∀ (ρ : Type) [Fintype ρ] [DecidableEq ρ]
    (X : Matrix ((L → Bool) × ρ) ((L → Bool) × ρ) ℂ),
    let J := cleanEmbedding L A
    let Y := channel (amplify (isometryMatrix ((nativeIsometry p).comp J))) X
    traceNorm (Y - channel (amplify (isometryMatrix (J.comp U))) X) ≤ ε*traceNorm X ∧
    traceNorm (partialTrace (cleanOutputLayout L A ρ) Y -
      channel (amplify (isometryMatrix U)) X) ≤ ε*traceNorm X

private theorem clean_amplify_entry {L A ρ : Type} [Fintype L] [Fintype A]
    [DecidableEq L] [DecidableEq A] [DecidableEq ρ]
    (U : RegisterKet L →ₗᵢ[ℂ] RegisterKet L)
    (x y : (L → Bool) × ρ) (b : A → Bool) :
    amplify (isometryMatrix ((cleanEmbedding L A).comp U)) (cleanOutputLayout L A ρ (x,b)) y =
      if b = (fun _ => false) then amplify (isometryMatrix U) x y else 0 := by
  classical
  have work : (∀ a, b a = false) ↔ b = (fun _ => false) := funext_iff.symm
  let v := U (EuclideanSpace.single y.1 1)
  change (if x.2 = y.2 then cleanEmbedding L A v (Sum.elim x.1 b) else 0) =
    if b = (fun _ => false) then (if x.2 = y.2 then v x.1 else 0) else 0
  rw [cleanEmbedding_apply]
  by_cases h : x.2 = y.2 <;> simp [h, cleanInput, work]

theorem discard_clean_ideal {L A ρ : Type} [Fintype L] [Fintype A] [Fintype ρ]
    [DecidableEq L] [DecidableEq A] [DecidableEq ρ]
    (U : RegisterKet L →ₗᵢ[ℂ] RegisterKet L)
    (X : Matrix ((L → Bool) × ρ) ((L → Bool) × ρ) ℂ) :
    partialTrace (cleanOutputLayout L A ρ)
      (channel (amplify (isometryMatrix ((cleanEmbedding L A).comp U))) X) =
    channel (amplify (isometryMatrix U)) X := by
  classical
  ext x y
  let B := amplify (isometryMatrix U) (ρ := ρ)
  let zero : A → Bool := fun _ => false
  change (∑ b : A → Bool, channel (amplify (isometryMatrix ((cleanEmbedding L A).comp U))) X
    (cleanOutputLayout L A ρ (x,b)) (cleanOutputLayout L A ρ (y,b))) = channel B X x y
  simp only [channel,Matrix.mul_apply,Matrix.conjTranspose_apply,clean_amplify_entry]
  rw [Finset.sum_eq_single zero]
  · simp [zero,B]
  · intro b _ hb
    simp [show b ≠ (fun _ => false) from hb]
  · simp

theorem cleanApprox_channels {L A : Type} [Fintype L] [Fintype A]
    [DecidableEq L] [DecidableEq A] (p : Program (L ⊕ A))
    (U : RegisterKet L →ₗᵢ[ℂ] RegisterKet L) (η ε : ℝ)
    (h : CleanApprox p U.toContinuousLinearMap η) (budget : 2*η ≤ ε) :
    CleanChannelApprox p U ε := by
  intro ρ _ _ X
  have e := approxOn_traceNorm (cleanEmbedding L A) p U η h X
  have xnn : 0 ≤ traceNorm X := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have e' := e.trans (mul_le_mul_of_nonneg_right budget xnn)
  refine ⟨e',?_⟩
  rw [← discard_clean_ideal (A := A) U X,← partialTrace_sub]
  exact (partialTrace_traceNorm_le _ _).trans e'

/-- The discrete log-log budget used by the synthesis envelope. -/
def loglog (n : ℕ) : ℕ := Nat.clog 2 (n+2).log2+1

private theorem log_pos (n : ℕ) : 1 ≤ (n+2).log2 :=
  (Nat.le_log2 (by omega)).2 (by omega)

private theorem depth_at_precision (vas : VasconcelosBounded) (n K : ℕ) (δ : ℝ)
    (hp : synthesisPrecision δ+2 ≤ K*(n+2).log2) :
    max (vas.depthConstant*(Nat.clog 2 (synthesisPrecision δ+2)+1)) 1 ≤
      (vas.depthConstant*(Nat.clog 2 K+1)+1)*loglog n := by
  apply (synthesisClockDepth_loglog vas n K δ hp).trans
  apply max_le
  · have h : Nat.clog 2 K+Nat.clog 2 (n+2).log2+1 ≤
        (Nat.clog 2 K+1)*loglog n := by
      unfold loglog
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      omega
    exact (Nat.mul_le_mul_left _ h).trans (by rw [← Nat.mul_assoc, Nat.add_mul]; omega)
  · exact Nat.succ_le_of_lt (by unfold loglog; positivity)

/-- Finite synthesis with a uniform logarithmic precision and
log-log depth envelope. The partitioned synthesis proof places the
bounded-arity module of each site on its own clean work bank. -/
theorem synthesize_family (vas : VasconcelosBounded) (a b : ℕ) :
    ∃ C D : ℕ, ∀ n : ℕ, ∀ {L : Type} [Fintype L] [DecidableEq L]
      (bs : List (PartitionedLayer L)) (ε : ℝ), 0 < ε → ε < 1 →
      ε⁻¹ ≤ ((n : ℝ)+2)^a → (PartitionedLayer.gateCount bs : ℝ)+1 ≤ ((n : ℝ)+2)^b →
      ∃ (R : Register) (p : Program (L ⊕ R.Wire)),
        CleanApprox p (PartitionedLayer.idealRun bs).toContinuousLinearMap (ε/2) ∧
        CleanChannelApprox p (PartitionedLayer.idealRun bs) ε ∧
        depth p ≤ C*bs.length*loglog n ∧
        Fintype.card R.Wire ≤ PartitionedLayer.gateCount bs*(D*(n+2).log2) ∧
        ((∀ l ∈ bs, FanoutExpansion.OrdinaryProgram l.native) → FanoutExpansion.OrdinaryProgram p) := by
  let K := 2*(a+b+1)+2
  let C := vas.depthConstant*(Nat.clog 2 K+1)+1
  refine ⟨C,vas.ancillaryConstant*K,?_⟩
  intro n L _ _ bs ε ep es ei sites
  let s := PartitionedLayer.gateCount bs
  let δ := synthesisTolerance s ε
  obtain ⟨pos,small,herr⟩ := synthesisTolerance_bounds s ep es
  have prec := synthesisPrecision_log_bound n (a+b+1) pos
    (synthesisTolerance_inv_bound n s a b ep ei sites)
  obtain ⟨R,p,h,d,w,o⟩ := vas.synthesize_partitioned bs δ pos small
  have h' := h.mono herr
  refine ⟨R,p,h',cleanApprox_channels p _ _ ε h' (by linarith),?_,?_,o⟩
  · exact d.trans ((Nat.mul_le_mul_left _ (depth_at_precision vas n K δ prec)).trans_eq (by dsimp only [C]; ac_rfl))
  · apply w.trans
    apply Nat.mul_le_mul_left
    exact (Nat.mul_le_mul_left vas.ancillaryConstant
      ((Nat.le_succ _).trans prec)).trans_eq (by rw [Nat.mul_assoc])

private theorem ordinary_seed {n : ℕ} {p : Program (Fin n)}
    (h : FanoutExpansion.OrdinaryProgram p) :
    ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g := by
  intro l hl g hg
  cases g <;> exact h l hl _ hg

/-- Compress a synthesized source in consecutive blocks. Keep the
original input coordinates and the joint-output error certificate. -/
theorem compile_synthesized {L R : Type} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
    (p : Program (L ⊕ R)) (ord : FanoutExpansion.OrdinaryProgram p)
    (U : RegisterKet L →ₗᵢ[ℂ] RegisterKet L) (ε : ℝ)
    (h : CleanApprox p U.toContinuousLinearMap ε) (r t : ℕ) (fits : depth p ≤ r*t) :
    ∃ (A : Register) (q : Program (L ⊕ (R ⊕ A.Wire))),
      CleanApprox q U.toContinuousLinearMap ε ∧ depth q ≤ r*Assembly.depthBound ∧
      Fintype.card (L ⊕ (R ⊕ A.Wire)) ≤
        ordinaryPolynomial (Fintype.card (L ⊕ R)) t * 2^(ordinaryExponent*(t+1)^2) := by
  let e := Fintype.equivFin (L ⊕ R)
  let p' := p.map (Layer.rename e.toEmbedding)
  have ho : FanoutExpansion.OrdinaryProgram p' := FanoutExpansion.ordinary_rename _ ord
  have hd : p'.length ≤ r*t := by simpa only [p',List.length_map,depth] using fits
  obtain ⟨A,q,hq,d,w⟩ := serial_compile p' (ordinary_seed ho) hd
  have h₀ : ApproxOn (cleanEmbedding L R) p U.toContinuousLinearMap ε := h
  let f := (Equiv.sumCongr e.symm (Equiv.refl A.Wire)).trans (Equiv.sumAssoc L R A.Wire)
  refine ⟨A,q.map (Layer.rename f.toEmbedding),((h₀.rename e).after_exact hq).unindex_work e,?_,?_⟩
  · simpa only [depth,List.length_map,Manuscript.depthBound] using d
  · rw [← Fintype.card_congr f]
    exact w

theorem synth_width (n a b D N r : ℕ)
    (hN : N ≤ (n+2)^a) (hr : r ≤ (n+2)^b*(D*(n+2).log2)) :
    N+r ≤ (D+1)*(n+2)^(max a (b+1)) := by
  have bm : 1 ≤ n+2 := by omega
  have h1 := (Nat.log2_le_self (n+2))
  have p1 := Nat.pow_le_pow_right (by omega : 0 < n+2) (le_max_left a (b+1))
  have p2 := Nat.pow_le_pow_right (by omega : 0 < n+2) (le_max_right a (b+1))
  have rr : r ≤ D*(n+2)^(max a (b+1)) := by
    calc
      _ ≤ (n+2)^b*(D*(n+2)) := hr.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1))
      _ = D*(n+2)^(b+1) := by rw [pow_succ]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ p2
  rw [Nat.add_mul,Nat.one_mul,Nat.add_comm N r]
  exact Nat.add_le_add rr (hN.trans p1)

private theorem width_square_aux (c e n t k D W m : ℕ)
    (hm : m+2 ≤ D*(n+2)^W) (hn : n+2 ≤ D*(n+2)^W)
    (sq : (t+1)^2 ≤ k*(n+2).log2) :
    c*((m+1)*(t+1))^8*2^(e*(t+1)^2) ≤
      c*k^8*D^(16+e*k)*(n+2)^(W*(16+e*k)) := by
  let N := D*(n+2)^W
  have hlog : 2^(n+2).log2 ≤ n+2 := Nat.log2_self_le (by omega)
  have expBound : 2^(e*(t+1)^2) ≤ (n+2)^(e*k) := by
    calc
      _ ≤ 2^(e*(k*(n+2).log2)) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ sq)
      _ = (2^(n+2).log2)^(e*k) := by rw [← pow_mul]; congr 1; ac_rfl
      _ ≤ _ := Nat.pow_le_pow_left hlog _
  have small : t+1 ≤ k*(n+2) := by
    have h : t+1 ≤ (t+1)^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    exact h.trans (sq.trans (Nat.mul_le_mul_left _ (Nat.log2_le_self _)))
  have prod : (m+1)*(t+1) ≤ k*N^2 := by
    have hmn : m+1 ≤ N := (Nat.le_succ _).trans hm
    refine (Nat.mul_le_mul hmn (small.trans (Nat.mul_le_mul_left _ hn))).trans_eq ?_
    change N*(k*N) = k*N^2
    rw [pow_two,Nat.mul_left_comm]
  calc
    _ ≤ (c*(k*N^2)^8)*N^(e*k) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left prod 8))
        (expBound.trans (Nat.pow_le_pow_left hn _))
    _ = _ := by
      rw [mul_pow,← pow_mul,← Nat.mul_assoc c, Nat.mul_assoc (c*k^8),← pow_add]
      show c*k^8*N^(16+e*k) = _
      rw [show N = D*(n+2)^W from rfl, mul_pow, ← Nat.mul_assoc, ← pow_mul]

private theorem width_square_bound (n t k D W m : ℕ)
    (hm : m+2 ≤ D*(n+2)^W) (hn : n+2 ≤ D*(n+2)^W)
    (sq : (t+1)^2 ≤ k*(n+2).log2) :
    ordinaryPolynomial m t*2^(ordinaryExponent*(t+1)^2) ≤
      widthConstant*k^8*D^(16+ordinaryExponent*k)*(n+2)^(W*(16+ordinaryExponent*k)) :=
  width_square_aux widthConstant ordinaryExponent n t k D W m hm hn sq

/-- Shallow arbitrary-single-qubit sources at the manuscript threshold.
The square of the source depth times the log-log overhead is bounded
by a constant times the binary logarithm of the family index. -/
theorem shallow_family (vas : VasconcelosBounded) (a b w K : ℕ) :
    ∃ C E : ℕ, ∀ n : ℕ, ∀ {L : Type} [Fintype L] [DecidableEq L]
      (bs : List (PartitionedLayer L)) (ε : ℝ), 0 < ε → ε < 1 →
      ε⁻¹ ≤ ((n : ℝ)+2)^a → (PartitionedLayer.gateCount bs : ℝ)+1 ≤ ((n : ℝ)+2)^b →
      Fintype.card L ≤ (n+2)^w →
      (∀ l ∈ bs, FanoutExpansion.OrdinaryProgram l.native) →
      ((bs.length+1)*loglog n)^2 ≤ K*(n+2).log2 →
      ∃ (R : Register) (q : Program (L ⊕ R.Wire)),
        CleanApprox q (PartitionedLayer.idealRun bs).toContinuousLinearMap (ε/2) ∧
        CleanChannelApprox q (PartitionedLayer.idealRun bs) ε ∧
        depth q ≤ Assembly.depthBound ∧ Fintype.card (L ⊕ R.Wire) ≤ C*(n+2)^E := by
  obtain ⟨H,D,synth⟩ := synthesize_family vas a b
  let k := (H+1)^2*K
  let exp := 16+ordinaryExponent*k
  let W := max w (b+1)
  refine ⟨widthConstant*k^8*(D+3)^exp,W*exp,?_⟩
  intro n L _ _ bs ε ep es ei bsCount hL ord small
  obtain ⟨R,p,a,_,d,hR,ho⟩ := synth n bs ε ep es ei bsCount
  let t := H*bs.length*loglog n
  let N := (D+3)*(n+2)^W
  have num : PartitionedLayer.gateCount bs ≤ (n+2)^b := by
    exact_mod_cast (show (PartitionedLayer.gateCount bs : ℝ) ≤ ((n : ℝ)+2)^b by linarith)
  have r : Fintype.card R.Wire ≤ (n+2)^b*(D*(n+2).log2) :=
    hR.trans (Nat.mul_le_mul_right _ num)
  have widths : Fintype.card (L ⊕ R.Wire)+2 ≤ N := by
    rw [Fintype.card_sum]
    have h := synth_width n w b D _ _ hL r
    dsimp only [N]
    rw [show D+3 = (D+1)+2 by omega,Nat.add_mul]
    exact Nat.add_le_add h (by
      have hh : 1 ≤ (n+2)^W := Nat.succ_le_of_lt (by positivity)
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left 2 hh)
  have loglog_pos : 1 ≤ loglog n := by unfold loglog; omega
  have dep : t+1 ≤ (H+1)*((bs.length+1)*loglog n) := by
    dsimp only [t]
    rw [← Nat.mul_assoc]
    have first : H*bs.length+1 ≤ (H+1)*(bs.length+1) := by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
      omega
    exact (Nat.add_le_add_left loglog_pos _).trans (by
      simpa only [Nat.add_mul,Nat.one_mul] using Nat.mul_le_mul_right (loglog n) first)
  have sq : (t+1)^2 ≤ k*(n+2).log2 := by
    refine (Nat.pow_le_pow_left dep 2).trans ?_
    rw [mul_pow]
    simpa only [k,Nat.mul_assoc] using Nat.mul_le_mul_left ((H+1)^2) small
  obtain ⟨A,q,hq,dq,wq⟩ := compile_synthesized p (ho ord) _ (ε/2) a 1 t (by rwa [Nat.one_mul])
  refine ⟨R.sum A,q,hq,cleanApprox_channels q _ _ ε hq (by linarith),by rwa [Nat.one_mul] at dq,?_⟩
  apply wq.trans
  have np : n+2 ≤ N := by
    have hW : 1 ≤ W := by dsimp [W]; omega
    have h : n+2 ≤ (n+2)^W := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < n+2) hW
    exact h.trans (Nat.le_mul_of_pos_left _ (by omega))
  exact width_square_bound _ _ _ _ _ _ widths np sq


private theorem synth_width_envelope (n w b D logical work : ℕ)
    (hL : logical ≤ (n+2)^w) (hR : work ≤ (n+2)^b*(D*(n+2).log2)) :
    let N := (D+3)*(n+2)^(max w (b+1))
    logical+work+2 ≤ N ∧ n+2 ≤ N := by
  let W := max w (b+1)
  have h := synth_width n w b D _ _ hL hR
  have hh : 1 ≤ (n+2)^W := Nat.succ_le_of_lt (by positivity)
  have hW : 1 ≤ W := (Nat.succ_pos _).trans_le (le_max_right _ _)
  have hn : n+2 ≤ (n+2)^W := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < n+2) hW
  constructor
  · rw [show D+3 = (D+1)+2 by omega,Nat.add_mul]
    exact Nat.add_le_add h (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 2 hh)
  · exact hn.trans (Nat.le_mul_of_pos_left _ (by omega))

/-- The polynomial-width serial choice for arbitrary ordinary source
depth, in terms of the family's nominal input index. -/
theorem serial_family (vas : VasconcelosBounded) (a b w : ℕ) :
    ∃ H C E : ℕ, ∀ n : ℕ, ∀ {L : Type} [Fintype L] [DecidableEq L]
      (bs : List (PartitionedLayer L)) (ε : ℝ), 0 < ε → ε < 1 →
      ε⁻¹ ≤ ((n : ℝ)+2)^a → (PartitionedLayer.gateCount bs : ℝ)+1 ≤ ((n : ℝ)+2)^b →
      Fintype.card L ≤ (n+2)^w → (∀ l ∈ bs, FanoutExpansion.OrdinaryProgram l.native) →
      ∃ (R : Register) (q : Program (L ⊕ R.Wire)),
        CleanApprox q (PartitionedLayer.idealRun bs).toContinuousLinearMap (ε/2) ∧
        CleanChannelApprox q (PartitionedLayer.idealRun bs) ε ∧
        depth q ≤ (H*bs.length*loglog n ⌈/⌉ (n+2).log2.sqrt)*Assembly.depthBound ∧
        Fintype.card (L ⊕ R.Wire) ≤ C*(n+2)^E := by
  obtain ⟨H,D,synth⟩ := synthesize_family vas a b
  let exp := 16+ordinaryExponent*4
  let W := max w (b+1)
  refine ⟨H,widthConstant*4^8*(D+3)^exp,W*exp,?_⟩
  intro n L _ _ bs ε ep es ei bsCount hL ord
  obtain ⟨R,p,h,_,dep,work,ho⟩ := synth n bs ε ep es ei bsCount
  let t := (n+2).log2.sqrt
  let r := H*bs.length*loglog n ⌈/⌉ t
  have tp : 0 < t := Nat.sqrt_pos.mpr (log_pos n)
  have fits : depth p ≤ r*t := dep.trans
    ((le_smul_ceilDiv (b := H*bs.length*loglog n) tp).trans_eq (Nat.mul_comm t r))
  have sq : (t+1)^2 ≤ 4*(n+2).log2 := by
    have le : t+1 ≤ 2*t := by omega
    exact (Nat.pow_le_pow_left le 2).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.sqrt_le' _))
  have count : PartitionedLayer.gateCount bs ≤ (n+2)^b := by
    exact_mod_cast (show (PartitionedLayer.gateCount bs : ℝ) ≤ ((n : ℝ)+2)^b by linarith)
  obtain ⟨hm,hn⟩ := synth_width_envelope n w b D _ _ hL (work.trans (Nat.mul_le_mul_right _ count))
  obtain ⟨A,q,hq,dq,wq⟩ := compile_synthesized p (ho ord) _ (ε/2) h r t fits
  rw [← Fintype.card_sum] at hm
  exact ⟨R.sum A,q,hq,cleanApprox_channels q _ _ ε hq (by linarith),dq,
    wq.trans (width_square_bound _ _ _ _ _ _ hm hn sq)⟩

private theorem width_polylog_aux (c e m t B J Q : ℕ)
    (Bpos : 1 ≤ B) (hm : m+1 ≤ 2^(J*B)) (ht : t+1 ≤ Q*B) :
    c*((m+1)*(t+1))^8*2^(e*(t+1)^2) ≤ c*2^((8*(J+Q)+e*Q^2)*B^2) := by
  have prod : (m+1)*(t+1) ≤ 2^((J+Q)*B) := by
    rw [Nat.add_mul J Q B,pow_add]
    exact Nat.mul_le_mul hm (ht.trans Nat.lt_two_pow_self.le)
  have sq : (t+1)^2 ≤ Q^2*B^2 := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left ht 2
  have enlarge : B ≤ B^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ Bpos
  calc
    _ ≤ c*(2^((J+Q)*B))^8*2^(e*(Q^2*B^2)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left prod 8))
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ sq))
    _ = c*2^(((J+Q)*B)*8+e*(Q^2*B^2)) := by rw [← pow_mul,Nat.mul_assoc c,← pow_add]
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_right (by decide)
      have h := Nat.mul_le_mul_left (8*(J+Q)) enlarge
      calc
        _ = (8*(J+Q))*B + (e*Q^2)*B^2 := by ac_rfl
        _ ≤ (8*(J+Q))*B^2 + (e*Q^2)*B^2 := Nat.add_le_add_right h _
        _ = _ := (Nat.add_mul _ _ _).symm

/-- Fixed-depth, quasipolynomial-width side of the arbitrary-gate QNC
corollary. Together with `serial_family`, this keeps the square of the
log-log synthesis overhead visible in the exponent. -/
theorem nc_fixed_family (vas : VasconcelosBounded) (a b w k K : ℕ) (kp : 1 ≤ k) :
    ∃ E : ℕ, ∀ n : ℕ, ∀ {L : Type} [Fintype L] [DecidableEq L]
      (bs : List (PartitionedLayer L)) (ε : ℝ), 0 < ε → ε < 1 →
      ε⁻¹ ≤ ((n : ℝ)+2)^a → (PartitionedLayer.gateCount bs : ℝ)+1 ≤ ((n : ℝ)+2)^b →
      Fintype.card L ≤ (n+2)^w → (∀ l ∈ bs, FanoutExpansion.OrdinaryProgram l.native) →
      bs.length ≤ K*((n+2).log2+1)^k →
      ∃ (R : Register) (q : Program (L ⊕ R.Wire)),
        CleanApprox q (PartitionedLayer.idealRun bs).toContinuousLinearMap (ε/2) ∧
        CleanChannelApprox q (PartitionedLayer.idealRun bs) ε ∧
        depth q ≤ Assembly.depthBound ∧
        Fintype.card (L ⊕ R.Wire) ≤ widthConstant*2^(E*(((n+2).log2+1)^k*loglog n)^2) := by
  obtain ⟨H,D,synth⟩ := synthesize_family vas a b
  let W := max w (b+1)
  let J := D+3+W
  let Q := H*K+1
  refine ⟨8*(J+Q)+ordinaryExponent*Q^2,?_⟩
  intro n L _ _ bs ε ep es ei bsCount hL ord small
  obtain ⟨R,p,h,_,dep,work,ho⟩ := synth n bs ε ep es ei bsCount
  let T := (n+2).log2+1
  let B := T^k*loglog n
  let t := H*bs.length*loglog n
  have loglog_pos : 1 ≤ loglog n := by unfold loglog; omega
  have tB : T ≤ B := by
    have hT : T ≤ T^k := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by dsimp [T]; omega) kp
    exact hT.trans (Nat.le_mul_of_pos_right _ loglog_pos)
  have Bpos : 1 ≤ B := (Nat.succ_pos _).trans_le tB
  have ht : t+1 ≤ Q*B := by
    have e : t ≤ (H*K)*B := by
      dsimp only [t,B]
      calc
        _ ≤ H*(K*T^k)*loglog n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small)
        _ = _ := by ac_rfl
    rw [show Q = H*K+1 from rfl,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add e Bpos
  have count : PartitionedLayer.gateCount bs ≤ (n+2)^b := by
    exact_mod_cast (show (PartitionedLayer.gateCount bs : ℝ) ≤ ((n : ℝ)+2)^b by linarith)
  obtain ⟨hm,_⟩ := synth_width_envelope n w b D _ _ hL (work.trans (Nat.mul_le_mul_right _ count))
  rw [← Fintype.card_sum] at hm
  have hexp : Fintype.card (L ⊕ R.Wire)+1 ≤ 2^(J*B) := by
    have hT : n+2 ≤ 2^T := (Nat.lt_log2_self (n := n+2)).le
    calc
      _ ≤ (D+3)*(n+2)^W := (Nat.le_succ _).trans hm
      _ ≤ 2^(D+3)*(2^T)^W := Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hT _)
      _ = 2^((D+3)+T*W) := by rw [← pow_mul,← pow_add]
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        rw [show J = D+3+W from rfl,Nat.add_mul (D+3) W B,Nat.mul_comm T W]
        exact Nat.add_le_add (Nat.le_mul_of_pos_right _ Bpos) (Nat.mul_le_mul_left _ tB)
  obtain ⟨A,q,hq,dq,wq⟩ := compile_synthesized p (ho ord) _ (ε/2) h 1 t (by rwa [Nat.one_mul])
  exact ⟨R.sum A,q,hq,cleanApprox_channels q _ _ ε hq (by linarith),by rwa [Nat.one_mul] at dq,
    wq.trans (width_polylog_aux widthConstant ordinaryExponent _ _ B J Q Bpos hexp ht)⟩

end
end DepthReduction.Exact.ApproxFamilies

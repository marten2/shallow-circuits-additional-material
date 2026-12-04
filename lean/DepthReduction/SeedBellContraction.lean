module

public import DepthReduction.SeedExit

/-! # Contraction of the two physical seed stations

Each fixed input is first expanded in the graph basis on the B endpoints.
The emitted matching difference and the output Hadamards turn it into a
normalized Bell bra in the selected matching. The forward and return bras
then contract the Choi halves carrying the signed middle correction.
-/

@[expose] public section
namespace DepthReduction.Seed.Native.Spatial
open Circuit NativeBank Slots Teleportation

noncomputable def bellBra (π : Fin n → Fin n) (μ ν a b : Word n) :=
  (scale^n * character a ν) * basis (fun i => xor (a (π i)) (b i)) μ

noncomputable def walsh (a b : Word n) := scale^n * character a b

private theorem char_add (a b c : Word n) :
    character (fun i => xor (a i) (b i)) c = character a c * character b c := by
  simp only [character,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro i _
  cases a i <;> cases b i <;> cases c i <;> norm_num [Slots.phase]

private theorem orth1 (a b : Bool) :
    (∑ z : Bool, (scale * Slots.phase (a && z)) * (scale * Slots.phase (b && z))) =
      if a=b then 1 else 0 := by
  cases a <;> cases b <;> norm_num [Slots.phase,scale_sq]

theorem walsh_orthogonal (a b : Word n) :
    (∑ z : Word n, walsh a z * walsh b z) = basis a b := by
  classical
  have entry (v z : Word n) : walsh v z = ∏ i, scale * Slots.phase (v i && z i) := by
    simp [walsh,character,Finset.prod_mul_distrib]
  simp only [entry,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i z => (scale * Slots.phase (a i && z)) * (scale * Slots.phase (b i && z)))]
  simp only [orth1,Finset.prod_ite_zero,Finset.mem_univ,true_implies,Finset.prod_const_one]
  by_cases h : a=b
  · simp [h,basis]
  · have hn : ¬∀ i, a i = b i := fun hh => h (funext hh)
    simp [hn,basis,Ne.symm h]

private theorem graph_char (swap : Bool) (a z : Word 2) :
    Slots.phase (Readout.graph swap (a ∘ rail) (z ∘ rail)) = character (a ∘ matching2 swap) z := by
  cases swap <;> simp only [Readout.graph,character,Fin.prod_univ_two,Function.comp_apply,matching2,
    rail,Bool.not_false,Bool.not_true,ite_true]
  all_goals
    norm_num
    cases a 0 <;> cases a 1 <;> cases z 0 <;> cases z 1 <;> norm_num [Slots.phase]

/-- The actual switch-phase sign for one of the two matching stations. -/
def difference (a z : Word 2) :=
  xor (Readout.graph false (a ∘ rail) (z ∘ rail)) (Readout.graph true (a ∘ rail) (z ∘ rail))

theorem emitted_difference (j : ℕ) (q : Fin n) (raw : Wire n → Bool) :
    let bit := fun (back side : Bool) (i : Fin 2) => raw (.bell j q back side (i != 0))
    Bank.eval (switchPhase j q) raw =
      xor (difference (bit false true) (bit false false)) (difference (bit true true) (bit true false)) := by
  simp [switchPhase_eval,stationGraph,difference,Readout.graph,rail,
    Bool.xor_comm,Bool.xor_left_comm]

/-- Each summand is a column of the physical two-layer graph preparation,
the actual matching-difference phase, and the normalized outgoing H kernel
on both endpoints, with the four output records kept coherent. -/
noncomputable def stationFourier (swap : Bool) (r : Record) (a b : Word 2) : ℂ :=
  ∑ z : Word 2, run (graphBasis 2) (basis (Sum.elim a b)) (Sum.elim a z) *
    Slots.phase (swap && difference a z) * walsh (word2 r.a₀ r.a₁) a * walsh (word2 r.b₀ r.b₁) z

private theorem phase_xor (a b : Bool) : Slots.phase (xor a b) = Slots.phase a * Slots.phase b := by
  cases a <;> cases b <;> norm_num [Slots.phase]

private theorem chosen (swap : Bool) (a z : Word 2) :
    character a z * Slots.phase (swap && difference a z) = character (a ∘ matching2 swap) z := by
  have g := graph_char false a z
  have eq : (a ∘ matching2 false) = a := rfl
  rw [eq] at g
  rw [← g,← graph_char]
  unfold difference
  cases swap <;> cases Readout.graph false (a ∘ rail) (z ∘ rail) <;> cases Readout.graph true (a ∘ rail) (z ∘ rail) <;> norm_num [Slots.phase]

private theorem char_comm (v w : Word n) : character v w = character w v := by
  simp [character,Bool.and_comm]

/-- The physical readout kernel is the Bell matrix entry with precisely
the source-to-target permutation and the native A and B record labels. -/
theorem stationFourier_eq (swap : Bool) (r : Record) (a b : Word 2) :
    stationFourier swap r a b = bellBra (matching2 swap) (word2 r.b₀ r.b₁) (word2 r.a₀ r.a₁) a b := by
  let π := matching2 swap
  let μ := word2 r.b₀ r.b₁
  let ν := word2 r.a₀ r.a₁
  let label := fun i => xor (a (π i)) (b i)
  have weight (z : Word 2) : run (graphBasis 2) (basis (Sum.elim a b)) (Sum.elim a z) *
      Slots.phase (swap && difference a z) = walsh label z := by
    rw [graph_basis]
    change basis a a * (scale^2 * (character b z * character a z)) * _ = _
    rw [show basis a a = 1 by simp [basis],one_mul]
    change _ = scale^2 * character (fun i => xor (a (π i)) (b i)) z
    rw [char_add]
    change _ = scale^2 * (character (a ∘ matching2 swap) z * character b z)
    rw [← chosen]
    ring
  change (∑ z, _ * _ * walsh ν a * walsh μ z) = _
  simp only [weight]
  conv_lhs =>
    arg 2; ext z; rw [mul_comm (walsh label z) (walsh ν a),mul_assoc]
  rw [← Finset.mul_sum,walsh_orthogonal]
  change (scale^2 * character ν a) * _ = _
  rw [char_comm ν a]
  rfl

private theorem label_test (π : Fin n → Fin n) (a μ b : Word n) :
    μ = (fun i => xor (a (π i)) (b i)) ↔ (fun i => xor (a (π i)) (μ i)) = b := by
  constructor <;> intro h <;> funext i <;> have e := congrFun h i <;>
    cases ha : a (π i) <;> simpa [ha] using e

/-- A spatial Choi state joined by a Bell bra evaluates a native
teleportation matrix column for an arbitrary register permutation. -/
theorem bell_choi (π : Fin n → Fin n) (p : Program (Fin n)) (μ ν a out : Word n) :
    (∑ b : Word n, bellBra π μ ν a b * choiState p (Sum.elim b out)) =
      run (teleportMatched π p) (tripleInput (basis a)) (Sum.elim (Sum.elim ν μ) out) := by
  have coeff (b) : choiState p (Sum.elim b out) = scale^n*run p (basis b) out := by
    rw [← choi_prepare,choi_amplitude]; rfl
  rw [teleport_matched_basis]
  change _ = scale^(2*n) * character a ν * run p (basis (fun i => xor (a (π i)) (μ i))) out
  simp only [bellBra,coeff,basis,label_test, mul_ite, mul_one,mul_zero,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [show 2*n = n+n by omega,pow_add]; ring

/-- Move a native output operation across the teleportation branch. -/
private theorem teleport_post (π : Fin n → Fin n) (p : Program (Fin n)) (μ ν a : Word n) :
    (fun b => run (teleportMatched π p) (tripleInput (basis a)) (Sum.elim (Sum.elim ν μ) b)) =
      run p (fun b => run (teleportMatched π []) (tripleInput (basis a)) (Sum.elim (Sum.elim ν μ) b)) := by
  let x := fun i => xor (a (π i)) (μ i)
  let α := scale^(2*n)*character a ν
  have matrix (t : Program (Fin n)) : (fun b => run (teleportMatched π t) (tripleInput (basis a))
      (Sum.elim (Sum.elim ν μ) b)) = α • run t (basis x) := by
    funext b; rw [teleport_matched_basis]; rfl
  rw [matrix,matrix,run_nil]
  exact (congrArg (α • ·) (linearRun_apply p _).symm).trans ((map_smul (linearRun p) _ _).symm.trans (linearRun_apply p _))

/-- The six intermediate bits are the input half of the forward Choi
resource, the two intermediate live rails, and the input half of the
return resource. Their native Choi entries are all taken from railState. -/
noncomputable def routeContraction (spin : Rotation) (swap : Bool) (f l : Record) (a out : Word 2) : ℂ :=
  if spin = .identity then basis a out else
    ∑ mid : Word 2, ∑ b : Word 2, ∑ c : Word 2, stationFourier swap f a b * stationFourier swap l mid c *
      railState spin (Sum.elim (Sum.elim b mid) (Sum.elim c out))

private theorem station_matrix (sw : Bool) (r : Record) (ψ : Ket (Fin 2)) (out : Word 2) :
    stationRead sw r ψ out = ∑ x : Word 2, stationRead sw r (basis x) out * ψ x := by
  change run (teleportMatched _ []) (tripleInput ψ) _ = ∑ x : Word 2, run (teleportMatched _ []) (tripleInput (basis x)) _ * ψ x
  conv_rhs => arg 2; ext x; rw [teleport_matched_basis]
  rw [teleport_matched_exact]
  simp only [run_nil,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  ring

theorem routeContraction_eq (spin : Rotation) (swap : Bool) (f l : Record) (a out : Word 2)
    (active : spin ≠ .identity) :
    routeContraction spin swap f l a out =
      stationRead swap l (sweep (middle spin) (stationRead swap f (basis a))) out := by
  rw [routeContraction,ite_eq_right active,station_matrix]
  apply Finset.sum_congr rfl; intro mid _
  have compat (j : Word 2) : (∑ b : Word 2, stationFourier swap f a b * choiState (serial (middle spin))
      (Sum.elim b j)) = sweep (middle spin) (stationRead swap f (basis a)) j := by
    simp only [stationFourier_eq,bell_choi]
    exact (congrFun (teleport_post _ _ _ _ _) j).trans (by rw [run_serial]; rfl)
  have last : (∑ c : Word 2, stationFourier swap l mid c * choiState [] (Sum.elim c out)) =
      stationRead swap l (basis mid) out := by
    simp only [stationFourier_eq,bell_choi,stationRead]
  rw [←last,←compat]
  simp only [railState,ite_eq_right active,tensor]
  change (∑ b, ∑ c, stationFourier swap f a b * stationFourier swap l mid c *
      (choiState _ (Sum.elim b mid) * choiState _ (Sum.elim c out))) = _
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro b _
  ring

end DepthReduction.Seed.Native.Spatial

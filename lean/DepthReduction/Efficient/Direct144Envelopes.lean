module

public import DepthReduction.Efficient.Direct144Theorem
public import DepthReduction.SpreadReduction
public import DepthReduction.SpreadIncidence
public import DepthReduction.Manuscript.Source

/-! # Closed-form total wire bounds for the depth-144 construction -/

@[expose] public section

namespace DepthReduction.Efficient

open Circuit Seed.Native.Spatial ProbeSix

noncomputable section

/-- Factory-scaled prefactor for the initial seed layout. -/
def poly144Scale : ℕ := (Pivots.foldedFactoryWidthFactor + 1) * 20000000

/-- Polynomial prefactor shared by both clauses. -/
def poly144 (n d : ℕ) : ℕ :=
  5000000 * (poly144Scale ^ 4 * ((n + 1) * (d + 1)) ^ 8)

/-- Absolute factor in the initial degree budget. -/
def spreadIncidence144 : ℕ := 1024 * envelopeBase

/-- Propagation of a seed incidence exponent through the pairing rounds
and the fourth-degree terminal width bound. -/
def spreadExponentFactor (c : ℕ) : ℕ := 8 + 128 * 102 ^ 2 * c

/-- Exponent constant for a source of bounded symplectic spread. -/
def spreadExp144 : ℕ := spreadExponentFactor (spreadIncidence144.log2 + 3)

/-- Exponent constant for a bounded-arity ordinary source. -/
def exp144 : ℕ := spreadExp144

private theorem clock_width_le (x : ℕ) : Turn.twelveClockWidth x ≤ 5000000 * x ^ 4 := by
  let live := x + 12 * x + (12 * x) ^ 2
  have hx : x ≤ x ^ 2 := by
    cases x <;> simp
    nlinarith
  have hLive : live ≤ 157 * x ^ 2 := by
    dsimp [live]
    nlinarith
  have hSquare := Nat.pow_le_pow_left hLive 2
  have hx2 : x ^ 2 ≤ x ^ 4 := by
    simpa only [← pow_mul] using Nat.pow_le_pow_left hx 2
  change 200 * live ^ 2 + 47 * live ≤ _
  nlinarith only [hLive, hSquare, hx2]

private theorem seed_bounds {k b : ℕ} (q : Program (Fin k))
    (small : Seed.Native.Spread.Bound (b + 2) q) :
    layoutMass (roundState q) ≤ 200 * k * (q.length + 1) * (b + 2) ∧
    degreeBudget (roundState q).chain ≤ (b + 2) ^ (spreadIncidence144.log2 + 3) := by
  obtain ⟨sites, incidence⟩ := Seed.Native.Spread.initial_bounds q b small
  have hD : 1 ≤ q.length + 1 := by omega
  constructor
  · unfold layoutMass
    rw [Fintype.card_congr (split q), register_width]
    change 15 * k * q.length + 3 * k +
      ((Seed.emit 0 (fun _ => []) (q.map Seed.ofPhysical)).map List.length).sum ≤ _
    calc
      _ ≤ 15 * k * q.length + 3 * k + (q.length * (2 * k * ((1 + 6 * (b + 2)) * 9)) + 12 * k) :=
        Nat.add_le_add_left sites _
      _ ≤ 15 * k * (q.length + 1) + 3 * (k * (q.length + 1)) +
          ((q.length + 1) * (2 * k * ((7 * (b + 2)) * 9)) + 12 * (k * (q.length + 1))) := by
        have hk := Nat.le_mul_of_pos_right k hD
        have hb : 1 + 6 * (b + 2) ≤ 7 * (b + 2) := by omega
        gcongr <;> omega
      _ = k * (q.length + 1) * (30 + 126 * (b + 2)) := by ring
      _ ≤ _ := by
        calc
          _ ≤ k * (q.length + 1) * (200 * (b + 2)) :=
            Nat.mul_le_mul_left _ (by omega)
          _ = _ := by ac_rfl
  · have hDegree : Paper.incidence (roundState q).chain ≤ 1024 * (b + 2) ^ 2 := by
      change (OccurrenceGraph.graph (Seed.emit 0 (fun _ => []) (q.map Seed.ofPhysical))
        Seed.cut).degree + 1 ≤ _
      apply (Nat.add_le_add_right incidence 1).trans
      have ha : 12 ≤ 2 * (b + 2) * ((1 + 6 * (b + 2)) * 9) := by nlinarith
      rw [max_eq_right ha]
      nlinarith
    have hBase : spreadIncidence144 ≤ (b + 2) ^ (spreadIncidence144.log2 + 1) :=
      (Nat.lt_log2_self (n := spreadIncidence144)).le.trans (Nat.pow_le_pow_left (by omega) _)
    calc
      _ ≤ envelopeBase * (1024 * (b + 2) ^ 2) := Nat.mul_le_mul_left _ hDegree
      _ = spreadIncidence144 * (b + 2) ^ 2 := by unfold spreadIncidence144; ring
      _ ≤ (b + 2) ^ (spreadIncidence144.log2 + 1) * (b + 2) ^ 2 := Nat.mul_le_mul_right _ hBase
      _ = _ := (pow_add ..).symm

private theorem fold_fourth_power (c p b e : ℕ) :
    ((c * p ^ 2 * b ^ 2) * b ^ e) ^ 4 = (c ^ 4 * p ^ 8) * b ^ ((2 + e) * 4) := by
  rw [Nat.mul_assoc (c * p ^ 2), ← pow_add b, mul_pow, mul_pow, ← pow_mul p, ← pow_mul b]

private theorem exponent_le (c d : ℕ) :
    (2 + c * (32 * (102 * (d + 1)) ^ 2)) * 4 ≤ spreadExponentFactor c * (d + 1) ^ 2 := by
  unfold spreadExponentFactor
  have hd : 8 ≤ 8 * (d + 1) ^ 2 := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left 8 (Nat.one_le_pow 2 (d + 1) (by omega))
  calc
    _ = 8 + (128 * 102 ^ 2 * c) * (d + 1) ^ 2 := by ring
    _ ≤ 8 * (d + 1) ^ 2 + (128 * 102 ^ 2 * c) * (d + 1) ^ 2 := Nat.add_le_add_right hd _
    _ = _ := (Nat.add_mul ..).symm

private theorem terminal_width_envelope {f m a x C P B c y z : ℕ} (hB : 0 < B)
    (layout : f * m ≤ C * P ^ 2 * B ^ 2) (budget : a ≤ B ^ c) (steps : x ≤ y)
    (exp : (2 + c * y) * 4 ≤ z) :
    Turn.twelveClockWidth (f * (m * a ^ x)) ≤ 5000000 * (C ^ 4 * P ^ 8) * B ^ z := by
  have hPow : a ^ x ≤ B ^ (c * y) := by
    calc
      _ ≤ (B ^ c) ^ x := Nat.pow_le_pow_left budget x
      _ ≤ (B ^ c) ^ y := Nat.pow_le_pow_right (pow_pos hB _) steps
      _ = _ := (pow_mul B c y).symm
  have hSize : f * (m * a ^ x) ≤ (C * P ^ 2 * B ^ 2) * B ^ (c * y) :=
    (Nat.mul_assoc f m (a ^ x)).symm ▸ Nat.mul_le_mul layout hPow
  calc
    _ ≤ 5000000 * (f * (m * a ^ x)) ^ 4 := clock_width_le _
    _ ≤ 5000000 * (((C * P ^ 2 * B ^ 2) * B ^ (c * y)) ^ 4) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSize 4)
    _ = 5000000 * ((C ^ 4 * P ^ 8) * B ^ ((2 + c * y) * 4)) :=
      congrArg (5000000 * ·) (fold_fourth_power C P B (c * y))
    _ = 5000000 * (C ^ 4 * P ^ 8) * B ^ ((2 + c * y) * 4) := (Nat.mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB exp)

private theorem scale_layout (f n d b : ℕ) :
    f * (200 * (1000 * (n + 1) ^ 2 * (d + 1) * b) * (100 * (d + 1)) * b) =
      (f * 20000000) * ((n + 1) * (d + 1)) ^ 2 * b ^ 2 := by
  ring

private theorem scaled_seed_layout {k n d b : ℕ} (q : Program (Fin k))
    (hMass : layoutMass (roundState q) ≤ 200 * k * (q.length + 1) * (b + 2))
    (hw : k ≤ 1000 * (n + 1) ^ 2 * (d + 1) * (b + 2))
    (hd : q.length + 1 ≤ 100 * (d + 1)) :
    (Pivots.foldedFactoryWidthFactor + 1) * layoutMass (roundState q) ≤
      poly144Scale * ((n + 1) * (d + 1)) ^ 2 * (b + 2) ^ 2 := by
  calc
    _ ≤ (Pivots.foldedFactoryWidthFactor + 1) * (200 * k * (q.length + 1) * (b + 2)) :=
      Nat.mul_le_mul_left _ hMass
    _ ≤ (Pivots.foldedFactoryWidthFactor + 1) *
        (200 * (1000 * (n + 1) ^ 2 * (d + 1) * (b + 2)) * (100 * (d + 1)) * (b + 2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hw) hd))
    _ = _ := scale_layout _ n d (b + 2)

private theorem expanded_exponent (d : ℕ) :
    (2 + (spreadIncidence144.log2 + 3) * (32 * (102 * (d + 1)) ^ 2)) * 4 ≤
      spreadExp144 * (d + 1) ^ 2 :=
  exponent_le (spreadIncidence144.log2 + 3) d

private theorem expanded_steps {m d : ℕ} (h : m + 1 ≤ 102 * (d + 1)) :
    32 * (m + 1) ^ 2 ≤ 32 * (102 * (d + 1)) ^ 2 :=
  Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left h 2)

private theorem state_terminal_bound {n d b : ℕ} (s : Paper.Composition.RoundState)
    (hLayout : (Pivots.foldedFactoryWidthFactor + 1) * layoutMass s ≤
      poly144Scale * ((n + 1) * (d + 1)) ^ 2 * (b + 2) ^ 2)
    (hBase : degreeBudget s.chain ≤ (b + 2) ^ (spreadIncidence144.log2 + 3))
    (hBanks : s.chain.banks.length + 1 ≤ 102 * (d + 1)) :
    Turn.twelveClockWidth ((Pivots.foldedFactoryWidthFactor + 1) * (layoutMass s *
      degreeBudget s.chain ^ (32 * (s.chain.banks.length + 1) ^ 2))) ≤
      poly144 n d * (b + 2) ^ (spreadExp144 * (d + 1) ^ 2) :=
  terminal_width_envelope (B := b + 2) (C := poly144Scale) (z := spreadExp144 * (d + 1) ^ 2)
    (Nat.succ_pos (b + 1)) hLayout hBase (expanded_steps hBanks) (expanded_exponent d)


private theorem numbered_width_le {k n d b : ℕ} (q : Program (Fin k))
    (small : Seed.Native.Spread.Bound (b + 2) q)
    (hw : k ≤ 1000 * (n + 1) ^ 2 * (d + 1) * (b + 2))
    (hd : q.length + 1 ≤ 100 * (d + 1)) :
    sourceWidth147 q ≤ poly144 n d * (b + 2) ^ (spreadExp144 * (d + 1) ^ 2) := by
  obtain ⟨hMass, hBase⟩ := seed_bounds q small
  have hBanks : (roundState q).chain.banks.length + 1 ≤ 102 * (d + 1) := by
    change (Seed.emit 0 (fun _ => []) (q.map Seed.ofPhysical)).length + 1 ≤ _
    rw [Seed.emit_length, List.length_map]
    omega
  exact state_terminal_bound (roundState q) (scaled_seed_layout q hMass hw hd) hBase hBanks

private theorem ordinary_numbered_bound {n : ℕ} (p : Program (Fin n))
    (h : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    sourceWidth147 (OrdinaryFlag.program p) ≤ poly144 n p.length * 2 ^ (exp144 * (p.length + 1) ^ 2) := by
  have small : Seed.Native.Spread.Bound 2 (OrdinaryFlag.program p) := by
    intro l hl g hg
    have ordinary := OrdinaryFlag.program_ordinary p h l hl g hg
    cases g with
    | H q | S q | T q => simp [Gate.support]
    | cnot c t ne => simp [Gate.support, ne]
    | fanout c qs ne => exact ordinary.elim
  apply numbered_width_le (b := 0) _ small
  · rw [OrdinaryFlag.ambient_width]
    nlinarith [Nat.zero_le (n ^ 2 * p.length), Nat.zero_le (n * p.length)]
  · have hDepth := OrdinaryFlag.program_depth p
    unfold depth at hDepth
    omega

private theorem spread_numbered_bound {n b : ℕ} (s : Seed.Native.Spread.Source n b) :
    sourceWidth147 s.stage.numbered ≤
      poly144 n s.tDepth * (b + 2) ^ (spreadExp144 * (s.tDepth + 1) ^ 2) := by
  obtain ⟨_, time, width, _, _⟩ := s.physical_limits
  apply numbered_width_le _ (s.stage.numbered_support (s.resources).2.2.2)
  · apply width.trans
    unfold Seed.Native.Spread.Source.wires Seed.Native.Spread.Source.widthPerClifford
    let size := (n + 1) ^ 2 * (b + 2)
    have hn : n ≤ (n + 1) ^ 2 := by nlinarith
    have hscale : (n + 1) ^ 2 ≤ size := Nat.le_mul_of_pos_right _ (by omega)
    have hBig := hn.trans hscale
    have hOne : 1 ≤ size := by
      simpa using Nat.mul_le_mul (Nat.one_le_pow 2 (n + 1) (by omega)) (show 1 ≤ b + 2 by omega)
    have hb : 2 * n * b ≤ 2 * size := by
      rw [show 2 * size = 2 * (n + 1) ^ 2 * (b + 2) by simp [size, mul_assoc]]
      gcongr; omega
    have hBase : 69 * (2 * n) + 86 * (2 * n) ^ 2 ≤ 482 * (n + 1) ^ 2 := by nlinarith
    have hCliff : 69 * (2 * n) + 86 * (2 * n) ^ 2 + 2 * n * b ≤ 484 * size := by
      calc
        _ ≤ 482 * size + 2 * size := Nat.add_le_add (hBase.trans (Nat.mul_le_mul_left _ hscale)) hb
        _ = _ := by rw [← Nat.add_mul]
    have hD : 1 ≤ s.tDepth + 1 := by omega
    calc
      _ ≤ 2 * ((2 * n + 1) + (s.tDepth + 1) * (484 * size) + s.tDepth * n) := by gcongr
      _ ≤ 2 * (3 * size + (s.tDepth + 1) * (484 * size) + (s.tDepth + 1) * size) := by
        gcongr <;> omega
      _ ≤ 1000 * size * (s.tDepth + 1) := by
        have hconst := Nat.le_mul_of_pos_right (3 * size) hD
        nlinarith only [hconst, Nat.zero_le (size * (s.tDepth + 1))]
      _ = _ := by dsimp only [size]; ac_rfl
  · unfold depth Seed.Native.Spread.Source.clocks at time
    omega

/-- The depth-144 guarantee with closed width envelopes in the source
parameters. The ordinary clause uses a fixed exponential base. -/
theorem direct_144_envelopes :
    (∀ (n : ℕ) (p : Program (Fin n)), (∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) →
      Paper.implementsWithin p (min p.length 144) (poly144 n p.length * 2 ^ (exp144 * (p.length + 1) ^ 2))) ∧
    (∀ (n b : ℕ) (s : Seed.Native.Spread.Source n b),
      Paper.implementsWithin s.flatten (min s.flatten.length 144)
        (poly144 n s.tDepth * (b + 2) ^ (spreadExp144 * (s.tDepth + 1) ^ 2))) := by
  constructor
  · intro n p h
    obtain ⟨a, c, hc, hd, hw⟩ := direct_144_main.1 n p
    exact ⟨a, c, hc, hd, hw.trans (ordinary_numbered_bound p h)⟩
  · intro n b s
    obtain ⟨a, c, hc, hd, hw⟩ := direct_144_main.2 n b s
    exact ⟨a, c, hc, hd, hw.trans (spread_numbered_bound s)⟩

private theorem rotOnlyT {n : ℕ} (rot : Fin n → Seed.Rotation) (j : ℕ) :
    Seed.Native.Spread.OnlyT (Manuscript.Source.rotLayer rot j) := by
  intro g hg
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg
  exact ⟨q, rfl⟩

private def prependRotations {n b : ℕ} (hb : 1 ≤ b) (rot : Fin n → Seed.Rotation) :
    List ℕ → Seed.Native.Spread.Source n b → Seed.Native.Spread.Source n b
  | [], rest => rest
  | j :: js, rest =>
    .step [] (by simp [GeneralClifford.IsClifford])
      (Manuscript.Sparse.mono hb Manuscript.Sparse.nil)
      (Manuscript.Source.rotLayer rot j) (rotOnlyT rot j) (prependRotations hb rot js rest)

private theorem prependRotations_flatten {n b : ℕ} (hb : 1 ≤ b) (rot : Fin n → Seed.Rotation)
    (js : List ℕ) (rest : Seed.Native.Spread.Source n b) :
    (prependRotations hb rot js rest).flatten = js.map (Manuscript.Source.rotLayer rot) ++ rest.flatten := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [prependRotations, Seed.Native.Spread.Source.flatten, ih]

private theorem prependRotations_depth {n b : ℕ} (hb : 1 ≤ b) (rot : Fin n → Seed.Rotation)
    (js : List ℕ) (rest : Seed.Native.Spread.Source n b) :
    (prependRotations hb rot js rest).tDepth = js.length + rest.tDepth := by
  induction js with
  | nil => simp [prependRotations]
  | cons j js ih =>
    simp only [prependRotations, Seed.Native.Spread.Source.tDepth, ih, List.length_cons]
    omega

private def lowerStages {n b : ℕ} (hb : 1 ≤ b)
    (last : Seed.Native.Spread.Source n b) :
    (stages : List (Manuscript.Stage n)) →
      (∀ st ∈ stages, Seed.Native.Spread.Sparse st.clifford b) → Seed.Native.Spread.Source n b
  | [], _ => last
  | st :: stages, sparse =>
    .step st.clifford st.isClifford (sparse st (by simp))
      (Manuscript.Source.rotLayer st.rot 0) (rotOnlyT st.rot 0)
      (prependRotations hb st.rot (List.range' 1 6)
        (lowerStages hb last stages (fun r hr => sparse r (List.mem_cons_of_mem _ hr))))

private theorem lowerStages_flatten {n b : ℕ} (hb : 1 ≤ b)
    (last : Seed.Native.Spread.Source n b) (stages : List (Manuscript.Stage n))
    (sparse : ∀ st ∈ stages, Seed.Native.Spread.Sparse st.clifford b) :
    (lowerStages hb last stages sparse).flatten =
      stages.flatMap Manuscript.Source.stageProgram ++ last.flatten := by
  induction stages with
  | nil => rfl
  | cons st stages ih =>
    simp only [lowerStages, Seed.Native.Spread.Source.flatten, prependRotations_flatten,
      ih, List.flatMap_cons, Manuscript.Source.stageProgram, List.append_assoc]
    rfl

private theorem lowerStages_depth {n b : ℕ} (hb : 1 ≤ b)
    (last : Seed.Native.Spread.Source n b) (stages : List (Manuscript.Stage n))
    (sparse : ∀ st ∈ stages, Seed.Native.Spread.Sparse st.clifford b) :
    (lowerStages hb last stages sparse).tDepth = 7 * stages.length + last.tDepth := by
  induction stages with
  | nil => simp [lowerStages]
  | cons st stages ih =>
    simp only [lowerStages, Seed.Native.Spread.Source.tDepth, prependRotations_depth,
      ih, List.length_cons, List.length_range']
    omega

/-- The spread envelope for the native realization of a manuscript source,
including inverse T rotations. The native realization uses seven T layers
per source stage, with identity Clifford stages inserted as needed. -/
theorem direct_144_manuscript {n b : ℕ} (s : Manuscript.Source n) (sparse : s.Sparse b) :
    Paper.implementsWithin s.program (min s.program.length 144)
      (poly144 n (7 * s.tDepth) * (b + 2) ^ ((98 * spreadExp144) * (s.tDepth + 1) ^ 2)) := by
  let last : Seed.Native.Spread.Source n (max b 1) :=
    .finish s.last s.lastClifford (Manuscript.Sparse.mono (Nat.le_max_left _ _) sparse.2)
  let legacy := lowerStages (Nat.le_max_right b 1) last s.stages
    (fun st h => Manuscript.Sparse.mono (Nat.le_max_left _ _) (sparse.1 st h))
  have program_eq : legacy.flatten = s.program := lowerStages_flatten ..
  have depth_eq : legacy.tDepth = 7 * s.tDepth := by
    unfold legacy
    rw [lowerStages_depth]
    rfl
  have h := direct_144_envelopes.2 n (max b 1) legacy
  rw [program_eq, depth_eq] at h
  obtain ⟨a, c, hc, hd, hw⟩ := h
  refine ⟨a, c, hc, hd, hw.trans (Nat.mul_le_mul_left _ ?_)⟩
  have hbase : max b 1 + 2 ≤ (b + 2) ^ 2 := by
    rcases le_total b 1 with hb | hb
    · rw [max_eq_right hb]; nlinarith
    · rw [max_eq_left hb]; nlinarith
  refine (Nat.pow_le_pow_left hbase _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by omega)
  have hscale : 7 * s.tDepth + 1 ≤ 7 * (s.tDepth + 1) := by omega
  calc
    _ ≤ 2 * (spreadExp144 * (7 * (s.tDepth + 1)) ^ 2) := by gcongr
    _ = _ := by ring

end
end DepthReduction.Efficient

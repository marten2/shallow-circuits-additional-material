module

public import DepthReduction.Manuscript.HDChain
public import DepthReduction.Manuscript.Source
public import DepthReduction.SeedIncidence
public import DepthReduction.BankLocality

/-! # The relayed Hadamard–diagonal chain (`lem:relayed` (a)–(e), (h))

The chain `H_{Y_m} D_m ⋯ H_{Y_1} D_1` of `lem:relayed` (`construction.tex`,
`sec:relay`, "Writing frame labels into fresh registers", "Spread and
incidence")

**Construction.** For a source `U = C_{d+1} T_d C_d ⋯ T_1 C_1`
(`Manuscript.Source`), the `d + 1` blocks `Source.blocks` carry the rotations of
`T_j` and the nonzero columns of the rows of the frame map `M_j`
(`Spread.transfers C_j`, `def:spread`). The diagonals are the existing seed
banks: block `j` (0-based, the paper's `D_{j+1}`) is `Seed.bank l_j j prev`,
where `prev` are the outgoing frame polynomials `f_{j-1}` of the previous block
(`Seed.frame`, `lem:coherent-gadget`(b)), and the last diagonal (`j = d`, the
paper's write-only block `D_{d+1}`) has no rotations. `chainBanks` lists them;
the old seed emitter `Seed.emit` adds one more `output` bank, which the manuscript
replaces by `C_out` (`emit_split`).

So `D_j = (-1)^{v_j^X · G_j(y_j) + v_j · t_j}` with
`v_j = s_j + M_j f_{j-1}(v_{j-1}, r_{j-1})`, literally:
* `Seed.Wire.source j i` is the native shift bit `s_{j+1,i}` (read-only, `Y_ro`);
* `Seed.Wire.write j i` is the label target `t_{j+1,i}`;
* `Seed.Wire.bell j q ret side rail` is a gadget vertex of `y_{j+1}`: column
  `0 = (f,t)`, `1 = (f,f)`, `2 = (t,t)`, `3 = (t,f)` for `(ret, side)`
  (`colBits`), rail `false = A`.

The cut `relayCut` is `Seed.cut` (`Y_{j+1} = {write j, bell j}`) restricted to
the `d + 1` real boundaries, so that `def:hd-chain`'s range condition holds for
every name (`HDChain.inRange`).

**Results.**
* (a) `relayed_blocks`: `m = d + 1`;
* (b) `relayed_readOnly`, `relayed_uses`, `relayed_apart`, and the bundled
  `relayHD` (`IsHD`: `unique`, `inRange`, `adjacent`; no constant monomials);
* (c) `relayHD.arity` (degree `≤ 4`) and `relayed_last_degree` (`≤ 3`);
* (d) `relayed_register`: `|Y_{j+1}| = 8 τ_{j+1} + 2n`, via the explicit names
  `ChainWire` and `chainEquiv : ChainWire S ≃ register`;
* (e) `relayed_terms`, `relayed_sites`;
* (h) `relayed_incidence`: `a_0 = O(ℓ)`, namely `incidence ≤ 8(108ℓ+2)+1`, from the
  per-wire counts `seedBank_hits_before` (`≤ 2(1+6ℓ)` in `D_{j+1}`) and
  `seedBank_hits_after` (`≤ 108ℓ` in `D_{j+2}`, by the column weights of `M_{j+2}`).
-/

@[expose] public section

namespace DepthReduction.Manuscript

open Bank

variable {N : ℕ}

/-! ## The diagonals -/

/-- The diagonals `D_{j+1}, D_{j+2}, …` of the layers `ls`, starting at block
index `j` with incoming frame polynomials `prev`. -/
def chainBanks : ℕ → (Seed.Coord N → Poly (Seed.Wire N)) → List (Seed.Layer N) →
    List (Poly (Seed.Wire N))
  | _, _, [] => []
  | j, prev, l :: ls => Seed.bank l j prev :: chainBanks (j + 1) (Seed.frame l j) ls

/-- The old seed emitter is the chain followed by one `output` bank. -/
theorem emit_split (j : ℕ) (prev : Seed.Coord N → Poly (Seed.Wire N)) (ls : List (Seed.Layer N)) :
    ∃ last, Seed.emit j prev ls = chainBanks j prev ls ++ [last] := by
  induction ls generalizing j prev with
  | nil => exact ⟨_, rfl⟩
  | cons l ls ih =>
    obtain ⟨last, h⟩ := ih (j + 1) (Seed.frame l j)
    exact ⟨last, by simp [Seed.emit, chainBanks, h]⟩

/-- The incoming frame polynomials of block `j + k`: `prev` for `k = 0`, else the
outgoing frame of layer `k - 1`. -/
def prevAt (prev : Seed.Coord N → Poly (Seed.Wire N)) (j : ℕ) (ls : List (Seed.Layer N)) :
    ℕ → Seed.Coord N → Poly (Seed.Wire N)
  | 0 => prev
  | k + 1 => match ls[k]? with
    | some l => Seed.frame l (j + k)
    | none => fun _ => []

/-- The `d + 1` real boundaries of the chain: `Seed.cut` restricted to
`b ≤ d + 1`. -/
def relayCut (S : Source N) (b : ℕ) (w : Seed.Wire N) : Bool :=
  Seed.cut b w && decide (b ≤ S.tDepth + 1)

/-- The relayed chain of `lem:relayed`. -/
noncomputable def relayChain (S : Source N) : ActiveChain where
  Name := Seed.Wire N
  banks := chainBanks 0 (fun _ => []) S.blocks
  cut := relayCut S

/-! ## Generic facts about `chainBanks` -/

section Generic

theorem chainBanks_length (j : ℕ) (prev : Seed.Coord N → Poly (Seed.Wire N))
    (ls : List (Seed.Layer N)) : (chainBanks j prev ls).length = ls.length := by
  induction ls generalizing j prev with
  | nil => rfl
  | cons l ls ih => simp [chainBanks, ih]

theorem prevAt_succ_cons (prev : Seed.Coord N → Poly (Seed.Wire N)) (j : ℕ) (l : Seed.Layer N)
    (ls : List (Seed.Layer N)) (k : ℕ) :
    prevAt prev j (l :: ls) (k + 1) = prevAt (Seed.frame l j) (j + 1) ls k := by
  cases k with
  | zero => simp [prevAt]
  | succ k =>
    simp only [prevAt, List.getElem?_cons_succ]
    rw [show j + (k + 1) = j + 1 + k by omega]

theorem chainBanks_getElem? (j : ℕ) (prev : Seed.Coord N → Poly (Seed.Wire N))
    (ls : List (Seed.Layer N)) (k : ℕ) (hk : k < ls.length) :
    (chainBanks j prev ls)[k]? = some (Seed.bank ls[k] (j + k) (prevAt prev j ls k)) := by
  induction ls generalizing j prev k with
  | nil => simp at hk
  | cons l ls ih =>
    cases k with
    | zero => simp [chainBanks, prevAt]
    | succ k =>
      simp only [chainBanks, List.getElem?_cons_succ, List.getElem_cons_succ]
      rw [ih (j + 1) (Seed.frame l j) k (by simpa using hk), prevAt_succ_cons,
        show j + 1 + k = j + (k + 1) by omega]

/-- Every wire of a frame polynomial `f_j` lies in `Y_{j+1}` (cut at `j + 1`). -/
theorem seedFrame_cut (l : Seed.Layer N) (j : ℕ) (i : Seed.Coord N) :
    ∀ t ∈ Seed.frame l j i, ∀ w ∈ t, Seed.cut (j + 1) w = true := by
  obtain ⟨q, ax⟩ := i
  cases hr : l.rotation q <;> cases ax <;>
    simp [Seed.frame, hr, seedFrame, lit, select, mul, Seed.cut]

/-- Every wire of a phase polynomial of block `j` lies in `Y_{j+1}`. -/
theorem seedPhase_cut (l : Seed.Layer N) (j : ℕ) (i : Seed.Coord N) :
    ∀ t ∈ Seed.phase l j i, ∀ w ∈ t, Seed.cut (j + 1) w = true := by
  unfold Seed.phase
  split
  · simp [Seed.switchPhase, quadratic, sum, mul, lit, Seed.cut]
  · simp [lit, Seed.cut]

/-- Phase monomials are nonconstant. -/
theorem seedPhase_nonconst (l : Seed.Layer N) (j : ℕ) (i : Seed.Coord N) :
    ∀ t ∈ Seed.phase l j i, t ≠ [] := by
  unfold Seed.phase
  split
  · simp [Seed.switchPhase, quadratic, sum, mul, lit]
  · simp [lit]

/-- Monomials of `mul p q` are concatenations. -/
theorem mem_mul_poly {α : Type*} {p q : Poly α} {t : List α} (h : t ∈ mul p q) :
    ∃ u ∈ p, ∃ v ∈ q, t = u ++ v := by
  obtain ⟨u, hu, h⟩ := List.mem_flatMap.mp h
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
  exact ⟨u, hu, v, hv, rfl⟩

/-- A monomial of `Seed.bank l j prev`: a row term times a phase monomial. -/
theorem mem_seedBank {l : Seed.Layer N} {j : ℕ} {prev : Seed.Coord N → Poly (Seed.Wire N)}
    {t : List (Seed.Wire N)} (ht : t ∈ Seed.bank l j prev) :
    ∃ i : Seed.Coord N, ∃ u v, (u = [.source j i] ∨ ∃ k ∈ l.transfer i, u ∈ prev k) ∧
      v ∈ Seed.phase l j i ∧ t = u ++ v := by
  obtain ⟨p, hp, ht⟩ := List.mem_flatten.mp ht
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul_poly ht
  refine ⟨i, u, v, ?_, hv, rfl⟩
  rcases List.mem_append.mp hu with hu | hu
  · left; simpa [lit] using hu
  · right
    obtain ⟨r, hr, hu⟩ := List.mem_flatten.mp hu
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
    exact ⟨k, hk, hu⟩

theorem seedBank_nonconst (l : Seed.Layer N) (j : ℕ) (prev : Seed.Coord N → Poly (Seed.Wire N)) :
    ∀ t ∈ Seed.bank l j prev, t ≠ [] := by
  intro t ht
  obtain ⟨i, u, v, _, hv, rfl⟩ := mem_seedBank ht
  simp [seedPhase_nonconst l j i v hv]

/-- Adjacent use for the chain: block `j + k` reads only its own sources, the
wires cut at `j + k` and the wires cut at `j + k + 1`. -/
theorem chainBanks_uses (ls : List (Seed.Layer N)) (j : ℕ)
    (prev : Seed.Coord N → Poly (Seed.Wire N))
    (hp : ∀ i, ∀ t ∈ prev i, ∀ w ∈ t, Seed.cut j w = true) :
    ∀ k p, (chainBanks j prev ls)[k]? = some p → ∀ t ∈ p, ∀ w ∈ t,
      (∃ i, w = .source (j + k) i) ∨ Seed.cut (j + k) w = true ∨
        Seed.cut (j + k + 1) w = true := by
  induction ls generalizing j prev with
  | nil => intro k p h; simp [chainBanks] at h
  | cons l ls ih =>
    intro k p h
    cases k with
    | zero =>
      simp only [chainBanks, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      intro t ht w hw
      obtain ⟨i, u, v, hu, hv, rfl⟩ := mem_seedBank ht
      rcases List.mem_append.mp hw with hw | hw
      · rcases hu with rfl | ⟨k, _, hk⟩
        · left; exact ⟨i, by simpa using hw⟩
        · right; left; simpa using hp k u hk w hw
      · right; right; simpa using seedPhase_cut l j i v hv w hw
    | succ k =>
      intro t ht w hw
      have := ih (j + 1) (Seed.frame l j) (seedFrame_cut l j) k p
        (by simpa [chainBanks] using h) t ht w hw
      simpa only [show j + 1 + k = j + (k + 1) by omega] using this

theorem chainBanks_degree (ls : List (Seed.Layer N)) (j : ℕ)
    (prev : Seed.Coord N → Poly (Seed.Wire N)) (hp : ∀ i, degreeLE (prev i) 2) :
    ∀ p ∈ chainBanks j prev ls, degreeLE p 4 := by
  obtain ⟨last, h⟩ := emit_split j prev ls
  intro p hp'
  exact Seed.emit_degree j prev ls hp p (by rw [h]; exact List.mem_append_left _ hp')

theorem chainBanks_nonconst (ls : List (Seed.Layer N)) (j : ℕ)
    (prev : Seed.Coord N → Poly (Seed.Wire N)) :
    ∀ p ∈ chainBanks j prev ls, ∀ t ∈ p, t ≠ [] := by
  induction ls generalizing j prev with
  | nil => simp [chainBanks]
  | cons l ls ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact seedBank_nonconst l j prev
    · exact ih _ _ p hp

theorem chainBanks_sites (ls : List (Seed.Layer N)) (b : ℕ)
    (rows : ∀ l ∈ ls, ∀ i, (l.transfer i).length ≤ b) (j : ℕ)
    (prev : Seed.Coord N → Poly (Seed.Wire N)) (hp : ∀ i, (prev i).length ≤ 6) :
    ∀ p ∈ chainBanks j prev ls, p.length ≤ 2 * N * ((1 + 6 * b) * 9) := by
  induction ls generalizing j prev with
  | nil => simp [chainBanks]
  | cons l ls ih =>
    intro p hp'
    rcases List.mem_cons.mp hp' with rfl | hp'
    · exact Seed.bank_sites l j b (rows l (by simp)) prev hp
    · exact ih (fun l' hl' => rows l' (List.mem_cons_of_mem _ hl')) (j + 1) (Seed.frame l j)
        (Seed.frame_sites l j) p hp'

/-- The last diagonal of a chain whose last layer has no rotations (the paper's
write-only block) has degree at most `3`. -/
theorem chainBanks_last_degree (ls : List (Seed.Layer N)) (j : ℕ)
    (prev : Seed.Coord N → Poly (Seed.Wire N)) (hp : ∀ i, degreeLE (prev i) 2)
    (hlast : ∀ l ∈ ls.getLast?, ∀ q, l.rotation q = .identity) :
    ∀ p ∈ (chainBanks j prev ls).getLast?, degreeLE p 3 := by
  induction ls generalizing j prev with
  | nil => simp [chainBanks]
  | cons l ls ih =>
    cases ls with
    | nil =>
      intro p hp'
      simp only [chainBanks, List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hp'
      subst hp'
      have hid : ∀ q, l.rotation q = .identity := hlast l (by simp)
      apply degree_sum
      intro r hr
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
      have hph : Seed.phase l j i = lit (.write j i) := by simp [Seed.phase, hid]
      rw [hph]
      apply degree_mul (a := 2) (b := 1) _ (degree_lit _)
      apply degree_add (degree_mono (degree_lit _) (by decide))
      apply degree_sum
      intro q hq
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hq
      exact hp a
    | cons l' ls =>
      intro p hp'
      have e : (chainBanks j prev (l :: l' :: ls)).getLast? =
          (chainBanks (j + 1) (Seed.frame l j) (l' :: ls)).getLast? := by
        simp [chainBanks]
      rw [e] at hp'
      exact ih (j + 1) (Seed.frame l j) (Seed.frame_degree l j)
        (fun l₀ h₀ => hlast l₀ (by simpa using h₀)) p hp'

theorem mem_seedCoords (i : Seed.Coord N) : i ∈ Seed.coords N := by
  obtain ⟨q, ax⟩ := i
  cases ax <;> simp [Seed.coords]

theorem source_mem_seedBank (l : Seed.Layer N) (j : ℕ) (prev : Seed.Coord N → Poly (Seed.Wire N))
    (i : Seed.Coord N) {v : List (Seed.Wire N)} (hv : v ∈ Seed.phase l j i) :
    (Seed.Wire.source j i :: v) ∈ Seed.bank l j prev := by
  apply List.mem_flatten.mpr
  refine ⟨_, List.mem_map.mpr ⟨i, mem_seedCoords i, rfl⟩, ?_⟩
  exact List.mem_flatMap.mpr ⟨[.source j i], by simp [lit], List.mem_map.mpr ⟨v, hv, rfl⟩⟩

theorem write_mem_seedPhase (l : Seed.Layer N) (j : ℕ) (i : Seed.Coord N) :
    [Seed.Wire.write j i] ∈ Seed.phase l j i := by
  simp [Seed.phase, lit]

theorem bell_mem_seedPhase (l : Seed.Layer N) (j : ℕ) (q : Fin N) (hq : l.rotation q ≠ .identity)
    (r s rail : Bool) : ∃ v ∈ Seed.phase l j (q, .X), Seed.Wire.bell j q r s rail ∈ v := by
  have hs : Seed.phase l j (q, .X) = lit (.write j (q, .X)) ++ Seed.switchPhase j q := by
    simp [Seed.phase, hq]
  rw [hs]
  cases s
  · exact ⟨[.bell j q r true rail, .bell j q r false rail], by
      cases r <;> cases rail <;> simp [Seed.switchPhase, quadratic, sum, mul, lit], by simp⟩
  · exact ⟨[.bell j q r true rail, .bell j q r false rail], by
      cases r <;> cases rail <;> simp [Seed.switchPhase, quadratic, sum, mul, lit], by simp⟩

theorem seedFrame_wires (l : Seed.Layer N) (j : ℕ) (m : Seed.Coord N) :
    ∀ t ∈ Seed.frame l j m, ∀ w ∈ t, (∃ ax, w = .write j (m.1, ax)) ∨
      (l.rotation m.1 ≠ .identity ∧ ∃ r s rail, w = .bell j m.1 r s rail) := by
  obtain ⟨q, ax⟩ := m
  cases hr : l.rotation q <;> cases ax <;>
    simp [Seed.frame, hr, seedFrame, lit, select, mul]

theorem seedPhase_wires (l : Seed.Layer N) (j : ℕ) (i : Seed.Coord N) :
    ∀ t ∈ Seed.phase l j i, ∀ w ∈ t, w = .write j i ∨
      (l.rotation i.1 ≠ .identity ∧ ∃ r s rail, w = .bell j i.1 r s rail) := by
  unfold Seed.phase
  split
  · rename_i h
    simp [Seed.switchPhase, quadratic, sum, mul, lit, h.2]
  · simp [lit]

end Generic

/-! ## Occurrence counts (for (h)) -/

section Counting

theorem countP_polySum {α : Type*} (f : List α → Bool) (ps : List (Poly α)) :
    (sum ps).countP f = (ps.map (List.countP f)).sum := by
  simp [sum, List.countP_flatten]

theorem countP_polyMul_left {α : Type*} [DecidableEq α] (p q : Poly α) (a : α)
    (h : ∀ u ∈ p, a ∉ u) :
    (mul p q).countP (fun t => a ∈ t) = p.length * q.countP (fun t => a ∈ t) := by
  induction p with
  | nil => simp [mul]
  | cons u p ih =>
    have hu : a ∉ u := h u (List.mem_cons_self ..)
    have ih' := ih (fun u' hu' => h u' (List.mem_cons_of_mem _ hu'))
    simp only [mul, List.flatMap_cons, List.countP_append, List.countP_map] at ih' ⊢
    rw [ih', List.length_cons, Nat.succ_mul]
    have : (q.countP ((fun t => decide (a ∈ t)) ∘ (u ++ ·))) = q.countP (fun t => a ∈ t) := by
      congr 1; funext v; simp [hu]
    rw [this]; ring

theorem countP_polyMul_right {α : Type*} [DecidableEq α] (p q : Poly α) (a : α)
    (h : ∀ v ∈ q, a ∉ v) :
    (mul p q).countP (fun t => a ∈ t) = p.countP (fun t => a ∈ t) * q.length := by
  induction p with
  | nil => simp [mul]
  | cons u p ih =>
    simp only [mul, List.flatMap_cons, List.countP_append, List.countP_map] at ih ⊢
    rw [ih, List.countP_cons]
    by_cases hu : a ∈ u
    · have : (q.countP ((fun t => decide (a ∈ t)) ∘ (u ++ ·))) = q.length := by
        rw [List.countP_eq_length]; intro v _; simp [hu]
      rw [this]; simp [hu]; ring
    · have : (q.countP ((fun t => decide (a ∈ t)) ∘ (u ++ ·))) = 0 := by
        rw [List.countP_eq_zero]; intro v hv; simp [hu, h v hv]
      rw [this]; simp [hu]

theorem seedCoords_nodup : (Seed.coords N).Nodup := by
  unfold Seed.coords
  rw [List.nodup_flatMap]
  refine ⟨fun q _ => by simp, ?_⟩
  refine (List.nodup_finRange N).imp ?_
  intro a b hab
  simp [Function.onFun, Ne.symm hab]

theorem sum_seedCoords {M : Type*} [AddCommMonoid M] (f : Seed.Coord N → M) :
    ((Seed.coords N).map f).sum = ∑ i, f i := by
  rw [← List.sum_toFinset f seedCoords_nodup]
  congr 1
  ext i; simp [mem_seedCoords i]

theorem countP_seedBank (l : Seed.Layer N) (j : ℕ) (P : Seed.Coord N → Poly (Seed.Wire N))
    (a : Seed.Wire N) :
    (Seed.bank l j P).countP (fun t => a ∈ t) = ∑ i, (mul (lit (.source j i) ++
      sum ((l.transfer i).map P)) (Seed.phase l j i)).countP (fun t => a ∈ t) := by
  unfold Seed.bank
  rw [countP_polySum, List.map_map]
  exact sum_seedCoords _


/-- The wires of a phase monomial of coordinate `i`: its label target, and gadget
vertices of `i.1` when `i` is an `X` coordinate. -/
theorem seedPhase_wires_X (l : Seed.Layer N) (j : ℕ) (i : Seed.Coord N) :
    ∀ t ∈ Seed.phase l j i, ∀ w ∈ t, w = .write j i ∨
      (i.2 = .X ∧ ∃ r s rail, w = .bell j i.1 r s rail) := by
  unfold Seed.phase
  split
  · rename_i h
    simp [Seed.switchPhase, quadratic, sum, mul, lit, h.1]
  · simp [lit]

theorem switchPhase_count (j : ℕ) (q : Fin N) (a : Seed.Wire N) :
    (Seed.switchPhase j q).countP (fun t => a ∈ t) ≤ 2 := by
  rcases a with ⟨j', i⟩ | ⟨j', i⟩ | ⟨j', q', r, s, rail⟩ | i
  all_goals simp [Seed.switchPhase, quadratic, sum, mul, lit, List.countP_cons]
  by_cases h1 : j' = j
  · by_cases h2 : q' = q
    · subst h1 h2; cases r <;> cases s <;> cases rail <;> simp
    · simp [h2]
  · simp [h1]


/-- Summed over all coordinates, a wire lies in at most two phase monomials of a
block: a label target `t_{j,c}` in one, a gadget vertex in two. -/
theorem seedPhase_count (l : Seed.Layer N) (j : ℕ) (a : Seed.Wire N) :
    ∑ i, (Seed.phase l j i).countP (fun t => a ∈ t) ≤ 2 := by
  have zero : ∀ i, (∀ r s rail, a ≠ .bell j i.1 r s rail ∨ i.2 ≠ .X) → a ≠ .write j i →
      (Seed.phase l j i).countP (fun t => a ∈ t) = 0 := by
    intro i hb hw
    rw [List.countP_eq_zero]
    intro t ht hat
    rcases seedPhase_wires_X l j i t ht a (by simpa using hat) with h | ⟨hx, r, s, rail, h⟩
    · exact hw h
    · rcases hb r s rail with h' | h'
      · exact h' h
      · exact h' hx
  rcases a with ⟨j', c⟩ | ⟨j', c⟩ | ⟨j', q, r, s, rail⟩ | c
  · rw [Finset.sum_eq_zero (fun i _ => zero i (by simp) (by simp))]; omega
  · by_cases hj : j' = j
    · subst hj
      rw [Finset.sum_eq_single c (fun i _ hi => zero i (by simp) (by simpa [eq_comm] using hi))
        (by simp)]
      unfold Seed.phase
      split <;> simp [Seed.switchPhase, quadratic, sum, mul, lit]
    · rw [Finset.sum_eq_zero (fun i _ => zero i (by simp) (by simp [hj]))]; omega
  · by_cases hj : j' = j
    · subst hj
      rw [Finset.sum_eq_single (q, .X) (fun i _ hi => zero i (by
          intro r' s' rail'
          by_cases h1 : i.1 = q
          · right; intro h2; exact hi (Prod.ext h1 h2)
          · left; simp [Ne.symm h1]) (by simp)) (by simp)]
      unfold Seed.phase
      split
      · rw [List.countP_append]
        have := switchPhase_count (N := N) j' q (.bell j' q r s rail)
        simp [lit]; omega
      · simp [lit]
    · rw [Finset.sum_eq_zero (fun i _ => zero i (by simp [hj]) (by simp))]; omega
  · rw [Finset.sum_eq_zero (fun i _ => zero i (by simp) (by simp))]; omega


/-- (h), the block before the cut: a wire of `Y_{j+1}` lies in at most
`2(1 + 6ℓ)` monomials of block `j`, since the row terms do not use it. -/
theorem seedBank_hits_before (l : Seed.Layer N) (j ℓ : ℕ)
    (rows : ∀ i, (l.transfer i).length ≤ ℓ) (P : Seed.Coord N → Poly (Seed.Wire N))
    (hP : ∀ i, (P i).length ≤ 6) (hPc : ∀ i, ∀ t ∈ P i, ∀ w ∈ t, Seed.cut j w = true)
    (a : Seed.Wire N) (ha : Seed.cut (j + 1) a = true) :
    ((Seed.bank l j P).filter (fun t => a ∈ t)).length ≤ 2 * (1 + 6 * ℓ) := by
  rw [← List.countP_eq_length_filter, countP_seedBank]
  have row (i : Seed.Coord N) : (lit (Seed.Wire.source j i) ++ sum ((l.transfer i).map P)).length
      ≤ 1 + 6 * ℓ := by
    rw [List.length_append]
    have h := sum_map_bound (l.transfer i) P 6 (fun q _ => hP q)
    change 1 + _ ≤ 1 + 6 * ℓ
    rw [Nat.mul_comm] at h
    exact Nat.add_le_add_left (h.trans (Nat.mul_le_mul_left 6 (rows i))) _
  have off (i : Seed.Coord N) : ∀ u ∈ lit (Seed.Wire.source j i) ++ sum ((l.transfer i).map P),
      a ∉ u := by
    intro u hu hau
    rcases List.mem_append.mp hu with hu | hu
    · simp [lit] at hu; subst hu
      simp at hau; subst hau; simp [Seed.cut] at ha
    · obtain ⟨r, hr, hu⟩ := List.mem_flatten.mp hu
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
      have := Seed.cut_unique a (hPc k u hu a hau) ha
      omega
  calc ∑ i, (mul (lit (Seed.Wire.source j i) ++ sum ((l.transfer i).map P))
          (Seed.phase l j i)).countP (fun t => a ∈ t)
      = ∑ i, (lit (Seed.Wire.source j i) ++ sum ((l.transfer i).map P)).length *
          (Seed.phase l j i).countP (fun t => a ∈ t) :=
        Finset.sum_congr rfl (fun i _ => countP_polyMul_left _ _ a (off i))
    _ ≤ ∑ i, (1 + 6 * ℓ) * (Seed.phase l j i).countP (fun t => a ∈ t) :=
        Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (row i))
    _ = (1 + 6 * ℓ) * ∑ i, (Seed.phase l j i).countP (fun t => a ∈ t) := by
        rw [Finset.mul_sum]
    _ ≤ (1 + 6 * ℓ) * 2 := Nat.mul_le_mul_left _ (seedPhase_count l j a)
    _ = 2 * (1 + 6 * ℓ) := Nat.mul_comm _ _


/-- A frame polynomial of coordinate `k` meets the wire `a` only if `k` sits on the
qubit of `a`. -/
theorem seedFrame_count (l : Seed.Layer N) (j : ℕ) (k : Seed.Coord N) (a : Seed.Wire N) :
    (Seed.frame l j k).countP (fun t => a ∈ t) ≤ if k.1 = Seed.host a then 6 else 0 := by
  split_ifs with hk
  · exact (List.countP_le_length).trans (Seed.frame_sites l j k)
  · apply le_of_eq
    rw [List.countP_eq_zero]
    intro t ht hat
    exact hk (Seed.frame_support l j k t ht a (by simpa using hat)).symm

/-- (h), the block after the cut: a wire of `Y_{j+1}` lies in at most `108ℓ`
monomials of block `j + 1`, given column weights `≤ ℓ` of its transfer map. -/
theorem seedBank_hits_after (l l' : Seed.Layer N) (j ℓ : ℕ)
    (sup : Seed.Coord N → Finset (Seed.Coord N)) (htr : ∀ i, l'.transfer i = (sup i).toList)
    (hcol : ∀ k, (Finset.univ.filter fun i => k ∈ sup i).card ≤ ℓ)
    (a : Seed.Wire N) (ha : Seed.cut (j + 1) a = true) :
    ((Seed.bank l' (j + 1) (Seed.frame l j)).filter (fun t => a ∈ t)).length ≤ 108 * ℓ := by
  rw [← List.countP_eq_length_filter, countP_seedBank]
  let g : Seed.Coord N → ℕ := fun k => if k.1 = Seed.host a then 6 else 0
  have off (i : Seed.Coord N) : ∀ v ∈ Seed.phase l' (j + 1) i, a ∉ v := by
    intro v hv hav
    have := Seed.cut_unique a (seedPhase_cut l' (j + 1) i v hv a hav) ha
    omega
  have row (i : Seed.Coord N) :
      (lit (Seed.Wire.source (j + 1) i) ++ sum ((l'.transfer i).map (Seed.frame l j))).countP
        (fun t => a ∈ t) ≤ ∑ k ∈ sup i, g k := by
    rw [List.countP_append, countP_polySum, List.map_map, htr, ← Finset.sum_map_toList]
    have h0 : (lit (Seed.Wire.source (j + 1) i)).countP (fun t => a ∈ t) = 0 := by
      rw [List.countP_eq_zero]
      intro t ht hat
      simp [lit] at ht; subst ht
      simp at hat; subst hat; simp [Seed.cut] at ha
    rw [h0, Nat.zero_add]
    apply List.sum_le_sum
    intro k _
    exact seedFrame_count l j k a
  have gsum : ∑ k, g k = 12 := by
    simp only [g, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (Seed.host a)]
    · simp; rfl
    · intro b _ hb; simp [hb]
    · simp
  clear_value g
  calc ∑ i, (mul (lit (Seed.Wire.source (j + 1) i) ++ sum ((l'.transfer i).map (Seed.frame l j)))
          (Seed.phase l' (j + 1) i)).countP (fun t => a ∈ t)
      = ∑ i, (lit (Seed.Wire.source (j + 1) i) ++
          sum ((l'.transfer i).map (Seed.frame l j))).countP (fun t => a ∈ t) *
          (Seed.phase l' (j + 1) i).length :=
        Finset.sum_congr rfl (fun i _ => countP_polyMul_right _ _ a (off i))
    _ ≤ ∑ i, (∑ k ∈ sup i, g k) * 9 :=
        Finset.sum_le_sum (fun i _ => Nat.mul_le_mul (row i) (Seed.phase_sites l' (j + 1) i))
    _ = 9 * ∑ k, (Finset.univ.filter fun i => k ∈ sup i).card * g k := by
        rw [← Finset.sum_mul, Nat.mul_comm]
        congr 1
        calc ∑ i, ∑ k ∈ sup i, g k = ∑ i, ∑ k, if k ∈ sup i then g k else 0 := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [Finset.sum_ite_mem, Finset.univ_inter]
          _ = ∑ k, ∑ i, if k ∈ sup i then g k else 0 := Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl (fun k _ => ?_)
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    _ ≤ 9 * ∑ k, ℓ * g k :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun k _ => Nat.mul_le_mul_right _ (hcol k)))
    _ = 108 * ℓ := by rw [← Finset.mul_sum, gsum]; ring


theorem prevAt_zero_props (ls : List (Seed.Layer N)) (j : ℕ) (i : Seed.Coord N) :
    (prevAt (fun _ => []) 0 ls j i).length ≤ 6 ∧
      ∀ t ∈ prevAt (fun _ => []) 0 ls j i, ∀ w ∈ t, Seed.cut j w = true := by
  cases j with
  | zero => simp [prevAt]
  | succ k =>
    simp only [prevAt]
    cases ls[k]? with
    | some l =>
      refine ⟨Seed.frame_sites l (0 + k) i, ?_⟩
      have := seedFrame_cut l (0 + k) i
      simpa using this
    | none => simp

theorem prevAt_zero_succ (ls : List (Seed.Layer N)) (k : ℕ) (hk : k < ls.length) :
    prevAt (fun _ => []) 0 ls (k + 1) = Seed.frame ls[k] k := by
  simp [prevAt, List.getElem?_eq_getElem hk]

end Counting

/-! ## The relayed chain -/

section Relayed

variable (S : Source N)

theorem relayChain_banks : (relayChain S).banks = chainBanks 0 (fun _ => []) S.blocks := rfl

theorem relayChain_cut : (relayChain S).cut = relayCut S := rfl

theorem relayCut_eq_true {S : Source N} {b : ℕ} {w : Seed.Wire N} :
    relayCut S b w = true ↔ Seed.cut b w = true ∧ b ≤ S.tDepth + 1 := by
  simp [relayCut]

theorem seedCut_pos {b : ℕ} {w : Seed.Wire N} (h : Seed.cut b w = true) : 1 ≤ b := by
  cases w <;> simp [Seed.cut] at h <;> omega

/-- The transfer rows of the blocks have the row weights of `M_j`. -/
theorem blocks_rows (ℓ : ℕ) (h : S.Sparse ℓ) :
    ∀ l ∈ S.blocks, ∀ i, (l.transfer i).length ≤ ℓ := by
  intro l hl i
  simp only [Source.blocks, List.mem_append, List.mem_map, List.mem_singleton] at hl
  rcases hl with ⟨st, hst, rfl⟩ | rfl
  · simpa [Seed.Native.Spread.transfers] using (h.1 st hst).1 i
  · simpa [Seed.Native.Spread.transfers] using h.2.1 i

theorem blocks_getLast_rotation :
    ∀ l ∈ S.blocks.getLast?, ∀ q, l.rotation q = .identity := by
  intro l hl q
  simp only [Source.blocks, List.getLast?_append, List.getLast?_singleton, Option.mem_def,
    Option.some_or, Option.some.injEq] at hl
  subst hl
  rfl

theorem blocks_rotation_lt (j : Fin S.tDepth) (h : j.val < S.blocks.length) :
    (S.blocks[j.val]'h).rotation = (S.stage j).rot := by
  have hj : j.val < (S.stages.map fun st : Stage N =>
      (⟨st.rot, Seed.Native.Spread.transfers st.clifford⟩ : Seed.Layer N)).length := by
    simpa [Source.tDepth] using j.isLt
  simp only [Source.blocks]
  rw [List.getElem_append_left hj]
  simp [Source.stage]; rfl

theorem blocks_rotation_ne {j : ℕ} (h : j < S.blocks.length) {q : Fin N}
    (hq : (S.blocks[j]'h).rotation q ≠ .identity) :
    ∃ hj : j < S.tDepth, (S.stage ⟨j, hj⟩).rot q ≠ .identity := by
  by_cases hj : j < S.tDepth
  · refine ⟨hj, ?_⟩
    rwa [← blocks_rotation_lt S ⟨j, hj⟩ h]
  · exfalso
    apply hq
    have hl : S.blocks.length = S.tDepth + 1 := S.blocks_length
    have hjd : j = S.tDepth := by omega
    subst hjd
    have := blocks_getLast_rotation S (S.blocks[S.tDepth]'h) (by
      rw [List.getLast?_eq_getElem?]; simp [hl]) q
    exact this

/-- (a) There are `m = d + 1` blocks. -/
theorem relayed_blocks : (relayChain S).banks.length = S.tDepth + 1 := by
  exact (chainBanks_length _ _ _).trans S.blocks_length

/-- (b) The native shift wires `s_{j,i}` are read-only (`Y_ro`). -/
theorem relayed_readOnly (j : ℕ) (i : Seed.Coord N) (b : ℕ) :
    (relayChain S).cut b (.source j i) = false := rfl

/-- (b) Adjacent use: diagonal `j` (the paper's `D_{j+1}`) reads only its own
native shifts, `Y_j` (cut at `j`) and `Y_{j+1}` (cut at `j + 1`). -/
theorem relayed_uses (j : ℕ) (p : Poly (Seed.Wire N)) (hp : (relayChain S).banks[j]? = some p) :
    ∀ t ∈ p, ∀ w ∈ t, (∃ i, w = .source j i) ∨ relayCut S j w = true ∨
      relayCut S (j + 1) w = true := by
  have hj : j < S.tDepth + 1 := by
    have := (List.getElem?_eq_some_iff.mp hp).1
    rwa [relayed_blocks] at this
  intro t ht w hw
  have := chainBanks_uses S.blocks 0 (fun _ => []) (by simp) j p hp t ht w hw
  simp only [Nat.zero_add] at this
  rcases this with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (relayCut_eq_true.mpr ⟨h, by omega⟩))
  · exact Or.inr (Or.inr (relayCut_eq_true.mpr ⟨h, by omega⟩))

/-- (b) Diagonals two or more blocks apart share only `Y_ro`. -/
theorem relayed_apart {j k : ℕ} (hjk : j + 2 ≤ k) {p q : Poly (Seed.Wire N)}
    (hp : (relayChain S).banks[j]? = some p) (hq : (relayChain S).banks[k]? = some q)
    {t t' : List (Seed.Wire N)} (ht : t ∈ p) (ht' : t' ∈ q) {w : Seed.Wire N}
    (hw : w ∈ t) (hw' : w ∈ t') : ∃ j' i, w = .source j' i := by
  rcases relayed_uses S j p hp t ht w hw with ⟨i, rfl⟩ | h | h
  · exact ⟨j, i, rfl⟩
  all_goals
    rcases relayed_uses S k q hq t' ht' w hw' with ⟨i, rfl⟩ | h' | h'
    · exact ⟨k, i, rfl⟩
    all_goals
      have := Seed.cut_unique w (relayCut_eq_true.mp h).1 (relayCut_eq_true.mp h').1
      omega

/-- (b) The read-only register `Y_ro` is exactly the native shift wires. -/
theorem relayed_readOnly_iff (w : (relayChain S).Register) :
    (∀ b, relayCut S b w.val = false) ↔ ∃ j i, w.val = .source j i := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := exists_uses w.property
    obtain ⟨t, ht, hw⟩ := (uses_iff j w.val).mp hj
    rcases relayed_uses S j _ (getElem?_of_mem_bankAt ht) t ht w.val hw with ⟨i, hi⟩ | h' | h'
    · exact ⟨j, i, hi⟩
    · simp [h j] at h'
    · simp [h (j + 1)] at h'
  · rintro ⟨j, i, hi⟩ b
    rw [hi]; rfl

/-- (b), (c) The relayed chain as an adjacent-block Hadamard–diagonal chain of
gate degree `4` (`def:hd-chain`). -/
noncomputable def relayHD : HDChain where
  chain := relayChain S
  unique := fun a _ _ hi hj => Seed.cut_unique a (relayCut_eq_true.mp hi).1 (relayCut_eq_true.mp hj).1
  inRange := by
    intro a i hi
    obtain ⟨h1, h2⟩ := relayCut_eq_true.mp hi
    rw [relayed_blocks]
    exact ⟨seedCut_pos h1, h2⟩
  adjacent := by
    intro j p hp t ht w hw b hb
    obtain ⟨last, he⟩ := emit_split 0 (fun _ => []) S.blocks
    have hlt : j < (chainBanks 0 (fun _ => []) S.blocks).length :=
      (List.getElem?_eq_some_iff.mp hp).1
    have hp' : (Seed.emit 0 (fun _ => []) S.blocks)[j]? = some p := by
      rw [he, List.getElem?_append_left hlt]; exact hp
    exact Seed.emit_local S.blocks j p hp' t ht w hw b (relayCut_eq_true.mp hb).1
  degree := 4
  arity := chainBanks_degree S.blocks 0 _ (by simp [degreeLE])
  nonconst := chainBanks_nonconst S.blocks 0 _

@[simp] theorem relayHD_chain : (relayHD S).chain = relayChain S := rfl

@[simp] theorem relayHD_degree : (relayHD S).degree = 4 := rfl

theorem relayChain_isHD : IsHD (relayChain S) := (relayHD S).isHD

theorem relayChain_degreeLE : DegreeLE (relayChain S) 4 := (relayHD S).degreeLE

theorem relayChain_nonConst : NonConst (relayChain S) := (relayHD S).nonConst

/-- (c) The final write-only diagonal `D_{d+1}` has degree at most `3`. -/
theorem relayed_last_degree : ∀ p ∈ (relayChain S).banks.getLast?, degreeLE p 3 :=
  chainBanks_last_degree S.blocks 0 _ (by simp [degreeLE]) (blocks_getLast_rotation S)

/-- (e) Each diagonal `D_{j+1}` has `O(ℓ(τ_{j+1} + n))` monomials. -/
theorem relayed_terms (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (h : S.Sparse ℓ) (j : ℕ) (p : Poly (Seed.Wire N))
    (hp : (relayChain S).banks[j]? = some p) : p.length ≤ 126 * ℓ * (S.tCount j + N) := by
  have hb := chainBanks_sites S.blocks ℓ (blocks_rows S ℓ h) 0 (fun _ => []) (by simp) p
    (List.mem_of_getElem? hp)
  calc p.length ≤ 2 * N * ((1 + 6 * ℓ) * 9) := hb
    _ ≤ 126 * ℓ * (S.tCount j + N) := by nlinarith

/-- (e) The total monomial count `L_0 = O(ℓ n (d+1))`. -/
theorem relayed_sites (ℓ : ℕ) (h : S.Sparse ℓ) :
    (relayChain S).sites ≤ (S.tDepth + 1) * (2 * N * ((1 + 6 * ℓ) * 9)) := by
  have hb := chainBanks_sites S.blocks ℓ (blocks_rows S ℓ h) 0 (fun _ => []) (by simp)
  have := List.sum_le_length_nsmul ((relayChain S).banks.map List.length)
    (2 * N * ((1 + 6 * ℓ) * 9)) (by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact hb p hp)
  simpa [ActiveChain.sites, relayed_blocks] using this

/-- The transfer rows of the blocks are the supports of `M_j`, of column weight `≤ ℓ`. -/
theorem blocks_cols (ℓ : ℕ) (h : S.Sparse ℓ) :
    ∀ l ∈ S.blocks, ∃ sup : Seed.Coord N → Finset (Seed.Coord N),
      (∀ i, l.transfer i = (sup i).toList) ∧
        ∀ k, (Finset.univ.filter fun i => k ∈ sup i).card ≤ ℓ := by
  intro l hl
  simp only [Source.blocks, List.mem_append, List.mem_map, List.mem_singleton] at hl
  rcases hl with ⟨st, hst, rfl⟩ | rfl
  · exact ⟨_, fun _ => rfl, (h.1 st hst).2⟩
  · exact ⟨_, fun _ => rfl, h.2.2⟩

/-- (h) Incidence `a_0 = O(ℓ)`: every wire of `Y_{j+1}` lies in at most
`2 + 12ℓ` monomials of `D_{j+1}` and at most `108ℓ` monomials of `D_{j+2}`. -/
theorem relayed_incidence (ℓ : ℕ) (h : S.Sparse ℓ) :
    incidence (relayChain S) ≤ 8 * (108 * ℓ + 2) + 1 := by
  unfold incidence
  apply Nat.add_le_add_right
  have hlen : (relayChain S).banks.length = S.blocks.length := chainBanks_length _ _ _
  have bank_eq : ∀ k p, (relayChain S).banks[k]? = some p → ∃ hk : k < S.blocks.length,
      p = Seed.bank S.blocks[k] k (prevAt (fun _ => []) 0 S.blocks k) := by
    intro k p hp
    have hk : k < S.blocks.length := hlen ▸ (List.getElem?_eq_some_iff.mp hp).1
    refine ⟨hk, ?_⟩
    have e := chainBanks_getElem? 0 (fun _ => []) S.blocks k hk
    rw [Nat.zero_add] at e
    exact Option.some.inj (hp.symm.trans e)
  refine (OccurrenceGraph.degree_bound (relayChain S).banks (relayChain S).cut 4 (108 * ℓ + 2)
    (relayChain_degreeLE S) ?_ ?_).trans (by ring_nf; omega)
  · intro j a ha
    apply OccurrenceGraph.hits_bound_at
    intro p hp
    obtain ⟨hk, rfl⟩ := bank_eq j p hp
    have hc := (relayCut_eq_true.mp ha).1
    refine (seedBank_hits_before _ j ℓ (blocks_rows S ℓ h _ (List.getElem_mem hk)) _
      (fun i => (prevAt_zero_props S.blocks j i).1) (fun i => (prevAt_zero_props S.blocks j i).2)
      a hc).trans (by omega)
  · intro j a ha
    apply OccurrenceGraph.hits_bound_at
    intro p hp
    obtain ⟨hk, rfl⟩ := bank_eq (j + 1) p hp
    have hc := (relayCut_eq_true.mp ha).1
    obtain ⟨sup, htr, hcol⟩ := blocks_cols S ℓ h _ (List.getElem_mem hk)
    rw [prevAt_zero_succ S.blocks j (by omega)]
    exact (seedBank_hits_after _ _ j ℓ sup htr hcol a hc).trans (by omega)

end Relayed

/-! ## (d) Registers: explicit names -/

/-- The `(returning, inputSide)` bits of gadget column `0, 1, 2, 3`
(`(f,t)`, `(f,f)`, `(t,t)`, `(t,f)`). -/
def colBits : Fin 4 → Bool × Bool := ![(false, true), (false, false), (true, true), (true, false)]

theorem colBits_injective : Function.Injective colBits := by decide

theorem colBits_surjective : Function.Surjective colBits := by decide

section Register

variable (S : Source N)

/-- Explicit names of the chain register `Y_ro ∪ Y_1 ∪ ⋯ ∪ Y_{d+1}`: native
shifts `s_{j+1,i}`, label targets `t_{j+1,i}`, and the gadget vertices
(column `< 4`, rail) of the `T` sites. -/
abbrev ChainWire := (Fin (S.tDepth + 1) × Seed.Coord N) ⊕ (Fin (S.tDepth + 1) × Seed.Coord N) ⊕
  (S.TSite × Fin 4 × Bool)

/-- The seed name of a chain wire. -/
def ChainWire.toWire : ChainWire S → Seed.Wire N
  | .inl (j, i) => .source j i
  | .inr (.inl (j, i)) => .write j i
  | .inr (.inr (g, c, rail)) => .bell g.1 g.2.1 (colBits c).1 (colBits c).2 rail

theorem ChainWire.toWire_injective : Function.Injective (ChainWire.toWire S) := by
  rintro (⟨j, i⟩ | ⟨j, i⟩ | ⟨⟨j, q, hq⟩, c, r⟩) (⟨j', i'⟩ | ⟨j', i'⟩ | ⟨⟨j', q', hq'⟩, c', r'⟩) h <;>
    simp only [ChainWire.toWire, reduceCtorEq, Seed.Wire.source.injEq, Seed.Wire.write.injEq,
      Seed.Wire.bell.injEq] at h
  · obtain ⟨h1, rfl⟩ := h; rw [Fin.ext h1]
  · obtain ⟨h1, rfl⟩ := h; rw [Fin.ext h1]
  · obtain ⟨h1, rfl, h2, h3, rfl⟩ := h
    obtain rfl := Fin.ext h1
    obtain rfl := colBits_injective (Prod.ext h2 h3)
    rfl

/-- A wire of a monomial of block `k` lies in the register. -/
theorem mem_relay_wires {k : ℕ} (hk : k < S.blocks.length) {t : List (Seed.Wire N)}
    (ht : t ∈ Seed.bank (S.blocks[k]'hk) k (prevAt (fun _ => []) 0 S.blocks k))
    {w : Seed.Wire N} (hw : w ∈ t) : w ∈ (relayChain S).wires := by
  have hp := chainBanks_getElem? 0 (fun _ => []) S.blocks k hk
  rw [Nat.zero_add] at hp
  exact ActiveChain.mem_wires (relayChain S) (List.mem_of_getElem? hp) ht hw

/-- The register of the relayed chain is exactly the named wires. -/
theorem wires_iff (w : Seed.Wire N) :
    w ∈ (relayChain S).wires ↔ ∃ c : ChainWire S, ChainWire.toWire S c = w := by
  have hl : S.blocks.length = S.tDepth + 1 := S.blocks_length
  constructor
  · intro hw
    obtain ⟨k, hk⟩ := exists_uses hw
    obtain ⟨t, ht, hwt⟩ := (uses_iff (c := relayChain S) k w).mp hk
    have hlt : k < S.blocks.length := by
      have := lt_of_mem_bankAt ht
      rwa [relayed_blocks, ← hl] at this
    have e1 := getElem?_of_mem_bankAt ht
    have e2 := chainBanks_getElem? 0 (fun _ => []) S.blocks k hlt
    rw [relayChain_banks] at e1
    rw [Nat.zero_add] at e2
    have e3 : bankAt (relayChain S) k = Seed.bank (S.blocks[k]'hlt) k
        (prevAt (fun _ => []) 0 S.blocks k) := Option.some.inj (e1.symm.trans e2)
    have ht' : t ∈ Seed.bank (S.blocks[k]'hlt) k (prevAt (fun _ => []) 0 S.blocks k) := by
      rw [← e3]; exact ht
    obtain ⟨i, u, v, hu, hv, rfl⟩ := mem_seedBank ht'
    have hkd : k < S.tDepth + 1 := by omega
    rcases List.mem_append.mp hwt with hw | hw
    · rcases hu with rfl | ⟨m, _, hm⟩
      · have hw' : w = .source k i := List.mem_singleton.mp hw
        exact ⟨.inl (⟨k, hkd⟩, i), by rw [hw']; rfl⟩
      · cases k with
        | zero => simp [prevAt] at hm
        | succ k =>
          have hk' : k < S.blocks.length := by omega
          simp only [prevAt, List.getElem?_eq_getElem hk', Nat.zero_add] at hm
          rcases seedFrame_wires _ k m u hm w hw with ⟨ax, rfl⟩ | ⟨hr, r, s, rail, rfl⟩
          · exact ⟨.inr (.inl (⟨k, by omega⟩, (m.1, ax))), rfl⟩
          · obtain ⟨hkt, hq⟩ := blocks_rotation_ne S hk' hr
            obtain ⟨c, hc⟩ := colBits_surjective (r, s)
            exact ⟨.inr (.inr (⟨⟨k, hkt⟩, m.1, hq⟩, c, rail)), by simp [ChainWire.toWire, hc]⟩
    · rcases seedPhase_wires _ k i v hv w hw with rfl | ⟨hr, r, s, rail, rfl⟩
      · exact ⟨.inr (.inl (⟨k, hkd⟩, i)), rfl⟩
      · obtain ⟨hkt, hq⟩ := blocks_rotation_ne S hlt hr
        obtain ⟨c, hc⟩ := colBits_surjective (r, s)
        exact ⟨.inr (.inr (⟨⟨k, hkt⟩, i.1, hq⟩, c, rail)), by simp [ChainWire.toWire, hc]⟩
  · rintro ⟨c, rfl⟩
    rcases c with ⟨j, i⟩ | ⟨j, i⟩ | ⟨⟨j, q, hq⟩, c, rail⟩
    · have hj : j.val < S.blocks.length := by omega
      exact mem_relay_wires S hj (source_mem_seedBank _ _ _ i (write_mem_seedPhase _ _ i))
        (List.mem_cons_self ..)
    · have hj : j.val < S.blocks.length := by omega
      exact mem_relay_wires S hj (source_mem_seedBank _ _ _ i (write_mem_seedPhase _ _ i))
        (by simp [ChainWire.toWire])
    · have hj : j.val < S.blocks.length := by have := j.isLt; omega
      have hr : (S.blocks[j.val]'hj).rotation q ≠ .identity := by
        rwa [blocks_rotation_lt S j hj]
      obtain ⟨v, hv, hb⟩ := bell_mem_seedPhase _ j.val q hr (colBits c).1 (colBits c).2 rail
      exact mem_relay_wires S hj (source_mem_seedBank _ _ _ (q, .X) hv) (List.mem_cons_of_mem _ hb)

/-- The register of the relayed chain, by explicit names. -/
noncomputable def chainEquiv : ChainWire S ≃ (relayChain S).Register :=
  Equiv.ofBijective (fun c => ⟨ChainWire.toWire S c, (wires_iff S _).mpr ⟨c, rfl⟩⟩)
    ⟨fun a b h => ChainWire.toWire_injective S (congrArg Subtype.val h), by
      rintro ⟨w, hw⟩
      obtain ⟨c, rfl⟩ := (wires_iff S w).mp hw
      exact ⟨c, rfl⟩⟩

@[simp] theorem chainEquiv_apply (c : ChainWire S) :
    (chainEquiv S c).val = ChainWire.toWire S c := rfl

/-- The `T` sites of stage `j`: `τ_{j+1}` of them. -/
theorem card_TSite_at (j : ℕ) :
    (Finset.univ.filter fun g : S.TSite => j = g.1.val).card = S.tCount j := by
  rw [Finset.card_filter, Fintype.sum_sigma]
  by_cases hj : j < S.tDepth
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp [S.tCount_fin ⟨j, hj⟩, Fintype.card_subtype]
    · intro b _ hb
      have : j ≠ b.val := fun h => hb (Fin.ext h.symm)
      simp [this]
    · simp
  · rw [S.tCount_of_le (by omega)]
    apply Finset.sum_eq_zero
    intro b _
    have : j ≠ b.val := by have := b.isLt; omega
    simp [this]

/-- (d) `|Y_{j+1}| = 8 τ_{j+1} + 2n` for `j ≤ d` (`τ_{d+1} = 0`). -/
theorem relayed_register (j : ℕ) (hj : j ≤ S.tDepth) :
    (Finset.univ.filter fun w : (relayChain S).Register => relayCut S (j + 1) w.val = true).card =
      8 * S.tCount j + 2 * N := by
  rw [← Fintype.card_subtype]
  rw [← Fintype.card_congr ((chainEquiv S).subtypeEquiv
    (p := fun c => relayCut S (j + 1) (ChainWire.toWire S c) = true) (fun c => by simp))]
  rw [Fintype.card_subtype, Finset.card_filter]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [ChainWire.toWire, relayCut, Seed.cut, Bool.false_and, Bool.false_eq_true, ite_false,
    Finset.sum_const_zero, zero_add]
  have e1 : (Finset.univ.filter fun x : Fin (S.tDepth + 1) × Seed.Coord N => j = x.1.val).card
      = 2 * N := by
    rw [show (Finset.univ.filter fun x : Fin (S.tDepth + 1) × Seed.Coord N => j = x.1.val) =
        {(⟨j, by omega⟩ : Fin (S.tDepth + 1))} ×ˢ Finset.univ by
      ext ⟨a, i⟩; simp [Fin.ext_iff, eq_comm]]
    simp only [Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, one_mul, Seed.Coord]
    rw [show Fintype.card Seed.Axis = 2 from rfl, Nat.mul_comm]
  have e2 : (Finset.univ.filter fun x : S.TSite × Fin 4 × Bool => j = x.1.1.val).card
      = 8 * S.tCount j := by
    rw [show (Finset.univ.filter fun x : S.TSite × Fin 4 × Bool => j = x.1.1.val) =
        (Finset.univ.filter fun g : S.TSite => j = g.1.val) ×ˢ Finset.univ by
      ext ⟨a, i⟩; simp]
    rw [Finset.card_product, card_TSite_at]
    simp [Nat.mul_comm]
  simp [hj, e1, e2]
  omega

/-- (d) `|Y_{d+1}| = 2n`. -/
theorem relayed_register_last :
    (Finset.univ.filter fun w : (relayChain S).Register =>
      relayCut S (S.tDepth + 1) w.val = true).card = 2 * N := by
  simpa [Source.tCount_of_le S le_rfl] using relayed_register S S.tDepth le_rfl

/-- (f) The chain register has `2n(d+1)` read-only wires and
`Σ_j |Y_j| = 8τ + 2n(d+1)` adaptive wires. -/
theorem relayed_card :
    Fintype.card (relayChain S).Register =
      2 * N * (S.tDepth + 1) + (2 * N * (S.tDepth + 1) + 8 * Fintype.card S.TSite) := by
  rw [← Fintype.card_congr (chainEquiv S)]
  simp only [ChainWire, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Seed.Coord]
  have hax : Fintype.card Seed.Axis = 2 := rfl
  rw [hax]
  ring

end Register

end DepthReduction.Manuscript

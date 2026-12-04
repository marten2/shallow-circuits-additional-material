module

public import DepthReduction.BellMatching
public import DepthReduction.Pairing
public import DepthReduction.ProbeAmplitude

/-! # Amplitudes of the emitted paper probe

Each literal selects identity or the one-step cyclic matching used by
`Pairing.routeSwitches`. Following the selected permutations on all paths
recovers the exact correction polynomials used in the receiving frame.
-/

@[expose] public section

namespace DepthReduction.ProbeProgram
open ProbeAmplitude
variable {α : Type*}

def bit (b : Bool) : Bit := if b then 1 else 0
private theorem bit_xor (a b : Bool) : bit (xor a b) = bit a + bit b := by decide +revert

/-- A hop on the complete finite path register, addressed by the two physical
records at its incoming and outgoing ends. -/
def physicalHop (n : ℕ) (v : α → Bool) (rail : Bool) (h : α × Hop α) :
    ProbeAmplitude.Hop (Fin (n+1)) where
  matchRail := if v h.1 then finRotate _ else Equiv.refl _
  z j := if v (h.2.incoming rail j) then 1 else 0
  x j := if v (h.2.outgoing rail j) then 1 else 0

private def trace (v : α → Bool) (rail : Bool) (hs : List (α × Hop α)) (p : ℕ) :=
  walk rail (hs.map Prod.snd) (hs.map (fun h => v h.1)) p

private def recordsValue (v : α → Bool) (s : List α) : Bit := (s.map (bit ∘ v)).sum

private theorem trace_physical (n : ℕ) (v : α → Bool) (rail : Bool) (hs : List (α × Hop α))
    (p : Fin (n+1)) (bound : p.val+hs.length ≤ n) (st : State (Fin (n+1))) :
    let hops := hs.map (physicalHop n v rail)
    let t := trace v rail hs p
    let q := livePath hops p
    q.val = t.1 ∧ zFrame hops p = recordsValue v t.2.1 ∧
      (run hops st).word q = st.word p + recordsValue v t.2.2 := by
  induction hs generalizing p st with
  | nil => simp [trace,walk,run,livePath,zFrame,recordsValue]
  | cons h hs ih =>
    let k := physicalHop n v rail h
    let p' := k.matchRail p
    have start : p.val < n := by simp only [List.length_cons] at bound; omega
    have step : p'.val = p.val + (v h.1).toNat := by
      dsimp only [p',k,physicalHop]
      cases e : v h.1
      · simp
      · simp only [ite_true,Bool.toNat_true,finRotate_apply]
        exact Fin.val_add_one_of_lt start
    have next : p'.val+hs.length ≤ n := by
      simp only [List.length_cons] at bound
      rw [step]; have := Bool.toNat_le (v h.1); omega
    obtain ⟨endpt,z,x⟩ := ih p' next (hop k st)
    have word : (hop k st).word p' = st.word p + bit (v (h.2.outgoing rail p')) := by
      change st.word (k.matchRail.symm (k.matchRail p)) + _ = _
      rw [Equiv.symm_apply_apply]; rfl
    rw [word,add_assoc] at x
    simp only [List.map_cons,livePath,List.foldl_cons,run,zFrame,trace,walk,recordsValue,
      List.sum_cons,Function.comp_apply] at endpt z x ⊢
    rw [step] at endpt z x
    exact ⟨endpt,congrArg (bit (v (h.2.incoming rail p)) + ·) z,x⟩

def Route.hops (r : Route α) (v : α → Bool) (b : Bool) := r.program.map (physicalHop r.program.length v b)

def Route.exitWord (r : Route α) (v : α → Bool) (b : Bool) (p : Fin (r.program.length+1)) :=
  bit (v (r.exits b p))

def vacuum {n : ℕ} : State (Fin (n+1)) := ⟨fun _ => 0,0⟩

/-- Full recorded phase, including the acceptance CZ and Fourier readout on
the live and dummy rails. The first rail is `false`, the second is `true`. -/
def Route.exponent (r : Route α) (v : α → Bool) (a b : Bit) : Bit :=
  read (Fin.last r.program.length) (r.exitWord v false) (r.exitWord v true)
    (run (r.hops v false) (insertBit vacuum 0 a 0))
    (run (r.hops v true) (insertBit vacuum 0 b 0))

private theorem parity_bit (xs : List α) (v : α → Bool) :
    bit (Junction.parity (xs.map v)) = recordsValue v xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change bit (xor (v x) (Junction.parity (xs.map v))) = bit (v x) + _
    rw [bit_xor,ih]; rfl

private theorem route_trace (r : Route α) (v : α → Bool) (rail : Bool) :
    let hs := r.hops v rail
    let t := trace v rail r.program 0
    let q := livePath hs 0
    q.val = t.1 ∧ zFrame hs 0 = recordsValue v t.2.1 ∧
      (run hs vacuum).word q = recordsValue v t.2.2 := by
  simpa only [vacuum,zero_add,Fin.val_zero,Route.hops] using
    trace_physical r.program.length v rail r.program 0 (by simp) vacuum

private theorem trace_path (r : Route α) (v : α → Bool) (rail : Bool) :
    (trace v rail r.program 0).1 = (r.controls.map v).count true := by
  simpa [trace,Route.controls,Function.comp_def] using
    walk_end (r.program.map Prod.snd) (r.controls.map v) (by simp [Route.controls]) rail 0

private theorem hit_value (r : Route α) (v : α → Bool) (rail : Bool) :
    (if livePath (r.hops v rail) 0 = Fin.last r.program.length then 1 else 0 : Bit) =
      bit (r.controls.all v) := by
  have acc := accepts r v rail
  have ptr := (route_trace r v rail).1
  simp only [Route.controls, List.map_map, Function.comp_def] at acc
  have hit : livePath (r.hops v rail) 0 = Fin.last r.program.length ↔ r.controls.all v := by
    change _ ↔ (r.program.map Prod.fst).all v = true
    rw [← acc]; change _ ↔ (trace v rail r.program 0).1 = _
    rw [← ptr]; exact Fin.ext_iff
  simp [hit,bit]

private theorem compiled_coefficient (r : Route α) (v : α → Bool) (rail : Bool) :
    let out := livePath (r.hops v rail) 0
    let hit : Bit := if out = Fin.last r.program.length then 1 else 0
    r.exitWord v rail out + zFrame (r.hops v rail) 0 + hit * (run (r.hops v (!rail)) vacuum).word out =
      bit (Bank.eval (r.compile rail) v) := by
  obtain ⟨p,hz,_⟩ := route_trace r v rail
  obtain ⟨p',_,hx⟩ := route_trace r v (!rail)
  have eq : livePath (r.hops v rail) 0 = livePath (r.hops v (!rail)) 0 :=
    Fin.ext (p.trans ((trace_path ..).trans ((trace_path ..).symm.trans p'.symm)))
  dsimp only
  rw [Route.correct,parity_bit,hz,eq,hx,← eq]
  have hit : livePath (r.hops v rail) 0 = Fin.last r.program.length ↔
      (trace v rail r.program 0).1 = r.program.length := by rw [← p]; exact Fin.ext_iff
  simp only [hit,Route.exitWord,p,Route.records]
  simp only [Route.controls,List.map_map, Function.comp_def]
  change _ = recordsValue v (r.exits rail (trace v rail r.program 0).1 ::
    ((trace v rail r.program 0).2.1 ++ if (trace v rail r.program 0).1 = r.program.length
      then (trace v (!rail) r.program 0).2.2 else []))
  split <;> simp [recordsValue,add_assoc]

/-- The simulated amplitude exponent has the product of the tested literals
as its quadratic coefficient. Its linear coefficients are exactly the two
correction polynomials emitted by the compiler. The constant is the entire
dummy-path phase for this same transcript. -/
theorem Route.exponent_eq (r : Route α) (v : α → Bool) (a b : Bit) :
    r.exponent v a b = r.exponent v 0 0 + bit (r.controls.all v)*a*b +
      a*bit (Bank.eval (r.compile false) v) + b*bit (Bank.eval (r.compile true) v) := by
  have eq : livePath (r.hops v false) 0 = livePath (r.hops v true) 0 := by
    apply Fin.ext
    rw [(route_trace r v false).1,(route_trace r v true).1,trace_path,trace_path]
  have h := routed_branch (r.hops v false) (r.hops v true) 0 (Fin.last r.program.length)
    (r.exitWord v false) (r.exitWord v true) eq a b
  change r.exponent v a b = _
  rw [show r.exponent v 0 0 = ProbeAmplitude.read (Fin.last r.program.length) (r.exitWord v false) (r.exitWord v true) (run (r.hops v false) vacuum) (run (r.hops v true) vacuum) by
    unfold Route.exponent; simp [insertBit,vacuum]]
  have h' := compiled_coefficient r v true
  simp only [Bool.not_true] at h'
  rw [← eq] at h'
  dsimp only at h
  have hf := compiled_coefficient r v false
  simp only [Bool.not_false] at hf
  simp only [vacuum] at hf h'
  rw [hf,h',hit_value] at h
  exact h

end DepthReduction.ProbeProgram

namespace DepthReduction.SiteCompiler.Right
open ProbeProgram Bank ProbeAmplitude

/-- Phase accumulated by all predicate probes for one transposition of a
receiving subset. The site compiler gives each occurrence its own records. -/
def swapExponent (r : Right α k) (s : List (Fin k)) (j : ℕ) (v : α → Bool) (a b : Bit) :=
  ((List.finRange (r.terms s).length).map fun i => (r.route s j i).exponent v a b).sum

/-- One transposition's contribution to the endpoint's emitted error. -/
def swapError (r : Right α k) (s : List (Fin k)) (j : ℕ) (rail : Bool) : Poly α :=
  sum ((List.finRange (r.terms s).length).map fun i => (r.route s j i).compile rail)

private theorem controls_eq (r : Right α k) (s : List (Fin k)) (j : ℕ) (i : Fin (r.terms s).length) :
    (r.route s j i).controls = (r.terms s).get i := by
  simp [route,Route.controls,List.map_map,Function.comp_def]

private theorem monomial_sum (q : Poly α) (v : α → Bool) :
    (q.map fun t => bit (t.all v)).sum = bit (eval q v) := by
  induction q with
  | nil => rfl
  | cons t ts ih =>
    change bit (t.all v) + _ = bit (xor (t.all v) (eval ts v))
    rw [bit_xor]; exact congrArg (bit (t.all v) + ·) ih

/-- The product over the compiler's predicate occurrences implements the
wanted transposition controlled by the full inherited subset parity. This
also applies when two occurrences expand to the same monomial. -/
theorem swapExponent_eq (r : Right α k) (s : List (Fin k)) (j : ℕ) (v : α → Bool) (a b : Bit) :
    r.swapExponent s j v a b = r.swapExponent s j v 0 0 + bit (eval (r.terms s) v)*a*b +
      a*bit (eval (r.swapError s j false) v) + b*bit (eval (r.swapError s j true) v) := by
  let ids := List.finRange (r.terms s).length
  have preds : (ids.map (fun i => bit (((r.terms s).get i).all v))).sum = bit (eval (r.terms s) v) := by
    simpa only [List.map_map,Function.comp_def,ids] using
      (congrArg (fun ts => (ts.map (fun t : List α => bit (t.all v))).sum)
        (List.map_get_finRange (r.terms s))).trans (monomial_sum _ v)
  have err (rail : Bool) : (ids.map (fun i => bit (eval ((r.route s j i).compile rail) v))).sum =
      bit (eval (r.swapError s j rail) v) := by
    rw [swapError,Junction.eval_sum,parity_bit]
    simp [recordsValue,ids,List.map_map,Function.comp_def]
  unfold swapExponent
  conv_lhs => arg 1; arg 1; ext i; rw [Route.exponent_eq,controls_eq]
  simp only [List.sum_map_add,List.sum_map_mul_left,List.sum_map_mul_right]
  rw [preds,err,err]

/-- The error attached to each endpoint sums precisely the two linear
coefficients of its incident transpositions, one coefficient per rail. -/
theorem errorAt_value (r : Right α k) (s : List (Fin k)) (rail : Bool) (p : ℕ) (v : α → Bool) :
    bit (eval (r.errorAt s rail p) v) =
      (((transpositions (2^k) (s.length%2 == 1)).filter (fun (a,b) => p == a || p == b)).map
        fun sw => bit (eval (r.swapError s sw.1 rail) v)).sum := by
  unfold errorAt
  generalize (List.filter _ (transpositions _ _)) = es
  induction es with
  | nil => rfl
  | cons sw es ih =>
    change bit (eval (sum (_ ++ _)) v) = _ + _
    rw [show ∀ xs ys : List (Poly α), sum (xs ++ ys) = sum xs ++ sum ys by simp [sum],eval_add,bit_xor]
    exact congrArg (bit (eval (r.swapError s sw.1 rail) v) + ·) ih

/-- Apply the emitted corrections to the physical Bell bra. Its odd endpoint
carries the parity label, and its even endpoint carries the phase label.
The residual scalar is independent of the two input bits. -/
theorem corrected_bra (r : Right α k) (s : List (Fin k)) (e o : ℕ) (v : α → Bool) (i j : Bool) :
    let x (p : ℕ) := eval (r.errorAt s false p) v
    let z (p : ℕ) := eval (r.errorAt s true p) v
    let μ := v (r.bell s o)
    let ν := v (r.bell s e)
    let μ' := eval (r.shifted s false e o) v
    let ν' := eval (r.shifted s true e o) v
    Slots.phase (xor (z e && i) (z o && j)) * Teleportation.bra μ ν (xor i (x e)) (xor j (x o)) =
      Slots.phase (xor (ν && x e) (z o && μ')) * Teleportation.bra μ' ν' i j := by
  simpa only [shifted,eval_add,eval_lit,Bool.false_eq_true,ite_true,ite_false,Bool.xor_assoc] using
    BellMatching.shifted_bra (v (r.bell s o)) (v (r.bell s e))
      (eval (r.errorAt s false e) v) (eval (r.errorAt s false o) v)
      (eval (r.errorAt s true e) v) (eval (r.errorAt s true o) v) i j

end DepthReduction.SiteCompiler.Right

namespace DepthReduction.SiteCompiler
open Bank Slots

theorem endpoint_B {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ matching n false false) :
    (p.2 : ZMod n) = Catalyst.B (p.1 : ZMod n) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have bound := List.mem_range.mp hi
  change ((B n (2*i) : ℕ) : ZMod n) = 1 - ((2*i : ℕ) : ZMod n)
  simp [B,ZMod.natCast_mod,Nat.cast_sub (show 2*i ≤ n+1 by omega)]

noncomputable def matchingBra {n : ℕ} (es : List (ℕ × ℕ))
    (μ ν : ℕ × ℕ → Bool) (q : ZMod n) : ℂ :=
  (es.map fun p => Teleportation.bra (μ p) (ν p)
    (decide ((p.1 : ZMod n) = q)) (decide ((p.2 : ZMod n) = q))).prod

private theorem phase_xor (a b : Bool) : phase (xor a b) = phase a * phase b := by
  cases a <;> cases b <;> simp [phase]

theorem matchingBra_eigen {n : ℕ} (M : ZMod n → ZMod n) (inv : Function.Involutive M) (es : List (ℕ × ℕ))
    (h : ∀ p ∈ es, (p.2 : ZMod n) = M (p.1 : ZMod n))
    (μ ν : ℕ × ℕ → Bool) (q : ZMod n) :
    matchingBra es μ ν (M q) =
      phase (Junction.parity (es.map fun p => μ p && ν p)) * matchingBra es μ ν q := by
  induction es with
  | nil => simp [matchingBra,phase,Junction.parity]
  | cons p ps ih =>
    have eq := h p (by simp)
    have equiv (u w : ZMod n) : u = M w ↔ M u = w :=
      ⟨fun e => by rw [e,inv w],fun e => by rw [← e,inv u]⟩
    have a : ((p.1 : ZMod n) = M q) ↔ (p.2 : ZMod n) = q := by rw [equiv,eq]
    have b : ((p.2 : ZMod n) = M q) ↔ (p.1 : ZMod n) = q := by rw [equiv,eq,inv]
    have tail := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    change Teleportation.bra _ _ _ _ * matchingBra ps μ ν (M q) =
      phase (xor _ _) * (Teleportation.bra _ _ _ _ * matchingBra ps μ ν q)
    rw [decide_eq_decide.mpr a,decide_eq_decide.mpr b,Teleportation.swap_bra,tail,phase_xor]
    unfold Junction.parity; ring

namespace Right

/-- Tensor product of the corrected physical Bell bras, evaluated on one-hot
position q in the subset register. -/
noncomputable def oneHotBra (r : Right α k) (s : List (Fin k)) (v : α → Bool) (q : ZMod (2^k)) : ℂ :=
  matchingBra (matching (2^k) false false)
    (fun p => eval (r.shifted s false p.1 p.2) v) (fun p => eval (r.shifted s true p.1 p.2) v) q

theorem oneHotBra_eigen (r : Right α k) (s : List (Fin k)) (v : α → Bool) (q : ZMod (2^k)) :
    r.oneHotBra s v (Catalyst.B q) = phase (eval (r.singlet s) v) * r.oneHotBra s v q := by
  unfold oneHotBra
  rw [matchingBra_eigen _ Catalyst.B_involution _ (fun _ => endpoint_B)]
  congr 2
  simp [singlet,quadratic,Junction.eval_sum,List.map_map,Function.comp_def,eval_mul,Bool.and_comm]

end Right

/-- Ordered subset of input positions corresponding to a catalyst bit mask. -/
def maskPositions : (k : ℕ) → Catalyst.BitMask k → List (Fin k)
  | 0, _ => []
  | k+1, (pick,rest) =>
    let tail := (maskPositions k rest).map Fin.succ
    if pick then 0 :: tail else tail

theorem mask_sublist (k : ℕ) (m : Catalyst.BitMask k) :
    (maskPositions k m).Sublist (List.finRange k) := by
  induction k with
  | zero => simp [maskPositions]
  | succ k ih =>
    obtain ⟨b,ms⟩ := m
    rw [List.finRange_succ]
    cases b
    · exact List.Sublist.cons _ ((ih ms).map Fin.succ)
    · exact List.Sublist.cons_cons _ ((ih ms).map Fin.succ)

/-- Each nonempty bit mask calls a subset present in the site generator. -/
theorem mask_emitted (m : Catalyst.BitMask k) (h : maskPositions k m ≠ []) :
    maskPositions k m ∈ subsets k := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_sublists.mpr (mask_sublist k m),by simpa using h⟩

abbrev LiveMask (k : ℕ) := {m : Catalyst.BitMask k // maskPositions k m ≠ []}

def emptyMask : (k : ℕ) → Catalyst.BitMask k
  | 0 => ()
  | k+1 => (false,emptyMask k)

def pivotMask (k : ℕ) : LiveMask (k+1) := ⟨(true,emptyMask k),by simp [maskPositions]⟩

theorem mask_injective (k : ℕ) : Function.Injective (maskPositions k) := by
  induction k with
  | zero => rintro ⟨⟩ ⟨⟩ _; rfl
  | succ k ih =>
    rintro ⟨a,p⟩ ⟨b,q⟩ h
    have map_inj : Function.Injective (List.map (Fin.succ : Fin k → Fin (k+1))) :=
      List.map_injective_iff.mpr (Fin.succ_injective k)
    have nonzero (m : Catalyst.BitMask k) : (0 : Fin (k+1)) ∉ (maskPositions k m).map Fin.succ := by simp
    cases a <;> cases b
    · exact congrArg (Prod.mk false) (ih (map_inj h))
    · have hz : (0 : Fin (k+1)) ∈ (maskPositions k p).map Fin.succ := by change 0 ∈ maskPositions (k+1) (false,p); rw [h]; exact List.mem_cons_self ..
      exact False.elim (nonzero p hz)
    · have hz : (0 : Fin (k+1)) ∈ (maskPositions k q).map Fin.succ := by change 0 ∈ maskPositions (k+1) (false,q); rw [← h]; exact List.mem_cons_self ..
      exact False.elim (nonzero q hz)
    · exact congrArg (Prod.mk true) (ih (map_inj (List.cons.inj h).2))

theorem mask_card (k : ℕ) : Fintype.card (Catalyst.BitMask k) = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Fintype.card (Bool × Catalyst.BitMask k) = _
    simp [ih,pow_succ,Nat.mul_comm]

/-- Exactly one mask for every member of the site's physical subset loop. -/
noncomputable def emittedMaskEquiv (k : ℕ) : LiveMask k ≃ {s // s ∈ subsets k} := by
  let f := fun (m : LiveMask k) => (⟨maskPositions k m.val,mask_emitted _ m.property⟩ : {s // s ∈ subsets k})
  apply Equiv.ofBijective f
  refine ⟨fun x y h => Subtype.ext (mask_injective k (congrArg Subtype.val h)),?_⟩
  let all := (Finset.univ : Finset (Catalyst.BitMask k)).toList
  have mem (s : List (Fin k)) (hs : s ∈ all.map (maskPositions k)) : s ∈ (List.finRange k).sublists := by
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp hs
    exact List.mem_sublists.mpr (mask_sublist k m)
  have perm := ((Finset.nodup_toList _).map (mask_injective k)).subperm mem
  have eq := perm.perm_of_length_le (by simp [List.length_sublists,mask_card])
  intro s
  obtain ⟨hs,ne⟩ := List.mem_filter.mp s.property
  obtain ⟨m,_,hm⟩ := List.mem_map.mp (eq.mem_iff.mpr hs)
  exact ⟨⟨m,by rw [hm]; simpa using ne⟩,Subtype.ext hm⟩

private theorem empty_control (xs : List Bool) (m : Catalyst.Mask xs) (h : maskPositions xs.length m = [])
    (odd b : Bool) : Catalyst.controls xs odd b m = (odd,b) := by
  induction xs generalizing odd b with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨pick,rest⟩ := m
    cases pick
    · exact ih rest (by simpa [maskPositions] using h) odd b
    · simp [maskPositions] at h

private def extendMask {A : Type*} [Zero A] {k : ℕ} (r : LiveMask k → A) (m : Catalyst.BitMask k) :=
  if h : maskPositions k m ≠ [] then r ⟨m,h⟩ else 0

private theorem sum_extend {A : Type*} [AddCommMonoid A] {k : ℕ} (r : LiveMask k → A) :
    ∑ m, extendMask r m = ∑ m, r m := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun m => maskPositions k m ≠ [])]
  have pos (m : LiveMask k) : extendMask r m.val = r m := by simp [extendMask,m.property]
  have neg (m : {m : Catalyst.BitMask k // ¬ maskPositions k m ≠ []}) : extendMask r m.val = 0 := by
    simp [extendMask,m.property]
  simp only [pos,neg,Finset.sum_const_zero,add_zero]

/-- Apply the physical nonempty subset translations to one-hot registers.
Embedding the tuple into the algebraic mask identity fixes the omitted
empty coordinate at zero throughout. -/
theorem liveMask_shift (x : Bool) (xs : List Bool)
    (r : LiveMask (xs.length+1) → ZMod (2^(xs.length+1))) :
    Catalyst.amplitude (2^xs.length) (∑ m, Catalyst.registerStep (x::xs) m.val (r m)) =
      (if (x::xs).all id then -1 else 1) * Catalyst.amplitude (2^xs.length) (∑ m, r m) := by
  have h := Catalyst.subset_catalyst x xs (extendMask r)
  dsimp only at h
  rw [sum_extend] at h
  have eq (m : Catalyst.Mask (x::xs)) : Catalyst.registerStep (x::xs) m (extendMask r m) =
      extendMask (fun t : LiveMask (xs.length+1) => Catalyst.registerStep (x::xs) t.val (r t)) m := by
    by_cases live : maskPositions (xs.length+1) m ≠ []
    · simp [extendMask,live]
    · have ctrl := empty_control (x::xs) m (by simpa using live) false false
      simp [extendMask,live,Catalyst.registerStep,ctrl]
  simp_rw [eq] at h
  rwa [sum_extend] at h

def liveReadSign (xs : List Bool) (s : LiveMask xs.length → Bool) : ℂ :=
  ∏ m, if (Catalyst.controls xs false false m.val).2 then phase (s m) else 1

/-- Exact contraction on the physically present nonempty-mask registers. -/
theorem liveMask_contraction (x : Bool) (xs : List Bool)
    (bell : LiveMask (xs.length+1) → ZMod (2^(xs.length+1)) → ℂ) (s : LiveMask (xs.length+1) → Bool)
    (eigen : ∀ m q, bell m (Catalyst.B q) = phase (s m) * bell m q) :
    let bits := x :: xs
    let κ := fun (q : LiveMask bits.length → ZMod (2^(xs.length+1))) =>
      (Catalyst.amplitude (2^xs.length) (∑ m, q m) : ℂ)
    let first := fun (m : LiveMask bits.length) (j : ZMod (2^(xs.length+1))) =>
      let (pos, fire) := Catalyst.controls bits false false m.val
      if fire then Catalyst.A pos j else j
    ∑ q, (∏ m, bell m (first m (q m))) * κ q =
      phase (bits.all id) * liveReadSign bits s * ∑ q, (∏ m, bell m (q m)) * κ q := by
  intro bits κ first
  let perm := Equiv.addRight (fun m : LiveMask bits.length => (Catalyst.weight bits false m.val : ZMod (2^(xs.length+1))))
  have step (q : LiveMask bits.length → ZMod (2^(xs.length+1))) (m) :
      perm q m = Catalyst.registerStep bits m.val (q m) := (Catalyst.registerStep_eq ..).symm
  have hκ (q) : κ (perm q) = phase (bits.all id) * κ q := by
    unfold κ
    simp_rw [step]
    erw [liveMask_shift x xs q]
    cases bits.all id <;> simp [phase,bits] at *
  have hb (q) : (∏ m, bell m (perm q m)) = liveReadSign bits s * ∏ m, bell m (first m (q m)) := by
    unfold liveReadSign; erw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro m _
    rw [step]; simp only [first,Catalyst.registerStep]
    obtain ⟨pos,fire⟩ := Catalyst.controls bits false false m.val
    cases fire <;> simp [eigen]
  have hs : liveReadSign bits s * liveReadSign bits s = 1 := by
    unfold liveReadSign; erw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro m _
    split <;> cases s m <;> simp [phase]
  have hg : phase (bits.all id) * phase (bits.all id) = 1 := by cases bits.all id <;> simp [phase]
  rw [← Equiv.sum_comp perm (fun q => (∏ m, bell m (q m)) * κ q),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  change _ = _ * ((∏ m, bell m (perm q m)) * κ (perm q))
  rw [hb,hκ]
  linear_combination - (liveReadSign bits s * liveReadSign bits s * (∏ m, bell m (first m (q m))) * κ q) * hg
    - ((∏ m, bell m (first m (q m))) * κ q) * hs

namespace Right

theorem catalyst_branch (x : Bool) (xs : List Bool) (r : Right α (xs.length+1)) (v : α → Bool) :
    let bits := x :: xs
    let bell := fun (m : LiveMask bits.length) => r.oneHotBra (maskPositions _ m.val) v
    let s := fun (m : LiveMask bits.length) => eval (r.singlet (maskPositions _ m.val)) v
    let κ := fun (q : LiveMask bits.length → ZMod (2^(xs.length+1))) =>
      (Catalyst.amplitude (2^xs.length) (∑ m, q m) : ℂ)
    let first := fun (m : LiveMask bits.length) (j : ZMod (2^(xs.length+1))) =>
      let (pos, fire) := Catalyst.controls bits false false m.val
      if fire then Catalyst.A pos j else j
    ∑ q, (∏ m, bell m (first m (q m))) * κ q =
      phase (bits.all id) * liveReadSign bits s * ∑ q, (∏ m, bell m (q m)) * κ q :=
  liveMask_contraction x xs _ _ (fun m => r.oneHotBra_eigen (maskPositions _ m.val) v)

end Right

private theorem cast_A (odd : Bool) (h : j < n) :
    ((A n odd j : ℕ) : ZMod n) = Catalyst.A odd (j : ZMod n) := by
  cases odd <;> simp [A,Catalyst.A,ZMod.natCast_mod,Nat.cast_sub (show j ≤ n+2 by omega),
    Nat.cast_sub (show j ≤ n by omega)]

private theorem cast_B (h : j < n) : ((B n j : ℕ) : ZMod n) = Catalyst.B (j : ZMod n) := by
  simp [B,Catalyst.B,Nat.cast_sub (show j ≤ n+1 by omega)]

private def remap (n : ℕ) (odd flip : Bool) (q : ZMod n) := if flip then Catalyst.A odd q else q

private theorem remap_involution (n : ℕ) (odd flip : Bool) : Function.Involutive (remap n odd flip) := by
  intro q
  cases flip <;> simp [remap,Catalyst.A_involution odd q]

private theorem endpoints_match (n : ℕ) (odd flip : Bool) (e : ℕ × ℕ) (he : e ∈ matching n odd flip) :
    (e.2 : ZMod n) = remap n odd flip (Catalyst.B (remap n odd flip (e.1 : ZMod n))) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  have hi := List.mem_range.mp hi
  have index_bound : 2*i < n := by omega
  cases flip
  · exact cast_B index_bound
  · have ha : A n odd (2*i) < n := Nat.mod_lt _ (by omega)
    have hb : B n (A n odd (2*i)) < n := Nat.mod_lt _ (by omega)
    change ((A n odd (B n (A n odd (2*i))) : ℕ) : ZMod n) = _
    rw [cast_A _ hb,cast_B ha,cast_A _ index_bound]; rfl

namespace Left

def subsetFlip (l : Left α k) (s : List (Fin k)) (v : α → Bool) :=
  eval (sum (s.map fun i => lit (l.flip i))) v

/-- The incoming subset flip acts on the one-hot position by A. The selected
physical bra uses the conjugated matching ABA on that branch. -/
noncomputable def oneHotBra (l : Left α k) (s : List (Fin k)) (v : α → Bool) (q : ZMod (2^k)) : ℂ :=
  let odd := s.length%2 == 1
  let flip := l.subsetFlip s v
  matchingBra (matching (2^k) odd flip) (fun p => v (l.bell s p.2)) (fun p => v (l.bell s p.1))
    (if flip then Catalyst.A odd q else q)

theorem oneHotBra_eigen (l : Left α k) (s : List (Fin k)) (v : α → Bool) (q : ZMod (2^k)) :
    l.oneHotBra s v (Catalyst.B q) = phase (eval (l.singlet s) v) * l.oneHotBra s v q := by
  let n := 2^k
  let odd := s.length%2 == 1
  let flip := l.subsetFlip s v
  let f := remap n odd flip
  let g := fun q => f (Catalyst.B (f q))
  have hf : ∀ q, f (f q) = q := remap_involution n odd flip
  have hg : Function.Involutive g := by
    intro j; change f (Catalyst.B (f (f (Catalyst.B (f j))))) = j
    rw [hf,Catalyst.B_involution,hf]
  have eig := matchingBra_eigen g hg (matching n odd flip) (endpoints_match n odd flip)
    (fun p => v (l.bell s p.2)) (fun p => v (l.bell s p.1)) (f q)
  have eq : g (f q) = f (Catalyst.B q) := by change f (Catalyst.B (f (f q))) = _; rw [hf]
  rw [eq] at eig
  apply eig.trans
  congr 2
  unfold Left.singlet
  rw [eval_select]
  change _ = if flip then _ else _
  cases flip <;> simp [graphPhase,quadratic,Junction.eval_sum,List.map_map,Function.comp_def,eval_mul,eval_lit,
    odd,n,Bool.and_comm]

theorem catalyst_branch (x : Bool) (xs : List Bool) (r : Left α (xs.length+1)) (v : α → Bool) :
    let bits := x :: xs
    let bell := fun (m : LiveMask bits.length) => r.oneHotBra (maskPositions _ m.val) v
    let s := fun (m : LiveMask bits.length) => eval (r.singlet (maskPositions _ m.val)) v
    let κ := fun (q : LiveMask bits.length → ZMod (2^(xs.length+1))) =>
      (Catalyst.amplitude (2^xs.length) (∑ m, q m) : ℂ)
    let first := fun (m : LiveMask bits.length) (j : ZMod (2^(xs.length+1))) =>
      let (pos, fire) := Catalyst.controls bits false false m.val
      if fire then Catalyst.A pos j else j
    ∑ q, (∏ m, bell m (first m (q m))) * κ q =
      phase (bits.all id) * liveReadSign bits s * ∑ q, (∏ m, bell m (q m)) * κ q :=
  liveMask_contraction x xs _ _ (fun m => r.oneHotBra_eigen (maskPositions _ m.val) v)

end Left

private theorem phase_select_xor (g a b : Bool) :
    phase (g && xor a b) = phase (g && a) * phase (g && b) := by
  cases g <;> cases a <;> cases b <;> simp [phase]

private theorem mask_factors (xs : List Bool) (m : Catalyst.Mask xs) (g odd b : Bool) :
    phase (g && (Catalyst.controls xs odd b m).2) = phase (g && b) *
      ∏ i : Fin xs.length, phase (g && (maskPositions _ m).contains i && xs.get i) := by
  induction xs generalizing b odd with
  | nil => simp [Catalyst.controls]
  | cons x xs ih =>
    obtain ⟨pick,m⟩ := m
    have member (i : Fin xs.length) :
        ((maskPositions xs.length m).map Fin.succ).contains i.succ =
          (maskPositions xs.length m).contains i := by simp
    change _ = _ * ∏ i : Fin (xs.length+1), _
    rw [Fin.prod_univ_succ]
    cases pick
    · simpa [Catalyst.controls,maskPositions,member,phase] using ih m odd b
    · rw [show (Catalyst.controls (x::xs) odd b (true,m)).2 = (Catalyst.controls xs (!odd) (xor b x) m).2 from rfl,
          ih m,phase_select_xor]
      simp [maskPositions,mul_assoc]

private theorem masked_prod {k : ℕ} (f : List (Fin k) → ℂ) :
    (∏ m : LiveMask k, f (maskPositions k m.val)) = ((subsets k).map f).prod := by
  let e := emittedMaskEquiv k
  have eq : ∀ m : LiveMask k, (e m).val = maskPositions k m.val := fun _ => rfl
  simp_rw [← eq]
  rw [Equiv.prod_comp e (fun s => f s.val),← Finset.prod_subtype (subsets k).toFinset (by simp) f]
  exact List.prod_toFinset f (((List.nodup_finRange k).sublists).filter _)

/-- Collect the emitted singlet signs by the data axes they correct. -/
theorem readSign_by_axis (bits : List Bool) (g : List (Fin bits.length) → Bool) :
    liveReadSign bits (fun m => g (maskPositions _ m.val)) =
      ∏ i : Fin bits.length, phase (bits.get i && Junction.parity
        (((subsets bits.length).filter (·.contains i)).map g)) := by
  unfold liveReadSign
  have term (m : LiveMask bits.length) :
      (if (Catalyst.controls bits false false m.val).2 then phase (g (maskPositions _ m.val)) else 1) =
        ∏ i : Fin bits.length, phase (g (maskPositions _ m.val) && (maskPositions _ m.val).contains i && bits.get i) := by
    have h := mask_factors bits m.val (g (maskPositions _ m.val)) false false
    cases e : (Catalyst.controls bits false false m.val).2 <;> simpa [e,phase] using h
  simp_rw [term]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  rw [masked_prod (fun s => phase (g s && s.contains i && bits.get i))]
  generalize subsets bits.length = ss
  induction ss with
  | nil => simp [phase,Junction.parity]
  | cons s ss ih =>
    simp only [List.map_cons,List.prod_cons,ih,List.filter_cons]
    split
    · rename_i h
      simp only [List.map_cons,Junction.parity,List.foldr_cons,phase_select_xor]
      rw [h,Bool.and_true,Bool.and_comm (g s)]
    · rename_i h
      rw [Bool.eq_false_iff.mpr h,Bool.and_false,Bool.false_and]; simp [phase]

private theorem combineFrame (bits : List Bool) (localBit : Fin bits.length → Bool)
    (g : List (Fin bits.length) → Bool) :
    (∏ i : Fin bits.length, phase (bits.get i && xor (localBit i)
      (Junction.parity (((subsets bits.length).filter (·.contains i)).map g)))) =
      (∏ i : Fin bits.length, phase (bits.get i && localBit i)) *
        liveReadSign bits (fun m => g (maskPositions _ m.val)) := by
  rw [readSign_by_axis,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  exact fun _ _ => phase_select_xor ..

/-- The correction written by each physical right site supplies the full
singlet readout sign of the contracted catalyst, once local exit and Z
records have been included. -/
theorem Right.frame_sign (bits : List Bool) (r : Right α bits.length) (v : α → Bool) :
    (∏ i : Fin bits.length, phase (bits.get i && eval (r.corrected i) v)) =
      (∏ i : Fin bits.length, phase (bits.get i && xor (v (r.z i)) (v (r.exit i)))) *
        liveReadSign bits (fun m => eval (r.singlet (maskPositions _ m.val)) v) := by
  simpa only [Right.corrected,eval_add,eval_lit,Junction.eval_sum,List.map_map,Function.comp_def] using
    combineFrame bits (fun i => xor (v (r.z i)) (v (r.exit i))) (fun s => eval (r.singlet s) v)

/-- The same factorization for the switched matching on the left site. -/
theorem Left.frame_sign (bits : List Bool) (l : Left α bits.length) (v : α → Bool) :
    (∏ i : Fin bits.length, phase (bits.get i && eval (l.corrected i) v)) =
      (∏ i : Fin bits.length, phase (bits.get i && xor (v (l.z i)) (v (l.exit i)))) *
        liveReadSign bits (fun m => eval (l.singlet (maskPositions _ m.val)) v) := by
  simpa only [Left.corrected,eval_add,eval_lit,Junction.eval_sum,List.map_map,Function.comp_def] using
    combineFrame bits (fun i => xor (v (l.z i)) (v (l.exit i))) (fun s => eval (l.singlet s) v)

/-- Amplitude of the tensor of the actual one-hot bras after all controlled
first involutions. The arity-dependent normalization of the input catalyst is
a common scalar, and can multiply either side of a branch identity. -/
noncomputable def contractedSite (bits : List Bool) (k : ℕ) (bell : LiveMask bits.length → ZMod (2^(k+1)) → ℂ) :=
  ∑ q : LiveMask bits.length → ZMod (2^(k+1)),
    (∏ m, let (positive,fire) := Catalyst.controls bits false false m.val
          bell m (if fire then Catalyst.A positive (q m) else q m)) *
      (Catalyst.amplitude (2^k) (∑ m, q m) : ℂ)

noncomputable def transcriptOverlap (n k : ℕ) (bell : LiveMask n → ZMod (2^(k+1)) → ℂ) :=
  ∑ q : LiveMask n → ZMod (2^(k+1)), (∏ m, bell m (q m)) * (Catalyst.amplitude (2^k) (∑ m, q m) : ℂ)

/-- Fine-grained data action of the right site. The overlap depends on the
physical transcript and arity. The extracted data supply their product sign
and the diagonal Pauli specified by the emitted corrected frame. -/
theorem Right.site_branch (x : Bool) (xs : List Bool) (r : Right α (xs.length+1)) (v : α → Bool) :
    let bits := x :: xs
    let bell := fun (m : LiveMask (xs.length+1)) => r.oneHotBra (maskPositions _ m.val) v
    (∏ i : Fin bits.length, phase (bits.get i && xor (v (r.z i)) (v (r.exit i)))) *
      contractedSite bits xs.length bell =
      phase (bits.all id) * (∏ i : Fin bits.length, phase (bits.get i && eval (r.corrected i) v)) *
        transcriptOverlap bits.length xs.length bell := by
  intro bits bell
  have h := Right.catalyst_branch x xs r v
  change contractedSite bits xs.length bell = phase (bits.all id) *
    liveReadSign bits (fun m => eval (r.singlet (maskPositions bits.length m.val)) v) *
    transcriptOverlap bits.length xs.length bell at h
  rw [h,Right.frame_sign]; ac_rfl

/-- Fine-grained data action of the left site. The overlap depends on the
physical transcript and arity. The extracted data supply their product sign
and the diagonal Pauli specified by the emitted corrected frame. -/
theorem Left.site_branch (x : Bool) (xs : List Bool) (r : Left α (xs.length+1)) (v : α → Bool) :
    let bits := x :: xs
    let bell := fun (m : LiveMask (xs.length+1)) => r.oneHotBra (maskPositions _ m.val) v
    (∏ i : Fin bits.length, phase (bits.get i && xor (v (r.z i)) (v (r.exit i)))) *
      contractedSite bits xs.length bell =
      phase (bits.all id) * (∏ i : Fin bits.length, phase (bits.get i && eval (r.corrected i) v)) *
        transcriptOverlap bits.length xs.length bell := by
  intro bits bell
  have h := Left.catalyst_branch x xs r v
  change contractedSite bits xs.length bell = phase (bits.all id) *
    liveReadSign bits (fun m => eval (r.singlet (maskPositions bits.length m.val)) v) *
    transcriptOverlap bits.length xs.length bell at h
  rw [h,Left.frame_sign]; ac_rfl

open Junction

private theorem par_cons (b : Bool) (s : List Bool) : Junction.parity (b::s) = xor b (Junction.parity s) := rfl

private theorem mask_controls (bits : List Bool) (m : Catalyst.BitMask bits.length) (odd b : Bool) :
    Catalyst.controls bits odd b m =
      (xor odd (((maskPositions _ m).length % 2) == 1),
       xor b (Junction.parity ((maskPositions _ m).map bits.get))) := by
  induction bits generalizing odd b with
  | nil => simp [Catalyst.controls,maskPositions,Junction.parity]
  | cons x xs ih =>
    obtain ⟨pick,m⟩ := m
    have succs : (((maskPositions xs.length m).map Fin.succ).map (x::xs).get) = (maskPositions xs.length m).map xs.get := by
      simp [List.map_map]
    cases pick
    · simp only [Catalyst.controls,List.length_cons,maskPositions,Bool.false_eq_true,ite_false,List.length_map,succs,ih]
    · simp only [Catalyst.controls,List.length_cons,maskPositions,ite_true,List.map_cons,par_cons,List.length_cons,List.length_map,succs,ih]
      let n := (maskPositions xs.length m).length
      have evenOdd : ((n+1)%2 == 1) = !(n%2 == 1) := by
        rcases Nat.mod_two_eq_zero_or_one n with h|h <;> simp [Nat.add_mod,h]
      rw [evenOdd]
      congr 1 <;> simp [n]

private theorem parity_xor (s : List ι) (f g : ι → Bool) :
    Junction.parity (s.map fun i => xor (f i) (g i)) = xor (Junction.parity (s.map f)) (Junction.parity (s.map g)) := by
  induction s with
  | nil => rfl
  | cons i s ih => simp only [List.map_cons,par_cons,ih,Bool.xor_assoc,Bool.xor_left_comm]

private theorem reflection_add (odd b c : Bool) (q : ZMod n) :
    (if b then Catalyst.A odd (if c then Catalyst.A odd q else q) else (if c then Catalyst.A odd q else q)) =
      if xor b c then Catalyst.A odd q else q := by
  cases b <;> cases c <;> simp [Catalyst.A_involution odd q]

/-- With flipped extracted input bits, the predicate product generates
exactly the additional A reflection needed for the ideal first involution. -/
theorem Right.compensated (bits : List Bool) (r : Right α bits.length) (m : LiveMask bits.length)
    (v : α → Bool) (q : ZMod (2^bits.length)) :
    let sub := maskPositions _ m.val
    let flip := eval (r.terms sub) v
    let pulled := Junction.parity (sub.map fun i => xor (bits.get i) (eval (r.predicates i) v))
    let odd := sub.length%2 == 1
    (if flip then Catalyst.A odd (if pulled then Catalyst.A odd q else q) else (if pulled then Catalyst.A odd q else q)) =
      let (sign,fire) := Catalyst.controls bits false false m.val
      if fire then Catalyst.A sign q else q := by
  intro sub flip pulled odd
  have hflip : flip = Junction.parity (sub.map fun i => eval (r.predicates i) v) := by
    change eval (sum (sub.map r.predicates)) v = _
    simp [eval_sum,List.map_map,Function.comp_def]
  have hx : xor flip pulled = Junction.parity (sub.map bits.get) := by
    rw [hflip]; dsimp only [pulled]; rw [parity_xor];
    generalize Junction.parity (sub.map bits.get) = a, Junction.parity (sub.map fun i => eval (r.predicates i) v) = b
    cases a <;> cases b <;> rfl
  rw [reflection_add,hx,mask_controls]
  simp [sub,odd]

end DepthReduction.SiteCompiler

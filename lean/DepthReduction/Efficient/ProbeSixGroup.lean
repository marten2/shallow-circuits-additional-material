module

public import DepthReduction.Efficient.ProbeSixJobs
public import DepthReduction.RightPairLoad
public import DepthReduction.Efficient.FrameSize

/-! # The six-qubit detector column on a single generated transposition -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix

open Circuit Pairing SiteCompiler ProbeProgram.Links
open Bank

variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A))

/-- A native output column with the job's selector copies supplied by the
same valuation used to read its six records. -/
noncomputable def jobWeight (j : Jobs cut ls rs) (v : Wire → Bool) (xx zz : Bool) : ℂ :=
  let t := jobSelectors cut ls rs j
  run (runReadout (List.finRange t.length)) (cleanInput (readoutInput (fun _ => 1) xx zz))
    (Sum.elim (Sum.elim (v ∘ t.get) (jobWord cut ls rs j v)) fun _ => false)

noncomputable def jobScalar (j : Jobs cut ls rs) (v : Wire → Bool) : ℂ :=
  let t := jobSelectors cut ls rs j
  let y := jobWord cut ls rs j v
  Slots.phase (Efficient.Probe.scalar ((t[2]?.map v).getD true) (y 2) (y 3) (y 4) (y 5)) / 8

def jobError (j : Jobs cut ls rs) (rail : Bool) : Poly Wire :=
  (jobProbe cut ls rs j).correction (jobSelectors cut ls rs j) rail

private theorem xor_phase (a b : Bool) : Slots.phase (xor a b) = Slots.phase a * Slots.phase b := by
  cases a <;> cases b <;> norm_num [Slots.phase]

private theorem cast_phase (a : Bool) :
    (((if a then -1 else 1 : ℚ)) : ℂ) = Slots.phase a := by
  cases a <;> norm_num [Slots.phase]

private theorem signed_column (s sw ex ez xx zz : Bool) :
    (((if xor (sw && xx && zz) (xor (ex && xx) (xor (ez && zz) s))
      then -1 else 1 : ℚ) / 8 : ℚ) : ℂ) =
      Slots.phase s / 8 * SwapReadout.sign sw ex ez xx zz := by
  rw [Rat.cast_div, cast_phase]
  simp only [SwapReadout.sign, xor_phase, Rat.cast_ofNat]
  ring

theorem job_weight_exact (j : Jobs cut ls rs) (v : Wire → Bool) (xx zz : Bool) :
    jobWeight cut ls rs j v xx zz =
      jobScalar cut ls rs j v *
        SwapReadout.sign ((jobSelectors cut ls rs j).all v)
          (eval (jobError cut ls rs j false) v) (eval (jobError cut ls rs j true) v) xx zz := by
  rw [jobWeight, branch_action, mul_one]
  simp only [selector_copy]
  rw [Efficient.Probe.branch_exact, jobScalar, jobError, jobError,
    Efficient.Probe.correction_eval, Efficient.Probe.correction_eval,
    ← selector_product _ _ (job_selectors_degree cut ls rs j)]
  exact signed_column _ _ _ _ xx zz

private theorem sign_mul (p a b q c d xx zz : Bool) :
    SwapReadout.sign p a b xx zz * SwapReadout.sign q c d xx zz =
      SwapReadout.sign (xor p q) (xor a c) (xor b d) xx zz := by
  have bits : xor (xor (p && xx && zz) (xor (a && xx) (b && zz)))
      (xor (q && xx && zz) (xor (c && xx) (d && zz))) =
      xor ((xor p q) && xx && zz) (xor ((xor a c) && xx) ((xor b d) && zz)) := by
    decide +revert
  simp only [SwapReadout.sign,← xor_phase,bits]

theorem weights_exact (js : List (Jobs cut ls rs)) (v : Wire → Bool) (xx zz : Bool) :
    (js.map (fun j => jobWeight cut ls rs j v xx zz)).prod =
      (js.map (fun j => jobScalar cut ls rs j v)).prod *
        SwapReadout.sign
          (Junction.parity (js.map fun j => (jobSelectors cut ls rs j).all v))
          (Junction.parity (js.map fun j => eval (jobError cut ls rs j false) v))
          (Junction.parity (js.map fun j => eval (jobError cut ls rs j true) v)) xx zz := by
  induction js with
  | nil => simp [Junction.parity, SwapReadout.sign, Slots.phase]
  | cons j js ih =>
    simp only [List.map_cons,List.prod_cons,Junction.parity,List.foldr_cons] at *
    rw [job_weight_exact,ih]
    rw [mul_mul_mul_comm, sign_mul]

variable (i : Fin rs.length) (m : Masks (rs.get i)) (sw : Swaps (rs.get i) m)

abbrev GroupTerms := (right cut ls (rs.get i)).terms m.val
abbrev GroupIndex := Fin (GroupTerms cut ls rs i m).length

def groupJob (p : GroupIndex cut ls rs i m) : Jobs cut ls rs := ⟨i,m,sw,p⟩

def groupJobs : List (Jobs cut ls rs) :=
  (List.finRange (GroupTerms cut ls rs i m).length).map (groupJob cut ls rs i m sw)

def groupError (rail : Bool) : Poly Wire :=
  sum ((groupJobs cut ls rs i m sw).map fun j => jobError cut ls rs j rail)

noncomputable def groupScalar (v : Wire → Bool) : ℂ :=
  ((groupJobs cut ls rs i m sw).map fun j => jobScalar cut ls rs j v).prod

theorem group_control (v : Wire → Bool) :
    Junction.parity ((groupJobs cut ls rs i m sw).map fun j => (jobSelectors cut ls rs j).all v) =
      eval (GroupTerms cut ls rs i m) v := by
  let ts := GroupTerms cut ls rs i m
  simp only [groupJobs,List.map_map,Function.comp_def,groupJob,jobSelectors]
  change Junction.parity ((List.finRange ts.length).map fun p => (ts.get p).all v) = _
  have h : (List.finRange ts.length).map (fun p => (ts.get p).all v) = ts.map (fun t => t.all v) := by
    simpa only [List.map_map,Function.comp_def] using
      congrArg (List.map (fun t : List Wire => t.all v)) (List.map_get_finRange ts)
  rw [h]
  simp [ts, Junction.parity, Bank.eval, List.foldr_map]

theorem group_weights_exact (v : Wire → Bool) (xx zz : Bool) :
    ((groupJobs cut ls rs i m sw).map fun j => jobWeight cut ls rs j v xx zz).prod =
      groupScalar cut ls rs i m sw v * SwapReadout.sign (eval (GroupTerms cut ls rs i m) v)
        (eval (groupError cut ls rs i m sw false) v) (eval (groupError cut ls rs i m sw true) v) xx zz := by
  rw [weights_exact,group_control]
  simp only [groupScalar,groupError,Junction.eval_sum,List.map_map,Function.comp_def]

/-- If a physical endpoint has this one incident transposition, the
literal error row of the optimized compiler is exactly the group row. -/
theorem endpoint_error_rows (e : ℕ × ℕ) (p : ℕ) (rail : Bool)
    (lower : sw.val = e.1)
    (hit : ((transpositions (2^(rs.get i).axes.length) (m.val.length % 2 == 1)).filter
      (fun (j,k) => p == j || p == k)) = [e]) :
    Efficient.errorAt (rs.get i) (right cut ls (rs.get i)) m.val rail p =
      groupError cut ls rs i m sw rail := by
  rw [Efficient.errorAt,hit]
  simp [groupError,groupJobs,groupJob,jobError,jobProbe,jobSelectors,header,lower,Function.comp_def,GroupTerms]
  rfl

theorem endpoint_error_generated (e : ℕ × ℕ) (p : ℕ) (rail : Bool)
    (lower : sw.val = e.1)
    (edge : e ∈ transpositions (2^(rs.get i).axes.length) (m.val.length % 2 == 1))
    (incident : p = e.1 ∨ p = e.2) :
    Efficient.errorAt (rs.get i) (right cut ls (rs.get i)) m.val rail p =
      groupError cut ls rs i m sw rail := by
  apply endpoint_error_rows cut ls rs i m sw e p rail lower
  let es := (transpositions (2^(rs.get i).axes.length) (m.val.length % 2 == 1)).filter
    (fun (j,k) => p == j || p == k)
  change es = [e]
  have one : es.length ≤ 1 := Efficient.endpoint_swaps _ _ _
  have mem : e ∈ es := List.mem_filter.mpr ⟨edge,by rcases incident with h|h <;> simp [h]⟩
  cases h : es with
  | nil => simp [h] at mem
  | cons a as =>
    rw [h] at one mem
    have zero : as.length = 0 := by simp only [List.length_cons] at one; omega
    obtain rfl := List.eq_nil_of_length_eq_zero zero
    exact congrArg (fun e => [e]) (List.mem_singleton.mp mem).symm

abbrev GroupInputs := GroupIndex cut ls rs i m × Bool

def copySource : GroupInputs cut ls rs i m → Option Bool := some ∘ Prod.snd

/-- The remaining matrix row after the shared Bell eigenbits are copied
to their private detector inputs. -/
noncomputable def groupRow (v : Wire → Bool) : Ket (GroupInputs cut ls rs i m) :=
  fun w => ((List.finRange (GroupTerms cut ls rs i m).length).map fun p =>
    jobWeight cut ls rs (groupJob cut ls rs i m sw p) v
      (w (p,false)) (w (p,true))).prod

/-- Contract the actual native Bell/fanout column with all simultaneous
six-qubit detector rows. Both corrections are the generated group rows. -/
theorem loaded_group_exact (v : Wire → Bool) (ψ : SwapReadout.PairKet) (a b : Bool) :
    (∑ w, groupRow cut ls rs i m sw v w *
      run (ProbeProgram.Load.circuit (copySource cut ls rs i m))
        (tensor (fun u => ψ (u false) (u true)) (NativeBank.basis fun _ => false))
        (Sum.elim (ProbeProgram.Load.bits a b) w)) =
      groupScalar cut ls rs i m sw v *
        SwapReadout.action (eval (GroupTerms cut ls rs i m) v)
          (eval (groupError cut ls rs i m sw false) v) (eval (groupError cut ls rs i m sw true) v) ψ a b := by
  rw [RightReadout.loaded_row]
  let weight (xx zz : Bool) := groupRow cut ls rs i m sw v
    (ProbeProgram.Load.tapped (copySource cut ls rs i m) (ProbeProgram.Load.bits xx zz))
  have h (xx zz : Bool) : weight xx zz =
      ((groupJobs cut ls rs i m sw).map fun j => jobWeight cut ls rs j v xx zz).prod := by
    simp [weight,groupRow,groupJobs,copySource,ProbeProgram.Load.tapped,ProbeProgram.Load.bits,
      List.map_map,Function.comp_def]
  have exactRow := SwapReadout.contracted (eval (GroupTerms cut ls rs i m) v)
    (eval (groupError cut ls rs i m sw false) v) (eval (groupError cut ls rs i m sw true) v)
    ψ (groupScalar cut ls rs i m sw v) weight
    (fun xx zz => (h xx zz).trans (group_weights_exact cut ls rs i m sw v xx zz))
  exact congrFun (congrFun exactRow a) b

end DepthReduction.Efficient.ProbeSix

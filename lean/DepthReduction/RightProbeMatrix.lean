module

public import DepthReduction.TranspositionPorts

/-! # The complete spatial probe matrix on a one-hot subset register

Every predicate contributes its normalized route path sum. Bell encoding and
decoding on the two data endpoints then gives the physical pair matrix. The
tensor product over all transpositions also includes every idle endpoint.
-/

@[expose] public section
namespace DepthReduction.RightReadout
open Bank SiteCompiler ProbeProgram Circuit NativeBank Slots

noncomputable def routeWeight (r : Route α) (v : α → Bool) (x z : Bool) :=
  let k := r.program.length
  let left := Kernel.contract (r.hops v false) (Native.signedState
    (ProbeAmplitude.insertBit vacuum 0 (bit x) 0))
  let right := Kernel.contract (r.hops v true) (Native.signedState
    (ProbeAmplitude.insertBit vacuum 0 (bit z) 0))
  Native.exitAmp (Fin.last k) (r.exitWord v false) (r.exitWord v true) left right

noncomputable def normRoute (r : Route α) :=
  let k := r.program.length
  scale^(2*(k+1)*(2*k+1))

theorem routeWeight_eq (r : Route α) (v : α → Bool) (x z : Bool) :
    routeWeight r v x z = normRoute r * Native.sign (r.exponent v (bit x) (bit z)) := by
  rw [routeWeight,Kernel.routed,←Route.exponent_eq]
  rfl

private theorem prodSign (ds : List ProbeAmplitude.Bit) :
    (ds.map Native.sign).prod = Native.sign ds.sum := by
  induction ds with
  | nil => norm_num [Native.sign,Native.value,phase]
  | cons d ds ih => simp [ih,Native.sign_add]

private theorem toSign (d : ProbeAmplitude.Bit) : Native.sign d = SwapReadout.zsign d := by
  have h : d = 0 ∨ d = 1 := by decide +revert
  rcases h with rfl|rfl <;> norm_num [Native.sign,Native.value,SwapReadout.zsign,phase]

variable (r : Right α k) (s : List (Fin k)) (v : α → Bool)

noncomputable def normSwap (j : ℕ) := ((List.finRange (r.terms s).length).map fun p => normRoute (r.route s j p)).prod

noncomputable def gain (j : ℕ) := normSwap r s j * SwapReadout.zsign (r.swapExponent s j v 0 0)

/-- Bell-decode the result of applying every physical route of this swap
to the two coherently copied XX and ZZ labels. -/
noncomputable def pair (j : ℕ) (ψ : SwapReadout.PairKet) :=
  SwapReadout.decode (fun x z => ((List.finRange (r.terms s).length).map (fun i =>
    routeWeight (r.route s j i) v x z)).prod * SwapReadout.encode ψ x z)

theorem pair_action (j : ℕ) (ψ : SwapReadout.PairKet) :
    pair r s v j ψ = fun u t => gain r s v j * SwapReadout.action (eval (r.terms s) v)
      (eval (r.swapError s j false) v) (eval (r.swapError s j true) v) ψ u t := by
  have weights (x z : Bool) : ((List.finRange (r.terms s).length).map (fun i =>
      routeWeight (r.route s j i) v x z)).prod =
      normSwap r s j * SwapReadout.zsign (r.swapExponent s j v (bit x) (bit z)) := by
    simp only [routeWeight_eq,List.prod_map_mul,normSwap,Right.swapExponent]
    rw [←toSign,←prodSign,List.map_map]
    rfl
  have pull (c : ℂ) (f : SwapReadout.PairKet) (u t : Bool) :
      SwapReadout.decode (fun x z => c * f x z) u t = c * SwapReadout.decode f u t := by
    simp only [SwapReadout.decode,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _; ring
  funext u t
  simp only [pair,weights,mul_assoc,pull]
  rw [show SwapReadout.decode (fun x z => SwapReadout.zsign (r.swapExponent s j v (bit x) (bit z)) *
    SwapReadout.encode ψ x z) = _ from SwapReadout.paper r s j v ψ]
  simp only [gain,mul_assoc]

def delta (a t : Bool) : ℂ := if t = a then 1 else 0

def wing (x z a t : Bool) := phase (a && z) * delta (xor a x) t

private theorem action_basis (a b x z fire u t : Bool) :
    SwapReadout.action fire x z (fun i j => delta a i * delta b j) u t =
      wing x z (if fire then b else a) u * wing x z (if fire then a else b) t := by
  cases a <;> cases b <;> cases x <;> cases z <;> cases fire <;> cases u <;> cases t <;>
    norm_num [SwapReadout.action,wing,delta,phase]

abbrev Swap (s : List (Fin k)) := Edges (2^k) (s.length%2 == 1)
abbrev Idle (s : List (Fin k)) := {i : Fin (2^k) // i ∉ Set.range (ports _ (s.length%2 == 1))}

noncomputable def totalGain := ∏ e : Swap s, gain r s v e.val.1

noncomputable def image (q : ZMod (2^k)) := reflect (s.length%2 == 1) (eval (r.terms s) v) q

def wireX (p : ℕ) := eval (r.errorAt s false p) v
def wireZ (p : ℕ) := eval (r.errorAt s true p) v

/-- Product of the actual two-endpoint branch matrices and the identity
matrices on the unused vertices, evaluated on the one-hot input q. -/
noncomputable def dataMatrix (q : ZMod (2^k)) (y : Fin (2^k) → Bool) :=
  (∏ e : Swap s, pair r s v e.val.1
    (fun i j => delta (hot q (endpoint e false)) i * delta (hot q (endpoint e true)) j)
    (y (endpoint e false)) (y (endpoint e true))) *
  ∏ i : Idle s, delta (hot q i.val) (y i.val)

private theorem split_prod {B C : Type} [Fintype B] [Fintype C] [DecidableEq C] (e : B ↪ C) (f : C → ℂ) :
    (∏ i, f (e i)) * (∏ j : {c // c ∉ Set.range e}, f j.val) = ∏ i, f i := by
  classical
  let equiv : B ⊕ {c // c ∉ Set.range e} ≃ C :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans (Equiv.sumCompl _)
  simpa [equiv,Fintype.prod_sum_type] using Equiv.prod_comp equiv f

/-- Only the reflected and X-corrected computational word has support.
The remaining Z factors and the independent route normalizations are kept. -/
theorem dataMatrix_eq (q : ZMod (2^k)) (y : Fin (2^k) → Bool) :
    let a := hot (image r s v q)
    dataMatrix r s v q y = totalGain r s v *
      ∏ p : Fin (2^k), wing (wireX r s v p) (wireZ r s v p) (a p) (y p) := by
  let a := hot (image r s v q)
  let f (p : Fin (2^k)) := wing (wireX r s v p) (wireZ r s v p) (a p) (y p)
  have moving (e : Swap s) :
      pair r s v e.val.1 (fun i j => delta (hot q (endpoint e false)) i * delta (hot q (endpoint e true)) j)
        (y (endpoint e false)) (y (endpoint e true)) =
      gain r s v e.val.1 * (f (endpoint e false) * f (endpoint e true)) := by
    simp only [pair_action,action_basis,f,wireX,wireZ,endpoint_error,a,image,hot_move]
    cases eval (r.terms s) v <;> rfl
  have fixed (i : Idle s) : delta (hot q i.val) (y i.val) = f i.val := by
    simp [f,a,wireX,wireZ,image,hot_fixed _ i.property,outside_error _ _ _ _ _ i.property,wing,phase]
  change _ = totalGain r s v * ∏ p, f p
  rw [dataMatrix,←split_prod (ports _ (s.length%2 == 1)) f]
  simp only [moving,fixed,Finset.prod_mul_distrib,totalGain,Fintype.prod_prod_type,Fintype.prod_bool]
  simp only [ports,Function.Embedding.coeFn_mk]
  unfold Idle
  ac_rfl

end DepthReduction.RightReadout

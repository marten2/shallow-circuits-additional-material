module

public import DepthReduction.RightProbeMatrix

/-! # Contracting a native eigenbit copy against the spatial route columns -/

@[expose] public section
namespace DepthReduction.RightReadout
open Circuit NativeBank ProbeProgram SiteCompiler

/-- Sum out the initially clean entrance qubits after the actual five layers
of Bell encoding, parallel fanout and decoding. The outgoing amplitude row
may couple arbitrary ports. -/
theorem loaded_row {R : Type} [Fintype R] [DecidableEq R] (src : R → Option Bool) (row : Ket R)
    (ψ : SwapReadout.PairKet) (i j : Bool) :
    (∑ t, row t * run (Load.circuit src) (tensor (fun b => ψ (b false) (b true)) (basis fun _ => false))
      (Sum.elim (Load.bits i j) t)) =
    SwapReadout.decode (fun x z => row (Load.tapped src (Load.bits x z)) * SwapReadout.encode ψ x z) i j := by
  classical
  let key (x z : Bool) := Load.tapped src (Load.bits x z)
  have supported (t : R → Bool) (x z : Bool) :
      (fun p => xor (t p) (key x z p)) = (fun _ => false) ↔ t = key x z := by
    simp [funext_iff]
  have col (t : R → Bool) : run (Load.circuit src)
      (tensor (fun b => ψ (b false) (b true)) (basis fun _ => false)) (Sum.elim (Load.bits i j) t) =
      ∑ x, ∑ z, (SwapReadout.encode ψ x z * Teleportation.bra z x i j) * (if t = key x z then 1 else 0) := by
    rw [Load.coherent]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,tensor,Load.bell,Function.comp_apply,
      Sum.elim_inl,Sum.elim_inr,Load.bits,Bool.false_eq_true,ite_false,ite_true,←mul_assoc]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro z _
    have project : basis (fun _ : R => false) (fun p => xor (t p) (key x z p)) =
        (if t = key x z then (1 : ℂ) else 0) := by
      by_cases h : t = key x z
      · simp [basis,h]
      · simp [basis,h,mt (supported t x z).mp h]
    exact congrArg (fun c : ℂ => SwapReadout.encode ψ x z * Teleportation.bra z x i j * c) project
  simp only [col,Finset.mul_sum,SwapReadout.decode]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro z _
  simp [mul_ite,key]
  ring

/-- Arbitrary computational column on all the input paths, including the
dummy paths. The outgoing links, graph connections and X readouts are
contracted exactly as in the emitted route. -/
noncomputable def routeColumn (r : Route α) (v : α → Bool) (w : Links.Port r.program.length → Bool) :=
  let left := Kernel.contract (r.hops v false) (basis (fun p => w (false,p)))
  let right := Kernel.contract (r.hops v true) (basis (fun p => w (true,p)))
  Native.exitAmp (Fin.last r.program.length) (r.exitWord v false) (r.exitWord v true) left right

theorem routeColumn_live (r : Route α) (v : α → Bool) (x z : Bool) :
    routeColumn r v (Links.live (Load.bits x z)) = routeWeight r v x z := by
  have column (b : Bool) :
      Native.signedState (ProbeAmplitude.insertBit (vacuum (n := r.program.length)) 0 (bit b) 0) =
        basis (fun p => if p = 0 then b else false) := by
    have unword : Native.word (fun p : Fin (r.program.length+1) => if p = 0 then bit b else 0) =
          fun p => if p = 0 then b else false := by
      funext p; cases b <;> by_cases h : p = 0 <;> simp [h,Native.word,Native.value,bit]
    simp [Native.signedState,ProbeAmplitude.insertBit,vacuum,unword,Native.sign,Native.value,Slots.phase]
  rw [routeWeight,column,column]; rfl

variable (r : Right α k) (s : List (Fin k)) (j : ℕ) (v : α → Bool)

abbrev Inputs := (t : Fin (r.terms s).length) × Links.Port (r.route s j t).program.length

def selector (q : Inputs r s j) := Load.entrance (k := fun t => (r.route s j t).program.length) q.1 q.2

/-- Matrix entry obtained by summing each physical entrance assignment,
using the actual native Bell/fanout preparation column and all spatial
route rows on that assignment. -/
noncomputable def loadedPair (ψ : SwapReadout.PairKet) (i l : Bool) :=
  ∑ w : Inputs r s j → Bool, ((List.finRange (r.terms s).length).map (fun p =>
    routeColumn (r.route s j p) v (fun q => w ⟨p,q⟩))).prod *
    run (Load.circuit (selector r s j)) (tensor (fun b => ψ (b false) (b true)) (basis fun _ => false))
      (Sum.elim (Load.bits i l) w)

theorem loadedPair_eq (ψ : SwapReadout.PairKet) (i l : Bool) :
    loadedPair r s j v ψ i l = pair r s v j ψ i l := by
  rw [loadedPair,loaded_row,pair]
  apply congrArg (fun f : SwapReadout.PairKet => SwapReadout.decode f i l)
  funext x z
  apply congrArg (· * SwapReadout.encode ψ x z)
  apply congrArg List.prod
  apply List.map_congr_left
  intro p _
  have tap (q : Links.Port (r.route s j p).program.length) :
      Load.tapped (selector r s j) (Load.bits x z) ⟨p,q⟩ = Links.live (Load.bits x z) q :=
    Load.entrance_tapped (fun t => (r.route s j t).program.length) x z p q
  rw [funext tap,routeColumn_live]

/-- Spatial data matrix before default Bell readout, retaining every physical
native copy and every dummy path. -/
noncomputable def loadedMatrix (q : ZMod (2^k)) (y : Fin (2^k) → Bool) :=
  (∏ e : Swap s, loadedPair r s e.val.1 v
    (fun i l => delta (hot q (endpoint e false)) i * delta (hot q (endpoint e true)) l)
    (y (endpoint e false)) (y (endpoint e true))) *
  ∏ i : Idle s, delta (hot q i.val) (y i.val)

theorem loadedMatrix_eq (q : ZMod (2^k)) : loadedMatrix r s v q = dataMatrix r s v q := by
  funext y
  simp only [loadedMatrix,loadedPair_eq,dataMatrix]

end DepthReduction.RightReadout

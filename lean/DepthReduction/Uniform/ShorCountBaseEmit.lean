module

public import DepthReduction.Uniform.LiteralTape
public import DepthReduction.Uniform.CircuitEncoding
public import DepthReduction.Uniform.ShorCountFixedWidth

/-! # Fixed-code selection of bounded count preparations

The below-cutoff cases form a finite set determined by the compiler
constants. Their tapes go into the transducer's code. Only a case
number is computed from the original tape. -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountBaseEmit

open Circuit CircuitCode NativeBank ShorCountFixedWidth
open ShorCountScale Exact.SumCosetPrep

private def natural (n : ℕ) : Query :=
  .counter ⟨0,Nat.clog 2 (n+1),.set 0 (.const n)⟩

private theorem natural_eval (n : ℕ) (t : Input) (i : ℕ) : (natural n).eval t i = n := by
  change n%(t.length+2)^(Nat.clog 2 (n+1)+1) = n
  refine Nat.mod_eq_of_lt ((Nat.lt_of_succ_le (Nat.le_pow_clog (by decide : 1 < 2) (n+1))).trans_le ?_)
  exact (Nat.pow_le_pow_left (show 2 ≤ t.length+2 by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))

private def emittingFrom (which : Query) : ℕ → List (List Bool) → Transducer
  | _, [] => literalTape []
  | start, bs :: rest => chooseTape (.arithAt .less (natural start) which)
      (literalTape bs) (emittingFrom which (start+1) rest)

private theorem emittingFrom_output (which : Query) (t : Input) (start : ℕ)
    (cases : List (List Bool)) (h : start ≤ which.eval t 0) :
    (emittingFrom which start cases).output t =
      Input.ofList (cases[which.eval t 0-start]?.getD []) := by
  induction cases generalizing start with
  | nil => exact literalTape_output [] _
  | cons bs rest ih =>
    rw [emittingFrom,chooseTape_output,literalTape_output]
    by_cases tail : start < which.eval t 0
    · have decideTrue : (Query.arithAt .less (natural start) which).eval t 0 = 1 := by
        change (if (natural start).eval t 0 < which.eval t 0 then 1 else 0) = _
        rw [natural_eval,ite_eq_left tail]
      rw [decideTrue,ite_eq_right (by decide : (1 : ℕ) ≠ 0),ih _ (by omega)]
      have j : which.eval t 0-start = (which.eval t 0-(start+1))+1 := by omega
      conv_rhs => rw [j]
      rfl
    · have equal : which.eval t 0 = start := by omega
      have decideFalse : (Query.arithAt .less (natural start) which).eval t 0 = 0 := by
        change (if (natural start).eval t 0 < which.eval t 0 then 1 else 0) = _
        rw [natural_eval,ite_eq_right tail]
      rw [decideFalse,ite_eq_left rfl,equal,Nat.sub_self]
      rfl

def baseCaseIndex (cutoff N s k : ℕ) : ℕ := (N*cutoff+s)*cutoff+k

/-- The rank can read the scale, the row count, and the probe index
from queries on the original tape. -/
@[no_expose] def baseCaseQuery (cutoff : ℕ) (scale rows probe : Query) : Query :=
  .arithAt .add
    (.arithAt .mul (.arithAt .add (.arithAt .mul scale (natural cutoff)) rows) (natural cutoff)) probe

theorem baseCaseQuery_eval (cutoff : ℕ) (scale rows probe : Query) (t : Input) (i : ℕ) :
    (baseCaseQuery cutoff scale rows probe).eval t i =
      baseCaseIndex cutoff (scale.eval t i) (rows.eval t i) (probe.eval t i) := by
  change ((scale.eval t i*(natural cutoff).eval t i + rows.eval t i)*
    (natural cutoff).eval t i + probe.eval t i) = _
  rw [natural_eval,baseCaseIndex]

private def shapeChart (cutoff : ℕ) :
    (Fin cutoff × Fin cutoff) × Fin cutoff ≃ Fin ((cutoff*cutoff)*cutoff) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

private theorem shapeChart_val {cutoff : ℕ} (x : (Fin cutoff × Fin cutoff) × Fin cutoff) :
    (shapeChart cutoff x).val = baseCaseIndex cutoff x.1.1.val x.1.2.val x.2.val := by
  change x.2.val+cutoff*(x.1.2.val+cutoff*x.1.1.val) = _
  simp only [baseCaseIndex]
  ring

def baseWidth (N s k K : ℕ) := (s+1)*(k+1)+(N^K-(s+1)*(k+1))

def baseLayout (N s k K : ℕ) :
    ((Fin (s+1) × Fin (k+1)) ⊕ Fin (N^K-(s+1)*(k+1))) ≃ Fin (baseWidth N s k K) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv

def EmitsBase (machine : Transducer) (which : Query) (cutoff K : ℕ) : Prop :=
  ∀ (t : Input) (N s k : ℕ), N < cutoff → s+1 ≤ N → 2^(k+1) ≤ N →
    which.eval t 0 = baseCaseIndex cutoff N s k →
    ∃ (p : Program (Fin (baseWidth N s k K))) (z : ℂ),
      read (machine.output t).toList = some ⟨baseWidth N s k K,p⟩ ∧
      depth p ≤ Manuscript.depthBound ∧ ‖z‖ = 1 ∧
      run p (basis (fun _ => false)) =
        z • relabel (baseLayout N s k K) (cleanInput (Exact.SumCoset.signed (s+1) k))

/-- With a fixed cutoff, the exact finite base family can be selected
by a fixed machine. This uses only templates independent of the
varying problem size and has no input field for prepared circuits. -/
theorem finiteBase_emitter (cutoff K : ℕ) (which : Query)
    (base : ∀ N s k, N < cutoff → s+1 ≤ N → 2^(k+1) ≤ N → FixedPrepared s k (N^K)) :
    ∃ machine : Transducer,
      (∃ C, ∀ n, machine.workspaceBits n ≤ C*Nat.clog 2 (n+2)) ∧ EmitsBase machine which cutoff K := by
  classical
  let Shape := (Fin cutoff × Fin cutoff) × Fin cutoff
  let Holds (x : Shape) (bs : List Bool) :=
    ∀ (rows : x.1.2.val+1 ≤ x.1.1.val) (bits : 2^(x.2.val+1) ≤ x.1.1.val),
      ∃ (p : Program (Fin (baseWidth x.1.1.val x.1.2.val x.2.val K))) (z : ℂ),
        read bs = some ⟨_,p⟩ ∧ depth p ≤ Manuscript.depthBound ∧ ‖z‖ = 1 ∧
        run p (basis (fun _ => false)) = z • relabel (baseLayout x.1.1.val x.1.2.val x.2.val K)
          (cleanInput (Exact.SumCoset.signed (x.1.2.val+1) x.2.val))
  have any (x : Shape) : ∃ bs, Holds x bs := by
    by_cases ok : x.1.2.val+1 ≤ x.1.1.val ∧ 2^(x.2.val+1) ≤ x.1.1.val
    · obtain ⟨p,dp,z,hz,act⟩ := base _ _ _ x.1.1.isLt ok.1 ok.2
      let e := baseLayout x.1.1.val x.1.2.val x.2.val K
      let q := p.map (Layer.rename e.toEmbedding)
      refine ⟨(encode q).bits,fun _ _ => ⟨q,z,read_encode_bits q,?_,hz,?_⟩⟩
      · simpa only [q,depth,List.length_map] using dp
      · rw [← Exact.ParallelKetFamilies.relabel_zero_basis e,rename_run,act]
        rfl
    · exact ⟨[],fun rows bits => (ok ⟨rows,bits⟩).elim⟩
  choose bytes valid using any
  let templates := List.ofFn (fun i => bytes ((shapeChart cutoff).symm i))
  let machine := emittingFrom which 0 templates
  refine ⟨machine,⟨_,machine.workspaceBits_le⟩,fun t N s k nBound rows bits pick => ?_⟩
  have kBound : k < cutoff := (Nat.lt_succ_self k).trans
    ((Nat.lt_two_pow_self (n := k+1)).trans_le bits |>.trans nBound)
  let x : Shape := ( (⟨N,nBound⟩,⟨s,by omega⟩),⟨k,kBound⟩ )
  have val : (shapeChart cutoff x).val = which.eval t 0 := (shapeChart_val x).trans pick.symm
  have len : which.eval t 0 < templates.length := by
    rw [← val]; simp [templates]
  have atIndex : templates[which.eval t 0] = bytes x := by
    simp only [templates,List.getElem_ofFn]
    rw [show (⟨which.eval t 0,_⟩ : Fin (cutoff*cutoff*cutoff)) = shapeChart cutoff x from Fin.ext val.symm,
      (shapeChart cutoff).symm_apply_apply]
  have output : machine.output t = Input.ofList (bytes x) := by
    rw [show machine = emittingFrom which 0 templates from rfl,emittingFrom_output _ _ _ _ (Nat.zero_le _),
      Nat.sub_zero,List.getElem?_eq_getElem len,Option.getD_some,atIndex]
  rw [output,Input.toList_ofList]
  exact valid x rows bits

/-- The fixed base dispatcher at the same cutoff and width exponent
as the safe recursive construction. The case rank is built from
ordinary dimension queries. -/
theorem safeRadixBase_emitter (scale rows probe : Query) :
    ∃ F A E : ℕ, 0 < F ∧
      (∀ N s k, s+1 ≤ N → 2^(k+1) ≤ N → FixedPrepared s k (N^(widthExponent F A E))) ∧
      ∃ machine : Transducer, (∃ C, ∀ n, machine.workspaceBits n ≤ C*Nat.clog 2 (n+2)) ∧
        EmitsBase machine (baseCaseQuery (2^(cutoffExponent F)) scale rows probe)
          (2^(cutoffExponent F)) (widthExponent F A E) := by
  obtain ⟨F,A,E,pos,prepared⟩ := fixed_preparation_at_explicit_width
  exact ⟨F,A,E,pos,prepared,finiteBase_emitter _ _ _ (fun N s k _ n d => prepared N s k n d)⟩

end DepthReduction.Uniform.ShorCountBaseEmit

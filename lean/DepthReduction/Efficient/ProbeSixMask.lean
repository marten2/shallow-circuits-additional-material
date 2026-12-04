module

public import DepthReduction.Efficient.ProbeSixGroup
public import DepthReduction.RightMaskContraction

/-! # Assemble the optimized detector columns on a one-hot subset register -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix
open Circuit NativeBank Pairing SiteCompiler ProbeProgram RightReadout Slots

variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A)) (i : Fin rs.length)
    (m : Links.Masks (rs.get i))

abbrev arity := (rs.get i).axes.length

abbrev groupIndex (e : Swap m.val) :=
  Pairing.Preparation.SiteReadout.Right.headOf rs i m e

/-- A native Bell-copy column contracted with all six-qubit detector rows
on its transposition. -/
noncomputable def maskPair (e : Swap m.val) (v : Wire → Bool) (ψ : SwapReadout.PairKet)
    (a b : Bool) : ℂ :=
  ∑ w, groupRow cut ls rs i m (groupIndex rs i m e) v w *
    run (Load.circuit (copySource cut ls rs i m))
      (tensor (fun u => ψ (u false) (u true)) (basis fun _ => false))
      (Sum.elim (Load.bits a b) w)

noncomputable def maskGain (v : Wire → Bool) : ℂ :=
  ∏ e : Swap m.val, groupScalar cut ls rs i m (groupIndex rs i m e) v

def maskError (v : Wire → Bool) (rail : Bool) (p : ℕ) : Bool :=
  Bank.eval (Efficient.errorAt (rs.get i) (right cut ls (rs.get i)) m.val rail p) v

private theorem mask_error_endpoint (e : Swap m.val) (v : Wire → Bool) (side rail : Bool) :
    maskError cut ls rs i m v rail (endpoint e side).val =
      Bank.eval (groupError cut ls rs i m (groupIndex rs i m e) rail) v := by
  apply congrArg (fun p => Bank.eval p v)
  apply endpoint_error_generated cut ls rs i m (groupIndex rs i m e) e.val _ rail rfl
    (List.mem_toFinset.mp e.property)
  cases side <;> simp [endpoint]

private theorem mask_error_idle (v : Wire → Bool) (rail : Bool) (p : Idle m.val) :
    maskError cut ls rs i m v rail p.val = false := by
  have empty : ((transpositions (2^arity rs i) (m.val.length%2 == 1)).filter
      (fun (a,b) => p.val.val == a || p.val.val == b)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he hit
    let sw : Swap m.val := ⟨e,List.mem_toFinset.mpr he⟩
    simp only [Bool.or_eq_true,beq_iff_eq] at hit
    rcases hit with h|h
    · exact p.property ⟨(sw,false),Fin.ext h.symm⟩
    · exact p.property ⟨(sw,true),Fin.ext h.symm⟩
  unfold maskError Efficient.errorAt
  rw [empty]
  rfl

/-- Computational output matrix before the outgoing default Bell readout.
The real detector rows share the original one-hot endpoint register. -/
noncomputable def maskMatrix (v : Wire → Bool) (q : ZMod (2^arity rs i))
    (y : Fin (2^arity rs i) → Bool) : ℂ :=
  (∏ e : Swap m.val, maskPair cut ls rs i m e v
    (fun a b => delta (hot q (endpoint e false)) a * delta (hot q (endpoint e true)) b)
    (y (endpoint e false)) (y (endpoint e true))) *
    ∏ p : Idle m.val, delta (hot q p.val) (y p.val)

private theorem pair_column (a b x z fire u t : Bool) :
    SwapReadout.action fire x z (fun i j => delta a i * delta b j) u t =
      wing x z (if fire then b else a) u * wing x z (if fire then a else b) t := by
  cases a <;> cases b <;> cases x <;> cases z <;> cases fire <;> cases u <;> cases t <;>
    norm_num [SwapReadout.action,wing,delta,phase]

private theorem product_on_partition {B C : Type} [Fintype B] [Fintype C] [DecidableEq C]
    (e : B ↪ C) (f : C → ℂ) :
    (∏ i, f (e i)) * (∏ j : {c // c ∉ Set.range e}, f j.val) = ∏ i, f i := by
  classical
  let equiv : B ⊕ {c // c ∉ Set.range e} ≃ C :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans (Equiv.sumCompl _)
  simpa [equiv,Fintype.prod_sum_type] using Equiv.prod_comp equiv f

/-- Only the reflected and X-corrected word survives. Every optimized
Pauli frame component and the record-only product of detector gains is explicit. -/
theorem mask_matrix_exact (v : Wire → Bool) (q : ZMod (2^arity rs i))
    (y : Fin (2^arity rs i) → Bool) :
    let a := hot (reflect (m.val.length%2 == 1) (Bank.eval (GroupTerms cut ls rs i m) v) q)
    maskMatrix cut ls rs i m v q y = maskGain cut ls rs i m v *
      ∏ p : Fin (2^arity rs i),
        wing (maskError cut ls rs i m v false p) (maskError cut ls rs i m v true p) (a p) (y p) := by
  intro a
  let f (p : Fin (2^arity rs i)) :=
    wing (maskError cut ls rs i m v false p) (maskError cut ls rs i m v true p) (a p) (y p)
  have moving (e : Swap m.val) :
      maskPair cut ls rs i m e v
        (fun j l => delta (hot q (endpoint e false)) j * delta (hot q (endpoint e true)) l)
        (y (endpoint e false)) (y (endpoint e true)) =
      groupScalar cut ls rs i m (groupIndex rs i m e) v *
        (f (endpoint e false) * f (endpoint e true)) := by
    rw [maskPair, loaded_group_exact cut ls rs i m (groupIndex rs i m e) v
      (fun j l => delta (hot q (endpoint e false)) j * delta (hot q (endpoint e true)) l)
      (y (endpoint e false)) (y (endpoint e true)), pair_column]
    simp only [f, mask_error_endpoint, a, hot_move]
    cases Bank.eval (GroupTerms cut ls rs i m) v <;> rfl
  have fixed (p : Idle m.val) : delta (hot q p.val) (y p.val) = f p.val := by
    simp [f,a,hot_fixed _ p.property,mask_error_idle,wing,phase]
  change _ = maskGain cut ls rs i m v * ∏ p, f p
  rw [maskMatrix,←product_on_partition (ports _ (m.val.length%2 == 1)) f]
  simp only [moving,fixed,Finset.prod_mul_distrib,maskGain,Fintype.prod_prod_type,Fintype.prod_bool]
  simp only [ports,Function.Embedding.coeFn_mk]
  unfold Idle
  ac_rfl

end DepthReduction.Efficient.ProbeSix

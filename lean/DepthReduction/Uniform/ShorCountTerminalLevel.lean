module

public import DepthReduction.Uniform.ShorCountScale

/-! # Find the terminal radix level in logarithmic workspace -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountTerminalLevel

open ShorCountScale ShorProductCandidateTape ShorWideCorrectionTape

private def childExponent (F : ℕ) : Expr 2 :=
  .arith .mul (.const 2) (.arith .div (.reg 1) (.const (cutoffExponent F)))

private def tick (F : ℕ) : Code 2 :=
  .branch (.arith .less (childExponent F) (.const (cutoffExponent F))) .skip
    (.seq (.set 1 (childExponent F)) (.set 0 (.arith .add (.reg 0) (.const 1))))

private def chooseLevel (F : ℕ) : CounterMachine :=
  ⟨1, Nat.clog 2 (cutoffExponent F+1)+1,
    .seq (.set 1 .length) (.repeat .length (tick F))⟩

/-- The state for a child request has only its level index and the current
exponent. The virtual tape's length initializes the root exponent. -/
@[no_expose] def terminalLevelQuery (F : ℕ) : Query :=
  let logarithmic := blankLength (.reindex (levelExponentQuery F) (smallConstant 0))
  .pullback (.counter (chooseLevel F)) logarithmic.lengthQuery logarithmic.bitQuery

private theorem iterate_cutoff (F : ℕ) (pos : 0 < F) (t : Input) (position : ℕ)
    (root : cutoffExponent F ≤ t.length) :
    let i := (chooseLevel F).eval t position
    i ≤ t.length ∧ cutoffExponent F ≤ (nextExponent F)^[i] t.length ∧
      nextExponent F ((nextExponent F)^[i] t.length) < cutoffExponent F := by
  let cap := (chooseLevel F).capacity t.length
  let ok := (chooseLevel F).capacity_pos t.length
  have expFit : t.length+1 < cap := by
    change t.length+1 < (t.length+2)^(Nat.clog 2 (cutoffExponent F+1)+2)
    exact (by omega : t.length+1 < t.length+2).trans_le
      (Nat.le_self_pow (by omega) _)
  have cutoffFit : cutoffExponent F < cap := root.trans_lt (by omega)
  have twoFit : 2 < cap := by unfold cutoffExponent at root; omega
  let init : Fin 2 → Fin cap := Function.update (fun _ => ⟨0,ok⟩) 1 ⟨t.length,by omega⟩
  let f := (tick F).run ok t position
  have child (r : Fin 2 → Fin cap) : ((childExponent F).eval ok t position r).val = nextExponent F (r 1).val := by
    change ((2 % cap) * ((r 1).val / (cutoffExponent F % cap) % cap)) % cap = _
    rw [Nat.mod_eq_of_lt twoFit,Nat.mod_eq_of_lt cutoffFit,
      Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt (r 1).isLt)]
    exact Nat.mod_eq_of_lt (((nextExponent_le F _ pos).trans (Nat.div_le_self ..)).trans_lt (r 1).isLt)
  have loop (j : ℕ) (bound : j ≤ t.length) :
      let r := (f^[j]) init
      let i := (r 0).val
      let e := (r 1).val
      i ≤ j ∧ e = (nextExponent F)^[i] t.length ∧ cutoffExponent F ≤ e ∧
        (i = j ∨ nextExponent F e < cutoffExponent F) := by
    induction j with
    | zero => simpa [init] using root
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      let r := (f^[j]) init
      obtain ⟨order,iter,active,stopped⟩ := ih (by omega)
      change (r 0).val ≤ j at order
      change (r 1).val = (nextExponent F)^[(r 0).val] t.length at iter
      change cutoffExponent F ≤ (r 1).val at active
      change (r 0).val = j ∨ nextExponent F (r 1).val < cutoffExponent F at stopped
      let e' := nextExponent F (r 1).val
      have branch : ((.arith .less (childExponent F) (.const (cutoffExponent F)) : Expr 2).eval
          ok t position r).val = if e' < cutoffExponent F then 1 else 0 := by
        change ((if ((childExponent F).eval ok t position r).val < cutoffExponent F % cap
          then 1 else 0) : ℕ) % cap = _
        rw [child,Nat.mod_eq_of_lt cutoffFit]
        split <;> simp [Nat.mod_eq_of_lt (by omega : 1 < cap)]
      change ((f r) 0).val ≤ j+1 ∧ ((f r) 1).val = (nextExponent F)^[((f r) 0).val] t.length ∧
        cutoffExponent F ≤ ((f r) 1).val ∧
          (((f r) 0).val = j+1 ∨ nextExponent F (((f r) 1).val) < cutoffExponent F)
      by_cases endTick : e' < cutoffExponent F
      · have same : f r = r := by
          change (if _ then _ else _) = r
          rw [branch,ite_eq_left endTick]
          rfl
        rw [same]
        exact ⟨by omega,iter,active,Or.inr endTick⟩
      · let r' := Function.update r 1 ((childExponent F).eval ok t position r)
        have unchanged : r' 0 = r 0 := by simp [r']
        have next : (r' 1).val = e' := by simpa [r', e'] using child r
        have iFit : (r 0).val+1 < cap := by omega
        have advance : f r = Function.update r' 0
            ((.arith .add (.reg 0) (.const 1) : Expr 2).eval ok t position r') := by
          change (if _ then _ else _) = _
          rw [branch,ite_eq_right endTick,ite_eq_left rfl]
          rfl
        have changed0 : ((f r) 0).val = (r 0).val+1 := by
          rw [advance,Function.update_self]
          change (((r' 0).val+1%cap)%cap) = _
          rw [unchanged,Nat.mod_eq_of_lt (by omega : 1 < cap),Nat.mod_eq_of_lt iFit]
        have changed1 : ((f r) 1).val = e' := by
          rw [advance,Function.update_of_ne (by decide),next]
        have prev : (r 0).val = j := stopped.resolve_right endTick
        rw [changed0,changed1,Function.iterate_succ_apply',← iter,show nextExponent F (r 1).val = e' from rfl]
        exact ⟨by omega,rfl,by omega,Or.inl (by omega)⟩
  have select : (chooseLevel F).eval t position = (((f^[t.length]) init) 0).val := by
    change ((f^[t.length % cap]) (Function.update (fun _ => ⟨0,ok⟩) 1
      ⟨t.length % cap, Nat.mod_lt _ ok⟩) 0).val = _
    simp [init,Nat.mod_eq_of_lt (by omega : t.length < cap)]
  rw [select]
  obtain ⟨fit,eq,active,stop⟩ := loop t.length le_rfl
  refine ⟨fit,eq ▸ active,?_⟩
  rw [← eq]
  rcases stop with same | below
  · have all : (nextExponent F)^[t.length+1] t.length = 0 := by
      have enough : Nat.clog 2 (t.length+1) ≤ t.length+1 :=
        (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_two_pow_self (n := t.length+1)).le
      have z := levelExponent_zero F (2^t.length) (t.length+1) pos (by rwa [Nat.log2_two_pow])
      simpa only [levelExponent,Nat.log2_two_pow] using z
    calc
      _ = (nextExponent F)^[t.length+1] t.length := by
        rw [eq,same,Function.iterate_succ_apply']
      _ < cutoffExponent F := by rw [all]; unfold cutoffExponent; omega
  · exact below

/-- On every nonbase root this query finds a real active parent whose child
is the first below-cutoff scale. -/
theorem terminalLevelQuery_eval (F : ℕ) (pos : 0 < F) (t : Input) (size : 2 ≤ t.length)
    (root : cutoffExponent F ≤ t.length.log2) :
    let i := (terminalLevelQuery F).eval t 0
    i ≤ t.length.log2 ∧ cutoffExponent F ≤ levelExponent F t.length i ∧
      levelScale F t.length (i+1) < 2^(cutoffExponent F) := by
  let logarithmic := blankLength (.reindex (levelExponentQuery F) (smallConstant 0))
  have size' : (logarithmic.output t).length = t.length.log2 := by
    change (levelExponentQuery F).eval t ((smallConstant 0).eval t 0) = _
    rw [smallConstant_eval _ _ _ (by decide),levelExponentQuery_eval F pos t size 0 (Nat.zero_le _)]
    rfl
  have active := iterate_cutoff F pos (logarithmic.output t) 0 (by rwa [size'])
  change let i := (chooseLevel F).eval (logarithmic.output t) 0; _
  dsimp only at active ⊢
  rw [size'] at active
  obtain ⟨fit,nonterminal,terminal⟩ := active
  refine ⟨fit,nonterminal,?_⟩
  rw [levelScale]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) terminal

/-- The scan returns the final active level, and every preceding level
therefore belongs to the active recursion path. -/
theorem terminalLevelQuery_active_prefix (F : ℕ) (pos : 0 < F) (t : Input)
    (size : 2 ≤ t.length) (root : cutoffExponent F ≤ t.length.log2) (j : ℕ)
    (early : j ≤ (terminalLevelQuery F).eval t 0) :
    cutoffExponent F ≤ levelExponent F t.length j := by
  have antitone : Antitone (levelExponent F t.length) := by
    apply antitone_nat_of_succ_le
    intro i
    rw [levelExponent,Function.iterate_succ_apply']
    exact (nextExponent_le F _ pos).trans (Nat.div_le_self ..)
  exact (terminalLevelQuery_eval F pos t size root).2.1.trans (antitone early)

end DepthReduction.Uniform.ShorCountTerminalLevel

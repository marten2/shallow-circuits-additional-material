module

public import DepthReduction.Efficient.ProbeSixMask

/-! # The outgoing Bell frame of the six-qubit right-side probes -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix

open Circuit NativeBank Pairing SiteCompiler ProbeProgram RightReadout Slots Bank
open Pairing.Preparation

noncomputable section

variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A)) (i : Fin rs.length)
    (m : Links.Masks (rs.get i))

local notation "N" => (2^arity rs i)
local notation "R" => (right cut ls (rs.get i))

omit [DecidableEq A] in
include m in
private theorem even_mask_size : ∃ n : ℕ, N = 2*n := by
  have mem := List.mem_toFinset.mp m.property
  have nonempty : m.val ≠ [] := by simpa using (List.mem_filter.mp mem).2
  obtain ⟨p,_⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨k,h⟩ := Nat.exists_eq_succ_of_ne_zero (show arity rs i ≠ 0 from Nat.ne_of_gt (Nat.zero_lt_of_lt p.isLt))
  exact ⟨2^k,by rw [h,pow_succ']⟩

private theorem default_product {n k : ℕ} (h : n = 2*k) (f : ℕ → ℂ) :
    (∏ p : Fin n, f p.val) = ((matching n false false).map fun e => f e.1 * f e.2).prod := by
  subst n
  let e := NativeBellMatching.siteMatching k false false
  rw [← e.prod_comp (fun p => f p.val), Fintype.prod_prod_type, ← NativeBellMatching.generated_pairs,
    List.map_map,←List.ofFn_eq_map,List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro p _
  simp [e,mul_comm]

def shiftedBit (v : Wire → Bool) (rail : Bool) (e : ℕ × ℕ) : Bool :=
  eval (Efficient.shifted (rs.get i) R m.val rail e.1 e.2) v

def readoutPhase (v : Wire → Bool) : ℂ := ((matching N false false).map fun e =>
  phase (xor (v ((R).bell m.val e.1) && maskError cut ls rs i m v false e.1)
    (maskError cut ls rs i m v true e.2 && shiftedBit cut ls rs i m v false e))).prod

def maskBra (v : Wire → Bool) (q : ZMod N) : ℂ :=
  matchingBra (matching N false false) (shiftedBit cut ls rs i m v false) (shiftedBit cut ls rs i m v true) q

/-- The six-port errors produce the actual optimized singlet exponent. -/
theorem mask_bra_eigen (v : Wire → Bool) (q : ZMod N) :
    maskBra cut ls rs i m v (Catalyst.B q) =
      phase (eval (Efficient.singlet (rs.get i) R m.val) v) * maskBra cut ls rs i m v q := by
  unfold maskBra
  rw [matchingBra_eigen _ Catalyst.B_involution _ (fun _ => endpoint_B)]
  congr 2
  simp [arity,Efficient.singlet,shiftedBit,quadratic,Junction.eval_sum,List.map_map,Function.comp_def,eval_mul,Bool.and_comm]

private theorem corrected_read (v : Wire → Bool) (q : ZMod N) :
    let w := fun p : Fin N => xor (hot q p) (maskError cut ls rs i m v false p.val)
    let z := ∏ p : Fin N, phase (hot q p && maskError cut ls rs i m v true p.val)
    SiteBellReadout.path N (m.val.length%2 == 1) false w (fun p => v ((R).bell m.val p)) * z =
      readoutPhase cut ls rs i m v * maskBra cut ls rs i m v q := by
  intro w z
  obtain ⟨k,hk⟩ := even_mask_size rs i m
  have hp (n k : ℕ) (h : n = 2*k) (x : Fin n → Bool) (out : ℕ → Bool) :
      SiteBellReadout.path n (m.val.length%2 == 1) false x out =
        ((matching n false false).map fun e =>
          Teleportation.bra (out e.2) (out e.1) (SiteBellReadout.atNat x e.1) (SiteBellReadout.atNat x e.2)).prod := by
    subst n
    exact SiteBellReadout.generated k _ _ _ _
  rw [hp N k hk]
  change _ * (∏ p : Fin N, phase (decide ((p.val : ZMod N) = q) && maskError cut ls rs i m v true p.val)) = _
  rw [default_product hk (fun p => phase (decide ((p : ZMod N) = q) && maskError cut ls rs i m v true p))]
  simp only [readoutPhase,maskBra,matchingBra,←List.prod_map_mul]
  apply congrArg List.prod
  apply List.map_congr_left
  intro e he
  have bounds : e.1 < N ∧ e.2 < N := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    have lt := List.mem_range.mp hp
    exact ⟨by change 2*p < N; omega,Nat.mod_lt _ (by positivity)⟩
  have bit (j : ℕ) (hj : j < N) : SiteBellReadout.atNat w j =
      xor (decide ((j : ZMod N) = q)) (maskError cut ls rs i m v false j) := by
    simp [SiteBellReadout.atNat,hj,w,hot]
  have mul_phase (a b x y : Bool) : phase (a && x) * phase (b && y) = phase (xor (x && a) (y && b)) := by
    cases a <;> cases b <;> cases x <;> cases y <;> norm_num [phase]
  rw [bit e.1 bounds.1,bit e.2 bounds.2,mul_phase,mul_comm (Teleportation.bra ..)]
  simpa only [shiftedBit,Efficient.shifted,maskError,eval_add,eval_lit,Bool.false_eq_true,ite_false,ite_true,Bool.xor_assoc]
    using BellMatching.shifted_bra (v ((R).bell m.val e.2)) (v ((R).bell m.val e.1))
      (maskError cut ls rs i m v false e.1) (maskError cut ls rs i m v false e.2)
      (maskError cut ls rs i m v true e.1) (maskError cut ls rs i m v true e.2)
      (decide ((e.1 : ZMod N) = q)) (decide ((e.2 : ZMod N) = q))

/-- Evaluate the physical default Bell measurement after the six-qubit
detector columns have all acted on the subset register. -/
def maskBranch (v : Wire → Bool) (q : ZMod N) : ℂ :=
  ∑ y : Fin N → Bool, SiteBellReadout.path N (m.val.length%2 == 1) false y (fun p => v ((R).bell m.val p)) *
    maskMatrix cut ls rs i m v q y

theorem mask_branch_exact (v : Wire → Bool) (q : ZMod N) :
    let r := reflect (m.val.length%2 == 1) (eval (GroupTerms cut ls rs i m) v) q
    maskBranch cut ls rs i m v q = (maskGain cut ls rs i m v * readoutPhase cut ls rs i m v) *
      maskBra cut ls rs i m v r := by
  classical
  intro r
  let x := hot r
  let w := fun p : Fin N => xor (x p) (maskError cut ls rs i m v false p.val)
  let z := ∏ p : Fin N, phase (x p && maskError cut ls rs i m v true p.val)
  have matrix (y : Fin N → Bool) : maskMatrix cut ls rs i m v q y = (maskGain cut ls rs i m v * z) * basis w y := by
    rw [mask_matrix_exact]
    simp only [wing,Finset.prod_mul_distrib,mul_assoc]
    congr 2
    change (∏ p, if y p = w p then (1:ℂ) else 0) = _
    simp [basis,Finset.prod_ite_zero,funext_iff]
  rw [maskBranch]
  simp only [matrix,basis,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have frame := corrected_read cut ls rs i m v r
  change SiteBellReadout.path N (m.val.length%2 == 1) false w (fun p => v ((R).bell m.val p)) * z = _ at frame
  rw [mul_left_comm _ (maskGain cut ls rs i m v) z,frame]
  ring

end

end DepthReduction.Efficient.ProbeSix

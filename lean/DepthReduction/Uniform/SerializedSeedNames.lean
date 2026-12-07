module

public import DepthReduction.Uniform.Logspace
public import DepthReduction.Manuscript.Relay.Chain

/-! # Numeric source, write and relay station names

Each time block has disjoint ranges for sources, writes and Bell
vertices. The old seed output uses odd names, which do not occur in
the manuscript relayed chain. A bounded arithmetic query reads the
exact manuscript cut from such a name.
-/

@[expose] public section

namespace DepthReduction.Uniform.SerializedSeedNames

open Seed

def coordCode {n : ℕ} (i : Coord n) : ℕ :=
  2*i.1.val + (match i.2 with | .X => 0 | .Z => 1)

def bellCode {n : ℕ} (i : Fin n) (r s rail : Bool) : ℕ :=
  8*i.val + 4*r.toNat + 2*s.toNat + rail.toNat

def stride (n : ℕ) : ℕ := 12*n+1

def wireName {n : ℕ} : Wire n → ℕ
  | .source j i => 2*(j*stride n + coordCode i)
  | .write j i => 2*(j*stride n + (2*n+coordCode i))
  | .bell j i r s rail => 2*(j*stride n + (4*n+bellCode i r s rail))
  | .output i => 2*coordCode i+1

theorem coordCode_lt {n : ℕ} (i : Coord n) : coordCode i < 2*n := by
  have h := i.1.isLt
  rcases i with ⟨q,a⟩
  cases a <;> simp [coordCode]; omega

theorem coordCode_injective {n : ℕ} : Function.Injective (coordCode (n := n)) := by
  rintro ⟨q,a⟩ ⟨r,b⟩ h
  cases a <;> cases b <;> simp only [coordCode] at h
  · exact congrArg (fun k : Fin n => (k,Axis.X)) (Fin.ext (by omega))
  · omega
  · omega
  · exact congrArg (fun k : Fin n => (k,Axis.Z)) (Fin.ext (by omega))

theorem bellCode_lt {n : ℕ} (q : Fin n) (r s rail : Bool) : bellCode q r s rail < 8*n := by
  have h := q.isLt
  cases r <;> cases s <;> cases rail <;> simp [bellCode] <;> omega

theorem bellCode_eq {n : ℕ} {q q' : Fin n} {r s rail r' s' rail' : Bool}
    (h : bellCode q r s rail = bellCode q' r' s' rail') :
    q = q' ∧ r = r' ∧ s = s' ∧ rail = rail' := by
  cases r <;> cases s <;> cases rail <;> cases r' <;> cases s' <;> cases rail' <;>
    simp only [bellCode, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one,
      Nat.add_zero] at h <;>
    first | (exact ⟨Fin.ext (by omega), rfl, rfl, rfl⟩) | omega

private theorem wireName_even_fields {n j field : ℕ} (h : field < stride n) :
    let name := 2*(j*stride n+field)
    name%2 = 0 ∧ (name/2)/stride n = j ∧ (name/2)%stride n = field := by
  have positive : 0 < stride n := by simp [stride]
  simp only [Nat.mul_mod_right, Nat.mul_div_cancel_left _ (show 0 < 2 by decide), true_and]
  rw [Nat.mul_comm j, Nat.add_comm, Nat.add_mul_div_left _ _ positive,
    Nat.div_eq_of_lt h, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  exact ⟨rfl,rfl⟩

private def numericFields (n name : ℕ) : ℕ × ℕ × ℕ :=
  let clock := (name/2)/stride n
  let field := (name/2)%stride n
  if name%2 = 1 then (3,0,name/2)
  else if field < 2*n then (0,clock,field)
  else if field < 4*n then (1,clock,field-2*n)
  else (2,clock,field-4*n)

private def wireFields {n : ℕ} : Wire n → ℕ × ℕ × ℕ
  | .source j i => (0,j,coordCode i)
  | .write j i => (1,j,coordCode i)
  | .bell j q r s rail => (2,j,bellCode q r s rail)
  | .output i => (3,0,coordCode i)

private theorem numericFields_wireName {n : ℕ} (w : Wire n) :
    numericFields n (wireName w) = wireFields w := by
  cases w with
  | source j i =>
    have b := coordCode_lt i
    obtain ⟨even, clock, entry⟩ := wireName_even_fields (n := n) (j := j)
      (field := coordCode i) (by simp [stride]; omega)
    simp only [numericFields, wireName, wireFields, even, clock, entry, b]
    rfl
  | write j i =>
    have b := coordCode_lt i
    obtain ⟨even, clock, entry⟩ := wireName_even_fields (n := n) (j := j)
      (field := 2*n+coordCode i) (by simp [stride]; omega)
    have h₂ : ¬ 2*n+coordCode i < 2*n := by omega
    have h₄ : 2*n+coordCode i < 4*n := by omega
    simp only [numericFields, wireName, wireFields, even, clock, entry, h₂, h₄]
    simp
  | bell j q r s rail =>
    have b := bellCode_lt q r s rail
    obtain ⟨even, clock, entry⟩ := wireName_even_fields (n := n) (j := j)
      (field := 4*n+bellCode q r s rail) (by simp [stride]; omega)
    have h₂ : ¬ 4*n+bellCode q r s rail < 2*n := by omega
    have h₄ : ¬ 4*n+bellCode q r s rail < 4*n := by omega
    simp only [numericFields, wireName, wireFields, even, clock, entry, h₂, h₄]
    simp
  | output i =>
    have odd : (2*coordCode i+1)%2 = 1 := by omega
    have half : (2*coordCode i+1)/2 = coordCode i := by omega
    simp [numericFields, wireName, wireFields, odd, half]

/-- Distinct symbolic names never alias before the terminal rank pass. -/
theorem wireName_injective {n : ℕ} : Function.Injective (wireName (n := n)) := by
  intro a b h
  have eq := congrArg (numericFields n) h
  rw [numericFields_wireName, numericFields_wireName] at eq
  cases a <;> cases b <;> simp [wireFields] at eq ⊢
  · exact ⟨eq.1, coordCode_injective eq.2⟩
  · exact ⟨eq.1, coordCode_injective eq.2⟩
  · rcases bellCode_eq eq.2 with ⟨rfl,rfl,rfl,rfl⟩
    simpa using eq.1
  · exact coordCode_injective eq

def numericCut (n boundary name : ℕ) : Bool :=
  decide (name%2 = 0) && decide (boundary = (name/2)/stride n + 1) &&
    decide (2*n ≤ (name/2)%stride n)

theorem numericCut_wireName {n : ℕ} (boundary : ℕ) (w : Wire n) :
    numericCut n boundary (wireName w) = Seed.cut boundary w := by
  cases w with
  | source j i =>
    have b := coordCode_lt i
    obtain ⟨even, _, field⟩ := wireName_even_fields (n := n) (j := j)
      (field := coordCode i) (by simp [stride]; omega)
    simp only [numericCut, wireName, Seed.cut, even, field]
    simp [Nat.not_le_of_lt b]
  | write j i =>
    have b := coordCode_lt i
    obtain ⟨even, clock, field⟩ := wireName_even_fields (n := n) (j := j)
      (field := 2*n+coordCode i) (by simp [stride]; omega)
    simp only [numericCut, wireName, Seed.cut, even, clock, field, Bool.beq_eq_decide_eq]
    simp
  | bell j q r s rail =>
    have b := bellCode_lt q r s rail
    obtain ⟨even, clock, field⟩ := wireName_even_fields (n := n) (j := j)
      (field := 4*n+bellCode q r s rail) (by simp [stride]; omega)
    have ge : 2*n ≤ 4*n+bellCode q r s rail := by omega
    simp only [numericCut, wireName, Seed.cut, even, clock, field, ge, Bool.beq_eq_decide_eq]
    simp
  | output i =>
    have odd : (2*coordCode i+1)%2 = 1 := by omega
    simp [numericCut, wireName, Seed.cut, odd]

private def constQ (k : ℕ) : Query := .counter ⟨0,k,.set 0 (.const k)⟩

private theorem constQ_eval (k : ℕ) (t : Input) (pos : ℕ) : (constQ k).eval t pos = k := by
  change k%(t.length+2)^(k+1) = k
  have lower : 2^(k+1) ≤ (t.length+2)^(k+1) := Nat.pow_le_pow_left (by omega) _
  have hk : k+1 < 2^(k+1) := Nat.lt_two_pow_self
  exact Nat.mod_eq_of_lt ((show k < k+1 by omega).trans (hk.trans_le lower))

/-- A pair of stage and local-index queries constructs an even
seed name without needing its owner term or a retained name table. -/
@[no_expose] def frameNameQuery (width stage field : Query) : Query :=
  .arithAt .mul (constQ 2)
    (.arithAt .add
      (.arithAt .mul stage (.arithAt .add (.arithAt .mul (constQ 12) width) (constQ 1))) field)

theorem frameNameQuery_eval (width stage field : Query) (t : Input) (pos : ℕ) :
    (frameNameQuery width stage field).eval t pos =
      2*(stage.eval t pos*stride (width.eval t pos)+field.eval t pos) := by
  simp only [frameNameQuery, Query.eval, Arith.eval, constQ_eval, stride]

/-- Local range for a source or write coordinate. -/
@[no_expose] def coordFieldQuery (width wire : Query) (axis : Axis) (write : Bool) : Query :=
  .arithAt .add (.arithAt .mul (constQ (if write then 2 else 0)) width)
    (.arithAt .add (.arithAt .mul (constQ 2) wire)
      (constQ (match axis with | .X => 0 | .Z => 1)))

theorem coordFieldQuery_eval (width wire : Query) (axis : Axis) (write : Bool)
    (t : Input) (pos : ℕ) :
    (coordFieldQuery width wire axis write).eval t pos =
      (if write then 2*width.eval t pos else 0) +
        (2*wire.eval t pos+(match axis with | .X => 0 | .Z => 1)) := by
  cases write <;> simp [coordFieldQuery,Query.eval,Arith.eval,constQ_eval]

/-- Local range for a Bell vertex, with fixed book-keeping bits. -/
@[no_expose] def bellFieldQuery (width wire : Query) (r s rail : Bool) : Query :=
  .arithAt .add (.arithAt .mul (constQ 4) width)
    (.arithAt .add (.arithAt .mul (constQ 8) wire)
      (constQ (4*r.toNat+2*s.toNat+rail.toNat)))

theorem bellFieldQuery_eval (width wire : Query) (r s rail : Bool) (t : Input) (pos : ℕ) :
    (bellFieldQuery width wire r s rail).eval t pos =
      4*width.eval t pos+(8*wire.eval t pos+4*r.toNat+2*s.toNat+rail.toNat) := by
  simp [bellFieldQuery,Query.eval,Arith.eval,constQ_eval,Nat.add_assoc]

private def notLess (a b : Query) : Query := .arithAt .sub (constQ 1) (.arithAt .less a b)

private def equal (a b : Query) : Query := .arithAt .mul (notLess a b) (notLess b a)

private theorem notLess_eval (a b : Query) (t : Input) (pos : ℕ) :
    (notLess a b).eval t pos = (decide (b.eval t pos ≤ a.eval t pos)).toNat := by
  by_cases h : a.eval t pos < b.eval t pos
  · simp [notLess, Query.eval, constQ_eval, Arith.eval, h, Nat.not_le_of_lt h]
  · simp [notLess, Query.eval, constQ_eval, Arith.eval, h, Nat.le_of_not_gt h]

private theorem equal_eval (a b : Query) (t : Input) (pos : ℕ) :
    (equal a b).eval t pos = (decide (a.eval t pos = b.eval t pos)).toNat := by
  simp only [equal, Query.eval, Arith.eval, notLess_eval]
  rcases lt_trichotomy (a.eval t pos) (b.eval t pos) with h | h | h
  · simp [h.ne, h.le, Nat.not_le_of_lt h]
  · simp [h]
  · simp [h.ne.symm, h.le, Nat.not_le_of_lt h]

private theorem toNat_and (a b : Bool) : a.toNat*b.toNat = (a && b).toNat := by
  cases a <;> cases b <;> decide

/-- The inputs to this fixed composition are bounded queries for the
source width, boundary number and numeric name. -/
@[no_expose] def seedCutQuery (width boundary name : Query) : Query :=
  let base := .arithAt .add (.arithAt .mul (constQ 12) width) (constQ 1)
  let half := .arithAt .div name (constQ 2)
  let clock := .arithAt .div half base
  let entry := .arithAt .mod half base
  .arithAt .mul
    (.arithAt .mul (equal (.arithAt .mod name (constQ 2)) (constQ 0))
      (equal boundary (.arithAt .add clock (constQ 1))))
    (notLess entry (.arithAt .mul (constQ 2) width))

theorem seedCutQuery_eval (input : Input) (pos : ℕ) (width boundary name : Query) :
    (seedCutQuery width boundary name).eval input pos =
      (numericCut (width.eval input pos) (boundary.eval input pos) (name.eval input pos)).toNat := by
  simp only [seedCutQuery, Query.eval, equal_eval, notLess_eval, constQ_eval, Arith.eval,
    numericCut, stride, toNat_and]
  rfl

/-- The relayed chain has no cut after its last real block. -/
@[no_expose] def relayCutQuery (width depth boundary name : Query) : Query :=
  .arithAt .mul (seedCutQuery width boundary name)
    (notLess (.arithAt .add depth (constQ 1)) boundary)

theorem relayCutQuery_wireName {n : ℕ} (S : Manuscript.Source n) (b : ℕ) (w : Wire n)
    (input : Input) (pos : ℕ) (width depth boundary name : Query)
    (hwidth : width.eval input pos = n) (hdepth : depth.eval input pos = S.tDepth)
    (hboundary : boundary.eval input pos = b) (hname : name.eval input pos = wireName w) :
    (relayCutQuery width depth boundary name).eval input pos = (Manuscript.relayCut S b w).toNat := by
  have cut := seedCutQuery_eval input pos width boundary name
  rw [hwidth, hboundary, hname, numericCut_wireName] at cut
  simp only [relayCutQuery, Query.eval, cut, notLess, constQ_eval, Arith.eval,
    hdepth, hboundary, Manuscript.relayCut]
  by_cases h : b ≤ S.tDepth+1
  · simp [h, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_ge h]

end DepthReduction.Uniform.SerializedSeedNames

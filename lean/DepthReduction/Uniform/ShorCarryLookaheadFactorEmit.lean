module

public import DepthReduction.Uniform.ShorCarryLookaheadRows
public import DepthReduction.Uniform.ShorFrameSerial

/-! # Emit all carry-lookahead literal copies as one native fanout clock -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCarryLookahead

open Circuit CircuitCode ShorUniform
open ShorFrameSerial TerminalSeedSerialize TerminalSource

set_option backward.isDefEq.respectTransparency false

abbrev factorWidth (n : ℕ) := n*n*(n+1)
abbrev inputWidth (n : ℕ) := n+n+2

def factorChart (n : ℕ) : Terms n × Fin (n+1) ≃ Fin (factorWidth n) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

def factorAddress (n : ℕ) : Factor n → ℕ
  | .inl (.inl j) => j.val
  | .inl (.inr j) => n+j.val
  | .inr b => n+n+b.toNat

theorem factorAddress_lt (n : ℕ) (u : Factor n) : factorAddress n u < inputWidth n := by
  rcases u with (i|i)|b
  · have := i.isLt
    simp only [factorAddress,inputWidth]
    omega
  · have := i.isLt
    simp only [factorAddress,inputWidth]
    omega
  · have := Bool.toNat_le b
    simp only [factorAddress,inputWidth]
    omega

/-- The factor origin includes the numerical zero and one pad ports, even
for inactive term slots. -/
def factorOrigin (n : ℕ) (j : Fin (factorWidth n)) : Option (Fin (inputWidth n)) :=
  let p := (factorChart n).symm j
  let u := factor n p.1 p.2
  some ⟨factorAddress n u,factorAddress_lt n u⟩

private def N := smallQuery
private def len : Query := .counter ⟨0,0,.set 0 .length⟩
private def add := Query.arithAt .add
private def mul := Query.arithAt .mul
private def div := Query.arithAt .div
private def mod := Query.arithAt .mod

private theorem len_eval (t : Input) (i : ℕ) : len.eval t i = t.length := by
  change t.length%(t.length+2)^1 = _
  rw [pow_one,Nat.mod_eq_of_lt (by omega)]

private def inputSize := add (add len len) (N 2)
private def factorSize := mul (mul len len) (add len (N 1))
private def pos := positionQuery 4
private def pair := div pos (add len (N 1))
private def candidate := div pair len
private def target := mod pair len
private def slot := mod pos (add len (N 1))
private def zeroPad := add (add len len) (N 1)
private def onePad := add (add len len) (N 2)

private def choose (a b yes no : Query) : Query := chooseQuery (lessQuery a b) yes no

private theorem choose_eval (a b yes no : Query) (t : Input) (i : ℕ) :
    (choose a b yes no).eval t i =
      if a.eval t i < b.eval t i then yes.eval t i else no.eval t i := by
  have bit : (lessQuery a b).eval t i ≤ 1 := by rw [lessQuery_eval]; exact Bool.toNat_le _
  rw [choose,chooseQuery_eval _ _ _ _ _ bit,lessQuery_eval]
  split <;> simp_all

private def factorField : Query :=
  choose candidate target
    (choose slot (N 1) (add candidate (N 1))
      (choose (add candidate slot) target (add (add len (add candidate slot)) (N 1)) onePad))
    (choose slot (N 1) zeroPad onePad)

private theorem pair_digits (B s g : ℕ) (h : g<B) : (s*B+g)/B = s ∧ (s*B+g)%B = g := by
  have pos' : 0<B := by omega
  rw [Nat.mul_comm s B,Nat.mul_add_div pos',Nat.div_eq_of_lt h,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt h]
  exact ⟨rfl,rfl⟩

private theorem factorChart_value (n : ℕ) (z : Terms n) (k : Fin (n+1)) :
    (factorChart n (z,k)).val = (z.1.val*n+z.2.val)*(n+1)+k.val := by
  change k.val+(n+1)*(z.2.val+n*z.1.val) = _
  ring

private theorem factorField_eval (t : Input) (j : Fin (factorWidth t.length)) :
    factorField.eval t j.val = (factorOrigin t.length j).elim 0 (fun x => x.val+1) := by
  let n := t.length
  obtain ⟨⟨z,k⟩,rfl⟩ := (factorChart n).surjective j
  let j := (factorChart n (z,k)).val
  have size : factorWidth n ≤ (n+2)^4 := by
    have a : n*n*(n+1) ≤ (n+2)*(n+2)*(n+2) := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    exact a.trans ((show (n+2)*(n+2)*(n+2)=(n+2)^3 by ring).trans_le (Nat.pow_le_pow_right (by omega) (by decide)))
  have pe : pos.eval t j = j := positionQuery_eval 4 t j ((factorChart n (z,k)).isLt.trans_le size)
  have x : j = (z.1.val*n+z.2.val)*(n+1)+k.val := factorChart_value n z k
  obtain ⟨q,r⟩ := pair_digits (n+1) (z.1.val*n+z.2.val) k.val k.isLt
  have pair_eq : pair.eval t j = z.1.val*n+z.2.val := by
    change pos.eval t j/(len.eval t j+(N 1).eval t j) = _
    rw [pe,len_eval,show (N 1).eval t j = 1 from smallQuery_eval 1 _ _]
    change j/(n+1) = _
    rw [x,q]
  have slot_eq : slot.eval t j = k.val := by
    change pos.eval t j%(len.eval t j+(N 1).eval t j) = _
    rw [pe,len_eval,show (N 1).eval t j = 1 from smallQuery_eval 1 _ _]
    change j%(n+1) = _
    rw [x,r]
  obtain ⟨cand,col⟩ := pair_digits n z.1.val z.2.val z.2.isLt
  have cand_eq : candidate.eval t j = z.1.val := by simp [candidate,div,Query.eval,Arith.eval,len_eval,n,pair_eq,cand]
  have target_eq : target.eval t j = z.2.val := by simp [target,mod,Query.eval,Arith.eval,len_eval,n,pair_eq,col]
  have part (a b : Query) : (add a b).eval t j = a.eval t j + b.eval t j := rfl
  change factorField.eval t j = _
  rw [factorField,choose_eval,cand_eq,target_eq,factorOrigin,Equiv.symm_apply_apply,Option.elim_some]
  by_cases live : z.1.val < z.2.val
  · rw [ite_eq_left live,factor,ite_eq_left live,choose_eval,slot_eq,show (N 1).eval t j=1 from smallQuery_eval 1 _ _]
    by_cases zero : k.val=0
    · have h : k.val < 1 := by omega
      simp [zero,add,Query.eval,Arith.eval,cand_eq,N,factorAddress]
    · have h : ¬ k.val < 1 := by omega
      rw [ite_eq_right h,ite_eq_right zero,choose_eval,part,cand_eq,slot_eq,target_eq]
      by_cases last : z.1.val+k.val < z.2.val
      · rw [dite_eq_left last,ite_eq_left last]
        simp [factorAddress,add,N,Query.eval,Arith.eval,len_eval,n,cand_eq,slot_eq]
      · rw [dite_eq_right last,ite_eq_right last]
        simp [onePad,factorAddress,add,N,Query.eval,Arith.eval,len_eval]
  · rw [ite_eq_right live,factor,ite_eq_right live,choose_eval,slot_eq,show (N 1).eval t j=1 from smallQuery_eval 1 _ _]
    by_cases h : k.val=0
    · have lt : k.val < 1 := by omega
      simp [h,zeroPad,factorAddress,add,N,Query.eval,Arith.eval,len_eval,n]
    · have lt : ¬ k.val < 1 := by omega
      simp [lt,h,onePad,factorAddress,add,N,Query.eval,Arith.eval,len_eval,n]

/-- The input payload is unused. Its length determines the complete
fanout schedule and workspace layout. -/
@[no_expose] def emitFactors : Transducer := emitScatter inputSize factorSize factorField

def factorProgram (n : ℕ) : Program (Fin (inputWidth n+factorWidth n)) :=
  [(generatedLayer (factorOrigin n)).rename finSumFinEquiv.toEmbedding]

theorem emitFactors_output (t : Input) :
    emitFactors.output t = Input.ofList (encode (factorProgram t.length)).bits := by
  refine emitScatter_output _ _ _ _ _ ?_ ?_ (factorField_eval t)
  · simp [inputSize,add,N,Query.eval,Arith.eval,len_eval]
  · simp [factorSize,add,mul,N,Query.eval,Arith.eval,len_eval]

theorem emitFactors_read (t : Input) :
    read (emitFactors.output t).toList = some ⟨inputWidth t.length+factorWidth t.length,factorProgram t.length⟩ := by
  rw [emitFactors_output,Input.toList_ofList,read_encode_bits]

theorem emitFactors_workspace : ∃ C, ∀ n, emitFactors.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitFactors.workspaceBits_le⟩

end DepthReduction.Uniform.ShorCarryLookahead

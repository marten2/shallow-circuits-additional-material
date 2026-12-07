module

public import DepthReduction.Exact.DyadicCatalysis
public import DepthReduction.Exact.PlacedReversibleRows
public import Init.Data.BitVec.Bitblast

/-! # Exact two-word XOR addition with a fixed carry register -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCleanAdder

open Circuit NativeBank

abbrev Data (n : ℕ) := (Fin n ⊕ Fin n) ⊕ Fin n
abbrev Work (n : ℕ) := Fin (n+1)
abbrev Wires (n : ℕ) := Data n ⊕ Work n

def numbered (n : ℕ) : Wires n ≃ Fin (n+n+n+(n+1)) :=
  (Equiv.sumCongr
    ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv)
    (Equiv.refl _)).trans finSumFinEquiv

def left {n : ℕ} (j : Fin n) : Wires n := .inl (.inl (.inl j))
def right {n : ℕ} (j : Fin n) : Wires n := .inl (.inl (.inr j))
def out {n : ℕ} (j : Fin n) : Wires n := .inl (.inr j)
def carry {n : ℕ} (j : Fin (n+1)) : Wires n := .inr j

def carryLo {n : ℕ} (j : Fin n) := carry j.castSucc
def carryHi {n : ℕ} (j : Fin n) := carry j.succ

def carrySite {n : ℕ} (j : Fin n) : Program (Wires n) :=
  let a := left j
  let b := right j
  let c := carryLo j
  let d := carryHi j
  have cd : c ≠ d := by
    intro eq
    have q := congrArg Fin.val (Sum.inr.inj eq)
    change j.val = j.val+1 at q
    omega
  toffoliLayers a b d (by simp [a,b,left,right]) (by simp [a,d,left,carryHi,carry]) (by simp [b,d,right,carryHi,carry]) ++
    toffoliLayers a c d (by simp [a,c,left,carryLo,carry]) (by simp [a,d,left,carryHi,carry]) cd ++
    toffoliLayers b c d (by simp [b,c,right,carryLo,carry]) (by simp [b,d,right,carryHi,carry]) cd

def copySite {n : ℕ} (j : Fin n) : Program (Wires n) :=
  serial [.cnot (left j) (out j) (by simp [left,out]),
    .cnot (right j) (out j) (by simp [right,out]),
    .cnot (carryLo j) (out j) (by simp [carryLo,carry,out])]

def computeCarry (n : ℕ) : (m : ℕ) → m ≤ n → Program (Wires n)
  | 0, _ => []
  | m+1, h => computeCarry n m (by omega) ++ carrySite ⟨m,by omega⟩

def clearCarry (n : ℕ) : (m : ℕ) → m ≤ n → Program (Wires n)
  | 0, _ => []
  | m+1, h => carrySite ⟨m,by omega⟩ ++ clearCarry n m (by omega)

def writeSum (n : ℕ) : (m : ℕ) → m ≤ n → Program (Wires n)
  | 0, _ => []
  | m+1, h => writeSum n m (by omega) ++ copySite ⟨m,by omega⟩

/-- Fixed native carry preparation, XOR sum, and carry erasure. -/
def program (n : ℕ) : Program (Wires n) :=
  computeCarry n n le_rfl ++ writeSum n n le_rfl ++ clearCarry n n le_rfl

theorem carrySite_depth {n : ℕ} (j : Fin n) : depth (carrySite j) = 30 := by
  simp only [carrySite,depth,List.length_append]
  rfl

theorem copySite_depth {n : ℕ} (j : Fin n) : depth (copySite j) = 3 := rfl

private theorem depth_append {W : Type*} [DecidableEq W] (p q : Program W) :
    depth (p ++ q) = depth p + depth q :=
  List.length_append

theorem computeCarry_depth (n m : ℕ) (h : m ≤ n) : depth (computeCarry n m h) = 30*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [computeCarry,depth_append,ih,carrySite_depth]
    omega

theorem clearCarry_depth (n m : ℕ) (h : m ≤ n) : depth (clearCarry n m h) = 30*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [clearCarry,depth_append,ih,carrySite_depth]
    omega

theorem writeSum_depth (n m : ℕ) (h : m ≤ n) : depth (writeSum n m h) = 3*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [writeSum,depth_append,ih,copySite_depth]
    omega

theorem program_depth (n : ℕ) : depth (program n) = 63*n := by
  unfold program
  rw [depth_append,depth_append,computeCarry_depth,writeSum_depth,clearCarry_depth]
  omega

def majority (a b c : Bool) : Bool := xor (a && b) (xor (a && c) (b && c))

def carryMove {n : ℕ} (i : Fin n) (x : Wires n → Bool) : Wires n → Bool :=
  Function.update x (carryHi i) (xor (x (carryHi i)) (majority (x (left i)) (x (right i)) (x (carryLo i))))

def copyMove {n : ℕ} (i : Fin n) (x : Wires n → Bool) : Wires n → Bool :=
  Function.update x (out i) (xor (x (out i)) (xor (x (left i)) (xor (x (right i)) (x (carryLo i)))))

theorem carrySite_basis {n : ℕ} (j : Fin n) (x : Wires n → Bool) :
    run (carrySite j) (basis x) = basis (carryMove j x) := by
  have cd : carryLo j ≠ carryHi j := by
    intro eq
    have q := congrArg Fin.val (Sum.inr.inj eq)
    change j.val = j.val+1 at q
    omega
  have ad : left j ≠ carryHi j := by simp [left,carryHi,carry]
  have bd : right j ≠ carryHi j := by simp [right,carryHi,carry]
  simp only [carrySite,run_append,toffoliLayers_basis,Function.update_of_ne ad,Function.update_of_ne bd,
    Function.update_of_ne cd,Function.update_self,Function.update_idem,carryMove,majority,Bool.xor_assoc]

private theorem cnot_basis {W : Type*} [DecidableEq W] (c t : W) (ne : c ≠ t) (x : W → Bool) :
    run (serial [.cnot c t ne]) (basis x) = basis (Function.update x t (xor (x t) (x c))) := by
  classical
  have act (y : W → Bool) : cnotWord c t y = Function.update y t (xor (y t) (y c)) := by
    funext j
    by_cases h : j = t
    · subst j; rw [cnotWord_at,Function.update_self]
    · rw [cnotWord_off h,Function.update_of_ne h]
  have inv (y : W → Bool) : cnotWord c t (cnotWord c t y) = y := by
    rw [act,act]
    simp [Function.update_of_ne ne]
  funext y
  rw [run_serial,sweep_cons,sweep_nil]
  change basis x (cnotWord c t y) = _
  rw [← act x]
  have eq : cnotWord c t y = x ↔ y = cnotWord c t x :=
    ⟨fun h => by rw [← h,inv],fun h => by rw [h,inv]⟩
  simp [basis,eq]

theorem copySite_basis {n : ℕ} (j : Fin n) (x : Wires n → Bool) :
    run (copySite j) (basis x) = basis (copyMove j x) := by
  have ad : left j ≠ out j := by simp [left,out]
  have bd : right j ≠ out j := by simp [right,out]
  have cd : carryLo j ≠ out j := by simp [carryLo,carry,out]
  have e : copySite j = serial [.cnot (left j) (out j) ad] ++
    serial [.cnot (right j) (out j) bd] ++ serial [.cnot (carryLo j) (out j) cd] := rfl
  simp only [e,run_append,cnot_basis,Function.update_self,
    Function.update_of_ne bd,Function.update_of_ne cd,Function.update_idem,copyMove,Bool.xor_assoc]

private theorem carryMove_twice {n : ℕ} (j : Fin n) (x : Wires n → Bool) :
    carryMove j (carryMove j x) = x := by
  have cd : carryLo j ≠ carryHi j := by
    intro eq
    have q := congrArg Fin.val (Sum.inr.inj eq)
    change j.val = j.val+1 at q
    omega
  have ad : left j ≠ carryHi j := by simp [left,carryHi,carry]
  have bd : right j ≠ carryHi j := by simp [right,carryHi,carry]
  simp [carryMove,Function.update_of_ne ad,Function.update_of_ne bd,Function.update_of_ne cd]

def basisWord {n : ℕ} (a b : BitVec n) (result : Fin n → Bool)
    (c : Fin (n+1) → Bool) : Wires n → Bool :=
  Sum.elim (Sum.elim (Sum.elim (fun i : Fin n => a.getLsbD i.val) (fun i : Fin n => b.getLsbD i.val))
    result) c

def partialCarry {n : ℕ} (a b : BitVec n) (m : ℕ) (j : Fin (n+1)) : Bool :=
  if j.val ≤ m then BitVec.carry j.val a b false else false

def partialSum {n : ℕ} (a b : BitVec n) (target : Fin n → Bool) (m : ℕ) (j : Fin n) :
    Bool := if j.val < m then xor (target j) ((a+b).getLsbD j.val) else target j

private theorem nextCarry {n : ℕ} (a b : BitVec n) (target : Fin n → Bool) (j : Fin n) :
    carryMove j (basisWord a b target (partialCarry a b j.val)) =
      basisWord a b target (partialCarry a b (j.val+1)) := by
  funext i
  rcases i with ((i|i)|i)|i
  all_goals try rfl
  change Function.update (basisWord a b target (partialCarry a b j.val)) (carryHi j)
      (xor (partialCarry a b j.val j.succ)
        (majority (a.getLsbD j.val) (b.getLsbD j.val) (partialCarry a b j.val j.castSucc))) (.inr i) =
      partialCarry a b (j.val+1) i
  by_cases e : i = j.succ
  · subst i
    change Function.update _ (carryHi j) _ (carryHi j) = _
    rw [Function.update_self]
    simp only [partialCarry,Fin.val_castSucc,Fin.val_succ, Nat.le_refl, ite_true, Nat.not_succ_le_self,
      ite_false, Bool.false_xor, BitVec.carry_succ, majority]
    cases a.getLsbD j.val <;> cases b.getLsbD j.val <;> cases BitVec.carry j.val a b false <;> decide
  · rw [Function.update_of_ne (by intro h; exact e (Sum.inr.inj h))]
    change partialCarry a b j.val i = _
    have ne : i.val ≠ j.val+1 := fun q => e (Fin.ext q)
    have iff : i.val ≤ j.val ↔ i.val ≤ j.val+1 := by omega
    simp [partialCarry,iff]

theorem computeCarry_basis {n : ℕ} (m : ℕ) (h : m ≤ n) (a b : BitVec n) (target : Fin n → Bool) :
    run (computeCarry n m h) (basis (basisWord a b target (fun _ => false))) =
      basis (basisWord a b target (partialCarry a b m)) := by
  induction m with
  | zero =>
    rw [computeCarry,run_nil]
    congr 1
    funext j
    rcases j with j|j
    · rfl
    · change false = partialCarry a b 0 j
      simp only [partialCarry,Nat.le_zero]
      split
      · rename_i h; rw [h,BitVec.carry_zero]
      · rfl
  | succ m ih =>
    rw [computeCarry,run_append,ih,carrySite_basis,nextCarry]

theorem clearCarry_basis {n : ℕ} (m : ℕ) (h : m ≤ n) (a b : BitVec n) (target : Fin n → Bool) :
    run (clearCarry n m h) (basis (basisWord a b target (partialCarry a b m))) =
      basis (basisWord a b target (fun _ => false)) := by
  induction m with
  | zero => simpa [clearCarry,computeCarry,run_nil] using (computeCarry_basis 0 h a b target).symm
  | succ m ih =>
    rw [clearCarry,run_append,carrySite_basis,← nextCarry a b target ⟨m,by omega⟩,carryMove_twice,ih]

private theorem nextSum {n : ℕ} (a b : BitVec n) (target : Fin n → Bool) (j : Fin n) :
    copyMove j (basisWord a b (partialSum a b target j.val) (partialCarry a b n)) =
      basisWord a b (partialSum a b target (j.val+1)) (partialCarry a b n) := by
  funext i
  rcases i with ((i|i)|i)|i
  all_goals try rfl
  change Function.update (basisWord a b (partialSum a b target j.val) (partialCarry a b n)) (out j)
      (xor (partialSum a b target j.val j)
        (xor (a.getLsbD j.val) (xor (b.getLsbD j.val) (partialCarry a b n j.castSucc)))) (.inl (.inr i)) =
      partialSum a b target (j.val+1) i
  by_cases e : i = j
  · subst i
    change Function.update _ (out j) _ (out j) = _
    rw [Function.update_self]
    have eq := BitVec.getLsbD_add j.isLt a b
    have keep : j.val ≤ n := Nat.le_of_lt j.isLt
    simp only [partialSum,partialCarry,Fin.val_castSucc,keep,ite_true,Nat.lt_irrefl,ite_false,
      Nat.lt_succ_self]
    rw [eq]
  · rw [Function.update_of_ne (by intro h; exact e (Sum.inr.inj (Sum.inl.inj h)))]
    change partialSum a b target j.val i = _
    have ne : i.val ≠ j.val := fun q => e (Fin.ext q)
    have iff : i.val < j.val ↔ i.val < j.val+1 := by omega
    simp [partialSum,iff]

theorem writeSum_basis {n : ℕ} (m : ℕ) (h : m ≤ n) (a b : BitVec n) (target : Fin n → Bool) :
    run (writeSum n m h) (basis (basisWord a b target (partialCarry a b n))) =
      basis (basisWord a b (partialSum a b target m) (partialCarry a b n)) := by
  induction m with
  | zero =>
    rw [writeSum,run_nil]
    have same : partialSum a b target 0 = target := by
      funext j
      exact ite_eq_right (Nat.not_lt_zero _)
    rw [same]
  | succ m ih =>
    rw [writeSum,run_append,ih,copySite_basis,nextSum]

theorem program_basis {n : ℕ} (a b : BitVec n) (target : Fin n → Bool) :
    run (program n) (basis (basisWord a b target (fun _ => false))) =
      basis (basisWord a b (fun j => xor (target j) ((a+b).getLsbD j.val)) (fun _ => false)) := by
  rw [program,run_append,run_append,computeCarry_basis,writeSum_basis,clearCarry_basis]
  congr 2
  funext j
  exact ite_eq_left j.isLt

open Exact.PlacedReversibleRows Exact.DyadicCatalysis

/-- Two input words are preserved. Their unsigned sum modulo `2^n`
is XORed into the third word. -/
noncomputable def addMove {n : ℕ} (x : Data n → Bool) : Data n → Bool :=
  let a := wordValue (fun j => x (.inl (.inl j)))
  let b := wordValue (fun j => x (.inl (.inr j)))
  Sum.elim (x ∘ Sum.inl) (fun j => xor (x (.inr j)) ((a+b).getLsbD j.val))

theorem addMove_involutive (n : ℕ) : Function.Involutive (addMove (n := n)) := by
  intro x
  funext j
  rcases j with i|i
  · rfl
  · let bit := ((wordValue (fun j => x (.inl (.inl j)))) +
        (wordValue (fun j => x (.inl (.inr j))))).getLsbD i.val
    change xor (xor (x (.inr i)) bit) bit = x (.inr i)
    rw [Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem program_clean_basis {n : ℕ} (x : Data n → Bool) :
    run (program n) (cleanInput (A := Work n) (basis x)) = cleanInput (basis (addMove x)) := by
  let a : BitVec n := wordValue (fun j => x (.inl (.inl j)))
  let b : BitVec n := wordValue (fun j => x (.inl (.inr j)))
  let t (j : Fin n) := x (.inr j)
  have ba (j : Fin n) : a.getLsbD j.val = x (.inl (.inl j)) :=
    congrFun ((wordEquiv n).apply_symm_apply _) j
  have bb (j : Fin n) : b.getLsbD j.val = x (.inl (.inr j)) :=
    congrFun ((wordEquiv n).apply_symm_apply _) j
  have pack : zeroExtend (A := Work n) x = basisWord a b t (fun _ => false) := by
    funext j
    rcases j with ((i|i)|i)|i
    · exact (ba i).symm
    · exact (bb i).symm
    · rfl
    · rfl
  have outPack : zeroExtend (A := Work n) (addMove x) =
      basisWord a b (fun j => xor (t j) ((a+b).getLsbD j.val)) (fun _ => false) := by
    funext j
    rcases j with ((i|i)|i)|i
    · exact (ba i).symm
    · exact (bb i).symm
    · rfl
    · rfl
  rw [clean_basis,pack,program_basis,clean_basis,outPack]

theorem program_clean {n : ℕ} (ψ : Ket (Data n)) :
    run (program n) (cleanInput (A := Work n) ψ) = cleanInput (ψ ∘ addMove) :=
  of_basis (program n) (addMove_involutive n).toPerm program_clean_basis ψ

end DepthReduction.Uniform.ShorCleanAdder

module

public import DepthReduction.Uniform.ShorPowerBoundary
public import DepthReduction.Uniform.SerializedScan

/-! # Read-only factor rows for the Shor residue bank

The tape begins with its row count and row width in unary. The
rectangular factor bits follow in little-endian row order. The residue
query indexes one row and reads it without keeping a full factor.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorPowerTape

open CircuitCode SerializedScan
open DepthReduction.Exact.DyadicCatalysis
open DepthReduction.Exact.ShorModExp

/-- The trailer can carry the modulus description or additional
tables. Row queries need only the header and the factor matrix. -/
def factorTape {r n : ℕ} (bits : Fin r × Fin n → Bool) (trailer : List Bool) : Input :=
  Input.ofList (putNat r ++ putNat n ++ List.ofFn (bits ∘ finProdFinEquiv.symm) ++ trailer)

theorem factorTape_length {r n : ℕ} (bits : Fin r × Fin n → Bool) (trailer : List Bool) :
    (factorTape bits trailer).length = r+n+2+r*n+trailer.length := by
  simp [factorTape,Input.ofList,putNat]
  omega

theorem factorTape_read {r n : ℕ} (bits : Fin r × Fin n → Bool) (trailer : List Bool)
    (row : Fin r) (j : Fin n) :
    (factorTape bits trailer).read (r+n+2+n*row.val+j.val) = bits (row,j) := by
  let k : Fin (r*n) := finProdFinEquiv (row,j)
  let head := putNat r ++ putNat n
  let rows := List.ofFn (bits ∘ (finProdFinEquiv : (Fin r × Fin n) ≃ Fin (r*n)).symm)
  have hhead : head.length = r+n+2 := by simp [head,putNat]; omega
  have hk : k.val = n*row.val+j.val := by
    change j.val+n*row.val = _
    omega
  rw [Nat.add_assoc,← hk,← hhead]
  have inside : k.val < rows.length := by simp [rows]
  have inside' : k.val < (rows ++ trailer).length := by
    simp only [List.length_append]; omega
  have avail : head.length+k.val < (head ++ (rows ++ trailer)).length := by
    simp only [List.length_append] at *
    omega
  change (Input.ofList (head ++ rows ++ trailer)).read _ = _
  rw [List.append_assoc, Input.read, dite_eq_left (show head.length+k.val <
    (Input.ofList (head ++ (rows ++ trailer))).length from avail)]
  change (head ++ (rows ++ trailer))[head.length+k.val]'avail = _
  rw [List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  rw [List.getElem_append_left inside]
  simp only [rows,List.getElem_ofFn,Function.comp_apply]
  exact congrArg bits (finProdFinEquiv.symm_apply_apply (row,j))

/-- Position packs the factor row and the requested small modulus. -/
def residuePosition (t : Input) (row q : ℕ) : ℕ := row*(t.length+1)+q

def rowStep : Code 8 :=
  .seq (.set 5 (.arith .mod
      (.arith .add (.reg 5) (.arith .mul (.reg 6) (.bit (.reg 0)))) (.reg 3)))
    (.seq (.set 6 (.arith .mod (.arith .mul (.const 2) (.reg 6)) (.reg 3))) (bump 0))

def rowResidue : Query :=
  .counter ⟨7,2,.seq (unary 0 1) (.seq (unary 0 2)
    (.seq (.set 3 slotIndex) (.seq (.set 4 clockIndex)
      (.seq (.set 0 (.arith .add (.reg 0) (.arith .mul (.reg 4) (.reg 2))))
        (.seq (.set 6 (.arith .mod (.const 1) (.reg 3)))
          (.seq (.repeat (.reg 2) rowStep) (.set 0 (.reg 5))))))))⟩

private theorem rowStep_correct {cap : ℕ} (t : Input) (pos q a : ℕ)
    (qpos : 0 < q) (hcap : 2*q+2 < cap) (s : Fin 8 → Fin cap)
    (cursor : (s 0).val = a) (smallA : a+1 < cap) (hq : (s 3).val = q)
    (sum : (s 5).val < q) (weight : (s 6).val < q) :
    let u := rowStep.run (by omega : 0 < cap) t pos s
    (u 0).val = a+1 ∧ (u 3).val = q ∧
      (u 5).val = ((s 5).val+(s 6).val*(t.read a).toNat)%q ∧
      (u 6).val = (2*(s 6).val)%q := by
  have bit : (t.read a).toNat ≤ 1 := by cases t.read a <;> decide
  have mult : (s 6).val*(t.read a).toNat ≤ (s 6).val := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (s 6).val bit
  have hs : (s 5).val + (s 6).val*(t.read a).toNat < cap := by omega
  have hw : 2*(s 6).val < cap := by omega
  have hsmall : 2 < cap := by omega
  have h1 : 1 < cap := by omega
  have hb : (t.read a).toNat < cap := by omega
  have rem (u : ℕ) : u % q < cap := (Nat.mod_lt _ qpos).trans (by omega)
  simp [rowStep,bump,Code.run,Expr.eval,Arith.eval,cursor,hq, Nat.mod_eq_of_lt, hb,
    show (s 6).val*(t.read a).toNat < cap by omega,hs,hw,hsmall,h1,rem,smallA]

private def rowPrefix (t : Input) (a k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, 2^j*(t.read (a+j)).toNat

private theorem scan_correct {cap : ℕ} (t : Input) (pos q a n : ℕ) (qpos : 0 < q)
    (hcap : 2*q+2 < cap) (limit : a+n < cap) (s : Fin 8 → Fin cap)
    (init : (s 0).val = a) (hq : (s 3).val = q)
    (acc : (s 5).val = 0) (pow : (s 6).val = 1%q) :
    ((rowStep.run (by omega : 0 < cap) t pos)^[n] s 5).val =
      rowPrefix t a n % q := by
  let f := rowStep.run (by omega : 0 < cap) t pos
  have inv : ∀ k ≤ n, ((f^[k] s 0).val = a+k) ∧ ((f^[k] s 3).val = q) ∧
      ((f^[k] s 5).val = rowPrefix t a k % q) ∧ ((f^[k] s 6).val = 2^k % q) := by
    intro k
    induction k with
    | zero => intro _; simpa [rowPrefix] using And.intro init (And.intro hq (And.intro acc pow))
    | succ k ih =>
      intro hk
      obtain ⟨cur,m,sm,wt⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      obtain ⟨c1,m1,s1,w1⟩ := rowStep_correct t pos q (a+k) qpos hcap (f^[k] s)
        cur (by omega) m (sm.trans_lt (Nat.mod_lt _ qpos)) (wt.trans_lt (Nat.mod_lt _ qpos))
      refine ⟨by simpa only [Nat.add_assoc] using c1,m1,?_,?_⟩
      · rw [s1,sm,wt,rowPrefix,rowPrefix,Finset.sum_range_succ]
        rw [Nat.add_mod, Nat.mul_mod]
        simp only [Nat.mod_mod]
        rw [← Nat.mul_mod]
        exact (Nat.add_mod _ _ _).symm
      · rw [w1,wt,pow_succ', Nat.mul_mod]
        simp only [Nat.mod_mod]
        exact (Nat.mul_mod _ _ _).symm
  exact (inv n le_rfl).2.2.1

private theorem rowPrefix_full {r n : ℕ} (bits : Fin r × Fin n → Bool)
    (tail : List Bool) (row : Fin r) :
    rowPrefix (factorTape bits tail) (r+n+2+n*row.val) n =
      (wordValue (fun j => bits (row,j))).toNat := by
  rw [rowPrefix, DepthReduction.Exact.PhaseGradientBlock.bitvec_toNat_sum,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have h : (wordValue (fun k => bits (row,k))).getLsbD j.val = bits (row,j) :=
    congrFun ((wordEquiv n).apply_symm_apply (fun k => bits (row,k))) j
  rw [factorTape_read bits tail row j,h]
  cases bits (row,j) <;> simp

/-- The physical query returns a complete small residue from one
read-only row. The factor itself can have arbitrarily many bits. -/
theorem rowResidue_eval {r n : ℕ} (bits : Fin r × Fin n → Bool)
    (tail : List Bool) (row : Fin r) (q : ℕ) (qpos : 0 < q)
    (small : q ≤ (factorTape bits tail).length) :
    rowResidue.eval (factorTape bits tail) (residuePosition (factorTape bits tail) row.val q) =
      (wordValue (fun j => bits (row,j))).toNat % q := by
  let t := factorTape bits tail
  let L := t.length
  let cap := (L+2)^3
  let pos := residuePosition t row.val q
  let a := r+n+2+n*row.val
  change q ≤ L at small
  have len : L = r+n+2+r*n+tail.length := factorTape_length bits tail
  have many : n*row.val+n ≤ r*n := by
    rw [← Nat.mul_succ, Nat.mul_comm n (row.val+1)]
    exact Nat.mul_le_mul_right n row.isLt
  have twice : 2*L+2 < cap := by
    change 2*L+2 < (L+2)^3
    have h : 4 ≤ (L+2)^2 := Nat.pow_le_pow_left (show 2 ≤ L+2 by omega) 2
    rw [Nat.pow_succ]
    exact (by omega : 2*L+2 < 4*(L+2)).trans_le (Nat.mul_le_mul_right _ h)
  have pp : 0 < cap := by omega
  have space : 2*q+2 < cap := by omega
  have limit : a+n < cap := by dsimp [a]; omega
  have point : pos < cap := calc
    _ < row.val*(L+1)+(L+1) := Nat.add_lt_add_left (show q < L+1 by omega) _
    _ = (row.val+1)*(L+1) := by ring
    _ ≤ (L+2)^2 := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul (by have := row.isLt; omega) (by omega)
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have unpack (s : Fin 8 → Fin cap) :
      (clockIndex.eval pp t pos s).val = row.val ∧ (slotIndex.eval pp t pos s).val = q :=
    packedIndices t row.val q pp s (by omega) (by omega) point
  let records := List.ofFn (bits ∘ (finProdFinEquiv : (Fin r × Fin n) ≃ Fin (r*n)).symm)
  let z : Fin 8 → Fin cap := fun _ => ⟨0,pp⟩
  let f := (unary 0 1).run pp t pos z
  let g := (unary 0 2).run pp t pos f
  have first : t = Input.ofList ([] ++ putNat r ++ (putNat n ++ (records ++ tail))) := by
    simp [t, factorTape, records, List.append_assoc]
  have second : t = Input.ofList (putNat r ++ putNat n ++ (records ++ tail)) := by
    simp [t, factorTape, records, List.append_assoc]
  obtain ⟨p1,_,c1⟩ := unary_correct t pos (by omega : 1 < cap) z 0 1 (by decide)
    [] _ r first (by omega) rfl
  obtain ⟨p2,w,c2⟩ := unary_correct t pos (by omega : 1 < cap) f 0 2 (by decide)
    (putNat r) _ n second (by omega) (by simpa only [List.length_nil, Nat.zero_add] using p1)
  have base : (g 0).val = r+n+2 := by
    change (g 0).val = _ at p2
    simp only [putNat,List.length_append,List.length_replicate,List.length_singleton] at p2
    omega
  let h := (.set 3 slotIndex : Code 8).run pp t pos g
  let j := (.set 4 clockIndex : Code 8).run pp t pos h
  let go := (.set 0 (.arith .add (.reg 0) (.arith .mul (.reg 4) (.reg 2))) : Code 8).run pp t pos j
  let s := (.set 6 (.arith .mod (.const 1) (.reg 3)) : Code 8).run pp t pos go
  have modVal : (j 3).val = q := by
    simpa only [j,h,Code.run,Function.update_of_ne (by decide : (3 : Fin 8) ≠ 4),
      Function.update_self] using (unpack g).2
  have rowVal : (j 4).val = row.val := by
    simpa only [j,Code.run,Function.update_self] using (unpack h).1
  have nVal : (j 2).val = n := w
  have j0 : (j 0).val = r+n+2 := base
  have go0 : (go 0).val = a := by
    have mulLt : row.val*n < cap := by rw [Nat.mul_comm]; dsimp [a] at limit; omega
    change ((j 0).val + ((j 4).val*(j 2).val)%cap)%cap = a
    rw [j0,rowVal,nVal,Nat.mod_eq_of_lt mulLt,Nat.mul_comm row.val n]
    exact Nat.mod_eq_of_lt (by omega)
  have s0 : (s 0).val = a := go0
  have sQ : (s 3).val = q := modVal
  have sn : (s 2).val = n := nVal
  have s5 : (s 5).val = 0 := by
    change (g 5).val = 0
    exact congrArg Fin.val ((c2 5 (by decide) (by decide)).trans (c1 5 (by decide) (by decide)))
  have s6 : (s 6).val = 1%q := by
    have bound : 1%q < cap := (Nat.mod_lt _ qpos).trans (by omega)
    change ((1%cap) % (go 3).val)%cap = _
    have g3 : (go 3).val = q := modVal
    rw [g3, Nat.mod_eq_of_lt (by omega : 1 < cap),Nat.mod_eq_of_lt bound]
  have found := scan_correct t pos q a n qpos space limit s s0 sQ s5 s6
  unfold rowResidue Query.eval CounterMachine.eval
  simp only [CounterMachine.capacity,Code.run,Expr.eval,Function.update_self]
  change ((rowStep.run pp t pos)^[((s 2).val)] s 5).val = _
  rw [sn,found]
  exact congrArg (· % q) (rowPrefix_full bits tail row)

/-- The width and the column order describe supplied factors only.
This predicate expresses the mathematical promise on the tape. -/
def RepeatedSquares {r n : ℕ} (bits : Fin r × Fin n → Bool) (a N : ℕ) : Prop :=
  ∀ j : Fin r, (wordValue (fun k => bits (j,k))).toNat = a^(2^j.val)%N

theorem repeatedSquare_residue {r n : ℕ} (bits : Fin r × Fin n → Bool)
    (tail : List Bool) (row : Fin r) (q a N : ℕ) (qpos : 0 < q)
    (small : q ≤ (factorTape bits tail).length) (valid : RepeatedSquares bits a N) :
    rowResidue.eval (factorTape bits tail) (residuePosition (factorTape bits tail) row.val q) =
      (a^(2^row.val)%N)%q := by rw [rowResidue_eval bits tail row q qpos small,valid row]

theorem rowResidue_workspace (n : ℕ) :
    rowResidue.workspaceBits n ≤ (rowResidue.workWords*6)*Nat.clog 2 (n+2) :=
  rowResidue.workspaceBits_le n

/-- Evaluating the supplied table agrees with the checked source XOR
oracle on every exponent and target word. -/
theorem suppliedBits_eq_modExp {r n : ℕ} (bits : Fin r × Fin n → Bool) (a N : ℕ)
    (valid : RepeatedSquares bits a N) :
    (fun (x : Fin r → Bool) => modularBits n N
      (selectedProduct (fun j => (wordValue (fun k => bits (j,k))).toNat) x)) = modExpBits n N a := by
  funext x i
  exact congrArg (·.testBit i.val)
    (ShorPowerBoundary.modularPower_from_table r a N (fun j => (wordValue (fun k => bits (j,k))).toNat) valid x)

end DepthReduction.Uniform.ShorPowerTape

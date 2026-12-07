module

public import DepthReduction.Uniform.ShorCleanAdder
public import DepthReduction.Uniform.ShorIntervalTreeCode

/-! # Numbered clock encoding of the clean XOR adder -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCleanAdder

open Circuit CircuitCode ShorIntervalTreeClock

abbrev flatWidth (n : ℕ) := n+n+n+(n+1)

def flatProgram (n : ℕ) : Program (Fin (flatWidth n)) :=
  (program n).map (Layer.rename (numbered n).toEmbedding)

def carryClocks (n i : ℕ) : List (List GateCode) :=
  let a := i
  let b := n+i
  let c := n+n+n+i
  let d := n+n+n+(i+1)
  toffoliCode a b d ++ toffoliCode a c d ++ toffoliCode b c d

def copyClocks (n i : ℕ) : List (List GateCode) :=
  let o := n+n+i
  [[.cnot i o],[.cnot (n+i) o],[.cnot (n+n+n+i) o]]

def code (n : ℕ) : CircuitCode :=
  ⟨flatWidth n, (List.range n).flatMap (carryClocks n) ++
    (List.range n).flatMap (copyClocks n) ++ (List.range n).reverse.flatMap (carryClocks n)⟩

private theorem toffoli_encode {w : ℕ} (a b t : Fin w) (ab : a ≠ b) (at' : a ≠ t)
    (bt : b ≠ t) (lt : a < t) :
    (encode (toffoliLayers a b t ab at' bt)).clocks = toffoliCode a.val b.val t.val := by
  let p := toffoliLayers a b t ab at' bt
  have dep : p.length = 10 := toffoliLayers_depth a b t ab at' bt
  apply List.ext_getElem (by simp [encode,p,dep,toffoliCode])
  intro i live left
  have fit : i < toffoliDepth := by simpa [encode,p,dep,toffoliDepth] using live
  have idx : i < p.length := by simpa [encode,p] using live
  have h := toffoli_code_clock a b t ab at' bt lt fit
  have idx' : i < (toffoliLayers a b t ab at' bt).length := idx
  simpa only [encode,List.getElem_map,gates,List.getElem?_eq_getElem idx',List.getElem?_eq_getElem left,
    Option.getD_some] using h

private theorem left_val {n : ℕ} (i : Fin n) : (numbered n (left i)).val = i.val := rfl
private theorem right_val {n : ℕ} (i : Fin n) : (numbered n (right i)).val = n+i.val := rfl
private theorem out_val {n : ℕ} (i : Fin n) : (numbered n (out i)).val = n+n+i.val := rfl
private theorem lo_val {n : ℕ} (i : Fin n) : (numbered n (carryLo i)).val = n+n+n+i.val := rfl
private theorem hi_val {n : ℕ} (i : Fin n) : (numbered n (carryHi i)).val = n+n+n+(i.val+1) := rfl

theorem carrySite_clocks {n : ℕ} (j : Fin n) :
    (encode ((carrySite j).map (Layer.rename (numbered n).toEmbedding))).clocks =
      carryClocks n j.val := by
  have a : numbered n (left j) < numbered n (carryHi j) := by
    change (numbered n (left j)).val < _
    rw [left_val,hi_val]
    omega
  have b : numbered n (right j) < numbered n (carryHi j) := by
    change (numbered n (right j)).val < _
    rw [right_val,hi_val]
    omega
  have ab : numbered n (left j) ≠ numbered n (right j) := by simp [left,right]
  have ac : numbered n (left j) ≠ numbered n (carryLo j) := by simp [left,carryLo,carry]
  have bc : numbered n (right j) ≠ numbered n (carryLo j) := by simp [right,carryLo,carry]
  have cd : numbered n (carryLo j) ≠ numbered n (carryHi j) := by
    intro eq
    have z := congrArg Fin.val eq
    rw [lo_val,hi_val] at z
    omega
  have first := toffoli_encode _ _ _ ab a.ne b.ne a
  have second := toffoli_encode _ _ _ ac a.ne cd a
  have third := toffoli_encode _ _ _ bc b.ne cd b
  simp only [encode] at first second third
  simp only [carrySite,List.map_append,toffoli_rename,Equiv.toEmbedding_apply,encode]
  rw [first,second,third]
  simp only [left_val,right_val,hi_val,lo_val,carryClocks]

theorem copySite_clocks {n : ℕ} (j : Fin n) :
    (encode ((copySite j).map (Layer.rename (numbered n).toEmbedding))).clocks =
      copyClocks n j.val := rfl

private theorem append_clocks {n : ℕ} (p q : Program (Wires n)) :
    (encode ((p++q).map (Layer.rename (numbered n).toEmbedding))).clocks =
      (encode (p.map (Layer.rename (numbered n).toEmbedding))).clocks ++
        (encode (q.map (Layer.rename (numbered n).toEmbedding))).clocks := by
  simp [encode,List.map_append]

theorem computeCarry_clocks (n m : ℕ) (h : m ≤ n) :
    (encode ((computeCarry n m h).map (Layer.rename (numbered n).toEmbedding))).clocks =
      (List.range m).flatMap (carryClocks n) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [computeCarry,append_clocks,ih,carrySite_clocks,List.range_succ,List.flatMap_append]; rfl

theorem clearCarry_clocks (n m : ℕ) (h : m ≤ n) :
    (encode ((clearCarry n m h).map (Layer.rename (numbered n).toEmbedding))).clocks =
      (List.range m).reverse.flatMap (carryClocks n) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [clearCarry,append_clocks,ih,carrySite_clocks,List.range_succ,List.reverse_append,List.flatMap_append]
    simp

theorem writeSum_clocks (n m : ℕ) (h : m ≤ n) :
    (encode ((writeSum n m h).map (Layer.rename (numbered n).toEmbedding))).clocks =
      (List.range m).flatMap (copyClocks n) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [writeSum,append_clocks,ih,copySite_clocks,List.range_succ,List.flatMap_append]; rfl

theorem code_encode (n : ℕ) : code n = encode (flatProgram n) := by
  have e : (code n).clocks = (encode (flatProgram n)).clocks := by
    rw [flatProgram,program,append_clocks,append_clocks,computeCarry_clocks,writeSum_clocks,clearCarry_clocks]
    rfl
  change CircuitCode.mk (flatWidth n) (code n).clocks =
    CircuitCode.mk (flatWidth n) (encode (flatProgram n)).clocks
  rw [e]

end DepthReduction.Uniform.ShorCleanAdder

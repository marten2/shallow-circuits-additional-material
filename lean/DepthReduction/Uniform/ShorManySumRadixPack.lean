module

public import DepthReduction.Uniform.ShorManySumRadixScatter
public import DepthReduction.Exact.CatalyticQFTManySum

/-! # Source-emitted packing of parallel digit sums -/

@[expose] public section

namespace DepthReduction.Uniform.ShorManySumRadixPack

open Circuit CircuitCode NativeBank ShorUniform ShorManySumRadixScatter ShorFrameSerial
open TerminalSeedSerialize TerminalSource Exact.CatalyticQFT
open Exact.SubtractionPreparation (Words)
open ShorResidueSource (residueScatter_basis)
open Exact.VasconcelosWideCircuit (relabel_basis)

set_option backward.isDefEq.respectTransparency false

noncomputable section

abbrev digitWidth (c b : ℕ) := c*(2*b)
abbrev packedWidth (c b : ℕ) := PackedWidth c b+PackedWidth c b

def digitChart (c b : ℕ) : DigitOutputs c b ≃ Fin (digitWidth c b) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr finTwoEquiv.symm (Equiv.refl _)).trans
    finProdFinEquiv)).trans finProdFinEquiv

theorem digitChart_val {c b : ℕ} (d : Fin c) (side : Bool) (j : Fin b) :
    (digitChart c b (d,side,j)).val = (d.val*2+side.toNat)*b+j.val := by
  have native : (finTwoEquiv.symm side).val = side.toNat := by cases side <;> rfl
  change j.val+b*(finTwoEquiv.symm side).val+(2*b)*d.val = _
  rw [native]
  ring

/-- Low digits occupy their original positions. High digits are shifted
by one, and any unused positions have no source. -/
def origin (c b : ℕ) (u : Fin (packedWidth c b)) : Option (Fin (digitWidth c b)) :=
  (radixPackSource c b (finSumFinEquiv.symm u)).map (digitChart c b)

private def add := Query.arithAt .add
private def sub := Query.arithAt .sub
private def mul := Query.arithAt .mul
private def div := Query.arithAt .div
private def mod := Query.arithAt .mod
private def N := smallQuery

private def sourceWidth (s : Bool) : Query := mul (digitCountQuery s) (mul (N 2) (digitBitsQuery s))
private def word (s : Bool) : Query := mul (digitBitsQuery s) (add (digitCountQuery s) (N 1))
private def destWidth (s : Bool) : Query := add (word s) (word s)
private def position := positionQuery 7
private def inside (s : Bool) := mod position (word s)
private def digit (s : Bool) := div (inside s) (digitBitsQuery s)
private def lane (s : Bool) := mod (inside s) (digitBitsQuery s)
private def encodeRank (s : Bool) (i side : Query) :=
  add (add (mul (add (mul i (N 2)) side) (digitBitsQuery s)) (lane s)) (N 1)
private def field (s : Bool) := chooseQuery (lessQuery position (word s))
  (chooseQuery (lessQuery (digit s) (digitCountQuery s)) (encodeRank s (digit s) (N 0)) (N 0))
  (chooseQuery (lessQuery (N 0) (digit s)) (encodeRank s (sub (digit s) (N 1)) (N 1)) (N 0))

abbrev sourceDigitBits (s : Bool) (src : Source) := digitBits (rows s src)
abbrev sourceDigits (s : Bool) (src : Source) := digitCount (rows s src) (wordBits s src)

private theorem sourceWidth_eval (s : Bool) (src : Source) (i : ℕ) :
    (sourceWidth s).eval src.tape i = digitWidth (sourceDigits s src) (sourceDigitBits s src) := by
  simp [sourceWidth,mul,N,Query.eval,Arith.eval,digitCountQuery_eval,digitBitsQuery_eval]

private theorem word_eval (s : Bool) (src : Source) (i : ℕ) :
    (word s).eval src.tape i = PackedWidth (sourceDigits s src) (sourceDigitBits s src) := by
  simp [word,mul,add,N,Query.eval,Arith.eval,digitCountQuery_eval,digitBitsQuery_eval]

private theorem destWidth_eval (s : Bool) (src : Source) (i : ℕ) :
    (destWidth s).eval src.tape i = packedWidth (sourceDigits s src) (sourceDigitBits s src) := by
  simp [destWidth,add,Query.eval,Arith.eval,word_eval]

private theorem destWidth_le (s : Bool) (src : Source) :
    packedWidth (sourceDigits s src) (sourceDigitBits s src) ≤ (src.tape.length+2)^7 := by
  let B := src.tape.length+2
  have big : 2 ≤ B := by dsimp [B]; omega
  have bB := digitBits_bound s src
  have cB : sourceDigits s src ≤ B^3 := digitCount_bound s src
  have digit : sourceDigits s src+1 ≤ B^4 := by
    have pos : 0 < B^3 := by positivity
    have pair : 2*B^3 ≤ B^4 := calc
      _ ≤ B*B^3 := Nat.mul_le_mul_right _ big
      _ = _ := by ring
    omega
  have width : PackedWidth (sourceDigits s src) (sourceDigitBits s src) ≤ B^5 := by
    change sourceDigitBits s src*(sourceDigits s src+1) ≤ _
    calc
      _ ≤ B*B^4 := Nat.mul_le_mul bB digit
      _ = _ := by ring
  have room : 2*B^5 ≤ B^6 := calc
    _ ≤ B*B^5 := Nat.mul_le_mul_right _ big
    _ = _ := by ring
  exact ((Nat.add_le_add width width).trans (by omega : B^5+B^5 ≤ B^6)).trans
    (Nat.pow_le_pow_right (by omega) (by decide))

private theorem field_eval (s : Bool) (src : Source) (u : Fin (packedWidth (sourceDigits s src) (sourceDigitBits s src))) :
    (field s).eval src.tape u.val = (origin (sourceDigits s src) (sourceDigitBits s src) u).elim 0 (fun j => j.val+1) := by
  let n := sourceDigitBits s src
  let m := sourceDigits s src
  let P := PackedWidth m n
  let e : Words P ≃ Fin (P+P) := finSumFinEquiv
  have lt (x y yes no : Query) (i : ℕ) : (chooseQuery (lessQuery x y) yes no).eval src.tape i =
      if x.eval src.tape i < y.eval src.tape i then yes.eval src.tape i else no.eval src.tape i := by
    have boolean : (lessQuery x y).eval src.tape i ≤ 1 := by rw [lessQuery_eval]; exact Bool.toNat_le _
    rw [chooseQuery_eval _ _ _ _ _ boolean,lessQuery_eval]
    split <;> simp_all
  have pos : position.eval src.tape u.val = u.val := positionQuery_eval _ _ _ (u.isLt.trans_le (destWidth_le s src))
  have dim (u' : Fin P) (loc : u.val%P=u'.val) (d : Fin (m+1)) (j : Fin n)
      (idx : u' = Exact.SumTree.bitIndex n (m+1) (d,j)) :
      (digit s).eval src.tape u.val=d.val ∧ (lane s).eval src.tape u.val=j.val := by
    have same : u'.val = d.val*n+j.val := by
      rw [idx,Exact.SumTree.bitIndex_val]
      simp [Nat.mul_comm]
    have npos : 0 < n := by have := j.isLt; omega
    simp only [digit,lane,inside,div,mod,Query.eval,Arith.eval,pos,word_eval,digitBitsQuery_eval]
    change ((u.val%P)/n=d.val ∧ (u.val%P)%n=j.val)
    rw [loc,same,Nat.mul_comm d.val n,Nat.mul_add_div npos,Nat.div_eq_of_lt j.isLt,Nat.add_zero,
      Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt j.isLt]
    exact ⟨rfl,rfl⟩
  have rank (i side : Query) (j : Fin n) (hj : (lane s).eval src.tape u.val = j.val) :
      (encodeRank s i side).eval src.tape u.val = (i.eval src.tape u.val*2+side.eval src.tape u.val)*n+j.val+1 := by
    simp only [encodeRank,add,mul,N,Query.eval,Arith.eval,smallQuery_eval,digitBitsQuery_eval,hj]
    rfl
  rw [field,lt,pos,word_eval]
  have eu : e (e.symm u) = u := e.apply_symm_apply u
  rcases h : e.symm u with low|high
  · have uval : u.val = low.val := by
      rw [h] at eu
      exact (congrArg Fin.val eu).symm
    rw [ite_eq_left (show u.val<P by rw [uval]; exact low.isLt),lt,digitCountQuery_eval]
    obtain ⟨⟨d,j⟩,atLow⟩ := (Exact.SumTree.bitIndex n (m+1)).surjective low
    obtain ⟨nd,nj⟩ := dim low (by rw [uval,Nat.mod_eq_of_lt low.isLt]) d j atLow.symm
    rw [nd,rank _ _ _ nj,nd]
    simp only [N,smallQuery_eval,Nat.add_zero]
    unfold origin
    change _ = ((radixPackSource m n (e.symm u)).map (digitChart m n)).elim _ _
    rw [h,← atLow]
    simp only [radixPackSource,Sum.elim_inl,Equiv.symm_apply_apply]
    by_cases valid : d.val<m
    · rw [ite_eq_left valid,dite_eq_left valid,Option.map_some,Option.elim_some,digitChart_val]
      rfl
    · rw [ite_eq_right valid,dite_eq_right valid,Option.map_none,Option.elim_none]
  · have uval : u.val = P+high.val := by
      rw [h] at eu
      exact (congrArg Fin.val eu).symm
    rw [ite_eq_right (show ¬ u.val<P by rw [uval]; omega),lt,N,smallQuery_eval]
    obtain ⟨⟨d,j⟩,atHigh⟩ := (Exact.SumTree.bitIndex n (m+1)).surjective high
    obtain ⟨nd,nj⟩ := dim high (by rw [uval,Nat.add_mod_left,Nat.mod_eq_of_lt high.isLt]) d j atHigh.symm
    rw [nd,rank _ _ _ nj]
    simp only [sub,Query.eval,Arith.eval,nd,smallQuery_eval]
    unfold origin
    change _ = ((radixPackSource m n (e.symm u)).map (digitChart m n)).elim _ _
    rw [h,← atHigh]
    simp only [radixPackSource,Sum.elim_inr,Equiv.symm_apply_apply]
    refine Fin.cases ?_ (fun d => ?_) d
    · rfl
    · simp [digitChart_val]

/-- Emit the exact low/shifted-high packing fanout clock from the
sum dimensions on the original supplied-square tape. -/
@[no_expose] def emit (s : Bool) : Transducer := emitScatter (sourceWidth s) (destWidth s) (field s)

def program (c b : ℕ) : Program (Fin (digitWidth c b+packedWidth c b)) :=
  [(generatedLayer (origin c b)).rename finSumFinEquiv.toEmbedding]

theorem emit_output (s : Bool) (src : Source) :
    (emit s).output src.tape = Input.ofList (encode (program (sourceDigits s src) (sourceDigitBits s src))).bits :=
  emitScatter_output _ _ _ _ _ (sourceWidth_eval _ _ _) (destWidth_eval _ _ _) (field_eval _ _)

theorem emit_read (s : Bool) (src : Source) :
    read ((emit s).output src.tape).toList = some ⟨_,program (sourceDigits s src) (sourceDigitBits s src)⟩ := by
  rw [emit_output,Input.toList_ofList,read_encode_bits]

theorem emit_workspace (s : Bool) : ∃ C, ∀ n, (emit s).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emit s).workspaceBits_le⟩

/-- Common register layout for the digit values and the two addends. -/
def layout (c b : ℕ) : DigitOutputs c b ⊕ Words (PackedWidth c b) ≃ Fin (digitWidth c b+packedWidth c b) :=
  (Equiv.sumCongr (digitChart c b) finSumFinEquiv).trans finSumFinEquiv

/-- The gate list computes the checked packing map with exact phase on
arbitrary joint input kets. -/
theorem program_action (c b : ℕ) (ψ : Ket (DigitOutputs c b ⊕ Words (PackedWidth c b))) :
    run (program c b) (relabel (layout c b) ψ) =
      relabel (layout c b) (ψ ∘ Scatter.copyWord (radixPackSource c b)) := by
  let e : DigitOutputs c b ⊕ Words (PackedWidth c b) ≃ Fin (digitWidth c b) ⊕ Fin (packedWidth c b) :=
    Equiv.sumCongr (digitChart c b) finSumFinEquiv
  have merge (ψ : Ket (DigitOutputs c b ⊕ Words (PackedWidth c b))) :
      relabel (layout c b) ψ = relabel finSumFinEquiv (relabel e ψ) := rfl
  rw [merge,merge]
  change run ([generatedLayer (origin c b)].map (Layer.rename finSumFinEquiv.toEmbedding))
      (relabel finSumFinEquiv (relabel e ψ)) = _
  rw [rename_run,generatedLayer_action]
  apply congrArg (relabel finSumFinEquiv)
  funext y
  rw [run_singleton,Scatter.layer_act]
  apply congrArg ψ
  funext j
  rcases j with j|j
  · rfl
  · change xor (y (.inr (finSumFinEquiv j)))
      (((origin c b (finSumFinEquiv j)).map (fun i => y (.inl i))).getD false) =
        xor (y (.inr (finSumFinEquiv j)))
          (((radixPackSource c b j).map (fun i => y (.inl (digitChart c b i)))).getD false)
    rw [origin,Equiv.symm_apply_apply,Option.map_map]
    rfl

/-- The empty addend registers receive exactly the packed low and shifted
high digits used by the numerical many-word sum theorem. -/
theorem program_loaded_basis (c b : ℕ) (x : DigitOutputs c b → Bool) :
    run (program c b) (relabel (layout c b) (basis (Sum.elim x (fun _ => false)))) =
      relabel (layout c b) (basis (Sum.elim x (radixPacked c b x))) := by
  rw [program_action]
  apply congrArg (relabel (layout c b))
  have action : run [Scatter.layer (radixPackSource c b)] (basis (Sum.elim x (fun _ => false))) =
      basis (Sum.elim x (fun _ => false)) ∘ Scatter.copyWord (radixPackSource c b) := by
    funext w
    rw [run_singleton,Scatter.layer_act]
    rfl
  rw [← action]
  rw [residueScatter_basis]
  congr 1
  funext j
  rcases j with j|j
  · rfl
  · change xor false (((radixPackSource c b j).map x).getD false) = _
    simp [radixPacked]

/-- The same emitted clock erases the packed words exactly. -/
theorem program_replay (c b : ℕ) (ψ : Ket (DigitOutputs c b ⊕ Words (PackedWidth c b))) :
    run (program c b) (run (program c b) (relabel (layout c b) ψ)) = relabel (layout c b) ψ := by
  rw [program_action,program_action]
  apply congrArg (relabel (layout c b))
  funext w
  simp [Function.comp_def,Scatter.copy_twice]

end
end DepthReduction.Uniform.ShorManySumRadixPack

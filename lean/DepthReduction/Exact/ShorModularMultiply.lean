module

public import DepthReduction.Exact.ShorReconstruction

/-! # Bounded unsigned modular products for in-place exponentiation -/

@[expose] public section

namespace DepthReduction.Exact.ShorModExp

open Circuit ThresholdLayer DyadicCatalysis CatalyticQFT SubtractionPreparation

noncomputable section

/-- Each active bit pair contributes a precomputed residue. The unreduced
sum is at most `n²` times the modulus, independently of its magnitude. -/
def modularPartials (n N : ℕ) : Layer (Words n) (ManyWords (n*n) (3*n)) where
  arity _ := 2
  source o := Fin.cases (.inl (finProdFinEquiv.symm o.1).1)
    (fun _ => .inr (finProdFinEquiv.symm o.1).2)
  cutoff o := let pair := finProdFinEquiv.symm o.1
    if (2^(pair.1.val+pair.2.val)%N).testBit o.2.val then 2 else 3
  negate _ := false

private theorem modularPartials_value (n N : ℕ) (x : Words n → Bool) (r : Fin (n*n))
    (j : Fin (3*n)) : (modularPartials n N).value x (r,j) =
      (if x (.inl (finProdFinEquiv.symm r).1) && x (.inr (finProdFinEquiv.symm r).2)
        then 2^((finProdFinEquiv.symm r).1.val+(finProdFinEquiv.symm r).2.val)%N else 0).testBit j.val := by
  let a := x (.inl (finProdFinEquiv.symm r).1)
  let b := x (.inr (finProdFinEquiv.symm r).2)
  let c := 2^((finProdFinEquiv.symm r).1.val+(finProdFinEquiv.symm r).2.val)%N
  change xor false (decide ((if c.testBit j.val then 2 else 3) ≤ ∑ i : Fin 2,
    (x (Fin.cases (.inl (finProdFinEquiv.symm r).1)
      (fun _ => .inr (finProdFinEquiv.symm r).2) i)).toNat)) =
    (if a && b then c else 0).testBit j.val
  rw [Fin.sum_univ_two]
  change xor false (decide ((if c.testBit j.val then 2 else 3) ≤ a.toNat + b.toNat)) = _
  cases a <;> cases b <;> cases hc : c.testBit j.val <;> simp [hc]

/-- A finite table of modular partial products, one parallel many-word sum,
then the interval-selected remainder. -/
def modularMul (n N : ℕ) : (Words n → Bool) → Fin n → Bool :=
  remainderRead (n*n) (3*n) n N (by omega) ∘ manySumFunction (n*n) (3*n) ∘ (modularPartials n N).value

private theorem word_bits_toNat' (w a : ℕ) (h : a < 2^w) :
    (wordValue (fun i : Fin w => a.testBit i.val)).toNat = a := by
  have eq : wordValue (fun i : Fin w => a.testBit i.val) = BitVec.ofNat w a := by
    apply (wordEquiv w).injective
    rw [show wordValue = (wordEquiv w).symm from rfl,Equiv.apply_symm_apply]
    funext i
    change a.testBit i.val = (BitVec.ofNat w a).getLsbD i.val
    rw [BitVec.getLsbD_ofNat]
    simp [i.isLt]
  rw [eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]

private theorem word_toNat_bits {n : ℕ} (x : Fin n → Bool) :
    (wordValue x).toNat = ∑ i : Fin n, if x i then 2^i.val else 0 := by
  rw [PhaseGradientBlock.bitvec_toNat_sum]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [show (wordValue x).getLsbD i.val = x i from congrFun ((wordEquiv n).apply_symm_apply x) i])

theorem modularMul_correct (n N : ℕ) (x : Words n → Bool) (pos : 0 < N) (upper : N ≤ 2^n) :
    modularMul n N x = fun j =>
      (((wordValue (x ∘ Sum.inl)).toNat * (wordValue (x ∘ Sum.inr)).toNat) % N).testBit j.val := by
  let w := 3*n
  let m := n*n
  let f (r : Fin m) : ℕ :=
    let pair := finProdFinEquiv.symm r
    if x (.inl pair.1) && x (.inr pair.2) then 2^(pair.1.val+pair.2.val) % N else 0
  let total := ∑ r : Fin m, f r
  have range (r : Fin m) : f r < N := by
    dsimp only [f]
    split
    · exact Nat.mod_lt _ pos
    · exact pos
  have totalBound : total ≤ m*N := by
    calc
      _ ≤ ∑ _ : Fin m, N := Finset.sum_le_sum (fun r _ => (range r).le)
      _ = _ := by simp
  have mBound : m < 2^(n+n) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.lt_two_pow_self (n := n)) (Nat.lt_two_pow_self (n := n)).le (by positivity)
  have totalWidth : total < 2^w := by
    calc
      _ ≤ m*N := totalBound
      _ < 2^(n+n)*N := Nat.mul_lt_mul_of_pos_right mBound pos
      _ ≤ 2^(n+n)*2^n := Nat.mul_le_mul_left _ upper
      _ = _ := by rw [← pow_add]; congr 1; omega
  have rowWidth (r : Fin m) : f r < 2^w :=
    (range r).trans_le (upper.trans (Nat.pow_le_pow_right (by decide) (by dsimp [w]; omega)))
  have out : (wordValue (manySumFunction m w ((modularPartials n N).value x))).toNat = total := by
    unfold manySumFunction
    have eq : (∑ r : Fin m, (wordValue (fun i => (modularPartials n N).value x (r,i))).toNat) = total :=
      Finset.sum_congr rfl (fun r _ => by
        rw [show (fun j : Fin w => (modularPartials n N).value x (r,j)) =
          fun j => (f r).testBit j.val from funext (modularPartials_value n N x r),word_bits_toNat' _ _ (rowWidth r)])
    rw [eq]
    exact word_bits_toNat' _ _ totalWidth
  have modEq : total ≡ (wordValue (x ∘ Sum.inl)).toNat * (wordValue (x ∘ Sum.inr)).toNat [MOD N] := by
    rw [word_toNat_bits,word_toNat_bits,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have via := finProdFinEquiv.sum_comp f
    change (∑ pair : Fin n × Fin n, f (finProdFinEquiv pair)) = total at via
    rw [← via,Fintype.sum_prod_type]
    apply Nat.ModEq.sum
    intro i _
    apply Nat.ModEq.sum
    intro j _
    simp only [f,Equiv.symm_apply_apply,Function.comp_apply]
    by_cases h₁ : x (.inl i) = true
    · by_cases h₂ : x (.inr j) = true
      · simpa [h₁,h₂,pow_add] using Nat.mod_modEq (2^i.val*2^j.val) N
      · simp [h₁,Bool.eq_false_iff.mpr h₂,Nat.ModEq]
    · simp [Bool.eq_false_iff.mpr h₁,Nat.ModEq]
  change remainderRead m w n N _ (manySumFunction m w ((modularPartials n N).value x)) = _
  rw [remainderRead_correct _ _ _ _ _ _ pos (by rw [out]; nlinarith only [totalBound,pos]),out]
  exact congrArg (fun z => fun j : Fin n => z.testBit j.val) modEq

/-- The two-variable modular product has constant depth and an explicit
polynomial workspace expression, including modulus one. -/
theorem modularMul_clean :
    ∃ D A B C E F G H I J K L M P U V, ∀ n N,
      DecoderOracle (modularMul n N) D
        (n*n*(3*n)*(1+A*7^B) + 3*n + manySumWork C E F G H (n*n) (3*n) +
          remainderWork I J K L M P U V (n*n) (3*n) n) := by
  obtain ⟨A,B,layer⟩ := maskLayer_clean
  obtain ⟨C,E,F,G,H,add⟩ := mask_manySum_clean
  obtain ⟨I,J,K,L,M,P,U,V,rem⟩ := remainder_clean
  refine ⟨2*manySumDepth+2*manySumNativeDepth+remainderDepth,A,B,C,E,F,G,H,I,J,K,L,M,P,U,V,fun n N => ?_⟩
  have compute := (layer (modularPartials n N) 2 (fun _ => le_rfl)).comp
    ((add (n*n) (3*n)).comp (rem (n*n) (3*n) n N (by omega)))
  unfold modularMul
  simp only [ManyWords,Fintype.card_prod,Fintype.card_fin] at compute
  convert compute using 1 <;> first | rfl | ring

/-- On the valid residue sector this multiplies in place. Other binary
words are fixed, giving a full-space permutation when the base is a unit. -/
def modExpMulWord {r : ℕ} (n N a : ℕ) (x : Fin r ⊕ Fin n → Bool) : Fin r ⊕ Fin n → Bool :=
  Sum.elim (x ∘ Sum.inl) fun j =>
    let z := (wordValue (x ∘ Sum.inr)).toNat
    if z < N then (z * a^(wordValue (x ∘ Sum.inl)).toNat % N).testBit j.val else x (.inr j)

theorem modExpMulWord_inverse {r : ℕ} (n N a b : ℕ) (pos : 0 < N) (upper : N ≤ 2^n)
    (unit : (a : ZMod N) * (b : ZMod N) = 1) :
    Function.LeftInverse (modExpMulWord (r := r) n N b) (modExpMulWord n N a) := by
  let : NeZero N := ⟨by omega⟩
  intro x
  let z := (wordValue (x ∘ Sum.inr)).toNat
  let k := (wordValue (x ∘ Sum.inl)).toNat
  let y := modExpMulWord n N a x
  have xKeep : y ∘ Sum.inl = x ∘ Sum.inl := rfl
  by_cases hz : z < N
  · have first : y ∘ Sum.inr = fun j => (z * a^k % N).testBit j.val := by
      funext j
      exact ite_eq_left hz
    have zy : (wordValue (y ∘ Sum.inr)).toNat = z*a^k%N := by
      rw [first,word_bits_toNat' _ _ ((Nat.mod_lt _ pos).trans_le upper)]
    have result : (z*a^k%N)*b^k%N = z := by
      rw [← ZMod.val_natCast, Nat.cast_mul,Nat.cast_pow,← ZMod.val_natCast N (z*a^k),
        ZMod.natCast_zmod_val,Nat.cast_mul,Nat.cast_pow,mul_assoc,← mul_pow,unit,one_pow,mul_one,
        ZMod.val_natCast_of_lt hz]
    funext j
    rcases j with j|j
    · rfl
    · change (if (wordValue (y ∘ Sum.inr)).toNat < N then
        ((wordValue (y ∘ Sum.inr)).toNat*b^(wordValue (y ∘ Sum.inl)).toNat%N).testBit j.val
        else y (.inr j)) = x (.inr j)
      rw [xKeep,zy,ite_eq_left (Nat.mod_lt _ pos),show (wordValue (x ∘ Sum.inl)).toNat = k from rfl,result]
      exact congrFun ((wordEquiv n).apply_symm_apply (x ∘ Sum.inr)) j
  · have yx : y = x := by
      funext j
      rcases j with j|j
      · rfl
      · exact ite_eq_right hz
    change modExpMulWord n N b y = x
    rw [yx]
    funext j
    rcases j with j|j
    · rfl
    · exact ite_eq_right hz

/-- The inverse base can be precomputed for every coprime pair. -/
theorem modExpMulWord_coprime {r : ℕ} (n N a : ℕ) (pos : 0 < N) (upper : N ≤ 2^n)
    (coprime : a.Coprime N) :
    ∃ b : ℕ, Function.LeftInverse (modExpMulWord (r := r) n N b) (modExpMulWord n N a) ∧
      Function.RightInverse (modExpMulWord (r := r) n N b) (modExpMulWord n N a) := by
  let : NeZero N := ⟨by omega⟩
  let u := ZMod.unitOfCoprime a coprime
  let b := ((u⁻¹ : (ZMod N)ˣ) : ZMod N).val
  have act : (a : ZMod N) * (b : ZMod N) = 1 := by
    rw [show (b : ZMod N) = ((u⁻¹ : (ZMod N)ˣ) : ZMod N) from ZMod.natCast_zmod_val _,
      ← ZMod.coe_unitOfCoprime a coprime]
    exact u.mul_inv
  exact ⟨b,modExpMulWord_inverse n N a b pos upper act,
    modExpMulWord_inverse n N b a pos upper (by rw [mul_comm,act])⟩

private def guardRows {n : ℕ} (j : Fin n) : Bank.Poly (Fin n ⊕ (Fin n ⊕ Fin 1)) :=
  [[.inr (.inl j)],[.inr (.inr 0),.inr (.inl j)],[.inr (.inr 0),.inl j]]

private def guardProduct {n : ℕ} (x : Fin n ⊕ (Fin n ⊕ Fin 1) → Bool) (j : Fin n) : Bool :=
  if x (.inr (.inr 0)) then x (.inl j) else x (.inr (.inl j))

private theorem guard_clean : ∃ C E, ∀ n, DecoderOracle (guardProduct (n := n))
    (70*Manuscript.depthBound+246) (n*(3*(C*8^E))) := by
  obtain ⟨C,E,compile⟩ := ArithmeticBank.xor_write
  refine ⟨C,E,fun n => ?_⟩
  have deg (j : Fin n) : Bank.degreeLE (guardRows j) 2 := by
    intro t ht
    simp [guardRows] at ht
    rcases ht with rfl|rfl|rfl <;> simp
  obtain ⟨R,p,d,w,h⟩ := compile (guardRows (n := n)) 2 deg
  have sites : (CoherentWrite.controls.map (fun j : Fin n => (guardRows j).length)).sum = n*3 := by
    simp [guardRows,CoherentWrite.controls]
  rw [Fintype.card_sum (α := (Fin n ⊕ (Fin n ⊕ Fin 1)) ⊕ Fin n),CoherentWrite.write_sites,sites] at w
  refine ⟨R,p,d,(Nat.le_of_add_le_add_left w).trans_eq (by ring),fun ψ => ?_⟩
  rw [h]
  apply congrArg cleanInput
  funext y
  apply congrArg ψ
  funext i
  rcases i with i|j
  · rfl
  · let x := y ∘ Sum.inl
    suffices h : Bank.eval (guardRows j) x = guardProduct x j by
      simp [CoherentWrite.move,CoherentWrite.values,CoherentWrite.controls,writeMove,← h,x]
    unfold guardRows guardProduct Bank.eval
    cases ht : x (.inr (.inr 0)) <;> simp [ht]

private def guardCopy (n : ℕ) : Words n ⊕ (Fin n ⊕ Fin n) → Option (Words n) :=
  Sum.elim some (fun s => some (.inr (s.elim id id)))

/-- Multiplication by a residue, leaving binary words outside the valid
modulus sector fixed. The first register holds the multiplication factor. -/
def guardedMul (n N : ℕ) (x : Words n → Bool) (j : Fin n) : Bool :=
  if (wordValue (x ∘ Sum.inr)).toNat < N then modularMul n N x j else x (.inr j)

theorem guardedMul_clean : ∃ (D : ℕ) (width : ℕ → ℕ), AbsoluteCollapse.PolynomialWidth width ∧
    ∀ n N, DecoderOracle (guardedMul n N) D (width n) := by
  obtain ⟨D,A,B,C,E,F,G,H,I,J,K,L,M,P,U,V,mul⟩ := modularMul_clean
  obtain ⟨X,Y,wire⟩ := mask_wire_clean
  obtain ⟨S,T,Z,flag⟩ := remainder_flags_clean
  obtain ⟨A',B',select⟩ := guard_clean
  let width (n : ℕ) := 4*n + 4*n*(X*6^Y) + (2*n+1) +
    (n*n*(3*n)*(1+A*7^B)+3*n+manySumWork C E F G H (n*n) (3*n)+
      remainderWork I J K L M P U V (n*n) (3*n) n + n*(X*6^Y) +
      (2*n+2*n*S+((0+1)*(2*(n+1)))*(T*(n+6)^Z))) + n*(3*(A'*8^B'))
  refine ⟨2*manySumDepth+2*(D+manySumDepth+(2*manySumDepth+70*Manuscript.depthBound+246))+
    (70*Manuscript.depthBound+246),width,?_,fun n N => ?_⟩
  · unfold width manySumWork remainderWork Arithmetic.writeWidth
    dsimp only
    crt_poly
  have routes := ((mul n N).disjointPair ((wire (some : Fin n → Option (Fin n))).disjointPair (flag 0 n N)))
  have c := (wire (guardCopy n)).comp (routes.comp (select n))
  have eq : (guardProduct ∘ (fun x : Words n ⊕ (Fin n ⊕ Fin n) → Bool =>
      Sum.elim (modularMul n N (x ∘ Sum.inl))
        (Sum.elim (fun j : Fin n => ((some j : Option (Fin n)).map ((x ∘ Sum.inr) ∘ Sum.inl)).getD false)
          (remainderFlags 0 n N ((x ∘ Sum.inr) ∘ Sum.inr))))) ∘
        (fun x j => ((guardCopy n j).map x).getD false) = guardedMul n N := by
    funext x j
    change (if remainderFlags 0 n N (x ∘ Sum.inr) 0 then modularMul n N x j else x (.inr j)) = _
    simp [remainderFlags,guardedMul]
  rw [eq] at c
  obtain ⟨R,p,d,w,act⟩ := c
  refine ⟨R,p,d.trans_eq (by ring),w.trans_eq ?_,act⟩
  simp only [Words,Fintype.card_sum,Fintype.card_fin,width]
  ring

private theorem modExpWrite_clean : ∃ C E, ∀ r n N a : ℕ, 0 < N → N ≤ 2^n →
    DecoderOracle (modExpBits (r := r) n N a) productDepth (C*(r+n+4)^E) := by
  obtain ⟨C,E,eval⟩ := selected_product_uniform
  refine ⟨C,E,fun r n N a pos upper => ?_⟩
  let factors (j : Fin r) := a^(2^j.val)%N
  have source := eval factors n N pos upper (fun j => (Nat.mod_lt _ pos).le.trans upper)
  have eq : (fun x => modularBits n N (selectedProduct factors x)) = modExpBits n N a := by
    funext x j
    exact congrArg (·.testBit j.val) (selected_squares r a N x)
  rwa [eq] at source

private def expMulPorts (r n : ℕ) : Fin r ⊕ (Fin r ⊕ Fin n) → Option (Fin r ⊕ Fin n) :=
  Sum.elim (some ∘ Sum.inl) some

/-- Clean XOR evaluation of the full reversible word map for in-place
modular exponentiation. Both the exponent and invalid residues are kept. -/
theorem modExpMulWord_clean : ∃ D C E, ∀ r n N a : ℕ, 0 < N → N ≤ 2^n →
    DecoderOracle (modExpMulWord (r := r) n N a) D (C*(r+n+4)^E) := by
  obtain ⟨A,B,exp⟩ := modExpWrite_clean
  obtain ⟨X,Y,wire⟩ := mask_wire_clean
  obtain ⟨D,width,poly,mul⟩ := guardedMul_clean
  obtain ⟨M,F,cap⟩ := poly
  let w (s : ℕ) := (2*s+2*s*(X*6^Y))+(2*s+2*s*(X*6^Y)+A*(s+4)^B+M*(s+4)^F)
  have pw : AbsoluteCollapse.PolynomialWidth w := by
    unfold w
    crt_poly
  obtain ⟨C,E,bound⟩ := pw
  refine ⟨2*manySumDepth+2*(manySumDepth+(productDepth+manySumDepth))+(manySumDepth+D),C,E,
    fun r n N a pos upper => ?_⟩
  have copyR := wire (some : Fin r → Option (Fin r))
  have copyN := wire (some : Fin n → Option (Fin n))
  have mid := (exp r n N a pos upper).disjointPair copyN
  obtain ⟨R,p,d,v,act⟩ := (wire (expMulPorts r n)).comp
    ((copyR.disjointPair mid).comp (copyR.disjointPair (mul n N)))
  refine ⟨R,p,by convert d using 1; ring,?_,?_⟩
  · refine v.trans ((?_ : _ ≤ w (r+n)).trans (bound (r+n)))
    simp only [Fintype.card_sum,Fintype.card_fin] at v ⊢
    let u := X*6^Y
    have copyFirst : (r+(r+n))*u ≤ 2*(r+n)*u := Nat.mul_le_mul_right _ (by omega)
    have copyNext : r*u+(n*u+r*u) ≤ 2*(r+n)*u := by
      rw [← Nat.add_mul,← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    have fit : width n ≤ M*(r+n+4)^F := (cap n).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    dsimp only [w]
    dsimp only [u] at copyFirst copyNext
    omega
  · intro ψ
    rw [act]
    apply congrArg cleanInput
    apply congrArg (fun h => ψ ∘ writeMove h)
    funext x j
    rcases j with j|j
    · rfl
    · let bits := modExpBits n N a (x ∘ Sum.inl)
      let y : Words n → Bool := Sum.elim bits (x ∘ Sum.inr)
      let z := (wordValue (x ∘ Sum.inr)).toNat
      let e := a^(wordValue (x ∘ Sum.inl)).toNat
      change guardedMul n N y j = _
      have eword : (wordValue bits).toNat = e%N :=
        word_bits_toNat' _ _ ((Nat.mod_lt _ pos).trans_le upper)
      unfold guardedMul modExpMulWord
      change (if z < N then modularMul n N y j else x (.inr j)) =
        (if z < N then (z*e%N).testBit j.val else x (.inr j))
      rw [modularMul_correct n N y pos upper]
      change (if z < N then ((wordValue bits).toNat*z%N).testBit j.val else x (.inr j)) = _
      rw [eword,Nat.mod_mul_mod,mul_comm e z]

/-- Catalyst-free coprime modular exponentiation in place. The returned
inverse base specifies the permutation read by the exact ket action. -/
theorem native_modExpMul_inplace : ∃ D C E, ∀ r n N a : ℕ, 0 < N → N ≤ 2^n → a.Coprime N →
    ∃ (b : ℕ) (R : Paper.Composition.Register) (p : Program ((Fin r ⊕ Fin n) ⊕ R.Wire)),
      Function.LeftInverse (modExpMulWord (r := r) n N b) (modExpMulWord n N a) ∧
      Function.RightInverse (modExpMulWord (r := r) n N b) (modExpMulWord n N a) ∧
      depth p ≤ D ∧ Fintype.card ((Fin r ⊕ Fin n) ⊕ R.Wire) ≤ C*(r+n+4)^E ∧
      ∀ ψ, run p (cleanInput ψ) = cleanInput (ψ ∘ modExpMulWord n N b) := by
  obtain ⟨D,C,E,h⟩ := modExpMulWord_clean
  let w (s : ℕ) := 2*s+2*(C*(s+4)^E)
  have pw : AbsoluteCollapse.PolynomialWidth w := by
    unfold w
    crt_poly
  obtain ⟨A,B,cap⟩ := pw
  refine ⟨2*D+3,A,B,fun r n N a pos upper co => ?_⟩
  obtain ⟨b,inv,sur⟩ := modExpMulWord_coprime (r := r) n N a pos upper co
  obtain ⟨R,p,dp,wp,hp⟩ := h r n N a pos upper
  obtain ⟨S,q,dq,wq,hq⟩ := h r n N b pos upper
  let W := Fin r ⊕ Fin n
  let swap := Circuit.Reversible.swapRegisters (A := W)
  let A : Paper.Composition.Register := ⟨W ⊕ (R.Wire ⊕ S.Wire),inferInstance,inferInstance⟩
  refine ⟨b,A,ReversibleWrites.ofWrites p q swap,inv,sur,?_,?_,?_⟩
  · unfold ReversibleWrites.ofWrites
    rw [show depth ((onSharedData (p ++ parallel swap ([] : Program R.Wire)) q).map
      (Layer.rename (Equiv.sumAssoc _ _ _).toEmbedding)) =
        depth (onSharedData (p ++ parallel swap ([] : Program R.Wire)) q) from List.length_map _]
    rw [onSharedData_depth]
    rw [show depth (p ++ parallel swap ([] : Program R.Wire)) = depth p + depth (parallel swap ([] : Program R.Wire))
      from List.length_append,parallel_depth]
    have sd : max (depth swap) (depth ([] : Program R.Wire)) = 3 := rfl
    rw [sd]
    omega
  · change Fintype.card (W ⊕ (W ⊕ (R.Wire ⊕ S.Wire))) ≤ _
    refine (show _ ≤ w (r+n) from ?_).trans (cap (r+n))
    simp only [W,Fintype.card_sum,Fintype.card_fin,w]
    omega
  · intro ψ
    apply ReversibleWrites.ofWrites_exact p q swap _ _ inv sur
    · intro φ
      rw [hp]
      congr 2
      funext x i
      cases i <;> simp [writeMove,CoherentWrite.move,CoherentWrite.controls]
    · intro φ
      rw [hq]
      congr 2
      funext x i
      cases i <;> simp [writeMove,CoherentWrite.move,CoherentWrite.controls]
    · exact fun φ => funext (Circuit.Reversible.swap_action φ)

/-- Coprime in-place modular exponentiation at 144 fanout clocks and
with a bounded-arity realization at the same T-depth cap. -/
theorem exact_modExpMul_144 : ∃ K C E, ∀ r n N a : ℕ, 0 < N → N ≤ 2^n → a.Coprime N →
    ∃ (b : ℕ) (R : Paper.Composition.Register) (p q : Program ((Fin r ⊕ Fin n) ⊕ R.Wire)),
      Function.LeftInverse (modExpMulWord (r := r) n N b) (modExpMulWord n N a) ∧
      Function.RightInverse (modExpMulWord (r := r) n N b) (modExpMulWord n N a) ∧
      Clean p (· ∘ modExpMulWord n N b) ∧ depth p ≤ 144 ∧
      FanoutExpansion.OrdinaryProgram q ∧ Clean q (· ∘ modExpMulWord n N b) ∧
      FanoutExpansion.tClocks q ≤ 144 ∧ depth q ≤ K*Nat.clog 2 (r+n+4) ∧
      Fintype.card ((Fin r ⊕ Fin n) ⊕ R.Wire) ≤ C*(r+n+4)^E := by
  obtain ⟨D,A,B,source⟩ := native_modExpMul_inplace
  let compiler := Manuscript.DepthCompiler.direct144
  let width (s : ℕ) := A*(s+4)^B
  have poly : AbsoluteCollapse.PolynomialWidth width := ⟨A,B,fun _ => le_rfl⟩
  obtain ⟨C,E,bound⟩ := (native_spread_width_polynomial compiler D).comp poly
  refine ⟨144*(2*(Nat.clog 2 C+E)+1),C,E,fun r n N a pos upper co => ?_⟩
  obtain ⟨b,R,p,inv,sur,d,w,act⟩ := source r n N a pos upper co
  obtain ⟨S,v,⟨z,hz,h⟩,dv,wv⟩ := CompilerCompression.native compiler R p _ (width (r+n)) D w d act
  have fit := wv.trans (bound (r+n))
  obtain ⟨q,ord,t,dq,eq⟩ := logarithmic_expansion v 144 C E (r+n) dv fit
  exact ⟨b,S,v,q,inv,sur,⟨z,hz,h⟩,dv,ord,⟨z,hz,fun ψ => (eq _).trans (h ψ)⟩,t,dq,fit⟩

end
end DepthReduction.Exact.ShorModExp

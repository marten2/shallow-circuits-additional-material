module

public import DepthReduction.Uniform.ShorProductPrimeQuery
public import DepthReduction.Uniform.ShorWideArithmetic

/-! # Source-derived auxiliary basis dimensions

The factor matrix's unary header and the original tape length
determine the exact width bound used in binary extraction. The
requested bit then determines the total number of auxiliary primes.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductCoefficientBasis

open CircuitCode SerializedScan ShorArithmeticTape ShorCRTBankQuery ShorPowerTape ShorWideArithmetic
open ShorProductPrimeQuery

def logPorts : Fin 2 ↪ Fin 5 := Fin.natAddEmb 3

/-- Registers one and two retain the factor count and row width.
The placed power scanner computes the logarithm in registers three and four. -/
def operandWidthScan : Code 5 :=
  .seq (unary 0 1) (.seq (unary 0 2)
    (.seq (redirectCode (.const 2) (powerScan.place logPorts))
      (.set 0 (.arith .add (.arith .add (.reg 4) (.const 1)) (.arith .mul (.reg 1) (.reg 2))))))

def operandWidth : Query := .counter ⟨4,1,operandWidthScan⟩

theorem operandWidth_factorTape_eval {r w : ℕ} (bits : Fin r × Fin w → Bool)
    (tail : List Bool) (position : ℕ) :
    let t := factorTape bits tail
    operandWidth.eval t position = t.length.log2+1+r*w := by
  let t := factorTape bits tail
  let L := t.length
  let cap := (L+2)^2
  have len : L = r+w+2+r*w+tail.length := factorTape_length bits tail
  have big : 2*L+2 < cap := by dsimp [cap]; rw [pow_two]; nlinarith
  have h : 0 < cap := by omega
  let z : Fin 5 → Fin cap := fun _ => ⟨0,h⟩
  let a := (unary 0 1).run h t position z
  let b := (unary 0 2).run h t position a
  let suffix := List.ofFn (bits ∘ (finProdFinEquiv : (Fin r × Fin w) ≃ Fin (r*w)).symm) ++ tail
  obtain ⟨a0,a1,af⟩ := unary_correct t position (by omega) z 0 1 (by decide) []
    (putNat w ++ suffix) r (by simp [t,factorTape,suffix,List.append_assoc]) (by omega) rfl
  obtain ⟨_,b2,bf⟩ := unary_correct t position (by omega) a 0 2 (by decide) (putNat r)
    suffix w (by simp [t,factorTape,suffix,List.append_assoc]) (by omega)
    (by simpa only [List.length_nil,Nat.zero_add] using a0)
  have b1 : (b 1).val = r := (congrArg Fin.val (bf 1 (by decide) (by decide))).trans a1
  have b2' : (b 2).val = w := b2
  have sub : b ∘ logPorts = fun _ => ⟨0,h⟩ := by
    funext j
    fin_cases j
    · exact (bf 3 (by decide) (by decide)).trans (af 3 (by decide) (by decide))
    · exact (bf 4 (by decide) (by decide)).trans (af 4 (by decide) (by decide))
  let s := (redirectCode (.const 2) (powerScan.place logPorts)).run h t position b
  have redirected : s = (powerScan.place logPorts).run h t 2 b :=
    redirectCode_run _ _ _ _ _ _ _ (fun _ => rfl)
  have ⟨inside,outside⟩ := Code.run_place logPorts h t 2 b powerScan
  have off (j : Fin 5) (small : j.val < 3) : j ∉ Set.range logPorts := by
    rintro ⟨i,hi⟩
    have e : 3+i.val = j.val := congrArg Fin.val hi
    omega
  have s1 : (s 1).val = r := by
    rw [redirected,outside 1 (off 1 (by decide))]
    exact b1
  have s2 : (s 2).val = w := by
    rw [redirected,outside 2 (off 2 (by decide))]
    exact b2'
  have s4 : (s 4).val = L.log2 := by
    have e := congrFun inside (1 : Fin 2)
    change ((powerScan.place logPorts).run h t 2 b) 4 = _ at e
    rw [redirected,e,sub,Nat.log2_eq_log_two]
    have spec := maximalExponentQuery_eval t 2 le_rfl (by change 2 ≤ L; omega)
    exact spec
  have logFits : L.log2 ≤ L := Nat.log2_le_self L
  change (((((s 4).val+(1%cap))%cap)+(((s 1).val*(s 2).val)%cap))%cap) = _
  rw [s1,s2,s4,Nat.mod_eq_of_lt (show 1 < cap by omega),
    Nat.mod_eq_of_lt (show L.log2+1 < cap by omega),
    Nat.mod_eq_of_lt (show r*w < cap by omega),
    Nat.mod_eq_of_lt (show L.log2+1+r*w < cap by omega)]

/-- The exact width bound for the selected and scaled product. -/
theorem operandWidth_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (position : ℕ) :
    let t := operandTape factors divisor
    operandWidth.eval t position = t.length.log2+1+r*w :=
  operandWidth_factorTape_eval _ _ position

def countFromWidth : Query :=
  .counter ⟨0,1,.set 0 (.arith .mul (.arith .add .position (.const 1)) .length)⟩

private theorem countFromWidth_eval (t : Input) (bit : ℕ) (fits : bit ≤ t.length) :
    countFromWidth.eval t bit = (bit+1)*t.length := by
  let L := t.length
  let c := (L+2)^2
  have big : L+1 < c := by dsimp [c]; rw [pow_two]; nlinarith
  have prod : (bit+1)*L < c := calc
    _ ≤ (L+1)*L := Nat.mul_le_mul_right _ (by omega)
    _ < c := by dsimp [c]; rw [pow_two]; nlinarith
  change (((bit%c+1%c)%c)*(L%c))%c = _
  rw [Nat.mod_eq_of_lt (show bit < c by omega), Nat.mod_eq_of_lt (show 1 < c by omega),
    Nat.mod_eq_of_lt (show bit+1 < c by omega), Nat.mod_eq_of_lt (show L < c by omega),
    Nat.mod_eq_of_lt prod]

/-- Request at bit j and get j+1 prime blocks of the checked width. -/
def operandBasisCount : Query :=
  .pullback countFromWidth operandWidth (.counter ⟨0,1,.skip⟩)

theorem operandBasisCount_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (bit : ℕ) (fits : bit ≤ (operandTape factors divisor).length.log2+1+r*w) :
    let t := operandTape factors divisor
    operandBasisCount.eval t bit = (bit+1)*(t.length.log2+1+r*w) := by
  let t := operandTape factors divisor
  let v : Input := ⟨operandWidth.eval t 0, fun _ => false⟩
  have length : v.length = t.length.log2+1+r*w := operandWidth_eval factors divisor 0
  change countFromWidth.eval v bit = _
  rw [countFromWidth_eval v bit (by rwa [length]), length]

theorem operandBasisDimensions_workspace (n : ℕ) :
    operandWidth.workspaceBits n ≤ operandWidth.workWords*operandWidth.workDegree*Nat.clog 2 (n+2) ∧
      operandBasisCount.workspaceBits n ≤ operandBasisCount.workWords*operandBasisCount.workDegree*Nat.clog 2 (n+2) :=
  ⟨operandWidth.workspaceBits_le n,operandBasisCount.workspaceBits_le n⟩


def basisTwo : Query := .counter ⟨0,1,.set 0 (.const 2)⟩

def basisZero : Query := .counter ⟨0,1,.skip⟩

def basisOne : Query := .counter ⟨0,1,.set 0 (.const 1)⟩

/-- The cutoff is zero, so the compact header uses the first odd primes.
Its length is the requested prime count plus the two unary delimiters. -/
def operandPoolLength : Query := .arithAt .add operandBasisCount basisTwo

def addressPower : ℕ → Expr 1
  | 0 => .const 1
  | d+1 => .arith .mul (addressPower d) (.arith .add .length (.const 2))

private theorem addressPower_eval (t : Input) (pos d cap : ℕ) (h : 0 < cap)
    (s : Fin 1 → Fin cap) (big : t.length+2 < cap) (fits : (t.length+2)^d < cap) :
    ((addressPower d).eval h t pos s).val = (t.length+2)^d := by
  induction d with
  | zero =>
    simp [addressPower, Expr.eval, Nat.mod_eq_of_lt (show 1 < cap by omega)]
  | succ d ih =>
    have prev : (t.length+2)^d < cap :=
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ d)).trans_lt fits
    change (((addressPower d).eval h t pos s).val*((t.length%cap+2%cap)%cap))%cap = _
    rw [ih prev,Nat.mod_eq_of_lt (show t.length < cap by omega),
      Nat.mod_eq_of_lt (show 2 < cap by omega),Nat.mod_eq_of_lt big,← pow_succ,Nat.mod_eq_of_lt fits]

def poolDecode (op : Arith) : Query :=
  .counter ⟨0,operandPoolLength.outputDegree+2,.set 0
    (.arith op .position (addressPower operandPoolLength.outputDegree))⟩

private theorem poolDecode_eval (t : Input) (request offset : ℕ)
    (index : request < (t.length+2)^2)
    (off : offset < (t.length+2)^operandPoolLength.outputDegree) :
    let address := Query.requestAddress 2 operandPoolLength.outputDegree t.length request offset
    (poolDecode .div).eval t address = request ∧ (poolDecode .mod).eval t address = offset := by
  let a := t.length+2
  let k := operandPoolLength.outputDegree
  let pos := Query.requestAddress 2 k t.length request offset
  let cap := a^(k+3)
  have h : 0 < cap := Nat.pow_pos (by dsimp [a]; omega)
  have power (d : ℕ) (small : d < k+3) : a^d < cap :=
    Nat.pow_lt_pow_right (by dsimp [a]; omega) small
  have fits : pos < cap :=
    (Query.requestAddress_lt (degree := 2) (request := request) off).trans (power _ (by omega))
  have aCap : a < cap := by simpa only [pow_one] using power 1 (by omega)
  have indexCap := index.trans (power 2 (by omega))
  have offsetCap := off.trans (power k (by omega))
  have dec := Query.requestAddress_decode (degree := 2) (request := request) off
  have l : pos/a^k = request := dec.1.trans (Nat.mod_eq_of_lt index)
  have r : pos%a^k = offset := dec.2
  let z : Fin 1 → Fin cap := fun _ => ⟨0,h⟩
  have stride : ((addressPower k).eval h t pos z).val = a^k :=
    addressPower_eval t pos k cap h z aCap (power _ (by omega))
  change (((pos%cap)/((addressPower k).eval h t pos z).val)%cap = request) ∧
    (((pos%cap)%((addressPower k).eval h t pos z).val)%cap = offset)
  rw [stride,Nat.mod_eq_of_lt fits,l,r,Nat.mod_eq_of_lt indexCap,Nat.mod_eq_of_lt offsetCap]
  exact ⟨rfl,rfl⟩

def operandPoolBit : Query :=
  let off := poolDecode .mod
  let original := poolDecode .div
  let count := .reindex operandBasisCount original
  .arithAt .mul (.arithAt .less basisZero off) (.arithAt .less off (.arithAt .add count basisOne))

def operandPoolTape (t : Input) (request : ℕ) : Input :=
  ⟨operandPoolLength.eval t (request%(t.length+2)^2),
    fun j => (operandPoolBit.eval t
      (Query.requestAddress 2 operandPoolLength.outputDegree t.length request j.val)).testBit 0⟩

/-- A virtual tape of the shape expected by the auxiliary prime and
basis-product generators, from the original operand tape and bit alone. -/
theorem operandPoolTape_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (bit : ℕ) (fits : bit ≤ (operandTape factors divisor).length.log2+1+r*w) :
    let t := operandTape factors divisor
    let width := t.length.log2+1+r*w
    operandPoolTape t bit = poolHeader 0 ((bit+1)*width) := by
  let t := operandTape factors divisor
  let width := t.length.log2+1+r*w
  let n := (bit+1)*width
  let out := operandPoolTape t bit
  let head := poolHeader 0 n
  have tsize : t.length = r+w+3+r*w+2*b := operandTape_length factors divisor
  have bitFit : bit < (t.length+2)^2 := by
    have l := Nat.log2_le_self t.length
    have widthFit : width ≤ 2*t.length+1 := by dsimp [width]; omega
    change bit ≤ width at fits
    rw [pow_two]
    nlinarith
  have num : operandBasisCount.eval t bit = n := operandBasisCount_eval factors divisor bit fits
  have length : out.length = n+2 := by
    change operandPoolLength.eval t (bit%(t.length+2)^2) = _
    rw [Nat.mod_eq_of_lt bitFit]
    change operandBasisCount.eval t bit + 2%(t.length+2)^2 = _
    rw [num,Nat.mod_eq_of_lt (by rw [pow_two]; nlinarith : 2 < (t.length+2)^2)]
  have headLen : head.length = n+2 := by simp [head,poolHeader,Input.ofList,putNat]
  apply Input.eq_of_read (length.trans headLen.symm)
  intro j
  by_cases inRange : j < n+2
  · have inside : j < out.length := by rwa [length]
    have inne : j < head.length := by rwa [headLen]
    have capacity : j < (t.length+2)^operandPoolLength.outputDegree := by
      have value := operandPoolLength.eval_lt t bit
      change operandPoolLength.eval t (bit%(t.length+2)^2) = n+2 at length
      rw [Nat.mod_eq_of_lt bitFit] at length
      rw [length] at value
      exact inRange.trans value
    obtain ⟨rReq,rOff⟩ := poolDecode_eval t bit j bitFit capacity
    let pos := Query.requestAddress 2 operandPoolLength.outputDegree t.length bit j
    have zero : basisZero.eval t pos = 0 := rfl
    have one : basisOne.eval t pos = 1 := by
      change 1%(t.length+2)^2 = _
      apply Nat.mod_eq_of_lt
      rw [pow_two]
      nlinarith
    have eval : operandPoolBit.eval t pos = (if 0 < j then 1 else 0)*(if j < n+1 then 1 else 0) := by
      unfold operandPoolBit
      simp only [Query.eval, Arith.eval]
      change (if basisZero.eval t pos < (poolDecode .mod).eval t pos then 1 else 0)*
        (if (poolDecode .mod).eval t pos < operandBasisCount.eval t ((poolDecode .div).eval t pos)+
          basisOne.eval t pos then 1 else 0) = _
      rw [show (poolDecode .mod).eval t pos = j from rOff,
        show (poolDecode .div).eval t pos = bit from rReq,zero,one,num]
    rw [Input.read,dite_eq_left inside,Input.read,dite_eq_left inne]
    have inList : j < (false :: (List.replicate n true ++ [false])).length := inne
    change (operandPoolBit.eval t pos).testBit 0 = (false :: (List.replicate n true ++ [false]))[j]'inList
    rw [eval]
    cases j with
    | zero => simp
    | succ j =>
      simp only [Nat.zero_lt_succ, ite_true, one_mul, List.getElem_cons_succ, Nat.succ_lt_succ_iff]
      by_cases hi : j < n
      · rw [ite_eq_left hi,List.getElem_append_left (by simpa using hi),List.getElem_replicate]
        rfl
      · have jn : j = n := by omega
        subst j
        rw [ite_eq_right (Nat.lt_irrefl _),List.getElem_append_right (by simp)]
        simp
  · have left : ¬ j < out.length := by rwa [length]
    have right : ¬ j < head.length := by rwa [headLen]
    rw [Input.read,dite_eq_right left,Input.read,dite_eq_right right]

end DepthReduction.Uniform.ShorProductCoefficientBasis

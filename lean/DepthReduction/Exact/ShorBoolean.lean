module

public import DepthReduction.Exact.ShorReconstruction
public import DepthReduction.Exact.ThresholdArithmetic

/-! # Boolean threshold-network certificate for internal CRT products -/

@[expose] public section

namespace DepthReduction.Exact.ShorModExp

open Circuit ThresholdLayer ThresholdLayer.Network CatalyticQFT DyadicCatalysis SubtractionPreparation
open SmallRegister
open AbsoluteCollapse (PolynomialWidth)

noncomputable section

def selectedResidueFan (r Q : ℕ) := r*(Q+(r*Q+1)*Q)+2

theorem selected_residue_network {r s : ℕ} (a : Fin r → ℕ) (p e : Fin s → ℕ) (b Q : ℕ)
    (hp : ∀ i, (p i).Prime ∧ p i ≠ 2 ∧ p i^e i ≤ Q) :
    Implements (selectedResidueBits a (fun i => p i^e i) b) 3
      (s*b*(2*selectedResidueFan r Q)) (selectedResidueFan r Q) := by
  classical
  let q (i : Fin s) := p i^e i
  have ecap (i : Fin s) : e i ≤ Q :=
    (Nat.lt_two_pow_self (n := e i)).le.trans
      ((Nat.pow_le_pow_left (hp i).1.two_le _).trans (hp i).2.2)
  choose v u hv hu table act using fun i : Fin s =>
    selected_product_odd_prime_power a (p i) (e i) (hp i).1 (hp i).2.1
  let base := r*Q+1
  let weight (o : Fin s × Fin b) (j : Fin r) := v o.1 j+base*u o.1 j
  let truth (o : Fin s × Fin b) (y : ℕ) := (table o.1 (y%base) (y/base)).val.testBit o.2.val
  let cap := Q+base*Q
  have bound (o : Fin s × Fin b) : (∑ j, weight o j) ≤ r*cap := by
    calc
      _ ≤ ∑ _j : Fin r, cap := by
        apply Finset.sum_le_sum
        intro j _
        exact Nat.add_le_add ((hv o.1 j).trans (ecap o.1))
          (Nat.mul_le_mul_left _ ((hu o.1 j).le.trans (hp o.1).2.2))
      _ = _ := by simp
  have net := implements_weightedTable (fun _ j => j) weight (r*cap) truth bound
  have eq : (fun x o => truth o (∑ j, weight o j*(x j).toNat)) =
      selectedResidueBits a q b := by
    funext x o
    let V := ∑ j : Fin r, if x j then v o.1 j else 0
    let B := ∑ j : Fin r, if x j then u o.1 j else 0
    obtain ⟨leV,_,res⟩ := act o.1 x
    have vle : V < base :=
      (leV.trans (Nat.mul_le_mul_left r (ecap o.1))).trans_lt (Nat.lt_succ_self _)
    have packed : (∑ j, weight o j*(x j).toNat) = V+base*B := by
      dsimp only [V,B]
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      cases x j <;> simp [weight]
    have top : (V+base*B)/base = B := by
      rw [Nat.add_mul_div_left V B (Nat.succ_pos _ : 0 < base),Nat.div_eq_of_lt vle,Nat.zero_add]
    simp only [truth,packed,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt vle,top]
    rw [← (show (selectedProduct a x : ZMod (q o.1)) = table o.1 V B from res),ZMod.val_natCast]
    rfl
  rw [eq] at net
  simpa only [Fintype.card_prod,Fintype.card_fin,selectedResidueFan,cap,base] using net

theorem reconstruction_arm_network {s : ℕ} (q : Fin s → ℕ) (pair : Pairwise (fun i j => (q i).Coprime (q j)))
    (b h n D N Q : ℕ) (sizes : ∀ i, 0 < q i ∧ q i ≤ Q) :
    Implements (reconstructionArmBits q pair b h n D N) 3
      (s*(h+n)*(2*(b*Q+2))) (b*Q+2) := by
  let O := Fin s × (Fin h ⊕ Fin n)
  let weight (o : O) (j : Fin b) := 2^j.val % q o.1
  let port (o : O) (j : Fin b) : Fin s × Fin b := (o.1,j)
  let truth (o : O) (x : ℕ) :=
    let u := maskCRTTable (q o.1) (maskCRTWeight q o.1) (x%q o.1) (maskCRTWeight_coprime q pair o.1)
    let v : ℕ := ⌈(D : ℝ)*(u : ℝ)/(q o.1 : ℝ)⌉₊
    let w := (u*maskCRTWeight q o.1) % N
    Sum.elim (fun i : Fin h => v.testBit i.val) (fun i : Fin n => w.testBit i.val) o.2
  have cap (o : O) : (∑ j, weight o j) ≤ b*Q := by
    calc
      _ ≤ ∑ _j : Fin b, Q := Finset.sum_le_sum fun j _ => (Nat.mod_lt _ (sizes o.1).1).le.trans (sizes o.1).2
      _ = _ := by simp
  have net := implements_weightedTable port weight (b*Q) truth cap
  have eq : (fun x o => truth o (∑ j, weight o j*(x (port o j)).toNat)) =
      reconstructionArmBits q pair b h n D N := by
    funext x o
    let a := wordValue (fun i => x (o.1,i))
    have num : (∑ j : Fin b, 2^j.val*(x (o.1,j)).toNat) = a.toNat := by
      have bits (j : Fin b) : x (o.1,j) = a.toNat.testBit j.val :=
        (congrFun ((wordEquiv b).apply_symm_apply (fun i => x (o.1,i))) j).symm
      simp only [bits]
      exact maskBinary_weight b a.toNat a.isLt
    have modEq : (∑ j : Fin b, weight o j*(x (port o j)).toNat) ≡ a.toNat [MOD q o.1] := by
      rw [← num]
      exact Nat.ModEq.sum (fun j _ => (Nat.mod_modEq (2^j.val) (q o.1)).mul Nat.ModEq.rfl)
    change truth o _ = truth o a.toNat
    unfold truth
    rw [show (∑ j : Fin b, weight o j*(x (port o j)).toNat) % q o.1 = a.toNat % q o.1 from modEq]
  rw [eq] at net
  simpa only [O,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin] using net

theorem reconstruction_correction_network (b d n M N : ℕ) :
    Implements (fun (x : Fin (b+d) → Bool) (j : Fin n) =>
      (-(((wordValue x).toNat/2^d : ℕ) : ZMod N)*(M : ZMod N)).val.testBit j.val)
      3 (n*(2*(b*2^b+2))) (b*2^b+2) := by
  let weight (_ : Fin n) (i : Fin b) := 2^i.val
  let port (_ : Fin n) (i : Fin b) : Fin (b+d) := ⟨i.val+d,Nat.add_lt_add_right i.isLt _⟩
  let table (j : Fin n) (a : ℕ) := (-(a : ZMod N)*(M : ZMod N)).val.testBit j.val
  have cap (j : Fin n) : (∑ i : Fin b, weight j i) ≤ b*2^b := by
    calc
      _ ≤ ∑ _ : Fin b, 2^b := Finset.sum_le_sum (fun i _ => Nat.pow_le_pow_right (by decide : 0 < 2) i.isLt.le)
      _ = _ := by simp
  have net := implements_weightedTable port weight (b*2^b) table cap
  have eq : (fun (x : Fin (b+d) → Bool) j => table j (∑ i : Fin b, weight j i*(x (port j i)).toNat)) =
      fun x j => table j ((wordValue x).toNat/2^d) := by
    funext x j
    let v := wordValue (maskCRTHighWord b d x)
    have bits (i : Fin b) : x (port j i) = v.toNat.testBit i.val :=
      (congrFun ((wordEquiv b).apply_symm_apply (maskCRTHighWord b d x)) i).symm
    have count : (∑ i : Fin b, weight j i*(x (port j i)).toNat) = (wordValue x).toNat/2^d := by
      simp only [bits,weight]
      rw [maskBinary_weight _ _ v.isLt]
      exact maskCRTHighWord_value b d x
    rw [count]
  rw [eq] at net
  simpa only [Fintype.card_fin,table] using net

def sumFan (s w : ℕ) := sumWidth s w+s*(s+2)*(2*(s+2))+8

def finishNetWidth (s b d n w : ℕ) :=
  let h := b+d
  let a := s*n
  s*h+a+(sumWidth s h+h+2*a)+(n*(2*(b*2^b+2))+n+2*a)+((s+1)*w+sumWidth (s+1) w)

def finishNetFan (s b d w : ℕ) :=
  1+sumFan s (b+d)+(b*2^b+2)+sumFan (s+1) w

theorem reconstruction_finish_network (s b d n w M N : ℕ) :
    Implements (reconstructionFinish s b d n w M N) 43 (finishNetWidth s b d n w)
      (finishNetFan s b d w) := by
  let identity (i : ManyWords s n) : Option (ManyWords s n) := some i
  let read := Implements.wire identity
  have net := (Implements.wire (armSplit s (b+d) n)).comp
    (((manySum_network s (b+d)).both read).comp
      (((reconstruction_correction_network b d n M N).both read).comp
        ((Implements.wire (extendCorrection s n w)).comp (manySum_network (s+1) w))))
  have eq : (manySumFunction (s+1) w ∘
      (fun x j => ((extendCorrection s n w j).map x).getD false) ∘
      (fun x => Sum.elim
        (fun i : Fin n => (-(((wordValue (x ∘ Sum.inl)).toNat/2^d : ℕ) : ZMod N)*(M : ZMod N)).val.testBit i.val)
        (fun j => ((identity j).map (x ∘ Sum.inr)).getD false)) ∘
      (fun x => Sum.elim (manySumFunction s (b+d) (x ∘ Sum.inl))
        (fun j => ((identity j).map (x ∘ Sum.inr)).getD false)) ∘
      (fun x j => ((armSplit s (b+d) n j).map x).getD false)) = reconstructionFinish s b d n w M N := by
    funext x j
    simp [Function.comp_def,armSplit,identity,reconstructionFinish]
  simp only [Function.comp_assoc,eq] at net
  apply net.mono (by decide)
  · simp only [finishNetWidth,ManyWords,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    omega
  · unfold finishNetFan sumFan
    omega

def flagNetWidth (s w : ℕ) := 2*w+(s+1)*(2*(2*(w+1)+2))

theorem remainder_flag_network (s w N : ℕ) :
    Implements (remainderFlags s w N) 5 (flagNetWidth s w) (2*(w+1)+2) := by
  let ps (j : Fin (s+1)) := IntervalFlags.intervalPoly w (j.val*N) ((j.val+1)*N)
  have poly := implements_poly ps (2*(w+1)) w (fun j => (IntervalFlags.intervalPoly_bounds ..).2)
    (fun j => (IntervalFlags.intervalPoly_bounds ..).1)
  have r := Implements.stage (railsLayer w) 1 (fun _ => le_rfl)
  rw [railsLayer_value] at r
  have net := r.comp poly
  have eq : (fun x o => Bank.eval (ps o) x) ∘ IntervalFlags.literalValues = remainderFlags s w N := by
    funext x j
    change Bank.eval _ (IntervalFlags.literalValues x) = _
    unfold ps
    rw [IntervalFlags.intervalPoly_eval _ _ _ (Nat.mul_le_mul_right _ (Nat.le_succ _)),
      addressValue_toNat]
    rfl
  rw [eq] at net
  apply net.mono (by decide)
  · simp only [flagNetWidth,IntervalFlags.Literal,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.mul_comm w 2]
    exact le_rfl
  · omega

def remainderNetWidth (s w n : ℕ) := 8*w+n+(s+1)+flagNetWidth s w+addWidth w

def remainderNetFan (s w : ℕ) := s+1+2*(w+1)+2+(w+5)

theorem remainder_network (s w n N : ℕ) (hn : n ≤ w) :
    Implements (remainderRead s w n N hn) 22 (remainderNetWidth s w n) (remainderNetFan s w) := by
  let duplicate : Fin w ⊕ Fin w → Option (Fin w) := Sum.elim some some
  let take (j : Fin n) : Option (Words w) := some (.inr (Fin.castLE hn j))
  have keep := Implements.wire (some : Fin w → Option (Fin w))
  have hc (o : Fin w) : (correctionRows s w N).arity o ≤ s+1 := by
    change (correctionSupport s w N o).card ≤ s+1
    simpa only [Fintype.card_fin] using Finset.card_le_univ (correctionSupport s w N o)
  have net := (Implements.wire duplicate).comp
    ((keep.both (remainder_flag_network s w N)).comp
      ((keep.both (Implements.stage (correctionRows s w N) _ hc)).comp
        ((addition_network w).comp (Implements.wire take))))
  have eq : (fun x j => ((take j).map x).getD false) ∘ Subtraction.addition ∘
      (fun x => Sum.elim (fun i => ((some i : Option (Fin w)).map (x ∘ Sum.inl)).getD false)
        ((correctionRows s w N).value (x ∘ Sum.inr))) ∘
      (fun x => Sum.elim (fun i => ((some i : Option (Fin w)).map (x ∘ Sum.inl)).getD false)
        (remainderFlags s w N (x ∘ Sum.inr))) ∘
      (fun x i => ((duplicate i).map x).getD false) = remainderRead s w n N hn := by
    rfl
  simp only [Function.comp_assoc,eq] at net
  apply net.mono (by decide)
  · simp only [remainderNetWidth,Fintype.card_sum,Fintype.card_fin]; omega
  · unfold remainderNetFan
    omega

private def finishWidthBound (v : ℕ) :=
  v*v+v*v+(sumWidth v v+v+2*(v*v))+(v*(2*(v*v+2))+v+2*(v*v))+(v*v+sumWidth v v)

private def finishFanBound (v : ℕ) :=
  1+sumFan v v+(v*v+2)+sumFan v v

private def crtNetworkBudget (v : ℕ) :=
  v+1+v*v*(2*selectedResidueFan v v)+selectedResidueFan v v+
  v*(v+v)*(2*(v*v+2))+(v*v+2)+finishWidthBound v+finishFanBound v+
  remainderNetWidth v v v+remainderNetFan v v

private theorem crtNetworkBudget_poly : PolynomialWidth crtNetworkBudget := by
  unfold crtNetworkBudget finishWidthBound finishFanBound sumFan sumWidth addWidth
    remainderNetWidth remainderNetFan flagNetWidth selectedResidueFan
  dsimp only
  crt_poly

private theorem pow_clog_bound (m : ℕ) : 2^(Nat.clog 2 m) ≤ 2*(m+1) := by
  by_cases h : m ≤ 1
  · rw [Nat.clog_of_right_le_one h 2,pow_zero]
    omega
  · have c := Nat.clog_pos (b := 2) (by decide) (by omega : 1 < m)
    have lt := Nat.pow_pred_clog_lt_self 2 (x := m) (by omega)
    have eq : Nat.clog 2 m = (Nat.clog 2 m-1)+1 := by omega
    conv_lhs => rw [eq,pow_succ]
    exact (Nat.mul_le_mul_right 2 lt.le).trans (by omega)

set_option maxHeartbeats 1100000 in
/-- The explicit Boolean circuit implementing the internal CRT diagram
has constant depth and a uniform polynomial width and fan-in. -/
theorem selected_product_boolean_uniform :
    ∃ C E, ∀ {r : ℕ} (a : Fin r → ℕ) n N, 0 < N → N ≤ 2^n → (∀ i, a i ≤ 2^n) →
      Implements (fun x => modularBits n N (selectedProduct a x)) 71
        (C*(r+n+4)^E) (C*(r+n+4)^E) := by
  let box (v : ℕ) := 32*(v+4)^2
  have poly : PolynomialWidth box := by
    unfold box
    crt_poly
  obtain ⟨C,E,cap⟩ := crtNetworkBudget_poly.comp poly
  refine ⟨C,E,fun {r} a n N pos upper factors => ?_⟩
  let K := 2*(r*n+4)
  let s := oddBankSize K
  let b := Nat.clog 2 (K+1)
  let c := Nat.clog 2 (s+1)
  let d := c+2
  let h := c+1+d
  let w := n+c
  let p := oddBankPrime K
  let e := oddBankExponent K
  let q := oddBankModulus K
  let M := ∏ i, q i
  let v := box (r+n)
  have hK : 7 ≤ K := by dsimp [K]; omega
  have props (i : Fin s) := oddBankPrime_properties hK i
  have pair := oddBankModulus_coprime hK
  have selected := selected_residue_network a p e b K props
  have arms := reconstruction_arm_network q pair b h n (2^d) N K
    (fun i => ⟨Nat.pow_pos (props i).1.pos,(props i).2.2⟩)
  have finish := reconstruction_finish_network s (c+1) d n w M N
  have rem := remainder_network s w n N (Nat.le_add_right n c)
  have circuit := selected.comp (arms.comp (finish.comp rem))
  simp only [Function.comp_assoc] at circuit
  have correct : remainderRead s w n N (Nat.le_add_right n c) ∘
      reconstructionFinish s (c+1) d n w M N ∘ reconstructionArmBits q pair b h n (2^d) N ∘
      selectedResidueBits a (fun i => p i^e i) b =
        fun x => modularBits n N (selectedProduct a x) :=
    selectedCRTValue_correct a n N pos upper factors
  rw [correct] at circuit
  have sK : s ≤ K+1 := oddBankSize_bound K
  have bK : b ≤ K+1 := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := K+1)).le
  have cK : c ≤ s+1 := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := s+1)).le
  have kv : r+n+4*(K+3) ≤ v := by
    dsimp [v,box,K]
    nlinarith [Nat.zero_le (r*r),Nat.zero_le (n*n),Nat.zero_le (r*n)]
  have rv : r ≤ v := by omega
  have nv : n ≤ v := by omega
  have Kv : K ≤ v := by omega
  have sv1 : s+1 ≤ v := by omega
  have sv : s ≤ v := by omega
  have bv : b ≤ v := by omega
  have cv : c+1 ≤ v := by omega
  have hv : h ≤ v := by dsimp [h,d]; omega
  have wv : w ≤ v := by dsimp [w]; omega
  have cp : 2^(c+1) ≤ v := by
    have first := Nat.mul_le_mul_right 2 (pow_clog_bound (s+1))
    rw [← pow_succ] at first
    exact first.trans (by omega)
  have fan1 : selectedResidueFan r K ≤ selectedResidueFan v v := by
    unfold selectedResidueFan
    gcongr
  have fan2 : b*K+2 ≤ v*v+2 := by gcongr
  have sumW_mono {s w : ℕ} (hs : s ≤ v) (hw : w ≤ v) : sumWidth s w ≤ sumWidth v v := by
    unfold sumWidth addWidth
    dsimp only
    gcongr
  have sumF_mono {s w : ℕ} (hs : s ≤ v) (hw : w ≤ v) : sumFan s w ≤ sumFan v v := by
    have hw' := sumW_mono hs hw
    unfold sumFan
    gcongr
  have finishW : finishNetWidth s (c+1) d n w ≤ finishWidthBound v := by
    have first := sumW_mono sv hv
    have second := sumW_mono sv1 wv
    unfold finishNetWidth finishWidthBound
    dsimp only
    gcongr
  have finishF : finishNetFan s (c+1) d w ≤ finishFanBound v := by
    have first := sumF_mono sv hv
    have second := sumF_mono sv1 wv
    unfold finishNetFan finishFanBound
    gcongr
  have remW : remainderNetWidth s w n ≤ remainderNetWidth v v v := by
    unfold remainderNetWidth flagNetWidth addWidth
    gcongr
  have remF : remainderNetFan s w ≤ remainderNetFan v v := by
    unfold remainderNetFan
    omega
  have totalW : s*b*(2*selectedResidueFan r K) +
      (s*(h+n)*(2*(b*K+2))+(finishNetWidth s (c+1) d n w+remainderNetWidth s w n)) ≤ crtNetworkBudget v := by
    have w1 : s*b*(2*selectedResidueFan r K) ≤ v*v*(2*selectedResidueFan v v) := by gcongr
    have w2 : s*(h+n)*(2*(b*K+2)) ≤ v*(v+v)*(2*(v*v+2)) := by gcongr
    unfold crtNetworkBudget
    omega
  have totalF : max (selectedResidueFan r K)
      (max (b*K+2) (max (finishNetFan s (c+1) d w) (remainderNetFan s w))) ≤ crtNetworkBudget v := by
    unfold crtNetworkBudget
    omega
  exact circuit.mono (by decide) (totalW.trans (cap (r+n))) (totalF.trans (cap (r+n)))

/-- The internal Boolean threshold construction supplies the original
modular-product network interface uniformly over all fixed residues. -/
theorem internal_modular_product_networks : Nonempty ModularProductNetworks := by
  obtain ⟨C,E,build⟩ := selected_product_boolean_uniform
  refine ⟨⟨72,E+C+1,?_⟩⟩
  intro r n N a low high factors
  obtain ⟨p,d,act⟩ := build a n N (by omega) high (fun i => (factors i).le.trans high)
  let base := r+n+4
  let m := base^(E+C+1)
  have mpos : 0 < m := Nat.pow_pos (by omega)
  have large : base ≤ m := by
    simpa only [pow_one] using
      Nat.pow_le_pow_right (by omega : 0 < base) (show 1 ≤ E+C+1 by omega)
  have fit : C*base^E ≤ m := by
    have cb : C ≤ base^C := (Nat.lt_two_pow_self (n := C)).le.trans
      (Nat.pow_le_pow_left (by omega) _)
    calc
      _ ≤ base^C*base^E := Nat.mul_le_mul_right _ cb
      _ = base^(E+C) := by rw [← pow_add,Nat.add_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
  have hr : r ≤ m := (by omega : r ≤ base).trans large
  have hn : n ≤ m := (by omega : n ≤ base).trans large
  let p' := p.widen fit fit
  obtain ⟨net,nd,na,hnet⟩ := p'.to_padded mpos (Fin.castLEEmb hr) (Fin.castLEEmb hn)
  refine ⟨m,m,hr,hn,net,le_rfl,le_rfl,?_,na,fun x j => ?_⟩
  · exact nd.trans (by simpa only [p',widen_length] using Nat.add_le_add_right d 1)
  · change evaluate net (fun i : Fin m => if h : i.val < r then x ⟨i.val,h⟩ else false)
        (Fin.castLEEmb hn j) = _
    rw [hnet,widen_apply]
    have start : (fun (i : Fin m) => if h : i.val < r then x ⟨i.val,h⟩ else false) ∘
        Fin.castLEEmb hr = x := by
      funext i
      change (if h : i.val < r then x ⟨i.val,h⟩ else false) = x i
      rw [dite_eq_left i.isLt]
    rw [start,act]

/-- A choice of the proved internal layered Boolean circuit family. -/
def internalNetworks : ModularProductNetworks :=
  Classical.choice internal_modular_product_networks

end
end DepthReduction.Exact.ShorModExp

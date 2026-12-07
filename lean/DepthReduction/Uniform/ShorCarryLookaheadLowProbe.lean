module

public import DepthReduction.Uniform.ShorCarryLookaheadJoin
public import DepthReduction.Uniform.SerializedCircuitRoute
public import DepthReduction.Exact.WeightProbe

/-! # Emit the lowest weight probe directly by row parity

The lowest probe of the full-weight test is parity modulo two. It has
no signed-coset work and no workspace on the physical chart. Higher
probe bits or another exact test are needed for general conjunctions.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorCarryLookaheadLowProbe

open Circuit CircuitCode NativeBank ShorUniform
open ShorCarryLookahead ShorParityEmit TerminalSource TerminalSeedSerialize
open ShorFrameSerial ShorWideCorrectionTape SerializedCircuitRoute SerializedCircuitSerial
open ShorIntervalSource (idleFrame idleFrame_output parallelFrame parallelFrame_output)

noncomputable section

abbrev rows (n : ℕ) := n*n
abbrev arity (n : ℕ) := n+1
abbrev width (n : ℕ) := factorWidth n+rows n

def flipRectangle (a r : ℕ) : Fin (a*r) ≃ Fin (r*a) :=
  (finProdFinEquiv : Fin a × Fin r ≃ Fin (a*r)).symm.trans
    ((Equiv.prodComm _ _).trans finProdFinEquiv)

private theorem divmod (a r : ℕ) (u : Fin a) (v : Fin r) :
    (v.val+r*u.val)/r = u.val ∧ (v.val+r*u.val)%r = v.val := by
  have pos : 0 < r := Nat.zero_lt_of_lt v.isLt
  rw [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt v.isLt,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt v.isLt]
  exact ⟨rfl,rfl⟩

private theorem flipRectangle_value (a r : ℕ) (q : Fin (a*r)) :
    (flipRectangle a r q).val = (q.val%r)*a+q.val/r := by
  obtain ⟨⟨u,v⟩,rfl⟩ := (finProdFinEquiv : Fin a × Fin r ≃ Fin (a*r)).surjective q
  simp only [flipRectangle,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.prodComm_apply]
  change u.val+a*v.val = ((v.val+r*u.val)%r)*a+(v.val+r*u.val)/r
  rw [(divmod a r u v).1,(divmod a r u v).2]
  ring

/-- Transpose the incidence rectangle so that each carry term's factors
remain contiguous. The target register is unchanged. -/
@[no_expose] def chart (n : ℕ) : Fin (0+arity n*rows n+rows n) ≃ Fin (width n) :=
  (finCongr (by simp only [Nat.zero_add])).trans
    (finSumFinEquiv.symm.trans ((Equiv.sumCongr (flipRectangle (arity n) (rows n))
      (Equiv.refl _)).trans finSumFinEquiv))

def address (n j : ℕ) : ℕ :=
  if j < arity n*rows n then (j%rows n)*arity n+j/rows n
  else if j < width n then j else 0

private theorem chart_agree (n : ℕ) (q : Fin (0+arity n*rows n+rows n)) :
    address n q.val = (chart n q).val := by
  let e := (finSumFinEquiv : Fin (arity n*rows n) ⊕ Fin (rows n) ≃ Fin (arity n*rows n+rows n))
  let p := (finCongr (by simp only [Nat.zero_add]) : Fin (0+arity n*rows n+rows n) ≃
    Fin (arity n*rows n+rows n))
  let j := e.symm (p q)
  have hc : e j = p q := e.apply_symm_apply _
  have hs : (e j).val = q.val := congrArg Fin.val hc
  change address n q.val = (finSumFinEquiv
    ((Equiv.sumCongr (flipRectangle (arity n) (rows n)) (Equiv.refl _)) j)).val
  rcases j with i|i
  · change i.val = q.val at hs
    rw [← hs,address,ite_eq_left i.isLt]
    exact (flipRectangle_value _ _ _).symm
  · change arity n*rows n+i.val = q.val at hs
    rw [← hs,address,ite_eq_right (by omega)]
    have hw : width n = arity n*rows n+rows n := by simp only [width,factorWidth,Nat.mul_comm]
    have hi : arity n*rows n+i.val < width n := by rw [hw]; exact Nat.add_lt_add_left i.isLt _
    rw [ite_eq_left hi]
    change arity n*rows n+i.val = factorWidth n+i.val
    rw [Nat.mul_comm (arity n) (rows n)]

def program (n : ℕ) : Program (Fin (width n)) :=
  (nativeProgram 0 (arity n) (rows n)).map (Layer.rename (chart n).toEmbedding)

def layout (n : ℕ) : SourceWires 0 (arity n) (rows n) ≃ Fin (width n) :=
  (ShorParityEmit.layout 0 (arity n) (rows n)).trans (chart n)

def sumView (n : ℕ) : SourceWires 0 (arity n) (rows n) ≃
    Fin (factorWidth n) ⊕ Fin (rows n) :=
  (layout n).trans finSumFinEquiv.symm

@[simp] theorem sumView_target (n : ℕ) (j : Fin (rows n)) :
    sumView n (.inr (.inl j)) = .inr j := by
  apply (finSumFinEquiv : Fin (factorWidth n) ⊕ Fin (rows n) ≃ Fin (width n)).injective
  change finSumFinEquiv (finSumFinEquiv.symm (layout n (.inr (.inl j)))) = _
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  change (chart n (ShorParityEmit.layout 0 (arity n) (rows n) (.inr (.inl j)))).val =
    factorWidth n+j.val
  rw [← chart_agree,ShorParityEmit.layout_target,Nat.zero_add,address]
  have hi := j.isLt
  have hw : width n = arity n*rows n+rows n := by simp only [width,factorWidth,Nat.mul_comm]
  rw [ite_eq_right (by omega),ite_eq_left (by rw [hw]; omega)]
  simp [Nat.mul_comm]

@[simp] theorem sumView_factor (n : ℕ) (j : Fin ((arity n)*(rows n))) :
    sumView n (.inr (.inr j)) = .inl (flipRectangle (arity n) (rows n) j) := by
  apply (finSumFinEquiv : Fin (factorWidth n) ⊕ Fin (rows n) ≃ Fin (width n)).injective
  change finSumFinEquiv (finSumFinEquiv.symm (layout n (.inr (.inr j)))) = _
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  change (chart n (ShorParityEmit.layout 0 (arity n) (rows n) (.inr (.inr j)))).val = _
  rw [← chart_agree,ShorParityEmit.layout_occurrence,Nat.zero_add,address,ite_eq_left j.isLt]
  exact (flipRectangle_value _ _ _).symm


def rowInput (n : ℕ) (x : SourceWires 0 (arity n) (rows n) → Bool) (j : Fin (rows n)) :
    Fin (arity n) → Bool := fun k => x (.inr (.inr (finProdFinEquiv (k,j))))

/-- Both source banks and all phases agree with the arithmetic parity
of the factor row on arbitrary joint kets. -/
theorem program_action (n : ℕ) (ψ : Ket (SourceWires 0 (arity n) (rows n))) :
    run (program n) (relabel (layout n) ψ) =
      relabel (layout n) (fun x => ψ (Sum.elim (x ∘ Sum.inl) (
        Sum.elim (fun j => xor (x (.inr (.inl j)))
          (Exact.WeightProbe.weight (rowInput n x j)).bodd) (x ∘ Sum.inr ∘ Sum.inr)))) := by
  let e := ShorParityEmit.layout 0 (arity n) (rows n)
  change run (program n) (relabel (chart n) (relabel e ψ)) = _
  rw [program,rename_run,nativeProgram_action]
  funext y
  let x := (y ∘ chart n) ∘ e
  change ψ (Sum.elim (x ∘ Sum.inl) (LinearWriteFast.faninWord (target (arity n) (rows n))
    (x ∘ Sum.inr))) = ψ (Sum.elim (x ∘ Sum.inl) (Sum.elim
      (fun j => xor (x (.inr (.inl j))) (Exact.WeightProbe.weight (rowInput n x j)).bodd)
      (x ∘ Sum.inr ∘ Sum.inr)))
  congr 1
  funext j
  rcases j with h|(j|j)
  · rfl
  · simp only [Sum.elim_inr,Sum.elim_inl,LinearWriteFast.faninWord,Function.comp_apply]
    rw [parityAt_column]
    rfl
  · rfl

/-- The factor on the lowest probe of the full-weight test is the bit
of the number of zeros, rather than the bit of the number of ones. -/
theorem mismatch_low {u : ℕ} (x : Fin u → Bool) :
    (u-Exact.WeightProbe.weight x).bodd = xor u.bodd (Exact.WeightProbe.weight x).bodd := by
  let w := Exact.WeightProbe.weight x
  have hw : w ≤ u := Exact.WeightProbe.weight_le x
  have e := congrArg Nat.bodd (Nat.sub_add_cancel hw)
  change Nat.bodd (u-w+w) = Nat.bodd u at e
  rw [Nat.bodd_add] at e
  change Nat.bodd (u-w) = xor u.bodd w.bodd
  cases h : w.bodd <;> simp_all

/-- The native parity-and-offset replacement agrees exactly with
the lowest ideal probe coefficient, with no change to its resource. -/
theorem lowest_amplitude {u : ℕ} (x : Fin u → Bool) (b : Bool)
    (v : Exact.WeightProbe.Coset u 0 → Bool) :
    Exact.WeightProbe.amplitude 0 u x b v =
      if b = (u-Exact.WeightProbe.weight x).bodd then Exact.SumCoset.signed (u+1) 0 v else 0 := by
  let d := u-Exact.WeightProbe.weight x
  have h : (Exact.WeightProbe.weight x : ℤ)-u = -(d : ℤ) := by
    have le := Exact.WeightProbe.weight_le x
    omega
  have shift : (∑ i, Exact.WeightProbe.shifts 0 u x i) = -(d : ZMod 2) := by
    rw [Exact.WeightProbe.shift_total,h,Int.cast_neg,Int.cast_natCast]
  change _ = if b = d.bodd then _ else _
  cases hd : d.bodd with
  | false =>
    have zero_mod : d%2 = 0 := by
      rw [Nat.mod_two_of_bodd,hd]
      rfl
    have zero : (d : ZMod 2) = 0 :=
      (ZMod.natCast_eq_zero_iff ..).2 (Nat.dvd_of_mod_eq_zero zero_mod)
    have ez := congrFun (Exact.SumCoset.signed_shift_zero _ (shift.trans (by rw [zero,neg_zero]))) v
    change Exact.SumCoset.signed _ _ ((Exact.SumCoset.shift _).symm v) = _ at ez
    cases b <;> simp [Exact.WeightProbe.amplitude,Slots.H,Slots.phase,ez]
    linear_combination (2 * Exact.SumCoset.signed (u+1) 0 v) * Slots.scale_sq
  | true =>
    have one_mod : d%2 = 1 := by
      rw [Nat.mod_two_of_bodd,hd]
      rfl
    have one : (d : ZMod 2) = 1 := by
      rw [← ZMod.natCast_mod d 2,one_mod,Nat.cast_one]
    have half : -(d : ZMod 2) = Catalyst.Encoding.half 0 := by rw [one]; decide
    have eo := congrFun (Exact.SumCoset.signed_shift_half _ (shift.trans half)) v
    change Exact.SumCoset.signed _ _ ((Exact.SumCoset.shift _).symm v) = _ at eo
    cases b <;> simp [Exact.WeightProbe.amplitude,Slots.H,Slots.phase,eo]
    linear_combination (2 * Exact.SumCoset.signed (u+1) 0 v) * Slots.scale_sq

/-- Keeping only the first K probes of the existing weight test is
insufficient. At arity 2^K, the all-zero and all-one control inputs
induce exactly the same translated resource and hence the same
probe amplitudes in every retained probe. -/
theorem low_prefix_collision (K : ℕ) (k : Fin K) (b : Bool)
    (v : Exact.WeightProbe.Coset (2^K) k.val → Bool) :
    Exact.WeightProbe.amplitude k.val (2^K) (fun _ : Fin (2^K) => false) b v =
      Exact.WeightProbe.amplitude k.val (2^K) (fun _ : Fin (2^K) => true) b v := by
  let z : Fin (2^K) → Bool := fun _ => false
  let o : Fin (2^K) → Bool := fun _ => true
  let M := 2^(k.val+1)
  have hz : (2^K : ℕ) % M = 0 := Nat.mod_eq_zero_of_dvd
    (pow_dvd_pow 2 (Nat.succ_le_of_lt k.isLt))
  have cast : ((2^K : ℕ) : ZMod M) = 0 := by
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hz)
  have zshift : ∑ i, Exact.WeightProbe.shifts k.val (2^K) z i = 0 := by
    rw [Exact.WeightProbe.shift_total]
    change (((Exact.WeightProbe.weight z : ℤ) - (2^K : ℕ) : ℤ) : ZMod M) = 0
    simp only [Exact.WeightProbe.weight,z,Bool.toNat_false,Finset.sum_const_zero,
      Nat.cast_zero,zero_sub,Int.cast_neg,Int.cast_natCast,cast,neg_zero]
  have oshift : ∑ i, Exact.WeightProbe.shifts k.val (2^K) o i = 0 := by
    rw [Exact.WeightProbe.shift_total]
    simp [Exact.WeightProbe.weight,o]
  have ez := congrFun (Exact.SumCoset.signed_shift_zero _ zshift) v
  have eo := congrFun (Exact.SumCoset.signed_shift_zero _ oshift) v
  change Exact.SumCoset.signed _ _ ((Exact.SumCoset.shift _).symm v) = _ at ez eo
  change Exact.WeightProbe.amplitude _ _ z b v = Exact.WeightProbe.amplitude _ _ o b v
  unfold Exact.WeightProbe.amplitude
  congr 1
  funext c
  cases c <;> simp [ez,eo]

theorem program_depth (n : ℕ) : depth (program n) = 3 := by
  simpa only [program,depth,List.length_map] using nativeProgram_depth 0 (arity n) (rows n)

private def N := smallQuery
private def len : Query := .counter ⟨0,0,.set 0 .length⟩
private def add := Query.arithAt .add
private def mul := Query.arithAt .mul
private def div := Query.arithAt .div
private def mod := Query.arithAt .mod

private theorem len_eval (t : Input) (i : ℕ) : len.eval t i = t.length := by
  change t.length%(t.length+2)^1 = _
  rw [pow_one,Nat.mod_eq_of_lt (by omega)]

private def aSize := add len (N 1)
private def rSize := mul len len
private def fSize := mul aSize rSize
private def wSize := add fSize rSize
private def choose (a b yes no : Query) : Query := chooseQuery (lessQuery a b) yes no

private theorem choose_eval (a b yes no : Query) (t : Input) (i : ℕ) :
    (choose a b yes no).eval t i =
      if a.eval t i < b.eval t i then yes.eval t i else no.eval t i := by
  have bit : (lessQuery a b).eval t i ≤ 1 := by rw [lessQuery_eval]; exact Bool.toNat_le _
  rw [choose,chooseQuery_eval _ _ _ _ _ bit,lessQuery_eval]
  split <;> simp_all

private def portQuery (q : Query) : Query :=
  choose q fSize (add (mul (mod q rSize) aSize) (div q rSize)) (choose q wSize q (N 0))

private theorem wSize_eval (t : Input) (i : ℕ) : wSize.eval t i = width t.length := by
  simp [wSize,fSize,aSize,rSize,add,mul,N,Query.eval,Arith.eval,len_eval,Nat.mul_comm]

private theorem portQuery_eval (q : Query) (t : Input) (i : ℕ) :
    (portQuery q).eval t i = address t.length (q.eval t i) := by
  simp [portQuery,choose_eval,wSize_eval,fSize,aSize,rSize,add,mul,div,mod,N,Query.eval,Arith.eval,len_eval,address]

private theorem address_le (n j : ℕ) : address n j ≤ width n := by
  unfold address
  have hw : width n = rows n*arity n+rows n := rfl
  by_cases hit : j < arity n*rows n
  · rw [ite_eq_left hit,hw]
    have nonzero : 0 < rows n := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,Nat.mul_zero] at hit
      omega
    have d : j/rows n < arity n := (Nat.div_lt_iff_lt_mul nonzero).mpr hit
    have m : j%rows n+1 ≤ rows n := Nat.mod_lt _ nonzero
    have c := Nat.mul_le_mul_right (arity n) m
    rw [Nat.add_mul,Nat.one_mul] at c
    omega
  · rw [ite_eq_right hit]
    split <;> omega

private def parityDims : Transducer :=
  (emitUnary (N 0)).append ((emitUnary aSize).append (emitUnary rSize))

private theorem parityDims_output (t : Input) :
    parityDims.output t = ShorParityEmit.dimensions 0 (arity t.length) (rows t.length) := by
  simp [parityDims,ShorParityEmit.dimensions,Transducer.append_output,emitUnary_output,Input.append_ofList,
    aSize,rSize,add,mul,N,Query.eval,Arith.eval,len_eval,List.append_assoc]

private def parityStream := ShorParityEmit.emit.comp parityDims

/-- The gate bytes are generated from the word length alone. -/
@[no_expose] def emit : Transducer := routeCircuit parityStream wSize portQuery

theorem emit_read (t : Input) :
    read (emit.output t).toList = some ⟨width t.length,program t.length⟩ := by
  apply routeCircuit_read _ _ _ t (schedule 0 (arity t.length) (rows t.length)) _
    (address t.length) _ (chart t.length).toEmbedding
  · rw [parityStream,Transducer.comp_output,parityDims_output,ShorParityEmit.emit_output]
  · exact wSize_eval t
  · intro q i
    exact portQuery_eval q t i
  · intro j _
    exact address_le t.length j
  · exact chart_agree t.length
  · exact schedule_decode _ _ _

theorem emit_workspace : ∃ C, ∀ n, emit.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emit.workspaceBits_le⟩

def offsetProgram (n : ℕ) : Program (Fin (width n)) :=
  if (arity n).bodd then
    (parallel ([] : Program (Fin (factorWidth n)))
      (NativePauli.program (fun _ : Fin (rows n) => true) (fun _ => false))).map
          (Layer.rename finSumFinEquiv.toEmbedding)
  else []

/-- The extra offset clocks act solely on the target bank, with phase one. -/
theorem offsetProgram_action (n : ℕ) (ψ : Ket (Fin (factorWidth n) ⊕ Fin (rows n))) :
    run (offsetProgram n) (relabel finSumFinEquiv ψ) = relabel finSumFinEquiv
      (fun x => ψ (Sum.elim (x ∘ Sum.inl) (fun j => xor (x (.inr j)) (arity n).bodd))) := by
  let e := (finSumFinEquiv : Fin (factorWidth n) ⊕ Fin (rows n) ≃ Fin (width n))
  cases h : (arity n).bodd with
  | false =>
    simp only [offsetProgram,h,Bool.false_eq_true,ite_false,run_nil]
    apply congrArg (relabel e)
    funext x
    congr 1
    funext j
    cases j <;> simp
  | true =>
    simp only [offsetProgram,h,ite_true,rename_run]
    apply congrArg (relabel e)
    funext x
    let l := x ∘ Sum.inl
    let r := x ∘ Sum.inr
    let p := NativePauli.program (fun _ : Fin (rows n) => true) (fun _ => false)
    have hrun := congrFun (Spectator.parallel_right_slice p ψ l) r
    rw [NativePauli.exact_action] at hrun
    have split : Sum.elim l r = x := by funext j; cases j <;> rfl
    change run (parallel ([] : Program (Fin (factorWidth n))) p) ψ (Sum.elim l r) =
      PauliRigidity.pauli _ _ (Spectator.rightSlice ψ l) r at hrun
    rw [split] at hrun
    apply hrun.trans
    unfold PauliRigidity.pauli PauliRigidity.weight PauliRigidity.shift Spectator.rightSlice
    simp [Slots.phase,l,r]

private def emitOffset : Transducer :=
  chooseTape (mod aSize (N 2)) (idleFrame wSize)
    (parallelFrame (idleFrame fSize) (emitAllX rSize))

private theorem emitOffset_read (t : Input) :
    read (emitOffset.output t).toList = some ⟨width t.length,offsetProgram t.length⟩ := by
  let n := t.length
  have a : (mod aSize (N 2)).eval t 0 = ((arity n).bodd).toNat := by
    simp [mod,aSize,add,N,Query.eval,Arith.eval,len_eval,n,Nat.mod_two_of_bodd]
  rw [emitOffset,chooseTape_output,a]
  cases h : (arity n).bodd with
  | false =>
    simp only [Bool.toNat_false,ite_true]
    rw [idleFrame_output,wSize_eval]
    change read (Input.ofList (encode ([] : Program (Fin (width n)))).bits).toList = _
    change (arity t.length).bodd = false at h
    simp only [Input.toList_ofList,read_encode_bits,offsetProgram,h,Bool.false_eq_true,ite_false]
    rfl
  | true =>
    simp only [Bool.toNat_true,Nat.one_ne_zero,ite_false]
    have left : (idleFrame fSize).output t =
        Input.ofList (encode ([] : Program (Fin (factorWidth n)))).bits := by
      rw [idleFrame_output]
      have size : fSize.eval t 0 = factorWidth n := by
        simp [fSize,aSize,rSize,add,mul,N,Query.eval,Arith.eval,len_eval,n,Nat.mul_comm]
      rw [size]
      rfl
    have right : (emitAllX rSize).output t =
        Input.ofList (encode (NativePauli.program (fun _ : Fin (rows n) => true) (fun _ => false))).bits := by
      apply emitAllX_output
      · simp [rSize,mul,Query.eval,Arith.eval,len_eval,n]
      · have d : 2 ≤ (n+2)^2 := (by decide : 2 ≤ 2^2).trans
          (Nat.pow_le_pow_left (by omega) _)
        have hn : n ≤ n+2 := Nat.le_add_right _ _
        calc
          rows n*2 ≤ (n+2)*(n+2)*(n+2)^2 := Nat.mul_le_mul (Nat.mul_le_mul hn hn) d
          _ = (t.length+2)^4 := by dsimp [n]; ring
    rw [parallelFrame_output _ _ _ _ _ left right,← TerminalMiddleBank.encode_parallel_offset
      finSumFinEquiv.toEmbedding rfl (fun _ => rfl) (fun _ => rfl),Input.toList_ofList,read_encode_bits]
    change (arity t.length).bodd = true at h
    simp only [offsetProgram,h,ite_true]
    rfl

/-- Lowest full-weight probe, including the offset XOR, with at most nine
clocks and only the factor and dirty probe wires. -/
def mismatchProgram (n : ℕ) := program n ++ offsetProgram n

@[no_expose] def emitMismatch : Transducer := serialGen emit emitOffset

theorem emitMismatch_read (t : Input) :
    read (emitMismatch.output t).toList = some ⟨width t.length,mismatchProgram t.length⟩ :=
  serialGen_read _ _ _ _ _ _ (emit_read t) (emitOffset_read t)

/-- The actual emitted program writes the low bit of each row's number
of zero factors, including on an arbitrary dirty probe target. -/
theorem mismatchProgram_action (n : ℕ) (ψ : Ket (SourceWires 0 (arity n) (rows n))) :
    run (mismatchProgram n) (relabel (layout n) ψ) =
      relabel (layout n) (fun x => ψ (Sum.elim (x ∘ Sum.inl) (
        Sum.elim (fun j => xor (x (.inr (.inl j)))
          (arity n-Exact.WeightProbe.weight (rowInput n x j)).bodd) (x ∘ Sum.inr ∘ Sum.inr)))) := by
  rw [mismatchProgram,run_append,program_action]
  let move := fun x : SourceWires 0 (arity n) (rows n) → Bool => Sum.elim (x ∘ Sum.inl)
    (Sum.elim (fun j => xor (x (.inr (.inl j))) (Exact.WeightProbe.weight (rowInput n x j)).bodd)
      (x ∘ Sum.inr ∘ Sum.inr))
  have eq (η : Ket (SourceWires 0 (arity n) (rows n))) :
      relabel (layout n) η = relabel finSumFinEquiv (relabel (sumView n) η) := by
    funext y
    unfold relabel
    congr 1
    funext j
    simp [sumView,Function.comp_apply]
  change run (offsetProgram n) (relabel (layout n) (ψ ∘ move)) = _
  rw [eq (ψ ∘ move),offsetProgram_action]
  funext y
  let z := y ∘ (finSumFinEquiv : Fin (factorWidth n) ⊕ Fin (rows n) ≃ Fin (width n))
  let z' := Sum.elim (z ∘ Sum.inl) (fun j => xor (z (.inr j)) (arity n).bodd)
  let x := y ∘ layout n
  let x' := z' ∘ sumView n
  change ψ (move x') = ψ (Sum.elim (x ∘ Sum.inl) (Sum.elim
    (fun j => xor (x (.inr (.inl j))) (arity n-Exact.WeightProbe.weight (rowInput n x j)).bodd)
    (x ∘ Sum.inr ∘ Sum.inr)))
  have relate (j : SourceWires 0 (arity n) (rows n)) : z (sumView n j) = x j := by
    simp [z,x,sumView,Function.comp_apply]
  have factor (j : Fin (arity n*rows n)) : x' (.inr (.inr j)) = x (.inr (.inr j)) := by
    simpa [x',z',Function.comp_apply] using relate (.inr (.inr j))
  have tgt (j : Fin (rows n)) :
      x' (.inr (.inl j)) = xor (x (.inr (.inl j))) (arity n).bodd := by
    have e := relate (.inr (.inl j))
    simp only [sumView_target] at e
    simp [x',z',Function.comp_apply,e]
  have bits (j : Fin (rows n)) : rowInput n x' j = rowInput n x j :=
    funext fun k => factor (finProdFinEquiv (k,j))
  congr 1
  funext j
  rcases j with h|(j|j)
  · exact Fin.elim0 h
  · simp only [move,Sum.elim_inr,Sum.elim_inl,tgt,bits,mismatch_low,Bool.xor_assoc]
  · exact factor j


theorem mismatchProgram_depth (n : ℕ) : depth (mismatchProgram n) ≤ 9 := by
  have hp := program_depth n
  change (program n).length = 3 at hp
  simp only [mismatchProgram,depth,List.length_append,hp,offsetProgram]
  split
  · simp [parallel,NativePauli.program]
  · simp

theorem width_bound (n : ℕ) : width n ≤ (n+2)^3 := by
  change n*n*(n+1)+n*n ≤ (n+2)^3
  nlinarith

theorem emitMismatch_workspace : ∃ C, ∀ n, emitMismatch.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitMismatch.workspaceBits_le⟩

end
end DepthReduction.Uniform.ShorCarryLookaheadLowProbe

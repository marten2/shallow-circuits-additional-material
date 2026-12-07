module

public import DepthReduction.Uniform.ShorParityComposition
public import DepthReduction.Uniform.ShorFlagBroadcast

/-! # Physical row broadcast, correction, and uncomputation -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCorrectionSchedule

open Circuit ShorUniform ShorParityEmit ShorFlagBroadcast ShorWeightedCopy
open ShorFinalEmit
open CircuitCode hiding width
open NativeBank

private theorem divisorPositive (src : Source) : 0 < bankSide src := by
  simp [bankSide]

private def head (p : ℕ) (i : Fin p) : Fin (p*p) :=
  ⟨i.val*p, Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt i.isLt)⟩

def row (p : ℕ) (i : Fin (p*p)) : Fin p :=
  ⟨i.val/p, (Nat.div_lt_iff_lt_mul (by
     have := i.isLt
     by_contra! h
     simp [show p = 0 by omega] at this)).mpr i.isLt⟩

private def rowMap (p : ℕ) (x : Fin (p*p) → Bool) (i : Fin (p*p)) : Bool :=
  if i.val%p = 0 then x i else xor (x i) (x (head p (row p i)))

private theorem rowHead (p : ℕ) (i : Fin p) :
    row p (head p i) = i := by
  apply Fin.ext
  exact Nat.mul_div_cancel _ (Nat.zero_lt_of_lt i.isLt)

private theorem rowMap_head (p : ℕ) (x : Fin (p*p) → Bool) (i : Fin p) :
    rowMap p x (head p i) = x (head p i) := by
  simp [rowMap, head, Nat.mul_mod_left]

private theorem rowMap_twice (p : ℕ) (x : Fin (p*p) → Bool) : rowMap p (rowMap p x) = x := by
  funext i
  by_cases z : i.val%p = 0
  · simp [rowMap,z]
  · have step : rowMap p (rowMap p x) i =
        xor (rowMap p x i) (rowMap p x (head p (row p i))) := ite_eq_right z
    rw [step, rowMap_head, show rowMap p x i = _ from ite_eq_right z]
    cases x i <;> cases x (head p (row p i)) <;> rfl

private def withRows (p : ℕ) (ψ : Ket (Fin p ⊕ Fin p)) : Ket (Fin (p*p) ⊕ Fin p) :=
  fun x => if ∀ i : Fin (p*p), i.val%p ≠ 0 → x (.inl i) = false then
    ψ (Sum.elim (fun i => x (.inl (head p i))) (x ∘ Sum.inr))
  else 0

/-- Ket with a flag at each row head, a target per column, and zeroes
in all interior row entries and private occurrence slots. -/
@[no_expose] noncomputable def flagInput (p : ℕ) (ψ : Ket (Fin p ⊕ Fin p)) : Ket (Fin (width p)) :=
  relabel (layout (p*p) p p) (cleanOccurrences (withRows p ψ))

private theorem placeBroadcast (p : ℕ) (pos : 0 < p) (ψ : Ket (Fin (p*p) ⊕ Fin p)) :
    run [nativeClock p] (relabel (layout (p*p) p p) (cleanOccurrences ψ)) =
      relabel (layout (p*p) p p) (cleanOccurrences
        (ψ ∘ fun x => Sum.elim (rowMap p (x ∘ Sum.inl)) (x ∘ Sum.inr))) := by
  rw [broadcast_action]
  funext x
  let e := layout (p*p) p p
  let y := x ∘ e
  have occurrences (i : Fin (p*p)) :
      broadcastWord p x (e (.inr (.inr i))) = y (.inr (.inr i)) := by
    have h : p ≤ (e (.inr (.inr i))).val/p :=
      (Nat.le_div_iff_mul_le pos).mpr (by simp [e])
    simp [broadcastWord,not_lt_of_ge h,y,Function.comp_apply]
  have targets (i : Fin p) : broadcastWord p x (e (.inr (.inl i))) = y (.inr (.inl i)) := by
    have h : p ≤ (e (.inr (.inl i))).val/p :=
      (Nat.le_div_iff_mul_le pos).mpr (by simp only [e, layout_target]; omega)
    simp [broadcastWord,not_lt_of_ge h,y,Function.comp_apply]
  have spectators (i : Fin (p*p)) :
      broadcastWord p x (e (.inl i)) = rowMap p (y ∘ Sum.inl) i := by
    have inside : i.val/p < p := (row p i).isLt
    by_cases z : i.val%p = 0
    · simp [broadcastWord,e,z,rowMap,y,Function.comp_apply]
    · change (if h : i.val/p < p ∧ i.val%p ≠ 0 then
          xor (x (e (.inl i))) (x (sourceWire p ⟨i.val/p,h.1⟩))
        else x (e (.inl i))) = _
      rw [dite_eq_left ⟨inside,z⟩]
      change xor (y (.inl i)) (y (.inl (head p (row p i)))) = _
      exact (ite_eq_right z).symm
  change cleanOccurrences ψ (broadcastWord p x ∘ e) =
    cleanOccurrences (ψ ∘ fun z => Sum.elim (rowMap p (z ∘ Sum.inl)) (z ∘ Sum.inr)) y
  have spelled : broadcastWord p x ∘ e = Sum.elim (rowMap p (y ∘ Sum.inl)) (y ∘ Sum.inr) := by
    funext j
    rcases j with i | i | i
    · exact spectators i
    · exact targets i
    · exact occurrences i
  rw [spelled]
  rfl

/-- The final correction XOR whose coefficient is the parity of the
selected row flags. This definition retains the flags and arbitrary
target bits. -/
noncomputable def flagMove (src : Source) (x : Fin (bankSide src) ⊕ Fin (bankSide src) → Bool) :
    Fin (bankSide src) ⊕ Fin (bankSide src) → Bool :=
  let p := bankSide src
  Sum.elim (x ∘ Sum.inl) (fun j => xor (x (.inr j))
    (Nat.bodd (∑ i : Fin p, (sourceMask src (finProdFinEquiv (i,j)) && x (.inl i)).toNat)))

/-- The same layout is used by all seven clocks. -/
noncomputable def correctionProgram (src : Source) : Program (Fin (width (bankSide src))) :=
  [nativeClock (bankSide src)] ++ paddedNative src ++ [nativeClock (bankSide src)]

theorem correctionProgram_depth (src : Source) : depth (correctionProgram src) = 7 := by
  simp only [correctionProgram,depth,List.length_append,List.length_singleton]
  exact congrArg (fun n => 1+n+1) (paddedNative_depth src)

private theorem rowMap_pair (p : ℕ) (pos : 0 < p) (x : Fin (p*p) → Bool)
    (clean : ∀ i : Fin (p*p), i.val%p ≠ 0 → x i = false) (i j : Fin p) :
    rowMap p x (finProdFinEquiv (i,j)) = x (head p i) := by
  let a := (finProdFinEquiv : Fin p × Fin p ≃ Fin (p*p)) (i,j)
  have val : a.val = j.val+p*i.val := rfl
  have modEq : a.val%p = j.val := by rw [val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]
  have divEq : row p a = i := by
    apply Fin.ext
    change a.val/p = _
    rw [val,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt j.isLt,Nat.zero_add]
  change rowMap p x a = _
  by_cases z : j.val = 0
  · have eq : a = head p i := by
      apply Fin.ext
      change a.val = i.val*p
      rw [val,z,Nat.zero_add,Nat.mul_comm]
    rw [eq,rowMap_head]
  · have nonzero : a.val%p ≠ 0 := modEq ▸ z
    simp [rowMap,nonzero,clean a nonzero,divEq]

/-- The emitted correction's native program restores both private
banks and implements the exact masked XOR on all logical kets. -/
theorem correctionProgram_clean (src : Source) (ψ : Ket (Fin (bankSide src) ⊕ Fin (bankSide src))) :
    run (correctionProgram src) (flagInput (bankSide src) ψ) =
      flagInput (bankSide src) (ψ ∘ flagMove src) := by
  let p := bankSide src
  let f (x : Fin (p*p) ⊕ Fin p → Bool) := Sum.elim (rowMap p (x ∘ Sum.inl)) (x ∘ Sum.inr)
  let G := maskedMove (sourceMask src)
  change run ([nativeClock p] ++ paddedNative src ++ [nativeClock p]) (flagInput p ψ) = _
  rw [run_append,run_append,flagInput,placeBroadcast p (divisorPositive src),maskedParity_clean,
    placeBroadcast p (divisorPositive src),flagInput]
  congr 1
  apply congrArg cleanOccurrences
  funext x
  let z := f (G (f x))
  have same (i : Fin (p*p)) : z (.inl i) = x (.inl i) := by
    change rowMap p (rowMap p (x ∘ Sum.inl)) i = _
    rw [rowMap_twice]
    rfl
  change withRows p ψ z = withRows p (ψ ∘ flagMove src) x
  by_cases clean : ∀ i : Fin (p*p), i.val%p ≠ 0 → x (.inl i) = false
  · simp only [withRows,same,ite_eq_left clean,Function.comp_apply]
    apply congrArg ψ
    funext j
    cases j with
    | inl i => rfl
    | inr j =>
      change maskedMove (sourceMask src) (f x) (.inr j) =
        (flagMove src (Sum.elim (fun i => x (.inl (head p i))) (x ∘ Sum.inr))) (.inr j)
      rw [maskedMove_column]
      unfold flagMove
      congr 2
      apply Finset.sum_congr rfl
      intro i _
      change (sourceMask src (finProdFinEquiv (i,j)) &&
        rowMap p (x ∘ Sum.inl) (finProdFinEquiv (i,j))).toNat =
        (sourceMask src (finProdFinEquiv (i,j)) && x (.inl (head p i))).toNat
      rw [rowMap_pair p (divisorPositive src) (x ∘ Sum.inl) clean]
      rfl
  · simp only [withRows,same,ite_eq_right clean]

/-- Put the logical flags at their physical row heads, leaving the
interior cells empty until the broadcast clock. -/
def flagRowWord (p : ℕ) (f : Fin p → Bool) (i : Fin (p*p)) : Bool :=
  if i.val%p = 0 then f (row p i) else false

def flagFrameWord (p : ℕ) (f b : Fin p → Bool) : Fin (width p) → Bool :=
  (Sum.elim (flagRowWord p f) (Sum.elim b (fun _ => false))) ∘ (layout (p*p) p p).symm

theorem flagFrameWord_row (p : ℕ) (f b : Fin p → Bool) (i : Fin (p*p)) :
    flagFrameWord p f b ((layout (p*p) p p) (.inl i)) = flagRowWord p f i := by
  simp [flagFrameWord]

theorem flagFrameWord_target (p : ℕ) (f b : Fin p → Bool) (i : Fin p) :
    flagFrameWord p f b ((layout (p*p) p p) (.inr (.inl i))) = b i := by
  simp [flagFrameWord]

theorem flagFrameWord_scratch (p : ℕ) (f b : Fin p → Bool) (i : Fin (p*p)) :
    flagFrameWord p f b ((layout (p*p) p p) (.inr (.inr i))) = false := by
  simp [flagFrameWord]

private theorem withRows_basis (p : ℕ) (f b : Fin p → Bool) :
    withRows p (basis (Sum.elim f b)) = basis (Sum.elim (flagRowWord p f) b) := by
  classical
  funext x
  let word := Sum.elim (flagRowWord p f) b
  have eq : x = word ↔
      (∀ i : Fin (p*p), i.val%p ≠ 0 → x (.inl i) = false) ∧
      Sum.elim (fun i => x (.inl (head p i))) (x ∘ Sum.inr) = Sum.elim f b := by
    constructor
    · rintro rfl
      constructor
      · intro i h; simp [word,flagRowWord,h]
      · funext j
        rcases j with i|i
        · have atHead : (head p i).val%p = 0 := by simp [head,Nat.mul_mod_left]
          simp only [word,Sum.elim_inl,flagRowWord,ite_eq_left atHead,rowHead]
        · rfl
    · rintro ⟨zero,values⟩
      funext j
      rcases j with i|i
      · by_cases h : i.val%p = 0
        · have atHead : head p (row p i) = i := by
            apply Fin.ext
            have nat := Nat.mod_add_div i.val p
            rw [h,Nat.zero_add,Nat.mul_comm] at nat
            exact nat
          simpa [word,flagRowWord,h,atHead] using congrFun values (.inl (row p i))
        · simpa [word,flagRowWord,h] using zero i h
      · exact congrFun values (.inr i)
  change withRows p (basis (Sum.elim f b)) x = basis word x
  by_cases zero : ∀ i : Fin (p*p), i.val%p ≠ 0 → x (.inl i) = false
  · rw [withRows,ite_eq_left zero]
    by_cases h : Sum.elim (fun i => x (.inl (head p i))) (x ∘ Sum.inr) = Sum.elim f b
    · simp only [basis,ite_eq_left h,ite_eq_left (eq.mpr ⟨zero,h⟩)]
    · simp only [basis,ite_eq_right h,ite_eq_right (fun k => h (eq.mp k).2)]
  · rw [withRows,ite_eq_right zero]
    simp only [basis,ite_eq_right (fun k => zero (eq.mp k).1)]

private theorem relabelBasis {A B : Type} (e : A ≃ B) (x : A → Bool) :
    relabel e (basis x) = basis (x ∘ e.symm) := by
  classical
  funext y
  have eq : y ∘ e = x ↔ y = x ∘ e.symm := by
    constructor
    · intro h; funext j
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using congrFun h (e.symm j)
    · intro h; funext j
      simpa only [Function.comp_apply,Equiv.symm_apply_apply] using congrFun h (e j)
  simp [relabel,basis,eq]

theorem flagInput_basis (p : ℕ) (f b : Fin p → Bool) :
    flagInput p (basis (Sum.elim f b)) = basis (flagFrameWord p f b) := by
  rw [flagInput,withRows_basis,cleanOccurrences_eq,Exact.PlacedReversibleRows.clean_basis,relabelBasis,relabelBasis]
  congr 1
  funext i
  obtain ⟨j,rfl⟩ := (layout (p*p) p p).surjective i
  simp only [Function.comp_apply,Equiv.symm_apply_apply,flagFrameWord]
  rcases j with (i|(i|i)) <;> rfl

theorem correctionProgram_basis (src : Source) (f b : Fin (bankSide src) → Bool) :
    run (correctionProgram src) (basis (flagFrameWord (bankSide src) f b)) =
      basis (flagFrameWord (bankSide src) f (fun j => flagMove src (Sum.elim f b) (.inr j))) := by
  let input := Sum.elim f b
  let output := flagMove src input
  have inv : Function.Involutive (flagMove src) := by
    intro x
    funext j
    rcases j with j|j
    · rfl
    · unfold flagMove
      simp only [Sum.elim_inr,Sum.elim_inl,Function.comp_apply]
      simp
  have pulled : basis input ∘ flagMove src = basis output := by
    classical
    funext y
    have eq : flagMove src y = input ↔ y = output :=
      ⟨fun h => by change y = flagMove src input; rw [← h,inv],
        fun h => by change y = flagMove src input at h; rw [h,inv]⟩
    simp [basis,eq]
  have encoded := flagInput_basis (bankSide src) f (fun j => output (.inr j))
  have rew : Sum.elim f (fun j => output (.inr j)) = output := by
    funext j; cases j <;> rfl
  rw [rew] at encoded
  rw [← flagInput_basis (bankSide src) f b,correctionProgram_clean,pulled,encoded]

def broadcastCode (src : Source) : CircuitCode :=
  layerCode (width (bankSide src)) (records (bankSide src))

def correctionCode (src : Source) : CircuitCode :=
  ⟨width (bankSide src),
    (broadcastCode src).clocks ++ (maskedParityCode src).clocks ++ (broadcastCode src).clocks⟩

/-- A fixed logspace emitter for the complete broadcast, masked read,
and uncomputation stage. -/
@[no_expose] def emitCorrection : Transducer :=
  serialGen (serialGen emitBroadcast emitSourceMaskedParity) emitBroadcast

theorem emitCorrection_output (src : Source) :
    emitCorrection.output src.tape = Input.ofList (correctionCode src).bits := by
  let b := broadcastCode src
  let m := maskedParityCode src
  have left := serialGen_output emitBroadcast emitSourceMaskedParity src.tape b m rfl
    (emitBroadcast_output src) (emitSourceMaskedParity_output src)
  exact serialGen_output (serialGen emitBroadcast emitSourceMaskedParity) emitBroadcast src.tape
    ⟨b.width,b.clocks++m.clocks⟩ b rfl left (emitBroadcast_output src)

theorem correctionCode_decode (src : Source) :
    (correctionCode src).decode = some (correctionProgram src) := by
  let p := bankSide src
  let b := broadcastCode src
  let m := maskedParityCode src
  have first := broadcast_decode p
  have mid := maskedParityCode_decode src
  have l : b.clocks.mapM (decodeClock (width p)) = some [nativeClock p] := first
  have c : m.clocks.mapM (decodeClock (width p)) = some (paddedNative src) := mid
  change (b.clocks ++ m.clocks ++ b.clocks).mapM (decodeClock (width p)) = _
  rw [List.mapM_append, List.mapM_append, l, c]
  rfl

theorem emitCorrection_read (src : Source) :
    CircuitCode.read ((emitCorrection.output src.tape).toList) =
      some ⟨width (bankSide src), correctionProgram src⟩ := by
  rw [emitCorrection_output,Input.toList_ofList,read_bits,correctionCode_decode]
  rfl

theorem emitCorrection_width (src : Source) :
    width (bankSide src) ≤ 9*(src.tape.length+2)^2 := by
  let p := bankSide src
  let L := src.tape.length+2
  have len := src.tape_length
  have hp : p ≤ 2*L := by unfold p bankSide Source.paddedWidth L; omega
  have square := Nat.mul_le_mul hp hp
  have bigger : p ≤ L^2 := by
    apply hp.trans
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by unfold L; omega)
  change width p ≤ 9*L^2
  unfold width
  rw [show 2*L*(2*L) = 4*L^2 by ring] at square
  omega

theorem emitCorrection_workspace :
    ∃ C, ∀ n, emitCorrection.workspaceBits n ≤ C * Nat.clog 2 (n+2) :=
  ⟨_,emitCorrection.workspaceBits_le⟩

open DepthReduction.Exact.ShorModExp

theorem sourceMask_onEdge (src : Source) (s w : ℕ) (j : Fin w) (k : Fin (s+1))
    (wordFit : w ≤ src.paddedWidth) (rowsFit : s ≤ src.paddedWidth) :
    let j' : Fin (bankSide src) := Fin.castLE (wordFit.trans (Nat.le_succ _)) j
    let k' : Fin (bankSide src) := Fin.castLE (Nat.succ_le_succ rowsFit) k
    sourceMask src (finProdFinEquiv (k',j')) =
      decide (k ∈ correctionSupport s w src.modulus.toNat j) := by
  change (sourceIncidence.output src.tape).read (j.val+(src.paddedWidth+1)*k.val) = _
  rw [Nat.add_comm, Nat.mul_comm (src.paddedWidth+1)]
  exact sourceIncidence_edge src s w j k wordFit rowsFit

/-- The output on a selected genuine interval is exactly the matching
correction row. The padded flags are zero in this input. -/
theorem flagMove_oneHot (src : Source) (s w : ℕ) (j : Fin w) (k : Fin (s+1))
    (wordFit : w ≤ src.paddedWidth) (rowsFit : s ≤ src.paddedWidth)
    (targetBits : Fin (bankSide src) → Bool) :
    let j' : Fin (bankSide src) := Fin.castLE (wordFit.trans (Nat.le_succ _)) j
    let k' : Fin (bankSide src) := Fin.castLE (Nat.succ_le_succ rowsFit) k
    flagMove src (Sum.elim (fun i => decide (i = k')) targetBits) (.inr j') =
      xor (targetBits j') ((correctionRows s w src.modulus.toNat).value (fun i => decide (i = k)) j) := by
  let p := bankSide src
  let j' : Fin p := Fin.castLE (wordFit.trans (Nat.le_succ _)) j
  let k' : Fin p := Fin.castLE (Nat.succ_le_succ rowsFit) k
  let S := correctionSupport s w src.modulus.toNat j
  let mask : Fin p → Bool := fun i => sourceMask src (finProdFinEquiv (i,j'))
  change xor (targetBits j') (Nat.bodd (∑ i : Fin p, (mask i && decide (i = k')).toNat)) = _
  have term (i : Fin p) :
      (mask i && decide (i = k')).toNat = if i = k' then (mask k').toNat else 0 := by
    by_cases hit : i = k' <;> simp [hit]
  simp only [term,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have pick : mask k' = decide (k ∈ S) := sourceMask_onEdge src s w j k wordFit rowsFit
  rw [pick]
  congr 1
  rw [← parity_oneHot s w src.modulus.toNat j k, LinearWriteFast.rowValues,
    DepthReduction.Manuscript.Pair.parity_map_eq_bodd, Finset.sum_map_toList]
  change Nat.bodd (decide (k ∈ S)).toNat = Nat.bodd (∑ l ∈ S, (decide (l = k)).toNat)
  have term' (l : Fin (s+1)) : (decide (l = k)).toNat = if l = k then 1 else 0 := by
    by_cases hit : l = k <;> simp [hit]
  simp only [term',Finset.sum_ite_eq']
  by_cases mem : k ∈ S <;> simp [mem]

open DepthReduction.Exact.DyadicCatalysis

/-- Embed the genuine interval flags in the padded correction layout. -/
noncomputable def paddedFlags (src : Source) (s w : ℕ) (x : Fin w → Bool) (i : Fin (bankSide src)) : Bool :=
  if h : i.val < s+1 then remainderFlags s w src.modulus.toNat x ⟨i.val,h⟩ else false

private theorem paddedFlags_eq_oneHot (src : Source) (s w : ℕ) (x : Fin w → Bool)
    (fit : s ≤ src.paddedWidth) (positive : 0 < src.modulus.toNat)
    (bound : (wordValue x).toNat < (s+1)*src.modulus.toNat) :
    let k : Fin (s+1) := ⟨(wordValue x).toNat/src.modulus.toNat,
      (Nat.div_lt_iff_lt_mul positive).mpr bound⟩
    paddedFlags src s w x = fun i => decide (i = Fin.castLE (Nat.succ_le_succ fit) k) := by
  let k : Fin (s+1) := ⟨(wordValue x).toNat/src.modulus.toNat,
    (Nat.div_lt_iff_lt_mul positive).mpr bound⟩
  have flags : ∀ (i : Fin (s+1)), remainderFlags s w src.modulus.toNat x i = decide (i = k) := by
    intro i
    unfold remainderFlags
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨lo,hi⟩
      apply Fin.ext
      have low := (Nat.le_div_iff_mul_le positive).mpr lo
      have high := (Nat.div_lt_iff_lt_mul positive).mpr hi
      change i.val = (wordValue x).toNat/src.modulus.toNat
      omega
    · rintro rfl
      exact ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_self _)⟩
  funext i
  unfold paddedFlags
  by_cases small : i.val < s+1
  · rw [dite_eq_left small, flags]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    change (⟨i.val,small⟩ : Fin (s+1)) = k ↔ i = (Fin.castLE (Nat.succ_le_succ fit) k : Fin (bankSide src))
    exact ⟨fun h => Fin.ext (congrArg (fun x : Fin (s+1) => x.val) h),
      fun h => Fin.ext (congrArg (fun x : Fin (bankSide src) => x.val) h)⟩
  · rw [dite_eq_right small]
    have different : i ≠ (Fin.castLE (Nat.succ_le_succ fit) k : Fin (bankSide src)) := by
      intro h
      have hval : i.val = k.val := congrArg Fin.val h
      exact small (hval ▸ k.isLt)
    change false = decide (i = (Fin.castLE (Nat.succ_le_succ fit) k : Fin (bankSide src)))
    exact (decide_eq_false different).symm

/-- The physically emitted XOR stage supplies the correction in the
existing remainder identity once the interval flags are initialized.
The addition and flag preparation are separate stages. -/
theorem emittedCorrection_remainderRead (src : Source) (s w n : ℕ) (hn : n ≤ w)
    (wordFit : w ≤ src.paddedWidth) (rowsFit : s ≤ src.paddedWidth)
    (x : Fin w → Bool) (positive : 0 < src.modulus.toNat)
    (bound : (wordValue x).toNat < (s+1)*src.modulus.toNat) :
    let y := flagMove src (Sum.elim (paddedFlags src s w x) (fun _ => false))
    let correction (j : Fin w) := y (.inr (Fin.castLE (wordFit.trans (Nat.le_succ _)) j))
    (fun j : Fin n => DepthReduction.Exact.Subtraction.addition (Sum.elim x correction)
      (.inr (Fin.castLE hn j))) =
      fun j => ((wordValue x).toNat % src.modulus.toNat).testBit j.val := by
  let k : Fin (s+1) := ⟨(wordValue x).toNat/src.modulus.toNat,
    (Nat.div_lt_iff_lt_mul positive).mpr bound⟩
  let f := paddedFlags src s w x
  let out (j : Fin w) := flagMove src (Sum.elim f (fun _ => false))
    (.inr (Fin.castLE (wordFit.trans (Nat.le_succ _)) j))
  have press (l : Fin (s+1)) : f (Fin.castLE (Nat.succ_le_succ rowsFit) l) =
      remainderFlags s w src.modulus.toNat x l := by
    change (if h : l.val < s+1 then remainderFlags s w src.modulus.toNat x ⟨l.val,h⟩ else false) = _
    rw [dite_eq_left l.isLt]
  have hot : f = fun i => decide (i = Fin.castLE (Nat.succ_le_succ rowsFit) k) :=
    paddedFlags_eq_oneHot src s w x rowsFit positive bound
  have flags : remainderFlags s w src.modulus.toNat x = fun l => decide (l = k) := by
    funext l
    rw [← press l, hot]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun h => Fin.ext (congrArg (fun x : Fin (bankSide src) => x.val) h),
      fun h => Fin.ext (congrArg (fun x : Fin (s+1) => x.val) h)⟩
  have output : out = (correctionRows s w src.modulus.toNat).value
      (remainderFlags s w src.modulus.toNat x) := by
    funext j
    dsimp only [out]
    rw [hot, flagMove_oneHot src s w j k wordFit rowsFit (fun _ => false), flags]
    exact Bool.false_xor _
  change (fun j : Fin n => DepthReduction.Exact.Subtraction.addition (Sum.elim x out)
    (.inr (Fin.castLE hn j))) = _
  rw [output]
  exact remainderRead_correct s w n src.modulus.toNat hn x positive bound

end DepthReduction.Uniform.ShorCorrectionSchedule

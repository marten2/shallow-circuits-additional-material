module

public import DepthReduction.Exact.Select
public import DepthReduction.Exact.ArithmeticBank
public import DepthReduction.Exact.ThresholdEval
public import DepthReduction.CircuitInverseCompact

/-! # Exact fanout demultiplexing with a supplied one-hot flag bank -/

@[expose] public section

namespace DepthReduction.Exact.Select

open Circuit NativeBank ThresholdLayer
open Paper.Composition (Register)

noncomputable section

abbrev DemuxWires (J I : Type) := (J ⊕ I) ⊕ (J × I)

def copiedBit {J I : Type} (x : J ⊕ I → Bool) (slot : J × I) : Bool :=
  x (.inl slot.1) && x (.inr slot.2)

def copySlotWord {J I : Type} (x : DemuxWires J I → Bool) : DemuxWires J I → Bool :=
  writeMove copiedBit x

def slotParity {J I : Type} [Fintype J] (x : J × I → Bool) (i : I) : Bool :=
  Junction.parity ((Finset.univ : Finset J).toList.map (fun j => x (j,i)))

def resetDataWord {J I : Type} [Fintype J] (x : DemuxWires J I → Bool) :
    DemuxWires J I → Bool :=
  Sum.elim (Sum.elim (fun j => x (.inl (.inl j)))
      (fun i => xor (x (.inl (.inr i))) (slotParity (x ∘ Sum.inr) i))) (x ∘ Sum.inr)

private theorem copySlotWord_twice {J I : Type} : Function.Involutive (copySlotWord (J := J) (I := I)) := by
  intro x
  funext i
  rcases i with ((i|i)|i)
  · rfl
  · rfl
  · change xor (xor (x (.inr i)) (copiedBit (x ∘ Sum.inl) i)) (copiedBit (x ∘ Sum.inl) i) = _
    cases x (.inr i) <;> cases copiedBit (x ∘ Sum.inl) i <;> rfl

private theorem resetDataWord_twice {J I : Type} [Fintype J] :
    Function.Involutive (resetDataWord (J := J) (I := I)) := by
  intro x
  funext i
  rcases i with ((i|i)|i)
  · rfl
  · change xor (xor (x (.inl (.inr i))) (slotParity (x ∘ Sum.inr) i)) (slotParity (x ∘ Sum.inr) i) = _
    cases x (.inl (.inr i)) <;> cases slotParity (x ∘ Sum.inr) i <;> rfl
  · rfl

private theorem parity_single {J : Type} [DecidableEq J] (ls : List J) (nd : ls.Nodup)
    (j : J) (b : Bool) :
    Junction.parity (ls.map (fun k => if k = j then b else false)) = if j ∈ ls then b else false := by
  induction ls with
  | nil => simp [Junction.parity]
  | cons k ls ih =>
    have hn := List.nodup_cons.mp nd
    have step : Junction.parity ((k::ls).map (fun k => if k = j then b else false)) =
        xor (if k = j then b else false)
          (Junction.parity (ls.map (fun k => if k = j then b else false))) := rfl
    rw [step,ih hn.2]
    by_cases h : k = j
    · subst k
      simp [hn.1]
    · simp [h,Ne.symm h]

def demuxInput {J I : Type} [DecidableEq J] (j : J) (x : I → Bool) : DemuxWires J I → Bool :=
  Sum.elim (Sum.elim (fun k => decide (k = j)) x) (fun _ => false)

def demuxOutput {J I : Type} [DecidableEq J] (j : J) (x : I → Bool) : DemuxWires J I → Bool :=
  Sum.elim (Sum.elim (fun k => decide (k = j)) (fun _ : I => false))
    (fun pair => if pair.1 = j then x pair.2 else false)

theorem demux_word {J I : Type} [Fintype J] [DecidableEq J] (j : J) (x : I → Bool) :
    resetDataWord (copySlotWord (demuxInput j x)) = demuxOutput j x := by
  have slot (k : J) (i : I) : copySlotWord (demuxInput j x) (.inr (k,i)) = if k = j then x i else false := by
    change xor false (decide (k = j) && x i) = _
    by_cases h : k = j <;> simp [h]
  have parity (i : I) : slotParity (copySlotWord (demuxInput j x) ∘ Sum.inr) i = x i := by
    unfold slotParity
    simp only [Function.comp_apply,slot]
    rw [parity_single _ (Finset.nodup_toList _) j (x i)]
    simp
  funext i
  rcases i with ((i|i)|⟨k,i⟩)
  · rfl
  · change xor (x i) (slotParity (copySlotWord (demuxInput j x) ∘ Sum.inr) i) = false
    rw [parity,Bool.xor_self]
  · exact slot k i

private def copyRows {J I : Type} : (J × I) → Bank.Poly (J ⊕ I) :=
  fun pair => [[.inl pair.1,.inr pair.2]]

private def resetRows {J I : Type} [Fintype J] : I → Bank.Poly (J × I) :=
  fun i => ((Finset.univ : Finset J).toList.map (fun j => [(j,i)]))

private theorem copyRows_bits {J I : Type} [DecidableEq J] [DecidableEq I] :
    CoherentWrite.values (copyRows (J := J) (I := I)) = copiedBit := by
  funext x o
  simp [CoherentWrite.values,copyRows, copiedBit,Bank.eval]

private theorem resetRows_bits {J I : Type} [Fintype J] [DecidableEq J] [DecidableEq I] :
    CoherentWrite.values (resetRows (J := J) (I := I)) = slotParity := by
  funext x j
  unfold CoherentWrite.values resetRows slotParity
  induction (Finset.univ : Finset J).toList with
  | nil => rfl
  | cons i rest ih =>
    simpa [Bank.eval,Junction.parity] using congrArg (xor (x (i,j))) ih

/-- The demultiplexer with a supplied one-hot selector. It is a physical
clean circuit on the full flag, target, and slot space with exact phase
on all kets. Its workspace outside that space is linear in the number
of slot bits. -/
theorem coherent_demux_one_hot :
    ∃ B : ℕ, ∀ {J I : Type} [Fintype J] [Fintype I] [DecidableEq J] [DecidableEq I],
      ∃ (R : Register) (p : Program (DemuxWires J I ⊕ R.Wire)),
        depth p ≤ 2*(70*Manuscript.depthBound+246) ∧
        Fintype.card R.Wire ≤ B*(Fintype.card J*Fintype.card I) ∧
        (∀ ψ, run p (cleanInput ψ) = cleanInput (ψ ∘ copySlotWord ∘ resetDataWord)) ∧
        ∀ (j : J) (x : I → Bool), run p (cleanInput (basis (demuxInput j x))) =
          cleanInput (basis (demuxOutput j x)) := by
  classical
  obtain ⟨C,E,compile⟩ := ArithmeticBank.xor_write
  refine ⟨2*(C*8^E),fun {J I} _ _ _ _ => ?_⟩
  let W := DemuxWires J I
  have copyDegree (j : J × I) : Bank.degreeLE (copyRows j) 2 := by
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    simp
  have resetDegree (i : I) : Bank.degreeLE (resetRows (J := J) i) 1 := by
    intro t ht
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
    simp
  obtain ⟨A,p,dp,wp,hp⟩ := compile copyRows 2 copyDegree
  obtain ⟨R,q,dq,wq,hq⟩ := compile (resetRows (J := J)) 1 resetDegree
  have resetAct (ψ : Ket ((J × I) ⊕ I)) :
      run q (cleanInput ψ) = (1 : ℂ) • cleanInput (ψ ∘ writeMove slotParity) := by
    rw [hq,resetRows_bits,one_smul]
    apply congrArg cleanInput
    funext y
    apply congrArg ψ
    funext i
    cases i <;> simp [CoherentWrite.move,CoherentWrite.controls,writeMove]
  let embed : (J × I) ⊕ I ↪ W := ⟨Sum.elim Sum.inr (fun i => .inl (.inr i)),by
    rintro (a|a) (b|b) h <;> cases h <;> rfl⟩
  obtain ⟨q',b,qd,on,off,act⟩ := Manuscript.Classical.place_phased embed q _ 1 resetAct
  have bEq : b = resetDataWord := by
    funext x i
    rcases i with ((j|i)|k)
    · apply off
      rintro ⟨j'|i',h⟩ <;> cases h
    · exact congrFun (on x) (.inr i)
    · exact congrFun (on x) (.inl k)
  have pa (ψ : Ket W) : run p (cleanInput ψ) = cleanInput (ψ ∘ copySlotWord) := by
    rw [hp,copyRows_bits]
    apply congrArg cleanInput
    funext y
    apply congrArg ψ
    funext i
    cases i <;> simp [CoherentWrite.move,CoherentWrite.controls,writeMove,copySlotWord]
  have qa (ψ : Ket W) : run q' (cleanInput ψ) = cleanInput (ψ ∘ resetDataWord) := by
    simpa only [bEq,one_smul] using act ψ
  let out := onSharedData p q'
  have work1 : Fintype.card A.Wire ≤ (Fintype.card J*Fintype.card I)*(C*8^E) := by
    rw [Fintype.card_sum (α := (J ⊕ I) ⊕ (J × I)),CoherentWrite.write_sites] at wp
    have sites : (CoherentWrite.controls.map (fun j : J × I => (copyRows j).length)).sum =
        Fintype.card J*Fintype.card I := by
      simp [copyRows,CoherentWrite.controls,Fintype.card_prod]
    rw [sites] at wp
    exact Nat.le_of_add_le_add_left wp
  have work2 : Fintype.card R.Wire ≤ (Fintype.card J*Fintype.card I)*(C*8^E) := by
    rw [Fintype.card_sum (α := (J × I) ⊕ I),CoherentWrite.write_sites] at wq
    have sites : (CoherentWrite.controls.map (fun i : I => (resetRows (J := J) i).length)).sum =
        Fintype.card J*Fintype.card I := by
      simp [resetRows,CoherentWrite.controls,Nat.mul_comm]
    rw [sites] at wq
    exact (Nat.le_of_add_le_add_left wq).trans (by gcongr; decide)
  have law (ψ : Ket W) : run out (cleanInput ψ) = cleanInput (ψ ∘ copySlotWord ∘ resetDataWord) :=
    onSharedData_exact _ _ _ _ pa qa ψ
  refine ⟨A.sum R,out,?_,?_,law,fun j x => ?_⟩
  · rw [show depth out = depth p+depth q' from onSharedData_depth _ _,qd,two_mul]
    exact Nat.add_le_add dp dq
  · change Fintype.card (A.Wire ⊕ R.Wire) ≤ _
    rw [Fintype.card_sum]
    exact (Nat.add_le_add work1 work2).trans_eq (by ring)
  · rw [law]
    apply congrArg cleanInput
    funext y
    have eq : copySlotWord (resetDataWord y) = demuxInput j x ↔ y = demuxOutput j x := by
      rw [← demux_word]
      constructor
      · intro h
        apply resetDataWord_twice.injective
        rw [resetDataWord_twice]
        exact copySlotWord_twice.injective (h.trans (copySlotWord_twice _).symm)
      · intro h
        rw [h,resetDataWord_twice,copySlotWord_twice]
    change basis (demuxInput j x) (copySlotWord (resetDataWord y)) = basis (demuxOutput j x) y
    simp [basis,eq]

/-- Embed an arbitrary joint index-and-data ket into either side of the
one-hot demultiplexer. An additional reference can be carried outside
this embedding by taking an arbitrary such ket in each reference slice. -/
def demuxSector {J I : Type} [Fintype J] [Fintype I] [DecidableEq I]
    (layout : J → (I → Bool) → DemuxWires J I → Bool)
    (ψ : J → (I → Bool) → ℂ) : Ket (DemuxWires J I) :=
  ∑ j, ∑ x, (ψ j x) • basis (layout j x)

/-- Forward and inverse actions on coherent one-hot superpositions,
with all circuit work initialized and returned to zero. -/
theorem coherent_demux_sector :
    ∃ B : ℕ, ∀ {J I : Type} [Fintype J] [Fintype I] [DecidableEq J] [DecidableEq I],
      ∃ (R : Register) (p : Program (DemuxWires J I ⊕ R.Wire)),
        depth p ≤ 2*(70*Manuscript.depthBound+246) ∧
        Fintype.card R.Wire ≤ B*(Fintype.card J*Fintype.card I) ∧
        ∀ ψ : J → (I → Bool) → ℂ,
          run p (cleanInput (demuxSector demuxInput ψ)) = cleanInput (demuxSector demuxOutput ψ) ∧
          run (Inverse.compact p) (cleanInput (demuxSector demuxOutput ψ)) =
            cleanInput (demuxSector demuxInput ψ) := by
  obtain ⟨B,h⟩ := coherent_demux_one_hot
  refine ⟨B,fun {J I} _ _ _ _ => ?_⟩
  obtain ⟨R,p,d,w,act,basisAct⟩ := h (J := J) (I := I)
  refine ⟨R,p,d,w,fun ψ => ?_⟩
  have coeff (j : J) (x : I → Bool) : basis (demuxInput j x) ∘ copySlotWord ∘ resetDataWord =
      basis (demuxOutput j x) := by
    have eq := basisAct j x
    rw [act] at eq
    funext y
    simpa [cleanInput] using congrFun eq (Sum.elim y (fun _ : R.Wire => false))
  have forward : run p (cleanInput (demuxSector demuxInput ψ)) = cleanInput (demuxSector demuxOutput ψ) := by
    rw [act]
    apply congrArg cleanInput
    funext y
    unfold demuxSector
    simp only [Function.comp_apply,Finset.sum_apply,Pi.smul_apply]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun x _ =>
      congrArg (ψ j x • ·) (congrFun (coeff j x) y)))
  refine ⟨forward,?_⟩
  rw [← forward,Inverse.compact_cancel]

end
end DepthReduction.Exact.Select

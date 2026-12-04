module

public import DepthReduction.Efficient.RelayCorrection

/-! # The state on the live output and the retained records -/

@[expose] public section
namespace DepthReduction.Efficient.Relay
open Circuit Circuit.CoherentWrite Seed Seed.Native RecordPhase

set_option synthInstance.maxSize 4096

variable {n : ℕ}

/-- The input arrangement contains the Bell records, live data and zero work. -/
def unfilled (y : Word n) : Bits (Core n)
  | .inl (.inl i) => y i
  | _ => false

def records (w : Bits (RelayRegister n)) : Bits (Register n) := w ∘ Sum.inl
def live (w : Bits (Core n)) : Word n := fun i => w (.inl (.inl i))

/-- The initialized input, expressed in the relay's clock layout. -/
noncomputable def correctionInput (φ : Ket (Triple n)) : Ket (RelayRegister n) := fun w =>
  let x := w ∘ Sum.inr
  if x = unfilled (live x) then φ (Sum.elim (records w) (live x)) else 0

/-- The output still holds these copies and the linear X mask. -/
noncomputable def filled (p : Program (Fin n)) (r : Bits (Register n)) (y : Word n) :
    Bits (Core n)
  | .inl (.inl i) => y i
  | .inr (.inl (.inl i)) => rowBits (transportRows p) (recordBits r) (i,.X)
  | j => readPort (recordBits r) (roleSource p j)

private theorem mask_parity (x : Bits (MaskPort n)) (i : Fin n) :
    LinearWriteFast.parityAt Prod.fst x i =
      Junction.parity ((Finset.univ : Finset (Coord n)).toList.map (fun a => x (i,a))) := by
  let e : Coord n ↪ MaskPort n := ⟨fun a => (i,a), fun _ _ h => congrArg Prod.snd h⟩
  have fiber : (Finset.univ.filter (fun r : MaskPort n => r.1 = i)) = Finset.univ.map e := by
    ext ⟨j,a⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · rintro rfl
      exact ⟨a,rfl⟩
    · rintro ⟨b,h⟩
      exact (congrArg Prod.fst h).symm
  let phase := Slots.phase
  have inject : Function.Injective phase := by
    intro a b h
    cases a <;> cases b <;> norm_num [phase,Slots.phase] at h <;> rfl
  apply inject
  have h :
      Slots.phase (Junction.parity ((Finset.univ.filter fun r : MaskPort n => r.1 = i).toList.map x) && true) =
      Slots.phase (Junction.parity ((Finset.univ : Finset (Coord n)).toList.map (fun a => x (i,a))) && true) := by
    rw [RecordPhase.parity_sign,RecordPhase.parity_sign,Finset.prod_map_toList,
      Finset.prod_map_toList,fiber,Finset.prod_map]
    rfl
  simpa only [phase,LinearWriteFast.parityAt,Bool.and_true] using h

theorem filled_copy (p : Program (Fin n)) (r : Bits (Register n)) (y : Word n) :
    Scatter.copyWord ((·.map recordWire) ∘ roleSource p)
      (Sum.elim r (maskWord (filled p r y))) = Sum.elim r (unfilled y) := by
  funext j
  rcases j with j|j
  · rfl
  rcases j with ((i|z)|((i|x)|((a|b)|s)))
  · simp [Scatter.copyWord,filled,maskWord,unfilled,roleSource]
  · simp [Scatter.copyWord,filled,maskWord,unfilled,readPort,recordBits]
  · simp only [Scatter.copyWord,maskWord,Sum.elim_inl,Sum.elim_inr,
      LinearWriteFast.faninWord,Function.comp_apply,filled,roleSource,Option.map_none,
      Option.getD_none,Bool.xor_false,unfilled]
    rw [mask_parity]
    change xor (rowBits (transportRows p) (recordBits r) (i,.X))
      (Junction.parity ((Finset.univ : Finset (Coord n)).toList.map
        (fun a => readPort (recordBits r) (xSource p (i,a))))) = false
    rw [copied_x]
    simp
  · simp [Scatter.copyWord,filled,maskWord,LinearWriteFast.faninWord,unfilled,readPort,recordBits]
  · simp [Scatter.copyWord,filled,maskWord,unfilled,readPort,recordBits]
  · simp [Scatter.copyWord,filled,maskWord,unfilled,readPort,recordBits]
  · simp [Scatter.copyWord,filled,maskWord,unfilled,readPort,recordBits]

private theorem filled_flip (p : Program (Fin n)) (r : Bits (Register n)) (y : Word n) :
    flipWord (filled p r y) = filled p r (shiftedBits (rowBits (transportRows p) (recordBits r)) y) := by
  funext j
  rcases j with ((i|z)|((i|x)|((a|b)|s))) <;> rfl

private theorem filled_factor (p : Program (Fin n)) (r : Bits (Register n)) (y : Word n) :
    coreFactor (filled p r y) =
      (correctionPhase p).eval (recordBits r) *
        signWeight (rowBits (transportRows p) (recordBits r)) y := by
  have records_correct :
      recordFactor (fun j => filled p r y (.inr (.inr j))) =
        (correctionPhase p).eval (recordBits r) := by
    rw [recordFactor,mul_comm,← eval_ports]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [Bool.and_comm]
    rfl
  rw [coreFactor,records_correct,mul_comm]
  congr 1
  rw [liveFactor,Fintype.prod_prod_type,signWeight]
  apply Finset.prod_congr rfl
  intro i _
  rw [← copied_z p i,parity_sign,Finset.prod_map_toList]
  rfl

/-- After the five correction clocks the coherent action is exact on every
supported output word, including the prescribed work values. -/
theorem filled_output (p : Program (Fin n)) (φ : Ket (Triple n))
    (r : Bits (Register n)) (y : Word n) :
    run (correctProgram p) (correctionInput φ) (Sum.elim r (filled p r y)) =
      correct p φ (Sum.elim r y) := by
  rw [correctProgram_action,filled_flip,filled_copy,filled_factor]
  have h : recordBits r = bellBits (r ∘ Sum.inr) (r ∘ Sum.inl) := by
    rw [← recordBits_bell]
    congr 1
    funext j; cases j <;> rfl
  have hr : Sum.elim (r ∘ Sum.inl) (r ∘ Sum.inr) = r := by
    funext j; cases j <;> rfl
  have input (a : Word n) : correctionInput φ (Sum.elim r (unfilled a)) = φ (Sum.elim r a) := by
    change (if unfilled a = unfilled a then φ (Sum.elim r a) else 0) = _
    simp
  rw [input,h]
  change _ = _ * _ * φ (Sum.elim (Sum.elim (r ∘ Sum.inl) (r ∘ Sum.inr)) _)
  rw [hr]
  rfl


/-- The correction has no amplitude outside the specified work values. -/
theorem correction_exact (p : Program (Fin n)) (φ : Ket (Triple n))
    (r : Bits (Register n)) (x : Bits (Core n)) :
    run (correctProgram p) (correctionInput φ) (Sum.elim r x) =
      if x = filled p r (live x) then correct p φ (Sum.elim r (live x)) else 0 := by
  classical
  split_ifs with h
  · conv_lhs => rw [h]
    exact filled_output p φ r (live x)
  rw [correctProgram_action]
  let src := ((·.map recordWire) ∘ roleSource p)
  let image (t : Bits (Core n)) := Scatter.copyWord src (Sum.elim r (maskWord (flipWord t)))
  change coreFactor (flipWord x) * correctionInput φ (image x) = 0
  have inj : Function.Injective image := by
    intro a b eq
    have eq' := congrArg (Scatter.copyWord src) eq
    simp only [image,Scatter.copy_twice] at eq'
    apply flipWord_involutive.injective
    apply maskWord_involutive.injective
    funext j
    exact congrFun eq' (.inr j)
  by_cases blank : (image x ∘ Sum.inr) = unfilled (live (image x ∘ Sum.inr))
  · let y := live (image x ∘ Sum.inr)
    let y' := shiftedBits (rowBits (transportRows p) (recordBits r)) y
    have twice : shiftedBits (rowBits (transportRows p) (recordBits r)) y' = y := by
      funext j
      simp [y',shiftedBits]
    have imageFilled : image (filled p r y') = Sum.elim r (unfilled y) := by
      change Scatter.copyWord src (Sum.elim r (maskWord (flipWord (filled p r y')))) = _
      rw [filled_flip,twice]
      exact filled_copy p r y
    have imageX : image x = Sum.elim r (unfilled y) := by
      funext j
      rcases j with i|i
      · rfl
      · exact congrFun blank i
    have eq := inj (imageX.trans imageFilled.symm)
    have eqLive : live x = y' := congrArg live eq
    apply False.elim
    apply h
    rw [eqLive]
    exact eq
  · simp [correctionInput,blank]

/-- Bell CNOT and Hadamard, followed by five correction clocks. -/
noncomputable def liveProgram (p : Program (Fin n)) : Program (RelayRegister n) :=
  parallel (bellProgram id) [] ++ correctProgram p

theorem liveProgram_depth (p : Program (Fin n)) : depth (liveProgram p) = 7 := rfl

private theorem bell_on_input (φ : Ket (Triple n)) :
    run (parallel (bellProgram id) ([] : Program (Core n))) (correctionInput φ) =
      correctionInput (run (parallel (bellProgram id) []) φ) := by
  funext w
  let r := w ∘ Sum.inl
  let x := w ∘ Sum.inr
  have split : Sum.elim r x = w := by
    funext j; cases j <;> rfl
  rw [← split]
  change Spectator.slice (run (parallel (bellProgram id) []) (correctionInput φ)) x r = _
  rw [Spectator.parallel_slice]
  change run (bellProgram id) (Spectator.slice (correctionInput φ) x) r =
    if x = unfilled (live x) then run (parallel (bellProgram id) []) φ (Sum.elim r (live x)) else 0
  by_cases ready : x = unfilled (live x)
  · have slice : Spectator.slice (correctionInput φ) x = Spectator.slice φ (live x) := by
      funext a
      change (if x = unfilled (live x) then φ (Sum.elim a (live x)) else 0) = _
      rw [ite_eq_left ready]
      rfl
    rw [slice,ite_eq_left ready]
    exact (congrFun (Spectator.parallel_slice (bellProgram id) φ (live x)) r).symm
  · have slice : Spectator.slice (correctionInput φ) x = 0 := by
      funext a
      change (if x = unfilled (live x) then φ (Sum.elim a (live x)) else 0) = _
      rw [ite_eq_right ready]
      rfl
    rw [slice,← linearRun_apply,map_zero,ite_eq_right ready]
    rfl

/-- The exact post-relay state. Its workspace values and Bell amplitudes
are independent of the live input, so every retired wire can be cleaned in
parallel with the next live computation. -/
theorem liveProgram_exact (p : Program (Fin n)) (cl : GeneralClifford.IsClifford p)
    (ψ : Ket (Fin n)) (r : Bits (Register n)) (x : Bits (Core n)) :
    run (liveProgram p) (correctionInput (Spread.attach p ψ)) (Sum.elim r x) =
      if x = filled p r (live x) then Slots.scale^(2*n) * run p ψ (live x) else 0 := by
  rw [liveProgram,run_append,bell_on_input,correction_exact,correct_bell_output p cl]
  rfl

end DepthReduction.Efficient.Relay

module

public import DepthReduction.Exact.ArithmeticBank
public import DepthReduction.Exact.InPlaceIncrement

/-! # One coherently programmed CNOT/fanout layer -/

@[expose] public section

namespace DepthReduction.Exact.Select

open Circuit
open Paper.Composition (Register)

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev FanoutCode (I : Type) := I × I
abbrev FanoutData (I : Type) := I ⊕ FanoutCode I

/-- An active source cannot be an active target in the same layer. -/
def ValidFanoutCode (p : FanoutCode I → Bool) : Prop :=
  ∀ i j k, p (i,j) = true → p (k,i) = false

def incomingParity (p : FanoutCode I → Bool) (x : I → Bool) (j : I) : Bool :=
  (Finset.univ.toList : List I).foldr (fun i v => xor (x i && p (i,j)) v) false

def programFanoutWord (p : FanoutCode I → Bool) (x : I → Bool) : I → Bool :=
  fun j => xor (x j) (incomingParity p x j)

omit [DecidableEq I] in
theorem fanout_word_involutive (p : FanoutCode I → Bool) (valid : ValidFanoutCode p) :
    Function.Involutive (programFanoutWord p) := by
  intro x
  have quiet (i j : I) (h : p (i,j) = true) : programFanoutWord p x i = x i := by
    unfold programFanoutWord incomingParity
    have fold (l : List I) : l.foldr (fun k v => xor (x k && p (k,i)) v) false = false := by
      induction l with
      | nil => rfl
      | cons k l ih => simp [valid i j k h,ih]
    rw [fold]
    simp
  have exactRow (i j : I) :
      (programFanoutWord p x i && p (i,j)) = (x i && p (i,j)) := by
    cases h : p (i,j)
    · simp
    · rw [quiet i j h]
  funext j
  have fold (l : List I) :
      l.foldr (fun i v => xor (programFanoutWord p x i && p (i,j)) v) false =
      l.foldr (fun i v => xor (x i && p (i,j)) v) false := by
    simp_rw [exactRow]
  change xor (xor (x j) (incomingParity p x j)) (incomingParity p (programFanoutWord p x) j) = x j
  rw [show incomingParity p (programFanoutWord p x) j = incomingParity p x j from fold _]
  cases x j <;> cases incomingParity p x j <;> rfl

def fanoutRow (j : I) : Bank.Poly (FanoutData I) :=
  [[.inl j]] ++ (Finset.univ.toList : List I).map (fun i => [.inl i, .inr (i,j)])

omit [DecidableEq I] in
theorem fanout_row_degree (j : I) : Bank.degreeLE (fanoutRow j) 2 := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · obtain rfl := List.mem_singleton.mp h
    simp
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    simp

omit [DecidableEq I] in
theorem fanout_row_eval (j : I) (v : FanoutData I → Bool) :
    Bank.eval (fanoutRow j) v = programFanoutWord (v ∘ Sum.inr) (v ∘ Sum.inl) j := by
  rw [fanoutRow,Bank.eval_add]
  change xor (Bank.eval (Bank.lit (.inl j)) v) _ = _
  rw [Bank.eval_lit]
  congr 1
  unfold incomingParity
  generalize (Finset.univ : Finset I).toList = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,Bank.eval,List.foldr_cons,List.all_cons,List.all_nil,Bool.and_true,
      Function.comp_apply] at ih ⊢
    rw [ih]

private abbrev Full (I : Type) := FanoutData I ⊕ I

private def swapLayout (I : Type) : (I ⊕ I) ⊕ FanoutCode I ≃ Full I :=
  ((Equiv.sumAssoc I I (FanoutCode I)).trans
    (Equiv.sumCongr (Equiv.refl I) (Equiv.sumComm I (FanoutCode I)))).trans
      (Equiv.sumAssoc I (FanoutCode I) I).symm

private def swapData (I : Type) [Fintype I] [DecidableEq I] : Program (Full I) :=
  (parallel (Reversible.swapRegisters (A := I)) ([] : Program (FanoutCode I))).map
    (Layer.rename (swapLayout I).toEmbedding)

private def wordSwap (v : Full I → Bool) : Full I → Bool :=
  Sum.elim (Sum.elim (v ∘ Sum.inr) (v ∘ Sum.inl ∘ Sum.inr)) (v ∘ Sum.inl ∘ Sum.inl)

private theorem swapData_action (ψ : Ket (Full I)) :
    run (swapData I) ψ = ψ ∘ wordSwap := by
  let e := swapLayout I
  let η := relabel e.symm ψ
  have hη : relabel e η = ψ := by
    funext x
    simp [η,relabel,Function.comp_def]
  conv_lhs => rw [← hη]
  rw [swapData,rename_run]
  funext x
  change run (parallel Reversible.swapRegisters ([] : Program (FanoutCode I))) η (x ∘ e) = ψ (wordSwap x)
  rw [ControlledIncrement.parallel_left_word _ _ (fun φ => funext (Reversible.swap_action φ))]
  apply congrArg ψ
  funext i
  rcases i with (i|i)|i <;> rfl

def fanoutAction (ψ : Ket (FanoutData I)) : Ket (FanoutData I) := fun x =>
  ψ (Sum.elim (programFanoutWord (x ∘ Sum.inr) (x ∘ Sum.inl)) (x ∘ Sum.inr))

/-- Work with arbitrary coherent superpositions of all legal descriptions.
No behavior is specified on amplitudes at invalid descriptions. -/
def FanoutInput (ψ : Ket (FanoutData I)) : Prop :=
  ∀ x, ¬ ValidFanoutCode (x ∘ Sum.inr) → ψ x = 0

omit [Fintype I] [DecidableEq I] in
/-- A valid basis code can accompany any data ket. Its code is preserved. -/
theorem fanout_basis_valid (p : FanoutCode I → Bool) (valid : ValidFanoutCode p) (ψ : Ket I) :
    FanoutInput (tensor ψ (NativeBank.basis p)) := by
  intro x invalid
  have ne : x ∘ Sum.inr ≠ p := fun h => invalid (h.symm ▸ valid)
  simp [tensor,NativeBank.basis,ne]

omit [DecidableEq I] in
theorem fanout_basis_action (p : FanoutCode I → Bool) (ψ : Ket I) :
    fanoutAction (tensor ψ (NativeBank.basis p)) =
      tensor (ψ ∘ programFanoutWord p) (NativeBank.basis p) := by
  funext x
  have code (w : I → Bool) : Sum.elim w (x ∘ Sum.inr) ∘ Sum.inr = x ∘ Sum.inr := rfl
  have data (w : I → Bool) : Sum.elim w (x ∘ Sum.inr) ∘ Sum.inl = w := rfl
  by_cases e : x ∘ Sum.inr = p <;> simp [fanoutAction,tensor,NativeBank.basis,code,data,e]

omit [DecidableEq I] in
private theorem fanout_row_count :
    (CoherentWrite.polynomial (fanoutRow (I := I)) CoherentWrite.controls).length =
      Fintype.card I*(Fintype.card I+1) := by
  unfold CoherentWrite.polynomial Bank.sum
  rw [List.length_flatten]
  simp [List.map_map,CoherentWrite.row,fanoutRow,CoherentWrite.controls]

/-- In-place programmable fanout using two polynomial XOR writes and
a three-clock data swap. The second write erases the old data on every
valid description. Scratch is quadratic in the data width. -/
theorem programmable_fanout :
    ∃ C : ℕ, ∀ {I : Type} [Fintype I] [DecidableEq I], ∃ (R : Register)
      (q : Program (FanoutData I ⊕ R.Wire)),
        depth q ≤ 2*(70*Manuscript.depthBound+246)+3 ∧
        Fintype.card R.Wire ≤ Fintype.card I+C*(Fintype.card I*(Fintype.card I+1)) ∧
        ∀ ψ, FanoutInput ψ → run q (cleanInput ψ) = cleanInput (fanoutAction ψ) := by
  obtain ⟨C,E,H⟩ := ArithmeticBank.xor_write
  refine ⟨C*8^E,fun {I} _ _ => ?_⟩
  obtain ⟨A,p,pd,pw,pa⟩ := H (fanoutRow (I := I)) 2 fanout_row_degree
  let e := Equiv.sumAssoc (FanoutData I) I A.Wire
  let q := (p ++ parallel (swapData I) ([] : Program A.Wire) ++ p).map (Layer.rename e.toEmbedding)
  let B : Register := ⟨I,inferInstance,inferInstance⟩
  refine ⟨B.sum A,q,?_,?_,fun ψ legal => ?_⟩
  · have ds : depth (parallel (swapData I) ([] : Program A.Wire)) = 3 := rfl
    simp only [q,depth,List.length_map,List.length_append] at ds pd ⊢
    omega
  · rw [fanout_row_count,show (2 : ℕ)+6 = 8 by decide] at pw
    simp only [Fintype.card_sum] at pw
    change Fintype.card (I ⊕ A.Wire) ≤ _
    rw [Fintype.card_sum,Nat.mul_comm (C*8^E)]
    omega
  let write (v : Full I → Bool) := Sum.elim (v ∘ Sum.inl) fun j =>
    xor (v (.inr j)) (programFanoutWord (v ∘ Sum.inl ∘ Sum.inr) (v ∘ Sum.inl ∘ Sum.inl) j)
  have action (χ : Ket (Full I)) : run p (cleanInput χ) = cleanInput (χ ∘ write) := by
    rw [pa]
    congr 1
    funext v
    apply congrArg χ
    funext j
    rcases j with j|j
    · rfl
    · have h : j ∈ (CoherentWrite.controls : List I) := by simp [CoherentWrite.controls]
      simp [CoherentWrite.move,CoherentWrite.values,h,write,fanout_row_eval,Function.comp_assoc]
  rw [← nested_input (A := I) (B := A.Wire) ψ,show q = _ from rfl,rename_run,
    run_append,run_append,action,logical_action,swapData_action,action]
  rw [← nested_input (A := I) (B := A.Wire) (fanoutAction ψ)]
  congr 2
  funext v
  let x := v ∘ Sum.inl ∘ Sum.inl
  let c := v ∘ Sum.inl ∘ Sum.inr
  let z := v ∘ Sum.inr
  let y := fun j => xor (z j) (programFanoutWord c x j)
  let w := fun j => xor (x j) (programFanoutWord c y j)
  change cleanInput ψ (Sum.elim (Sum.elim y c) w) =
    cleanInput (fanoutAction ψ) (Sum.elim (Sum.elim x c) z)
  by_cases ok : ValidFanoutCode c
  · have invol := fanout_word_involutive c ok
    have clean : (∀ j, w j = false) ↔ ∀ j, z j = false := by
      constructor
      · intro hw
        have eq : x = programFanoutWord c y := by
          funext j
          have h := hw j
          change xor (x j) (programFanoutWord c y j) = false at h
          cases hx : x j <;> cases hy : programFanoutWord c y j <;> simp_all
        have back : programFanoutWord c x = y := by rw [eq,invol y]
        intro j
        have q := congrFun back j
        change programFanoutWord c x j = xor (z j) (programFanoutWord c x j) at q
        cases hz : z j <;> cases hy : programFanoutWord c x j <;> simp_all
      · intro hz
        have eq : y = programFanoutWord c x := by funext j; simp [y,hz]
        intro j
        simp [w,eq,invol x]
    by_cases hz : ∀ j, z j = false
    · have e : y = programFanoutWord c x := by funext j; simp [y,hz]
      simp only [cleanInput,Sum.elim_inr,clean,hz,fanoutAction]
      rw [e]
      rfl
    · simp [cleanInput,clean,hz]
  · have hy := legal (Sum.elim y c) ok
    have hx := legal (Sum.elim (programFanoutWord c x) c) ok
    simp [cleanInput,fanoutAction,hy,hx,Function.comp_def]

end
end DepthReduction.Exact.Select

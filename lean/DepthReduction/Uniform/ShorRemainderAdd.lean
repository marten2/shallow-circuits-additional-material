module

public import DepthReduction.Uniform.ShorCleanAdderCode
public import DepthReduction.Uniform.ShorIntervalFlagBridge

/-! # Bridge the interval correction and the clean remainder adder -/

@[expose] public section

namespace DepthReduction.Uniform.ShorRemainderAdd

open Circuit NativeBank ShorUniform ShorIntervalSource TerminalSource
open Exact.PlacedReversibleRows Exact.DyadicCatalysis
open Exact.VasconcelosWideCircuit (relabel_basis)

abbrev baseWidth (w : ℕ) := frameWidth w + ShorFlagBroadcast.width (w+1)
abbrev Adder (w : ℕ) := Fin (ShorCleanAdder.flatWidth w)
abbrev Base (w : ℕ) := Fin (baseWidth w)
abbrev Wires (w n : ℕ) := (Base w ⊕ Adder w) ⊕ Fin n
abbrev width (w n : ℕ) := baseWidth w+ShorCleanAdder.flatWidth w+n

def chart (w n : ℕ) : Wires w n ≃ Fin (width w n) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv

def subtotalPort (w : ℕ) (j : Fin w) : Base w :=
  ⟨j.val, by
    have inRange := j.isLt
    change j.val < w+w+1+literalWires w+flagWidth w+rowBankWidth w+ShorFlagBroadcast.width (w+1)
    omega⟩

def correctionPort (w : ℕ) (j : Fin w) : Base w :=
  ⟨frameWidth w + ((w+1)*(w+1)+(w+1)*(w+1)) + j.val, by
    have inRange := j.isLt
    change frameWidth w+((w+1)*(w+1)+(w+1)*(w+1))+j.val <
      frameWidth w+((w+1)*(w+1)+(w+1)*(w+1)+(w+1))
    omega⟩

def loadOrigin (w : ℕ) (j : Adder w) : Option (Base w) :=
  if lo : j.val<w then some (subtotalPort w ⟨j.val,lo⟩)
  else if hi : j.val<w+w then some (correctionPort w ⟨j.val-w,by omega⟩)
  else none

/-- Only head positions of the two adder input words receive a copy. -/
def load (w n : ℕ) : Program (Wires w n) :=
  parallel [generatedLayer (loadOrigin w)] ([] : Program (Fin n))

def adder (w n : ℕ) : Program (Wires w n) :=
  parallel (parallel ([] : Program (Base w)) (ShorCleanAdder.flatProgram w)) ([] : Program (Fin n))

def copyOrigin {w n : ℕ} (fit : n ≤ w) (i : Fin n) :
    Option (Fin (baseWidth w+ShorCleanAdder.flatWidth w)) :=
  some (finSumFinEquiv (.inr (ShorCleanAdder.numbered w (ShorCleanAdder.out (Fin.castLE fit i)))))

theorem copyOrigin_val {w n : ℕ} (fit : n ≤ w) (i : Fin n) :
    ((copyOrigin (w := w) fit i).map Fin.val).getD 0 = baseWidth w+w+w+i.val := by
  change baseWidth w+(w+w+i.val) = _
  omega

def copy (w n : ℕ) (fit : n ≤ w) : Program (Wires w n) :=
  let e := Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl (Fin n))
  [generatedLayer (copyOrigin fit)].map (Layer.rename e.toEmbedding)

/-- Load, write the sum, copy its low output bits, erase sum, and unload.
The whole interval frame is preserved, including arbitrary spectator bits. -/
def body (w n : ℕ) (fit : n ≤ w) : Program (Wires w n) :=
  load w n ++ adder w n ++ copy w n fit ++ adder w n ++ load w n

def program (w n : ℕ) (fit : n ≤ w) : Program (Fin (width w n)) :=
  (body w n fit).map (Layer.rename (chart w n).toEmbedding)

noncomputable def result {w n : ℕ} (b : Base w → Bool) (i : Fin n) : Bool :=
  ((wordValue (b ∘ subtotalPort w)) + (wordValue (b ∘ correctionPort w))).getLsbD i.val

theorem result_fromWords {w n : ℕ} (b : Base w → Bool)
    (x c : Fin w → Bool) (first : b ∘ subtotalPort w = x) (second : b ∘ correctionPort w = c) :
    result (n := n) b = fun j => ((wordValue x)+(wordValue c)).getLsbD j.val := by
  unfold result
  rw [first,second]

/-- Identify the low bits with the addition used in the CRT remainder law. -/
theorem result_addition {w n : ℕ} (fit : n ≤ w) (b : Base w → Bool)
    (x c : Fin w → Bool) (first : b ∘ subtotalPort w = x) (second : b ∘ correctionPort w = c) :
    result (n := n) b = fun j =>
      Exact.Subtraction.addition (Sum.elim x c) (.inr (Fin.castLE fit j)) := by
  have spell : Exact.SubtractionPreparation.encode (wordValue x) (wordValue c) = Sum.elim x c := by
    funext j
    rcases j with j|j
    · exact congrFun ((wordEquiv w).apply_symm_apply x) j
    · exact congrFun ((wordEquiv w).apply_symm_apply c) j
  rw [result_fromWords b x c first second,← spell,Exact.Subtraction.addition_correct,BitVec.add_comm]
  rfl

theorem subtotalPort_val (w : ℕ) (j : Fin w) : (subtotalPort w j).val = j.val :=
  rfl

theorem correctionPort_correctionTarget (w : ℕ) (j : Fin w) :
    correctionPort w j = finSumFinEquiv
      (.inr (ShorParityEmit.layout ((w+1)*(w+1)) (w+1) (w+1) (.inr (.inl j.castSucc)))) := by
  apply Fin.ext
  change frameWidth w + ((w+1)*(w+1)+(w+1)*(w+1)) + j.val =
    frameWidth w + (ShorParityEmit.layout ((w+1)*(w+1)) (w+1) (w+1) (.inr (.inl j.castSucc))).val
  rw [ShorParityEmit.layout_target,Fin.val_castSucc]
  omega

theorem program_depth (w n : ℕ) (fit : n ≤ w) :
    depth (program w n fit) = 126*w+3 := by
  have d : depth (ShorCleanAdder.flatProgram w) = 63*w := by
    simpa [ShorCleanAdder.flatProgram,depth] using ShorCleanAdder.program_depth w
  have adderDepth : depth (adder w n) = 63*w := by
    rw [adder,parallel_depth,parallel_depth]
    simp [depth] at d ⊢
    exact d
  have loadDepth : depth (load w n) = 1 := rfl
  have copyDepth : depth (copy w n fit) = 1 := rfl
  simp only [program,body,depth,List.length_map,List.length_append]
  change depth (load w n) + depth (adder w n) + depth (copy w n fit) + depth (adder w n) +
    depth (load w n) = _
  rw [loadDepth,adderDepth,copyDepth]
  omega

private theorem generated_basis {n m : ℕ} (origin : Fin m → Option (Fin n)) (x : Fin n ⊕ Fin m → Bool) :
    run [generatedLayer origin] (basis x) = basis (Scatter.copyWord origin x) := by
  rw [generatedLayer_action,run_singleton]
  funext y
  have inv := Scatter.copy_twice origin
  have hit : Scatter.copyWord origin y = x ↔ y = Scatter.copyWord origin x :=
    ⟨fun h => by rw [← h, inv], fun h => by rw [h, inv]⟩
  rw [Scatter.layer_act]
  simp [basis,hit]

def addData {w : ℕ} (b : Base w → Bool) (z : Fin w → Bool) : ShorCleanAdder.Data w → Bool :=
  Sum.elim (Sum.elim (b ∘ subtotalPort w) (b ∘ correctionPort w)) z

def addWord {w : ℕ} (b : Base w → Bool) (z : Fin w → Bool) : Adder w → Bool :=
  zeroExtend (A := ShorCleanAdder.Work w) (addData b z) ∘ (ShorCleanAdder.numbered w).symm

def stageWord {w n : ℕ} (b : Base w → Bool) (a : Adder w → Bool) (y : Fin n → Bool) : Wires w n → Bool :=
  Sum.elim (Sum.elim b a) y

private theorem loadWord {w : ℕ} (b : Base w → Bool) :
    Scatter.copyWord (loadOrigin w) (Sum.elim b (fun _ => false)) =
      Sum.elim b (addWord b (fun _ => false)) := by
  funext j
  rcases j with i|i
  · rfl
  · obtain ⟨q,rfl⟩ := (ShorCleanAdder.numbered w).surjective i
    change xor false (((loadOrigin w (ShorCleanAdder.numbered w q)).map b).getD false) =
      zeroExtend (A := ShorCleanAdder.Work w) (addData b (fun _ => false))
        ((ShorCleanAdder.numbered w).symm ((ShorCleanAdder.numbered w) q))
    rw [Equiv.symm_apply_apply,Bool.false_xor]
    have room (i : Fin w) := i.isLt
    rcases q with (((i|i)|i)|i)
    · change ((loadOrigin w (ShorCleanAdder.numbered w (.inl (.inl (.inl i))))).map b).getD false = _
      have v : (ShorCleanAdder.numbered w (.inl (.inl (.inl i)))).val = i.val := rfl
      simp only [loadOrigin,v,dite_eq_left (room i)]
      rfl
    · have low : ¬ (w+i.val < w) := by omega
      have high : w+i.val < w+w := by have := room i; omega
      have v : (ShorCleanAdder.numbered w (.inl (.inl (.inr i)))).val = w+i.val := rfl
      simp only [loadOrigin,v,dite_eq_right low,dite_eq_left high]
      change b (correctionPort w ⟨w+i.val-w, _⟩) = b (correctionPort w i)
      congr 2
      exact Fin.ext (Nat.add_sub_cancel_left _ _)
    · have low : ¬ (w+w+i.val < w) := by omega
      have high : ¬ (w+w+i.val < w+w) := by omega
      have v : (ShorCleanAdder.numbered w (.inl (.inr i))).val = w+w+i.val := rfl
      simp only [loadOrigin,v,dite_eq_right low,dite_eq_right high]
      rfl
    · have low : ¬ (w+w+w+i.val < w) := by omega
      have high : ¬ (w+w+w+i.val < w+w) := by omega
      have v : (ShorCleanAdder.numbered w (.inr i)).val = w+w+w+i.val := rfl
      simp only [loadOrigin,v,dite_eq_right low,dite_eq_right high]
      rfl

theorem load_basis {w n : ℕ} (b : Base w → Bool) (y : Fin n → Bool) :
    run (load w n) (basis (stageWord b (fun _ => false) y)) =
      basis (stageWord b (addWord b (fun _ => false)) y) := by
  simp only [stageWord,tensor_basis,load,parallel_run,run_nil]
  rw [← tensor_basis b (fun _ : Adder w => false),generated_basis,loadWord,tensor_basis]

theorem unload_basis {w n : ℕ} (b : Base w → Bool) (y : Fin n → Bool) :
    run (load w n) (basis (stageWord b (addWord b (fun _ => false)) y)) =
      basis (stageWord b (fun _ => false) y) := by
  simp only [stageWord,tensor_basis,load,parallel_run,run_nil]
  rw [← tensor_basis b (addWord b (fun _ => false)),generated_basis,← loadWord,Scatter.copy_twice,tensor_basis]

theorem adder_basis {w n : ℕ} (b : Base w → Bool) (z : Fin w → Bool) (y : Fin n → Bool) :
    run (adder w n) (basis (stageWord b (addWord b z) y)) =
      basis (stageWord b (addWord b (fun j => xor (z j) (result b j))) y) := by
  simp only [stageWord,tensor_basis,adder,parallel_run,run_nil]
  congr 2
  have h := ShorCleanAdder.program_clean (basis (addData b z))
  have move : (basis (addData b z)) ∘ ShorCleanAdder.addMove =
      basis (addData b (fun j => xor (z j) (result b j))) := by
    have im : ShorCleanAdder.addMove (addData b z) =
        addData b (fun j => xor (z j) (result b j)) := by
      funext i
      rcases i with (i|i)|i <;> rfl
    rw [← im]
    have inv := ShorCleanAdder.addMove_involutive w
    funext x
    have tests : ShorCleanAdder.addMove x = addData b z ↔ x = ShorCleanAdder.addMove (addData b z) :=
      ⟨fun e => by rw [← e,inv], fun e => by rw [e,inv]⟩
    simp [basis,tests]
  rw [move,clean_basis,clean_basis] at h
  change run ((ShorCleanAdder.program w).map (Layer.rename (ShorCleanAdder.numbered w).toEmbedding))
    (basis (zeroExtend (A := ShorCleanAdder.Work w) (addData b z) ∘ (ShorCleanAdder.numbered w).symm)) =
    basis (zeroExtend (A := ShorCleanAdder.Work w) (addData b (fun j => xor (z j) (result b j))) ∘
      (ShorCleanAdder.numbered w).symm)
  rw [← relabel_basis,rename_run,h,relabel_basis]

theorem copy_basis {w n : ℕ} (fit : n ≤ w) (b : Base w → Bool) (z : Fin w → Bool) (y : Fin n → Bool) :
    run (copy w n fit) (basis (stageWord b (addWord b z) y)) =
      basis (stageWord b (addWord b z) (fun j => xor (y j) (z (Fin.castLE fit j)))) := by
  let e : (Fin (baseWidth w+ShorCleanAdder.flatWidth w) ⊕ Fin n) ≃ Wires w n :=
    Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl (Fin n))
  let p := Sum.elim b (addWord b z) ∘ finSumFinEquiv.symm
  let x := Sum.elim p y
  have transport (t : Fin n → Bool) : Sum.elim p t ∘ e.symm = stageWord b (addWord b z) t := by
    funext j
    rcases j with i|i
    · change p (finSumFinEquiv i) = _
      simp [p,Function.comp_def]
      rfl
    · rfl
  have hx : Scatter.copyWord (copyOrigin fit) x =
      Sum.elim p (fun j => xor (y j) (z (Fin.castLE fit j))) := by
    funext k
    rcases k with k|k
    · rfl
    · change xor (y k) (p (finSumFinEquiv (.inr (ShorCleanAdder.numbered w
          (ShorCleanAdder.out (Fin.castLE fit k)))))) = _
      simp only [p,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr,addWord]
      rfl
  change run ([generatedLayer (copyOrigin fit)].map (Layer.rename e.toEmbedding)) _ = _
  rw [← transport y,← relabel_basis,rename_run,generated_basis,hx,relabel_basis,transport]

/-- Clean on the source frame, arbitrary dirty result on the low output,
with all arithmetic scratch erased. -/
theorem body_basis {w n : ℕ} (fit : n ≤ w) (b : Base w → Bool) (y : Fin n → Bool) :
    run (body w n fit) (basis (stageWord b (fun _ => false) y)) =
      basis (stageWord b (fun _ => false) (fun j => xor (y j) (result b j))) := by
  rw [body,run_append,run_append,run_append,run_append,load_basis,adder_basis]
  simp only [Bool.false_xor]
  rw [copy_basis fit,adder_basis]
  simp only [Bool.xor_self]
  rw [unload_basis]
  rfl

theorem program_basis {w n : ℕ} (fit : n ≤ w) (b : Base w → Bool) (y : Fin n → Bool) :
    run (program w n fit) (relabel (chart w n) (basis (stageWord b (fun _ => false) y))) =
      relabel (chart w n) (basis (stageWord b (fun _ => false) (fun j => xor (y j) (result b j)))) := by
  rw [program,rename_run,body_basis fit]

def logicalChart (w n : ℕ) : (Base w ⊕ Fin n) ⊕ Adder w ≃ Wires w n :=
  (Equiv.sumAssoc (Base w) (Fin n) (Adder w)).trans
    ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm (Fin n) (Adder w))).trans
      (Equiv.sumAssoc (Base w) (Adder w) (Fin n)).symm)

def outputChart (w n : ℕ) : (Base w ⊕ Fin n) ⊕ Adder w ≃ Fin (width w n) :=
  (logicalChart w n).trans (chart w n)

noncomputable def move {w n : ℕ} (x : Base w ⊕ Fin n → Bool) : Base w ⊕ Fin n → Bool :=
  Sum.elim (x ∘ Sum.inl) (fun j => xor (x (.inr j)) (result (x ∘ Sum.inl) j))

theorem move_involutive (w n : ℕ) : Function.Involutive (move (w := w) (n := n)) := by
  intro x
  funext j
  rcases j with j|j
  · rfl
  · let r := result (x ∘ Sum.inl) j
    change xor (xor (x (.inr j)) r) r = x (.inr j)
    rw [Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

private theorem relabel_cancel {A B : Type} (e : A ≃ B) (ψ : Ket A) : relabel e.symm (relabel e ψ) = ψ := by
  funext x
  simp [relabel,Function.comp_def]

/-- Exact action on all logical superpositions, preserving the interval and
correction frame, with the adder workspace clean at the boundary. -/
theorem program_clean {w n : ℕ} (fit : n ≤ w) (ψ : Ket (Base w ⊕ Fin n)) :
    run (program w n fit) (relabel (outputChart w n) (cleanInput (A := Adder w) ψ)) =
      relabel (outputChart w n) (cleanInput (ψ ∘ move)) := by
  let e := outputChart w n
  let p := program w n fit
  have basisPack (x : Base w ⊕ Fin n → Bool) :
      relabel e (cleanInput (A := Adder w) (basis x)) =
        relabel (chart w n) (basis (stageWord (x ∘ Sum.inl) (fun _ => false) (x ∘ Sum.inr))) := by
    rw [clean_basis,relabel_basis,relabel_basis]
    congr 1
    funext j
    obtain ⟨j,rfl⟩ := (chart w n).surjective j
    change zeroExtend x ((logicalChart w n).symm ((chart w n).symm (chart w n j))) =
      stageWord (x ∘ Sum.inl) (fun _ => false) (x ∘ Sum.inr) ((chart w n).symm (chart w n j))
    rw [Equiv.symm_apply_apply]
    rcases j with (i|i)|i <;> rfl
  have basisAction (x : Base w ⊕ Fin n → Bool) :
      run p (relabel e (cleanInput (A := Adder w) (basis x))) =
        relabel e (cleanInput (basis (move x))) := by
    rw [basisPack,basisPack]
    dsimp only [p,program]
    rw [rename_run,body_basis fit]
    rfl
  have back (x : Base w ⊕ Fin n → Bool) :
      run (p.map (Layer.rename e.symm.toEmbedding)) (cleanInput (A := Adder w) (basis x)) =
        cleanInput (basis (move x)) := by
    conv_lhs => rw [← relabel_cancel e (cleanInput (A := Adder w) (basis x))]
    rw [rename_run,basisAction,relabel_cancel]
  have linear := of_basis (p.map (Layer.rename e.symm.toEmbedding)) (move_involutive w n).toPerm back ψ
  have h := rename_run e.symm p (relabel e (cleanInput (A := Adder w) ψ))
  rw [relabel_cancel,linear] at h
  have wanted := congrArg (relabel e) h.symm
  rw [show relabel e (relabel e.symm (run p (relabel e (cleanInput (A := Adder w) ψ)))) = _
    from relabel_cancel e.symm _] at wanted
  exact wanted

end DepthReduction.Uniform.ShorRemainderAdd

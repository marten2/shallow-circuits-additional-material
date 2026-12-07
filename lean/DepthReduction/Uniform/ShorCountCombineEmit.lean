module

public import DepthReduction.Uniform.ShorCountCombine
public import DepthReduction.Uniform.TerminalMergeCandidateScheduleBank
public import DepthReduction.Uniform.TerminalRetainedEmit

/-! # Emit one count-merge bank from its dimensions -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountCombine

open Circuit CircuitCode SerializedScan TerminalSeedSerialize TerminalMergeSchedule
  TerminalSerializedChain TerminalNameFlatten

def dimensionTape (a b : ℕ) : Input := Input.ofList (putNat a ++ putNat b)

def leftSize : Query := .counter ⟨2,2,.seq (unary 0 1) (.set 0 (.reg 1))⟩
def rightSize : Query := .counter ⟨2,2,.seq (unary 0 1) (.seq (unary 0 1) (.set 0 (.reg 1)))⟩

theorem dimensionTape_length (a b : ℕ) : (dimensionTape a b).length = a+b+2 := by
  simp [dimensionTape,Input.ofList,putNat]
  omega

theorem leftSize_eval (a b i : ℕ) : leftSize.eval (dimensionTape a b) i = a := by
  let t := dimensionTape a b
  let cap := (t.length+2)^3
  have hi : t.length+2 ≤ cap := Nat.le_self_pow (by decide) _
  let hp : 0 < cap := by omega
  let s : Fin 3 → Fin cap := fun _ => ⟨0,hp⟩
  let u := (unary 0 1).run hp t i s
  have number : (u 1).val = a := (unary_correct t i (by omega : 1 < cap) s 0 1 (by decide) []
    (putNat b) a rfl (by omega) rfl).2.1
  change (Function.update u 0 (u 1) 0).val = _
  rw [Function.update_self,number]

theorem rightSize_eval (a b i : ℕ) : rightSize.eval (dimensionTape a b) i = b := by
  let t := dimensionTape a b
  let cap := (t.length+2)^3
  have hi : t.length+2 ≤ cap := Nat.le_self_pow (by decide) _
  let hp : 0 < cap := by omega
  let s : Fin 3 → Fin cap := fun _ => ⟨0,hp⟩
  let u := (unary 0 1).run hp t i s
  have pos : (u 0).val = (putNat a).length := by
    simpa only [List.length_nil,Nat.zero_add] using (unary_correct t i (by omega : 1 < cap) s 0 1 (by decide) [] (putNat b)
      a rfl (by omega) rfl).1
  let v := (unary 0 1).run hp t i u
  have number : (v 1).val = b := (unary_correct t i (by omega : 1 < cap) u 0 1 (by decide)
    (putNat a) [] b (by simp [t,dimensionTape]) (by omega) pos).2.1
  change (Function.update v 0 (v 1) 0).val = _
  rw [Function.update_self,number]

def leftFlags : Query := .arithAt .add leftSize (smallQuery 1)
def rightFlags : Query := .arithAt .add rightSize (smallQuery 1)
def outputFlags : Query := .arithAt .add (.arithAt .add leftSize rightSize) (smallQuery 1)
def pairCount : Query := .arithAt .mul leftFlags rightFlags
def candidateCount : Query := .arithAt .mul outputFlags pairCount
def logicalWidth : Query := .arithAt .add (.arithAt .add leftFlags rightFlags) outputFlags

def candidate (degree : ℕ) : TermQuery :=
  let pos := positionQuery degree
  let block := .arithAt .mod pos pairCount
  let l := .arithAt .div block rightFlags
  let r := .arithAt .mod block rightFlags
  let out := .arithAt .div pos pairCount
  let term : TermQuery := ⟨smallQuery 3,fun j =>
    if j.val = 0 then l
    else if j.val = 1 then .arithAt .add leftFlags r
    else .arithAt .add (.arithAt .add leftFlags rightFlags) out⟩
  term.guard (eqQuery (.arithAt .add l r) out)

def slotCount (a b : ℕ) : ℕ := (a+b+1)*((a+1)*(b+1))
def width (a b : ℕ) : ℕ := a+1+(b+1)+(a+b+1)

def number (a b : ℕ) : Wires a b ≃ Fin (width a b) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Result a b))).trans finSumFinEquiv

def slotSpec (a b i : ℕ) : Option (List ℕ) :=
  let p := (a+1)*(b+1)
  let l := (i%p)/(b+1)
  let r := (i%p)%(b+1)
  let k := i/p
  if l+r = k then some [l,a+1+r,a+1+(b+1)+k] else none

theorem candidateCount_eval (a b : ℕ) : candidateCount.eval (dimensionTape a b) 0 = slotCount a b := by
  simp [candidateCount,pairCount,leftFlags,rightFlags,outputFlags,Query.eval,Arith.eval,
    leftSize_eval,rightSize_eval,smallQuery_eval,slotCount]

theorem logicalWidth_eval (a b : ℕ) : logicalWidth.eval (dimensionTape a b) 0 = width a b := by
  simp [logicalWidth,leftFlags,rightFlags,outputFlags,Query.eval,Arith.eval,
    leftSize_eval,rightSize_eval,smallQuery_eval,width]

theorem candidate_matches (a b i d : ℕ) (fit : i < ((dimensionTape a b).length+2)^d) :
    (candidate d).Matches (dimensionTape a b) i id (slotSpec a b i) := by
  let t := dimensionTape a b
  let p := (a+1)*(b+1)
  let l := i%p/(b+1)
  let r := i%p%(b+1)
  let k := i/p
  let pred := eqQuery (.arithAt .add (.arithAt .div (.arithAt .mod (positionQuery d) pairCount) rightFlags)
    (.arithAt .mod (.arithAt .mod (positionQuery d) pairCount) rightFlags))
    (.arithAt .div (positionQuery d) pairCount)
  let term : TermQuery := ⟨smallQuery 3,fun z =>
    if z.val = 0 then .arithAt .div (.arithAt .mod (positionQuery d) pairCount) rightFlags
    else if z.val = 1 then .arithAt .add leftFlags (.arithAt .mod (.arithAt .mod (positionQuery d) pairCount) rightFlags)
    else .arithAt .add (.arithAt .add leftFlags rightFlags) (.arithAt .div (positionQuery d) pairCount)⟩
  have live : pred.eval t i = (decide (l+r=k)).toNat := by
    simp only [pred,eqQuery_eval,Query.eval,Arith.eval,leftFlags,rightFlags,pairCount,
      leftSize_eval,rightSize_eval,smallQuery_eval,positionQuery_eval _ _ _ fit,l,r,k,p,t]
  have matchesTerm : term.Matches t i id (some [l,a+1+r,a+1+(b+1)+k]) := by
    refine ⟨by simp,by simp,smallQuery_eval _ _ _,?_⟩
    intro index w e
    fin_cases index
    · have ew := Option.some.inj e
      subst w
      simp only [term,t,l,pairCount,leftFlags,rightFlags,p,ite_true,Query.eval,
        Arith.eval,positionQuery_eval _ _ _ fit,leftSize_eval,rightSize_eval,smallQuery_eval,id]
    · have ew := Option.some.inj e
      subst w
      simp [term,t,r,pairCount,leftFlags,rightFlags,p,Query.eval,Arith.eval,
        positionQuery_eval _ _ _ fit,leftSize_eval,rightSize_eval,smallQuery_eval]
    · have ew := Option.some.inj e
      subst w
      simp [term,t,k,pairCount,leftFlags,rightFlags,p,Query.eval,Arith.eval,
        positionQuery_eval _ _ _ fit,leftSize_eval,rightSize_eval,smallQuery_eval]
    · simp at e
  by_cases h : l+r=k
  · have on : pred.eval t i = true.toNat := by rw [live,decide_eq_true h]
    change (term.guard pred).Matches t i id (if l+r=k then some _ else none)
    rw [ite_eq_left h]
    exact (TermQuery.guard_matches t i id pred term true _ on matchesTerm)
  · have off : pred.eval t i = 0 := by rw [live,decide_eq_false h]; rfl
    change (term.guard pred).Matches t i id (if l+r=k then some _ else none)
    rw [ite_eq_right h]
    change pred.eval t i * term.arity.eval t i = 0
    rw [off,Nat.zero_mul]

def emitBank : Transducer :=
  (unaryStream logicalWidth).append (candidateBankSerializer candidateCount (candidate candidateCount.outputDegree))

theorem emitBank_output (a b : ℕ) :
    emitBank.output (dimensionTape a b) =
      TerminalOriginTape.rawTape (width a b) ((List.range (slotCount a b)).filterMap (slotSpec a b)) := by
  rw [emitBank,Transducer.append_output,unaryStream_output,logicalWidth_eval,
    candidateBankSerializer_output candidateCount _ _ (slotCount a b) (slotSpec a b) id (candidateCount_eval a b)]
  · simp only [Input.append_ofList,TerminalOriginTape.rawTape,putBank,TerminalOriginTape.putTerm,
      TerminalNameFlatten.putTerm,List.map_id_fun,List.map_id]
  · intro i hi
    apply candidate_matches
    exact hi.trans (candidateCount_eval a b ▸ candidateCount.eval_lt (dimensionTape a b) 0)

def numericBank (a b : ℕ) : Bank.Poly (Fin (width a b)) :=
  (bank a b).map (List.map (number a b))

private theorem range_blocks (m n : ℕ) :
    List.range (m*n) = (List.range m).flatMap (fun i => (List.range n).map (i*n+·)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,List.range_add,ih,List.range_succ,List.flatMap_append]
    simp

private theorem block_digits (n q j : ℕ) (hj : j < n) :
    (q*n+j)/n = q ∧ (q*n+j)%n = j := by
  rw [Nat.mul_comm q n,Nat.add_comm,Nat.add_mul_div_left _ _ (by omega : 0 < n),
    Nat.div_eq_of_lt hj,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]
  exact ⟨rfl,rfl⟩

private theorem slot_block (a b : ℕ) (k : Result a b) (i : Fin ((a+1)*(b+1))) :
    slotSpec a b (k.val*((a+1)*(b+1))+i.val) =
      let ij := pairAt a b i
      if sumIndex ij.1 ij.2 = k then
        some ([(.inl (.inl ij.1)),(.inl (.inr ij.2)),(.inr k)].map
          (fun w : Wires a b => (number a b w).val))
      else none := by
  obtain ⟨h₁,h₂⟩ := block_digits ((a+1)*(b+1)) k.val i.val i.isLt
  simp only [slotSpec,h₁,h₂]
  have eq :
      (pairAt a b i).1.val + (pairAt a b i).2.val = k.val ↔
      sumIndex (pairAt a b i).1 (pairAt a b i).2 = k := by
    change (sumIndex (pairAt a b i).1 (pairAt a b i).2).val = k.val ↔ _
    exact Fin.ext_iff.symm
  change (if (pairAt a b i).1.val + (pairAt a b i).2.val = k.val then some _ else none) = _
  by_cases h : sumIndex (pairAt a b i).1 (pairAt a b i).2 = k
  · rw [ite_eq_left (eq.mpr h),ite_eq_left h]
    rfl
  · rw [ite_eq_right (mt eq.mp h),ite_eq_right h]

theorem numericBank_eq (a b : ℕ) :
    (List.range (slotCount a b)).filterMap (slotSpec a b) =
      (numericBank a b).map (List.map Fin.val) := by
  rw [slotCount,range_blocks,List.filterMap_flatMap]
  unfold numericBank bank CoherentWrite.polynomial Bank.sum
  simp only [List.map_map,List.flatten_eq_flatMap,List.flatMap_map,List.map_flatMap,Function.comp_def,orderedTargets,id]
  rw [← List.map_coe_finRange_eq_range (n := a+b+1),List.flatMap_map]
  apply List.flatMap_congr
  intro k _
  rw [List.filterMap_map,← List.map_coe_finRange_eq_range (n := (a+1)*(b+1)),List.filterMap_map]
  unfold CoherentWrite.row rows pairs
  rw [List.filter_map]
  simp only [List.map_map, Function.comp_def]
  have order {A B : Type} (f : A → B) (test : A → Bool) (xs : List A) :
      (xs.filter test).map f = xs.filterMap (fun x => if test x then some (f x) else none) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases e : test x <;> simp [e,ih]
  rw [order]
  apply List.filterMap_congr
  intro i _
  rw [slot_block]
  by_cases h : sumIndex (pairAt a b i).1 (pairAt a b i).2 = k <;> simp [h]

open TerminalSerializedBank TerminalRetainedEmit TerminalOrigins TerminalCompose NativeBank

def emitPhaseBank : Transducer := terminalBankSerializer.comp emitBank

theorem numericBank_degree (a b : ℕ) : Bank.degreeLE (numericBank a b) 3 := by
  intro t ht
  obtain ⟨v,inside,rfl⟩ := List.mem_map.mp ht
  simpa using bank_degree a b v inside

theorem emitPhaseBank_action (a b : ℕ) (ψ : Ket (Fin (width a b) ⊕ Work (numericBank a b))) :
    let p := numericBank a b
    let chart := (Equiv.sumCongr (Equiv.refl (Fin (width a b))) (bankNumbering p)).trans finSumFinEquiv
    CircuitCode.read (emitPhaseBank.output (dimensionTape a b)).toList =
      some ⟨width a b+(bankSlots p).length,terminalBankProgram p⟩ ∧
    run (terminalBankProgram p) (relabel chart ψ) = relabel chart (run (compile p) ψ) := by
  rw [emitPhaseBank,Transducer.comp_output,emitBank_output,numericBank_eq]
  exact terminalBankSerializer_action (numericBank a b)
    (Bank.degree_mono (numericBank_degree a b) (by decide)) ψ

theorem emitPhaseBank_workspace : ∃ C, ∀ n, emitPhaseBank.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitPhaseBank.workspaceBits_le⟩

end DepthReduction.Uniform.ShorCountCombine

module

public import DepthReduction.Uniform.TerminalMergeRuntimeFramedTerminalRead

/-! # Source-derived dimensions and wire queries of the framed terminal -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver.RuntimeFramedTerminal

open Circuit CircuitCode Manuscript Paper.Composition MergeViewDriver TransferExecutor

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- The framed terminal receives the parent's old words and its newly
allocated merge resource words. Both extents are fixed local queries. -/
def prefixWidthQuery : Query :=
  .arithAt .add PreparationWidthField.exteriorOld.query PreparationWidthField.fresh.query

def prefixWidthCode (C E : ℕ) := paddedObserverCode prefixWidthQuery C E

abbrev PrefixState (C E N j : ℕ) :=
  MergeViewDriver.State (paddedTableSlots (prefixWidthCode C E))
    (paddedTableCapacity (prefixWidthCode C E) (paddedViewBound C E N)) (2*j+2)

def prefixWidthPadding (C E : ℕ) (root : Input) :
    Fin (paddedTableCapacity (prefixWidthCode C E) (paddedViewBound C E root.length)) :=
  ⟨paddingSize C E root.length, ((show paddingSize C E root.length ≤ 3*paddingSize C E root.length+1 by omega).trans
    (le_max_right ..)).trans_lt (paddedTableSize_lt _ _)⟩

def prefixWidthStep (C E j : ℕ) (root : Input) :=
  let code := prefixWidthCode C E
  let size := paddedViewBound C E root.length
  let plan := paddedObserverPlan prefixWidthQuery C E j (j-1) size (by omega)
  MergeViewDriver.step plan (paddedTableEnough code size) root (fun _ => prefixWidthPadding C E root)

def answeredCall {slots cap stages : ℕ}
    (next : MergeViewDriver.State slots cap stages → Option (MergeViewDriver.State slots cap stages))
    (s : MergeViewDriver.State slots cap stages) : Call (MergeViewDriver.State slots cap stages) :=
  match next s with
  | some t => .continue t
  | none => match s with
    | ⟨_,.answered value,.empty _⟩ => .return value.val
    | _ => .stuck

def prefixWidthHandler (C E j : ℕ) (root : Input) : Handler Unit (PrefixState C E root.length j) :=
  ⟨fun _ => MergeViewDriver.State.enter (compilerGraphTarget j) .length (.empty _),
    answeredCall (prefixWidthStep C E j root)⟩

private theorem answeredCall_exact {slots cap stages : ℕ}
    {next : MergeViewDriver.State slots cap stages → Option (MergeViewDriver.State slots cap stages)}
    {s t : MergeViewDriver.State slots cap stages} {v : ℕ}
    (trace : MergeViewDriver.Runs next s t) (result : answeredCall next t = .return v) :
    CallRuns (answeredCall next) s v := by
  induction trace with
  | refl => exact .ret result
  | more h _ tail => exact .more (by simp only [answeredCall,h]) (tail result)

theorem prefixWidth_exact (C E parent : ℕ) {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (fits : let root := Input.ofList (encode p).bits
      PaddedCompilerGraphFits (parent+1) (paddingSize C E root.length) root) :
    let root := Input.ofList (encode p).bits
    let j := parent+1
    let a := ordinaryRoundOriginOperand p ord parent
    CallRuns (prefixWidthHandler C E j root).step ((prefixWidthHandler C E j root).start ())
      (CanonicalMergeOldWidth a.state) := by
  intro root j a
  obtain ⟨value,eq,trace⟩ :=
    paddedOperandObserver_exact prefixWidthQuery C E j (j-1) (by omega) root fits
  have observed : value.val = CanonicalMergeOldWidth a.state := by
    have idx : j-1 = parent := by dsimp [j]
    rw [eq,idx]
    let i : Fin j := ⟨parent,Nat.lt_succ_self _⟩
    have ho := PreparationWidthField.eval_operand p ord i .exteriorOld
    have hf := PreparationWidthField.eval_operand p ord i .fresh
    change PreparationWidthField.exteriorOld.query.eval (operandTapeAt root parent) 0 +
      PreparationWidthField.fresh.query.eval (operandTapeAt root parent) 0 = _
    rw [ho,hf]
    rfl
  change CallRuns (answeredCall (prefixWidthStep C E j root))
    (MergeViewDriver.State.enter (compilerGraphTarget j) .length (.empty _)) _
  apply answeredCall_exact trace
  rw [← observed]
  rfl

inductive PortState (C E N j : ℕ) where
  | route (reader : RuntimeAddress.State C E N j)
  | done (value : ℕ)

/-- Original parent ports use the actual origin service. Local elimination
and terminal scratch form the fresh suffix beyond the collected prefix. -/
def framedPortHandler (C E j : ℕ) (root : Input) (live old : ℕ) :
    Handler ℕ (PortState C E root.length j) where
  start x := if x < old then .route ((RuntimeAddress.handler C E j root).start (.port j (j-1) x))
    else .done (live+(x-old))
  step
    | .done v => .return v
    | .route r => RuntimeAddress.liftCall PortState.route ((RuntimeAddress.handler C E j root).step r)

private theorem framedPort_route (C E j : ℕ) (root : Input) (W N : ℕ)
    {r : RuntimeAddress.State C E root.length j} {v : ℕ}
    (exact_ : CallRuns (RuntimeAddress.handler C E j root).step r v) :
    CallRuns (framedPortHandler C E j root W N).step (.route r) v := by
  induction exact_ with
  | ret h => exact .ret (by simp only [framedPortHandler,h,RuntimeAddress.liftCall])
  | more h _ tail => exact .more (by simp only [framedPortHandler,h,RuntimeAddress.liftCall]) tail

theorem framedPort_exact (C E parent : ℕ) (root : Input) {W N : ℕ}
    (e : Fin N ↪ Fin W)
    (read : ∀ x : Fin N, CallRuns (RuntimeAddress.handler C E (parent+1) root).step
      ((RuntimeAddress.handler C E (parent+1) root).start (.port (parent+1) parent x.val)) (e x).val)
    (M : ℕ) (fit : N ≤ M) :
    let chart := (writePrefixLayout N M fit).symm.toEmbedding.trans
      ((e.sumMap (Function.Embedding.refl (Fin (M-N)))).trans finSumFinEquiv.toEmbedding)
    ∀ x : Fin M, CallRuns (framedPortHandler C E (parent+1) root W N).step
      ((framedPortHandler C E (parent+1) root W N).start x.val) (chart x).val := by
  intro chart x
  have prev : parent+1-1 = parent := by omega
  by_cases old : x.val < N
  · let y : Fin N := ⟨x.val,old⟩
    have hx : (writePrefixLayout N M fit).symm x = .inl y := by
      apply (writePrefixLayout N M fit).injective
      rw [Equiv.apply_symm_apply]
      rfl
    have output : (chart x).val = (e y).val := by
      change ((e.sumMap (Function.Embedding.refl (Fin (M-N)))).trans finSumFinEquiv.toEmbedding
        ((writePrefixLayout N M fit).symm x)).val = _
      rw [hx]
      rfl
    have start : (framedPortHandler C E (parent+1) root W N).start x.val =
        .route ((RuntimeAddress.handler C E (parent+1) root).start (.port (parent+1) parent x.val)) := by
      simp only [framedPortHandler,ite_eq_left old,prev]
    rw [output,start]
    exact framedPort_route C E (parent+1) root W N (read y)
  · let y : Fin (M-N) := ⟨x.val-N,by have := x.isLt; omega⟩
    have hx : (writePrefixLayout N M fit).symm x = .inr y := by
      apply (writePrefixLayout N M fit).injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      change x.val = N+(x.val-N)
      omega
    have output : (chart x).val = W+(x.val-N) := by
      change ((e.sumMap (Function.Embedding.refl (Fin (M-N)))).trans finSumFinEquiv.toEmbedding
        ((writePrefixLayout N M fit).symm x)).val = _
      rw [hx]
      rfl
    exact .ret (by simp only [framedPortHandler,ite_eq_right old,output])

end
end DepthReduction.Uniform.TerminalMergeReceiver.RuntimeFramedTerminal

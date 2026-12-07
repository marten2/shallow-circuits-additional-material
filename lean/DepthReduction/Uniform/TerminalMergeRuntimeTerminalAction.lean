module

public import DepthReduction.Uniform.TerminalMergeRuntimeTerminalBytes
public import DepthReduction.Uniform.TerminalMergePrefixJoin
public import DepthReduction.Spectator

/-! # Exact clean terminal execution on the collected layout -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver.RuntimeTerminalAddress

open Circuit CircuitCode Circuit.TerminalChain Manuscript Merge Manuscript.Pair TerminalInput

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- Apply the local ket map on each configuration of the untouched wires. -/
def liftOn {m w : ℕ} (e : Fin m ↪ Fin w) (U : Ket (Fin m) → Ket (Fin m))
    (ψ : Ket (Fin w)) : Ket (Fin w) :=
  let chart := placeEquiv e
  relabel chart (fun x => U (Spectator.slice (relabel chart.symm ψ) (x ∘ Sum.inr)) (x ∘ Sum.inl))

private theorem cleanPrefix_sum {m a : ℕ} (ψ : Ket (Fin m)) :
    cleanPrefix (Nat.le_add_right m a) ψ =
      relabel finSumFinEquiv (cleanInput (A := Fin a) ψ) := by
  funext x
  let e := writePrefixLayout m (m+a) (Nat.le_add_right m a)
  let f : Fin m ⊕ Fin a ≃ Fin (m+a) := finSumFinEquiv
  have work : (∀ s : Fin (m+a-m), x (e (.inr s)) = false) ↔
      ∀ s : Fin a, x (f (.inr s)) = false := by
    rw [writePrefixClean_iff]
    constructor
    · intro hz s
      exact hz _ (Nat.le_add_right m s.val)
    · intro hz s after
      obtain ⟨u | v,rfl⟩ := f.surjective s
      · change m ≤ u.val at after
        exact (u.isLt.not_ge after).elim
      · exact hz v
  have words : (x ∘ e) ∘ Sum.inl = (x ∘ f) ∘ Sum.inl := rfl
  change cleanInput ψ (x ∘ e) = cleanInput ψ (x ∘ f)
  by_cases zero : ∀ s : Fin (m+a-m), x (e (.inr s)) = false
  · simp only [cleanInput,Function.comp_apply,zero,work.mp zero,words]
    simp
  · simp only [cleanInput,Function.comp_apply,zero,mt work.mpr zero,ite_false]

private def keepSpectator {L X S : Type} : (L ⊕ X) ⊕ S ≃ (L ⊕ S) ⊕ X where
  toFun
    | .inl (.inl l) => .inl (.inl l)
    | .inl (.inr x) => .inr x
    | .inr s => .inl (.inr s)
  invFun
    | .inl (.inl l) => .inl (.inl l)
    | .inl (.inr s) => .inr s
    | .inr x => .inl (.inr x)
  left_inv := by rintro ((l|x)|s) <;> rfl
  right_inv := by rintro ((l|s)|x) <;> rfl

private def cleanForSlice {L X S : Type} [Fintype X] (ψ : Ket (L ⊕ S)) : Ket ((L ⊕ X) ⊕ S) :=
  relabel keepSpectator.symm (cleanInput ψ)

private theorem slice_cleanForSlice {L X S : Type} [Fintype X]
    (ψ : Ket (L ⊕ S)) (s : S → Bool) :
    Spectator.slice (cleanForSlice (X := X) ψ) s = cleanInput (Spectator.slice ψ s) := by
  funext y
  have word : ((Sum.elim y s ∘ keepSpectator.symm) ∘ Sum.inl) =
      Sum.elim (y ∘ Sum.inl) s := by
    funext j
    cases j <;> rfl
  have work : ((Sum.elim y s ∘ keepSpectator.symm) ∘ Sum.inr) = y ∘ Sum.inr := rfl
  change (if ∀ j : X, (((Sum.elim y s ∘ keepSpectator.symm) ∘ Sum.inr) j) = false then
      ψ ((Sum.elim y s ∘ keepSpectator.symm) ∘ Sum.inl) else 0) = cleanInput (Spectator.slice ψ s) y
  rw [word,work]
  rfl

private def liftSlices {L S : Type} (U : Ket L → Ket L) (ψ : Ket (L ⊕ S)) : Ket (L ⊕ S) :=
  fun x => U (Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl)

private theorem run_with_spectator {L X S : Type} [DecidableEq L] [DecidableEq X] [DecidableEq S]
    [Fintype X] [Fintype S] (p : Program (L ⊕ X)) (U : Ket L → Ket L)
    (action : ∀ ψ, run p (cleanInput ψ) = cleanInput (U ψ)) (ψ : Ket (L ⊕ S)) :
    run (parallel p ([] : Program S)) (cleanForSlice (X := X) ψ) = cleanForSlice (liftSlices U ψ) := by
  funext x
  let localWord := x ∘ Sum.inl
  let spectatorWord := x ∘ Sum.inr
  have glue : Sum.elim localWord spectatorWord = x := by
    funext j
    cases j <;> rfl
  rw [← glue]
  change Spectator.slice (run (parallel p []) (cleanForSlice ψ)) spectatorWord localWord =
    Spectator.slice (cleanForSlice (liftSlices U ψ)) spectatorWord localWord
  rw [Spectator.parallel_slice,slice_cleanForSlice,action,slice_cleanForSlice]
  have lift : Spectator.slice (liftSlices U ψ) spectatorWord = U (Spectator.slice ψ spectatorWord) := by
    funext y
    rfl
  rw [lift]

/-- Clean execution is preserved when only the active prefix is scattered.
The new private suffix has fixed numerical coordinates after the full
data register. Spectator wires can be entangled with the active wires. -/
theorem placeCleanPrefix {m w a : ℕ} (e : Fin m ↪ Fin w) (p : Program (Fin (m+a)))
    (U : Ket (Fin m) → Ket (Fin m))
    (act : ∀ φ, run p (cleanPrefix (Nat.le_add_right m a) φ) = cleanPrefix (Nat.le_add_right m a) (U φ))
    (ψ : Ket (Fin w)) :
    let placed := finSumFinEquiv.symm.toEmbedding.trans
      ((e.sumMap (Function.Embedding.refl (Fin a))).trans finSumFinEquiv.toEmbedding)
    run (p.map (Layer.rename placed)) (cleanPrefix (Nat.le_add_right w a) ψ) =
      cleanPrefix (Nat.le_add_right w a) (liftOn e U ψ) := by
  classical
  intro placed
  let B := PlaceOut e
  let localChart : Fin m ⊕ Fin a ≃ Fin (m+a) := finSumFinEquiv
  let denseChart : Fin w ⊕ Fin a ≃ Fin (w+a) := finSumFinEquiv
  let chart := placeEquiv e
  let joined : ((Fin m ⊕ Fin a) ⊕ B) ≃ Fin (w+a) :=
    keepSpectator.trans ((chart.sumCongr (Equiv.refl (Fin a))).trans denseChart)
  let localProgram := p.map (Layer.rename localChart.symm.toEmbedding)
  let packedProgram := parallel localProgram ([] : Program B)
  have circuit : packedProgram.map (Layer.rename joined.toEmbedding) = p.map (Layer.rename placed) := by
    change (parallel (p.map (Layer.rename localChart.symm.toEmbedding)) []).map (Layer.rename joined.toEmbedding) = _
    rw [parallel_nil_eq,map_rename_rename,map_rename_rename]
    apply rename_congr
    intro x
    obtain ⟨v,rfl⟩ := localChart.surjective x
    change joined (.inl (localChart.symm (localChart v))) =
      denseChart (Sum.map e id (localChart.symm (localChart v)))
    rw [Equiv.symm_apply_apply]
    cases v with
    | inl l => exact congrArg (fun x => denseChart (.inl x)) (placeEquiv_inl e l)
    | inr j => rfl
  have localAct (φ : Ket (Fin m)) :
      run localProgram (cleanInput φ) = cleanInput (U φ) := by
    have placedRun := rename_run localChart.symm p (relabel localChart (cleanInput φ))
    change run localProgram (relabel localChart.symm (relabel localChart (cleanInput φ))) =
      relabel localChart.symm (run p (relabel localChart (cleanInput φ))) at placedRun
    rw [Kernels.relabel_symm_relabel,← cleanPrefix_sum,act φ,cleanPrefix_sum,Kernels.relabel_symm_relabel] at placedRun
    exact placedRun
  let ψ' := relabel chart.symm ψ
  have transport (φ : Ket (Fin m ⊕ B)) :
      relabel joined (cleanForSlice (X := Fin a) φ) =
        cleanPrefix (Nat.le_add_right w a) (relabel chart φ) := by
    rw [cleanPrefix_sum]
    funext x
    change cleanInput φ (x ∘ joined ∘ keepSpectator.symm) =
      cleanInput (relabel chart φ) (x ∘ denseChart)
    have word : x ∘ joined ∘ keepSpectator.symm = (x ∘ denseChart) ∘ (chart.sumCongr (Equiv.refl _)) := by
      funext y
      change x (denseChart ((chart.sumCongr (Equiv.refl (Fin a))) (keepSpectator (keepSpectator.symm y)))) = _
      rw [Equiv.apply_symm_apply]
      rfl
    rw [word]
    rfl
  have inp : relabel joined (cleanForSlice (X := Fin a) ψ') = cleanPrefix (Nat.le_add_right w a) ψ := by
    rw [transport]
    exact congrArg (cleanPrefix (Nat.le_add_right w a)) (Kernels.relabel_relabel_symm chart ψ)
  rw [← circuit,← inp,rename_run]
  rw [show run packedProgram (cleanForSlice ψ') = cleanForSlice (liftSlices U ψ') from
    run_with_spectator localProgram U localAct ψ',transport]
  rfl

/-- The stopped terminal's exact step execution in the common dense chart. -/
def liftedAction {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (parent : ℕ) : Ket (Fin (ordinaryCollectedDenseWidth p ord (parent+1))) →
      Ket (Fin (ordinaryCollectedDenseWidth p ord (parent+1))) :=
  let c := (ordinaryRoundOriginOperand p ord (parent+1)).state.chain
  let e := activeDepthLayout c
  liftOn (oldDense p ord parent) (fun φ => relabel e (execute c.steps (relabel e.symm φ)))

theorem placedTerminal_clean {n priv : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (parent : ℕ)
    (q : Program (Fin (terminalWidth p ord parent+priv)))
    (act : let c := (ordinaryRoundOriginOperand p ord (parent+1)).state.chain
      ∀ φ : Ket c.Register,
        run q (cleanPrefix (Nat.le_add_right (terminalWidth p ord parent) priv)
          (relabel (activeDepthLayout c) φ)) =
          cleanPrefix (Nat.le_add_right (terminalWidth p ord parent) priv)
            (relabel (activeDepthLayout c) (execute c.steps φ)))
    (ψ : Ket (Fin (ordinaryCollectedDenseWidth p ord (parent+1)))) :
    let room := Nat.le_add_right (ordinaryCollectedDenseWidth p ord (parent+1)) priv
    run (q.map (Layer.rename (placement p ord parent priv))) (cleanPrefix room ψ) =
      cleanPrefix room (liftedAction p ord parent ψ) := by
  let c := (ordinaryRoundOriginOperand p ord (parent+1)).state.chain
  let e := activeDepthLayout c
  let U : Ket (Fin (terminalWidth p ord parent)) → Ket (Fin (terminalWidth p ord parent)) :=
    fun φ => relabel e (execute c.steps (relabel e.symm φ))
  have action (φ : Ket (Fin (terminalWidth p ord parent))) :
      run q (cleanPrefix (Nat.le_add_right (terminalWidth p ord parent) priv) φ) =
        cleanPrefix (Nat.le_add_right (terminalWidth p ord parent) priv) (U φ) := by
    have result := act (relabel e.symm φ)
    change run q (cleanPrefix _ (relabel e (relabel e.symm φ))) = cleanPrefix _ (U φ) at result
    rwa [Kernels.relabel_relabel_symm e φ] at result
  exact placeCleanPrefix (oldDense p ord parent) q U action ψ


/-- The runtime-selected, relocated terminal bytes have the clean action
required by the collected core join. -/
theorem emittedPlacedTerminal_clean_of_fits {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (C E parent : ℕ)
    (cutoff : parent+1 = ordinaryMergeRoundCount.eval (Input.ofList (encode p).bits) 0)
    (fits : let root := Input.ofList (encode p).bits
      PaddedCompilerGraphFits (parent+1) (paddingSize C E root.length) root) :
    let root := Input.ofList (encode p).bits
    let W := ordinaryCollectedDenseWidth p ord (parent+1)
    ∃ (priv : ℕ) (q : Program (Fin (W+priv))) (bytes : List Bool),
      ExitBytes.complete (RuntimeTerminalBytes.writer C E (parent+1) root) bytes ∧
      read bytes = some ⟨W+priv,q⟩ ∧ depth q ≤ 4*bankDepthBound ∧
      W+priv < W + RuntimeTerminalRead.byteCapacity C E root.length ∧
      ∀ ψ, run q (cleanPrefix (Nat.le_add_right W priv) ψ) =
        cleanPrefix (Nat.le_add_right W priv) (liftedAction p ord parent ψ) := by
  intro root W
  obtain ⟨priv,src,bytes,complete,parsed,dep,width,act⟩ :=
    RuntimeTerminalBytes.ordinary_exact_of_fits p ord C E parent cutoff fits
  let q := src.map (Layer.rename (placement p ord parent priv))
  have depthEq : depth q = depth src := List.length_map _
  exact ⟨priv,q,bytes,complete,parsed,depthEq.trans_le dep,width,placedTerminal_clean p ord parent src act⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver.RuntimeTerminalAddress

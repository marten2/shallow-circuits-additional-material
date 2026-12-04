module

public import DepthReduction.Efficient.NativeTurn

/-! # Absorb the flag Pauli into the exit Clifford

Move the Pauli through the return Hadamards and translate the remaining
Boolean banks by its X mask. The midpoint bank already commutes with the
Pauli. The translated banks fit the original fixed arity and width bounds.
-/

@[expose] public section

namespace DepthReduction.Efficient.Turn

open Bank Circuit Seed Seed.Native
open GeneralClifford (IsClifford)

variable {W : Type} [Fintype W] [DecidableEq W]

omit [DecidableEq W] in
private theorem numbered_pauli (p : SignedPauli W) (ψ : Ket W) :
    relabel (Fintype.equivFin W) (pauli p.mask p.weight ψ) =
      p.scalar • pauliAct p.bits (relabel (Fintype.equivFin W) ψ) := by
  let e := Fintype.equivFin W
  funext y
  have bits : (fun w => xor (y (e w)) (p.mask w)) = shiftedBits p.bits y ∘ e := by
    funext w
    simp [shiftedBits, SignedPauli.mask, e]
  have word : (y ∘ e) ∘ e.symm = y := by funext i; simp [Function.comp_def]
  change (p.scalar * signWeight p.bits ((y ∘ e) ∘ e.symm)) * ψ (fun w => xor (y (e w)) (p.mask w)) =
    p.scalar * (signWeight p.bits y * ψ (shiftedBits p.bits y ∘ e))
  rw [word, bits, mul_assoc]

private theorem commute_pauli (q : Program W) (cl : IsClifford q) (p : SignedPauli W) :
    ∃ t : SignedPauli W, ∀ ψ, Circuit.run q (pauli p.mask p.weight ψ) =
      pauli t.mask t.weight (Circuit.run q ψ) := by
  let e := Fintype.equivFin W
  let numbered := GeneralClifford.numbered q
  obtain ⟨z, hz, h⟩ := Spread.transport numbered (GeneralClifford.numbered_clifford cl) p.bits
  let t : SignedPauli W := ⟨rowBits (Spread.transfers numbered) p.bits, p.scalar*z,
    by rw [norm_mul, p.unit, hz, one_mul]⟩
  have action (ψ : Ket W) : Circuit.run numbered (relabel e ψ) = relabel e (Circuit.run q ψ) := rename_run ..
  refine ⟨t, fun ψ => ?_⟩
  have inj : Function.Injective (relabel e) := by
    intro a b eq
    funext x
    have h := congrFun eq (x ∘ e.symm)
    change a ((x ∘ e.symm) ∘ e) = b ((x ∘ e.symm) ∘ e) at h
    rw [show (x ∘ e.symm) ∘ e = x from funext fun i => by simp [Function.comp_def]] at h
    exact h
  apply inj
  rw [← action, numbered_pauli, ← linearRun_apply, map_smul, linearRun_apply, h,
    smul_smul, action, numbered_pauli]

variable (mask : W → Bool)

def translateBank (p : Poly W) : Poly W := p ++ midpoint mask p

omit [Fintype W] [DecidableEq W] in
private theorem translated_eval (p : Poly W) (x : W → Bool) :
    eval (translateBank mask p) x = eval p (fun w => xor (x w) (mask w)) := by
  rw [translateBank, eval_add, midpoint_eval, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

omit [Fintype W] [DecidableEq W] in
private theorem translated_degree (p : Poly W) (d : ℕ) (h : degreeLE p d) :
    degreeLE (translateBank mask p) d := by
  intro t ht
  rcases List.mem_append.mp ht with hp|hm
  · exact h t hp
  · exact (midpoint_degree mask p h t hm).trans (Nat.sub_le _ _)

omit [Fintype W] [DecidableEq W] in
private theorem translated_length (p : Poly W) (d : ℕ) (h : degreeLE p d) :
    (translateBank mask p).length ≤ (1+2^d)*p.length := by
  rw [translateBank, List.length_append, Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add_left (midpoint_length mask p d h) _

omit [Fintype W] [DecidableEq W] in
private theorem flip_involutive (x : W → Bool) :
    (fun w => xor (xor (x w) (mask w)) (mask w)) = x := by
  funext w
  simp

omit [Fintype W] [DecidableEq W] in
private theorem midpoint_flip (p : Poly W) (x : W → Bool) :
    eval (midpoint mask p) (fun w => xor (x w) (mask w)) = eval (midpoint mask p) x := by
  rw [midpoint_eval, midpoint_eval, flip_involutive, Bool.xor_comm]

omit [Fintype W] [DecidableEq W] in
private theorem bank_move (weight : (W → Bool) → ℂ) (p : Poly W) (ψ : Ket W) :
    NativeBank.action p (pauli mask weight ψ) = pauli mask weight (NativeBank.action (translateBank mask p) ψ) := by
  funext x
  simp only [NativeBank.action, pauli, translated_eval, flip_involutive]
  exact mul_left_comm ..

omit [Fintype W] [DecidableEq W] in
private theorem midpoint_move (weight : (W → Bool) → ℂ) (p : Poly W) (ψ : Ket W) :
    NativeBank.action (midpoint mask p) (pauli mask weight ψ) =
      pauli mask weight (NativeBank.action (midpoint mask p) ψ) := by
  funext x
  simp only [NativeBank.action, pauli, midpoint_flip]
  exact mul_left_comm ..

/-- The turn omits the Pauli gates and starts and ends with sign banks
whenever it has any live operations. -/
def BankEndpoints (plan : List (NativeStep W)) : Prop :=
  plan = [] ∨ ∃ a b, plan.head? = some (.bank a) ∧ plan.getLast? = some (.bank b)

private theorem open_plan (c : BankCompiler W) (p : SignedPauli W) (ss : List (TerminalChain.Step W))
    (arity : ∀ st ∈ ss, degreeLE st.bank 12) (hall : ∀ st ∈ ss, st.HadamardOnly) :
    ∃ (out : SignedPauli W) (plan : List (NativeStep W)),
      (∀ ψ, pauli out.mask out.weight (run (plan.map NativeStep.model) ψ) =
        run ((nativePlan p ss).map NativeStep.model) ψ) ∧
      (∀ st ∈ plan, ∀ q, st = .bank q → degreeLE q 12) ∧
      (plan.map (fun st => depth (st.programWith c))).sum ≤ c.bankDepth*(2*ss.length-1) + 2*(ss.length-1) ∧
      termCount (plan.map NativeStep.model) ≤ (2+2^12)*(ss.map fun st => st.bank.length).sum ∧
      BankEndpoints plan := by
  induction ss with
  | nil => exact ⟨p, [], fun _ => rfl, by simp, by simp, by rfl, Or.inl rfl⟩
  | cons st ss ih =>
    have head := arity st (by simp)
    cases ss with
    | nil =>
      let m := midpoint p.mask st.bank
      have degree : degreeLE m 12 := fun t ht => (midpoint_degree p.mask _ head t ht).trans (Nat.sub_le _ _)
      refine ⟨p, [.bank m], fun ψ => (midpoint_move p.mask p.weight st.bank ψ).symm, ?_, ?_, ?_, Or.inr ⟨m,m,rfl,rfl⟩⟩
      · rintro _ hp q rfl
        cases List.mem_singleton.mp hp
        exact degree
      · simpa [m] using NativeStep.bank_depth_with c m degree
      · have count := midpoint_length p.mask st.bank 12 head
        exact count.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    | cons next ss =>
      obtain ⟨out, plan, exactMid, arityMid, depthMid, widthMid, _⟩ := ih
        (fun t ht => arity t (List.mem_cons_of_mem _ ht)) (fun t ht => hall t (List.mem_cons_of_mem _ ht))
      let back := [Inverse.reversed st.boundary]
      have backCliff : IsClifford back := by
        intro l hl g hg i bad
        obtain rfl : l = Inverse.reversed st.boundary := List.mem_singleton.mp hl
        have isHad := hall st (by simp)
        obtain ⟨w, rfl⟩ := isHad g (List.mem_reverse.mp hg)
        cases bad
      obtain ⟨finish, transport⟩ := commute_pauli back backCliff out
      let last := translateBank finish.mask st.bank
      have lastDegree := translated_degree finish.mask st.bank 12 head
      let lead : List (NativeStep W) := [.bank st.bank, .boundary [st.boundary]]
      let tail : List (NativeStep W) := [.boundary back, .bank last]
      refine ⟨finish, lead ++ plan ++ tail, ?_, ?_, ?_, ?_, Or.inr ⟨st.bank,last,by simp [lead],by simp [tail]⟩⟩
      · intro ψ
        simp only [lead, tail, nativePlan, List.map_append, List.map_cons, List.map_nil, run,
          List.foldl_append, List.foldl_cons, List.foldl_nil, NativeStep.model, Step.act]
        change pauli finish.mask finish.weight (NativeBank.action last (Circuit.run back (run _ _))) =
          NativeBank.action st.bank (Circuit.run back (run _ _))
        rw [← bank_move finish.mask finish.weight, ← transport, exactMid]
      · rintro _ hp q rfl
        simp only [lead, tail, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with ((eq|bad)|mid)|bad|eq
        · cases eq; exact head
        · cases bad
        · exact arityMid _ mid _ rfl
        · cases bad
        · cases eq; exact lastDegree
      · have leadDepth := NativeStep.bank_depth_with c st.bank head
        have tailDepth := NativeStep.bank_depth_with c last lastDegree
        simp only [List.length_cons] at depthMid
        simp only [lead, tail, List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, NativeStep.boundary_depth_with, List.length_cons]
        rw [show 2*(ss.length+1+1)-1 = (2*(ss.length+1)-1)+2 by omega, Nat.mul_add, Nat.mul_two]
        change depth (NativeStep.programWith c (.bank st.bank)) + (1+0) + _ +
          (1+(depth (NativeStep.programWith c (.bank last))+0)) ≤ _
        omega
      · have hw := translated_length finish.mask st.bank 12 head
        change last.length ≤ _ at hw
        simp only [List.map_cons, List.sum_cons, Nat.mul_add] at widthMid
        simp only [lead, tail, List.map_append, List.map_cons, List.map_nil, term_count_append,
          termCount, NativeStep.model, Nat.add_zero, List.sum_cons, Nat.mul_add]
        omega

/-- The sign banks and their Hadamard boundaries use the original width
budget. The only remaining Pauli is a Clifford at the output. -/
theorem final_pauli_plan_with_ends (c : BankCompiler W) (p : SignedPauli W) (ss : List (TerminalChain.Step W))
    (arity : ∀ st ∈ ss, degreeLE st.bank 12) (hall : ∀ st ∈ ss, st.HadamardOnly) (small : ss.length ≤ 3) :
    ∃ (out : SignedPauli W) (plan : List (NativeStep W)),
      (∀ ψ, pauli out.mask out.weight (run (plan.map NativeStep.model) ψ) =
        run (schedule (terminalCut ss) p.mask p.weight true 0 (ss.map TerminalChain.Step.bank)) ψ) ∧
      depth (compileWith c plan) ≤ 5*c.bankDepth+4 ∧
      Fintype.card (workWith c plan) ≤ turnWidthFactor c * (ss.map fun st => st.bank.length).sum ∧
      (∀ st ∈ plan, ∀ q, st = .bank q → degreeLE q 12) ∧ BankEndpoints plan := by
  obtain ⟨out, plan, exactPlan, degree, dep, wid, ends⟩ := open_plan c p ss arity hall
  refine ⟨out, plan, fun ψ => (exactPlan ψ).trans (congrArg (fun s => run s ψ) (native_plan_model p ss)), ?_, ?_, degree, ends⟩
  · rw [compile_with_depth_sum, Nat.mul_comm 5]
    have banks := Nat.mul_le_mul_left c.bankDepth (show 2*ss.length-1 ≤ 5 by omega)
    omega
  · exact (work_card_with c plan degree).trans (by
      simpa only [turnWidthFactor, Nat.mul_assoc] using Nat.mul_le_mul_left c.bankWidth wid)

theorem final_pauli_plan (c : BankCompiler W) (p : SignedPauli W) (ss : List (TerminalChain.Step W))
    (arity : ∀ st ∈ ss, degreeLE st.bank 12) (hall : ∀ st ∈ ss, st.HadamardOnly) (small : ss.length ≤ 3) :
    ∃ (out : SignedPauli W) (plan : List (NativeStep W)),
      (∀ ψ, pauli out.mask out.weight (run (plan.map NativeStep.model) ψ) =
        run (schedule (terminalCut ss) p.mask p.weight true 0 (ss.map TerminalChain.Step.bank)) ψ) ∧
      depth (compileWith c plan) ≤ 5*c.bankDepth+4 ∧
      Fintype.card (workWith c plan) ≤ turnWidthFactor c * (ss.map fun st => st.bank.length).sum := by
  obtain ⟨out, plan, exactPlan, dep, wid, _, _⟩ := final_pauli_plan_with_ends c p ss arity hall small
  exact ⟨out, plan, exactPlan, dep, wid⟩

end DepthReduction.Efficient.Turn

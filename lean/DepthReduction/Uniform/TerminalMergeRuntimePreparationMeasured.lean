module

public import DepthReduction.Uniform.TerminalMergeRuntimePreparationDecode

/-! # Measure the actual maximum preparation depth before writing the header -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver.RuntimePreparationOverlay

open Circuit CircuitCode TransferExecutor MergeViewDriver

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def clockMaximum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => max (f n) (clockMaximum f n)

theorem le_clockMaximum (f : ℕ → ℕ) (n i : ℕ) (fit : i < n) :
    f i ≤ clockMaximum f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [clockMaximum]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ fit) with lt | rfl
    · exact (ih lt).trans (le_max_right ..)
    · exact le_max_left ..

theorem clockMaximum_le (f : ℕ → ℕ) (n cap : ℕ) (bounds : ∀ i < n, f i ≤ cap) :
    clockMaximum f n ≤ cap := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [clockMaximum,max_le_iff]
    exact ⟨bounds n (Nat.lt_succ_self _),ih (fun i hi => bounds i (by omega))⟩

inductive DepthScan (S : Type) where
  | next (remaining best : ℕ)
  | read (remaining best : ℕ) (localState : S)

def depthScanStep {S : Type} (service : Handler RuntimePreparationRead.Request S) : DepthScan S → Call (DepthScan S)
  | .next 0 best => .return best
  | .next (remaining+1) best => .continue (.read remaining best (service.start (.clocks remaining)))
  | .read remaining best s =>
    match service.step s with
    | .continue s' => .continue (.read remaining best s')
    | .return v => .continue (.next remaining (max best v))
    | .stuck => .stuck

theorem depthScan_exact {S : Type} (service : Handler RuntimePreparationRead.Request S)
    (f : ℕ → ℕ) (k best : ℕ)
    (counts : ∀ i < k, CallRuns service.step (service.start (.clocks i)) (f i)) :
    CallRuns (depthScanStep service) (.next k best) (max best (clockMaximum f k)) := by
  induction k generalizing best with
  | zero =>
    rw [clockMaximum,Nat.max_zero]
    exact .ret rfl
  | succ k ih =>
    have next := ih (max best (f k)) (fun i hi => counts i (by omega))
    rw [clockMaximum,← max_assoc]
    have lift {s : S} {v out : ℕ} (read : CallRuns service.step s v)
        (tail : CallRuns (depthScanStep service) (.next k (max best v)) out) :
        CallRuns (depthScanStep service) (.read k best s) out := by
      induction read with
      | ret h => exact .more (by simp only [depthScanStep,h ]) tail
      | more h _ aux => exact .more (by simp only [depthScanStep,h]) (aux tail)
    exact .more rfl (lift (counts k (Nat.lt_succ_self _)) next)

inductive MeasuredState (S T : Type) where
  | measure (state : DepthScan S)
  | emit (clocks : ℕ) (state : T)

def measureStep {S T : Type} (service : Handler RuntimePreparationRead.Request S)
    (write : ℕ → T → Option (Option Bool × T)) (start : T) : MeasuredState S T → Option (Option Bool × MeasuredState S T)
  | .measure scan =>
    match depthScanStep service scan with
    | .continue next => some (none,.measure next)
    | .return value => some (none,.emit value start)
    | .stuck => none
  | .emit d state => (write d state).map fun (bit,next) => (bit,.emit d next)

theorem measureStep_writes {S T : Type} (service : Handler RuntimePreparationRead.Request S)
    (write : ℕ → T → Option (Option Bool × T)) (start : T) (s : DepthScan S) (d : ℕ)
    (scan : CallRuns (depthScanStep service) s d) :
    ExitCompile.ByteJoin.Writes (measureStep service write start) (.measure s) [] (.emit d start) := by
  induction scan with
  | ret h => exact .more (bit := none) (by simp only [measureStep,h]) (.stop _)
  | more h _ ih => exact .more (bit := none) (by simp only [measureStep,h]) ih

theorem emitStep_writes {S T : Type} (service : Handler RuntimePreparationRead.Request S)
    (write : ℕ → T → Option (Option Bool × T)) (start : T) (d : ℕ)
    {a b : T} {out : List Bool} (trace : ExitCompile.ByteJoin.Writes (write d) a out b) :
    ExitCompile.ByteJoin.Writes (measureStep service write start) (.emit d a) out (.emit d b) := by
  induction trace with
  | stop => exact .stop _
  | more h _ ih => exact .more (by simp only [measureStep,h,Option.map_some]) ih

def measuredWriter (C E j k : ℕ) (root : Input) : ExitBytes.Writer :=
  ⟨_,.measure (.next k 0),
    measureStep (RuntimePreparationRead.handler C E j root) (fun d => ordinaryTickAt C E j k d root) (.ready .start)⟩

private theorem rawClock_le {n k : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (src : Fin k → CircuitCode) (raw : RawPreparations p ord src) (i : Fin k) :
    (src i).clocks.length ≤ clockBound := by
  have exactDepth : (src i).clocks.length = depth (ordinaryPreparationSet p ord k i).decoded.program := by
    have read := (raw i).2
    rw [read_bits] at read
    obtain ⟨layers,h⟩ : ∃ q, (src i).decode = some q := by
      cases h : (src i).decode with
      | none => simp [h] at read
      | some q => exact ⟨q,rfl⟩
    have typed : (⟨(src i).width,layers⟩ : (w : ℕ) × Program (Fin w)) =
        ⟨(ordinaryPreparationSet p ord k i).decoded.width,(ordinaryPreparationSet p ord k i).decoded.program⟩ := by
      simpa only [h,Option.map_some,Option.some.injEq] using read
    have eq1 : depth layers = depth (ordinaryPreparationSet p ord k i).decoded.program :=
      congrArg (fun (t : (w : ℕ) × Program (Fin w)) => depth t.2) typed
    have len {A B : Type} (f : A → Option B) (xs : List A) (ys : List B)
        (eq : xs.mapM f = some ys) : xs.length = ys.length := by
      induction xs generalizing ys with
      | nil => simp at eq; subst ys; rfl
      | cons x xs ih =>
        cases hx : f x with
        | none => simp [List.mapM_cons,hx] at eq
        | some y =>
          cases ht : xs.mapM f with
          | none => simp [List.mapM_cons,hx,ht] at eq
          | some zs =>
            simp [List.mapM_cons,hx,ht] at eq
            subst ys
            simp [ih zs ht]
    exact (len _ _ _ h).trans eq1
  rw [exactDepth]
  exact (ordinaryPreparationSet p ord k i).decoded.depth_le

/-- Only the measured number of clocks is emitted. This avoids paying
the loose preparation depth ceiling in the actual circuit bytes. -/
theorem measuredWriter_exact {n k : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (C E j : ℕ) (control : k ≤ j+1)
    (fits : PaddedCompilerGraphFits j (paddingSize C E (Input.ofList (encode p).bits).length)
      (Input.ofList (encode p).bits)) :
    let root := Input.ofList (encode p).bits
    let W := ordinaryCollectedDenseWidth p ord k
    ∃ (bytes : List Bool) (q : Program (Fin W)),
      ExitBytes.complete (measuredWriter C E j k root) bytes ∧
        read bytes = some ⟨W,q⟩ ∧ depth q ≤ clockBound ∧
        ∀ ψ, run q ψ = run (ordinaryDensePrepProgram p ord k) ψ := by
  intro root W
  obtain ⟨src,raw⟩ := rawPreparations_exists p ord k
  let service := RuntimePreparationRead.handler C E j root
  let f (i : ℕ) := if h : i < k then (src ⟨i,h⟩).clocks.length else 0
  let d := clockMaximum f k
  have counts (r : ℕ) (hr : r < k) :
      CallRuns service.step (service.start (.clocks r)) (f r) := by
    let i : Fin k := ⟨r,hr⟩
    let index : Fin (j+1) := Fin.castLE control i
    obtain ⟨trace,bound⟩ := rawPreparation_trace p ord C E j control fits src raw i
    have exact := RuntimePreparationRead.handler_clocks_exact C E j root index (src i) trace bound
    simpa [f,hr,i,index,service] using exact
  have limited : d ≤ clockBound := clockMaximum_le f k clockBound (fun r hr => by
    simpa only [f,dite_eq_left hr] using rawClock_le p ord src raw ⟨r,hr⟩)
  have size := ordinaryDensePrep_clockMax_le p ord src raw d (fun i => by
    simpa only [f,dite_eq_left i.isLt] using le_clockMaximum f k i.val i.isLt)
  have scan : CallRuns (depthScanStep service) (.next k 0) d := by
    simpa only [Nat.zero_max] using depthScan_exact service f k 0 counts
  have begin := measureStep_writes service (fun d => ordinaryTickAt C E j k d root) (.ready .start)
    (.next k 0) d scan
  obtain ⟨last,tr,done⟩ : ExitBytes.complete (ordinaryWriterAt C E j k d root) (ordinaryCodeAt p ord src d).bits :=
    ordinaryWriterAt_complete p ord C E j d control fits src raw
  have finish := emitStep_writes service (fun d => ordinaryTickAt C E j k d root) (.ready .start) d tr
  let prep := ordinaryDensePrepProgram p ord k
  refine ⟨(ordinaryCodeAt p ord src d).bits,prep ++ List.replicate (d-depth prep) idle,?_,
    ordinaryCodeAt_read p ord src raw d size,?_,?_⟩
  · refine ⟨.emit d last,?_,?_⟩
    · simpa only [List.nil_append,measuredWriter,service] using begin.append finish
    · simp only [measuredWriter,measureStep,ordinaryWriterAt] at done ⊢
      rw [done]
      rfl
  · simp only [depth,List.length_append,List.length_replicate]
    exact (Nat.add_sub_of_le size).trans_le limited
  · intro ψ
    rw [run_append]
    generalize d-depth prep = count
    induction count with
    | zero => rfl
    | succ count ih => rwa [List.replicate_succ,run_cons]

end

end DepthReduction.Uniform.TerminalMergeReceiver.RuntimePreparationOverlay

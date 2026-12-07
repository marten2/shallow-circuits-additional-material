module

public import DepthReduction.Uniform.ShorRadixCompilerBounds
public import DepthReduction.Uniform.ShorCountSites
public import DepthReduction.Uniform.ShorOrdinaryZeroReadout
public import DepthReduction.Uniform.ShorManySumRadixFlagSupport
public import DepthReduction.Uniform.ShorIntervalFrameEmit
public import DepthReduction.Uniform.TerminalMergePrefixJoin

/-! # Source-derived padding and the ordinary zero-readout compiler contract -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCompiledZeroReadout

open Circuit CircuitCode Exact.SmallArithmetic Exact.FanoutExpansion
open TerminalMergeReceiver (cleanPrefix cleanPrefix_trans writePrefixLayout prefixCircuit_logical)
open ShorIntervalSource (idleFrame idleFrame_output parallelFrame parallelFrame_output)

set_option backward.isDefEq.respectTransparency false

/-- The compiler reads ordinary circuit bytes. The target uses the same
input prefix and restores every added wire, with one common unit phase.
The width constants are uniform over its shallow input family. -/
def CleanOrdinaryCompiler (machine : Transducer) (K H : ℕ) : Prop :=
  ∃ A E : ℕ, ∀ {n : ℕ} (p : Program (Fin n)), OrdinaryProgram p →
    (depth p+1)^2 ≤ K*(n+2).log2 →
    ∃ (m : ℕ) (fits : n ≤ m) (q : Program (Fin m)) (z : ℂ),
      read (machine.output (Input.ofList (encode p).bits)).toList = some ⟨m,q⟩ ∧
      depth q ≤ H ∧ m ≤ A*(n+2)^E ∧ ‖z‖ = 1 ∧
      ∀ ψ, run q (cleanPrefix fits ψ) = z • cleanPrefix fits (run p ψ)

/-- Only the width header grows. The extra wires are an idle suffix. -/
def padLocal (kernel : Transducer) (u : Query) : Transducer :=
  parallelFrame kernel (idleFrame u)

def padded {m : ℕ} (p : Program (Fin m)) (u : ℕ) : Program (Fin (m+u)) :=
  p.map (Layer.rename (Fin.castLEEmb (Nat.le_add_right m u)))

theorem padded_depth {m : ℕ} (p : Program (Fin m)) (u : ℕ) : depth (padded p u) = depth p :=
  List.length_map _

theorem padded_ordinary {m : ℕ} (p : Program (Fin m)) (u : ℕ) (ordinary : OrdinaryProgram p) :
    OrdinaryProgram (padded p u) := ordinary_rename _ ordinary

private theorem encoded_padded_clocks {m : ℕ} (p : Program (Fin m)) (u : ℕ)
    (ordinary : OrdinaryProgram p) : (encode (padded p u)).clocks = (encode p).clocks := by
  simp only [padded,encode,List.map_map]
  apply List.map_congr_left
  intro l hl
  simp only [Function.comp_apply,Layer.rename,List.map_map]
  apply List.map_congr_left
  intro g hg
  have admissible := ordinary l hl g hg
  cases g <;> first | rfl | exact False.elim admissible

/-- Byte equality matters because the compiler consumes the canonical
ordinary encoding itself. No description of the padding is an extra
input, and the proof also retains the original gate order. -/
theorem padLocal_output {m : ℕ} (kernel : Transducer) (u : Query) (t : Input)
    (p : Program (Fin m)) (ordinary : OrdinaryProgram p)
    (bytes : kernel.output t = Input.ofList (encode p).bits) :
    (padLocal kernel u).output t = Input.ofList (encode (padded p (u.eval t 0))).bits := by
  rw [padLocal,parallelFrame_output _ _ _ _ _ bytes (idleFrame_output u t)]
  congr 2
  change CircuitCode.mk (m+u.eval t 0) (parallelRows (encode p).clocks []) =
    CircuitCode.mk (m+u.eval t 0) (encode (padded p (u.eval t 0))).clocks
  rw [encoded_padded_clocks p _ ordinary]
  cases (encode p).clocks <;> rfl

/-- The readout ABI is probe bits, dirty target, then private suffix. -/
def logicalChart (n : ℕ) : Logical n ≃ Fin (n+1) :=
  (Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv

def readoutLayout (n m : ℕ) (fits : n+1 ≤ m) :
    Logical n ⊕ Fin (m-(n+1)) ≃ Fin m :=
  (Equiv.sumCongr (logicalChart n) (Equiv.refl _)).trans (writePrefixLayout (n+1) m fits)

private theorem cancelRelabel {A B : Type} (e : A ≃ B) (ψ : Ket A) :
    relabel e.symm (relabel e ψ) = ψ := by
  funext x
  simp [relabel,Function.comp_def]

private theorem relabel_smul' {A B : Type} (e : A ≃ B) (z : ℂ) (ψ : Ket A) :
    relabel e (z • ψ) = z • relabel e ψ := rfl

theorem readoutLayout_clean (n m : ℕ) (fits : n+1 ≤ m) (ψ : Ket (Logical n)) :
    relabel (readoutLayout n m fits) (cleanInput ψ) = cleanPrefix fits (relabel (logicalChart n) ψ) := by
  funext x
  rfl

/-- The arithmetic emitter's direct sum chart and the compiler's
initialized numerical prefix describe exactly the same ket. -/
theorem sumChart_clean (n w : ℕ) (ψ : Ket (Logical n)) :
    let e : Logical n ⊕ Fin w ≃ Fin (n+1+w) :=
      (Equiv.sumCongr (logicalChart n) (Equiv.refl _)).trans finSumFinEquiv
    relabel e (cleanInput ψ) =
      cleanPrefix (Nat.le_add_right (n+1) w) (relabel (logicalChart n) ψ) := by
  intro e
  let fit := Nat.le_add_right (n+1) w
  let f := writePrefixLayout (n+1) (n+1+w) fit
  funext x
  have split : (∀ j : Fin w, x (e (.inr j)) = false) ↔
      (∀ j : Fin (n+1+w-(n+1)), x (f (.inr j)) = false) := by
    rw [TerminalMergeReceiver.writePrefixClean_iff fit x]
    constructor
    · intro clean j onWork
      let a : Fin w := ⟨j.val-(n+1),by omega⟩
      have addr : e (.inr a) = j := Fin.ext (by
        change n+1+(j.val-(n+1)) = j.val
        omega)
      exact addr ▸ clean a
    · intro clean j
      apply clean
      change n+1 ≤ n+1+j.val
      omega
  simp only [cleanPrefix,relabel,cleanInput,Function.comp_def]
  by_cases h : ∀ j : Fin w, x (e (.inr j)) = false
  · rw [ite_eq_left h,ite_eq_left (split.mp h)]
    rfl
  · rw [ite_eq_right h,ite_eq_right (fun clean => h (split.mpr clean))]

/-- Output bytes on the padded compiler's own prefix chart, followed by
a proved readout relocation. The compiler machine is the only explicit
certificate. It receives the derived circuit bytes, with no advice tape. -/
def compileLocal (compiler kernel : Transducer) (u : Query) : Transducer :=
  compiler.comp (padLocal kernel u)

def relocatedReadout {n m : ℕ} (fits : n+1 ≤ m) (p : Program (Fin m)) :
    Program (Logical n ⊕ Fin (m-(n+1))) :=
  p.map (Layer.rename (readoutLayout n m fits).symm.toEmbedding)

theorem relocatedReadout_depth {n m : ℕ} (fits : n+1 ≤ m) (p : Program (Fin m)) :
    depth (relocatedReadout fits p) = depth p := List.length_map _

theorem compiledLocal_readout (K H : ℕ) (compiler kernel : Transducer)
    (compiled : CleanOrdinaryCompiler compiler K H) :
    ∃ A E : ℕ, ∀ {n m : ℕ} (u : Query) (t : Input) (p : Program (Fin m)) (fits : n+1 ≤ m),
      kernel.output t = Input.ofList (encode p).bits → OrdinaryProgram p →
      (depth p+1)^2 ≤ K*(u.eval t 0+2).log2 →
      (∀ ψ : Ket (Logical n), run p (cleanPrefix fits (relabel (logicalChart n) ψ)) =
        cleanPrefix fits (relabel (logicalChart n) (zeroTest ψ))) →
      ∃ (r : ℕ) (fit : n+1 ≤ r) (q : Program (Fin r)) (z : ℂ),
        read ((compileLocal compiler kernel u).output t).toList = some ⟨r,q⟩ ∧
        depth q ≤ H ∧ r ≤ A*(m+u.eval t 0+2)^E ∧ ‖z‖ = 1 ∧
        ∀ ψ : Ket (Logical n), run (relocatedReadout fit q) (cleanInput ψ) =
          z • cleanInput (zeroTest ψ) := by
  obtain ⟨A,E,compute⟩ := compiled
  refine ⟨A,E,?_⟩
  intro n m u t p fits bytes ordinary shallow action
  let k := u.eval t 0
  let s := m+k
  let source := padded p k
  have sd : (depth source+1)^2 ≤ K*(s+2).log2 := by
    rw [show depth source = depth p from padded_depth p k]
    exact ShorRadixCompilerBounds.shallow_of_padding (show k ≤ s by dsimp [s]; omega) shallow
  obtain ⟨r,large,q,z,output,dep,width,unit,act⟩ := compute source (padded_ordinary p k ordinary) sd
  let mid : m ≤ s := Nat.le_add_right m k
  let fit := (fits.trans mid).trans large
  refine ⟨r,fit,q,z,?_,dep,width,unit,?_⟩
  · rw [compileLocal,Transducer.comp_output,padLocal_output kernel u t p ordinary bytes]
    exact output
  · intro ψ
    have onSource : run source (cleanPrefix (fits.trans mid) (relabel (logicalChart n) ψ)) =
        cleanPrefix (fits.trans mid) (relabel (logicalChart n) (zeroTest ψ)) := by
      rw [← cleanPrefix_trans fits mid,show source = p.map (Layer.rename (Fin.castLEEmb mid)) from rfl,
        prefixCircuit_logical,action]
      exact cleanPrefix_trans fits mid _
    have onResult := act (cleanPrefix (fits.trans mid) (relabel (logicalChart n) ψ))
    rw [onSource,cleanPrefix_trans,cleanPrefix_trans,← readoutLayout_clean,← readoutLayout_clean] at onResult
    let e := readoutLayout n r fit
    have eh := rename_run e.symm q (relabel e (cleanInput ψ))
    rw [cancelRelabel,onResult,relabel_smul',cancelRelabel] at eh
    exact eh

theorem compileLocal_workspace (compiler kernel : Transducer) (u : Query) :
    ∃ C, ∀ L, (compileLocal compiler kernel u).workspaceBits L ≤ C*Nat.clog 2 (L+2) :=
  ⟨_,(compileLocal compiler kernel u).workspaceBits_le⟩

open ShorCountScale ShorCountSites

/-- Read the growing parent's radix scale at the selected level, and
derive the idle suffix width without a separate advice field. -/
def radixPadQuery (F : ℕ) (level : Query) : Query :=
  .reindex (.arithAt .sub (childScaleQuery F) (ShorProductCandidateTape.smallConstant 1)) level

def radixProbeQuery (F : ℕ) (level : Query) : Query := .reindex (probeCountQuery F) level

theorem radixQueries_eval (F : ℕ) (positive : 0 < F) (level : Query) (t : Input)
    (large : 2 ≤ t.length) (selected : level.eval t 0 ≤ t.length.log2) :
    let b := radixDigits F t.length (level.eval t 0)
    (radixPadQuery F level).eval t 0 = Exact.RadixColumn.Size b ∧
      (radixProbeQuery F level).eval t 0 = 2*b := by
  intro b
  constructor
  · change (childScaleQuery F).eval t (level.eval t 0) -
      (ShorProductCandidateTape.smallConstant 1).eval t (level.eval t 0) = _
    rw [childScaleQuery_eval F positive t large _ selected,
      ShorProductCandidateTape.smallConstant_eval _ _ _ (by decide),levelScale]
    change 2^(2*b)-1 = (2^b)^2-1
    rw [← pow_mul,Nat.mul_comm b 2]
  · exact probeCountQuery_eval F positive t large _ selected

/-- A logarithmic-depth balanced ordinary test at the actual probe
arity fits the padded compiler's shallow constant. -/
theorem radixKernel_bounds (b : ℕ) (growing : 1 ≤ b) {m : ℕ} (p : Program (Fin m))
    (wide : m ≤ 5*(2*b+1)) (clocks : depth p ≤ 40*Nat.clog 2 (2*b)+15) :
    let u := Exact.RadixColumn.Size b
    m ≤ 5*(u+2) ∧ (depth p+1)^2 ≤ (20*104^2)*(u+2).log2 := by
  intro u
  have arity : 2*b+1 ≤ u+2 := by
    have power : 2*b < 2^(2*b) := Nat.lt_two_pow_self
    have size : u+1 = (2^b)^2 := ShorCountSites.countRows b
    rw [← pow_mul,Nat.mul_comm b 2] at size
    omega
  refine ⟨wide.trans (Nat.mul_le_mul_left _ arity),?_⟩
  have cap : depth p ≤ depthBudget (2*b) := by unfold depthBudget; omega
  exact (Nat.pow_le_pow_left (Nat.succ_le_succ cap) _).trans
    (ShorRadixCompilerBounds.zeroReadout_shallow b growing)

/-- The actual source-generated load enters the compiler chart with the
same padded width as the future clean zero-test kernel. Its distinct
CNOT rows contain one copy per real probe. -/
def emitPaddedRadixLoad (F : ℕ) (level : Query) : Transducer :=
  padLocal (ShorOrdinaryZeroReadout.emitLoad (radixProbeQuery F level)) (radixPadQuery F level)

theorem emitPaddedRadixLoad_output (F : ℕ) (positive : 0 < F) (level : Query) (t : Input)
    (large : 2 ≤ t.length) (selected : level.eval t 0 ≤ t.length.log2) :
    let b := radixDigits F t.length (level.eval t 0)
    let u := Exact.RadixColumn.Size b
    (emitPaddedRadixLoad F level).output t = Input.ofList
      (encode (padded (ShorOrdinaryZeroReadout.loadProgram (2*b)) u)).bits := by
  intro b u
  obtain ⟨padding,probes⟩ := radixQueries_eval F positive level t large selected
  have bytes := ShorOrdinaryZeroReadout.emitLoad_output (radixProbeQuery F level) t
  rw [probes,ShorOrdinaryZeroReadout.loadCode_encode] at bytes
  rw [emitPaddedRadixLoad,padLocal_output _ _ _ _ (ShorOrdinaryZeroReadout.load_ordinary _) bytes,padding]

theorem emitPaddedRadixLoad_read (F : ℕ) (positive : 0 < F) (level : Query) (t : Input)
    (large : 2 ≤ t.length) (selected : level.eval t 0 ≤ t.length.log2) :
    let b := radixDigits F t.length (level.eval t 0)
    let u := Exact.RadixColumn.Size b
    let p := padded (ShorOrdinaryZeroReadout.loadProgram (2*b)) u
    read ((emitPaddedRadixLoad F level).output t).toList =
      some ⟨ShorOrdinaryZeroReadout.width (2*b)+u,p⟩ ∧ depth p = 1 ∧ OrdinaryProgram p := by
  intro b u p
  refine ⟨?_,(padded_depth _ _).trans (ShorOrdinaryZeroReadout.load_depth _),
    padded_ordinary _ _ (ShorOrdinaryZeroReadout.load_ordinary _)⟩
  rw [emitPaddedRadixLoad_output F positive level t large selected,Input.toList_ofList,read_encode_bits]

noncomputable section

open ShorManySumRadixFlagScatter (probes)
open ShorManySumRadixFlagReadout (Frame Tests toggle)
open ShorManySumRadixFlagSupport (Supported markWord)

/-- The compiler-produced suffix at one site is repeated only on its
own private wires. Logical ports use the checked numbered count frame. -/
def siteWork (n r : ℕ) : Paper.Composition.Register :=
  ⟨Fin (r-(n+1)),inferInstance,inferInstance⟩

def compiledBank {u r : ℕ} (fits : probes u+1 ≤ r) (q : Program (Fin r)) :
    Program (Frame u ⊕ (Σ _ : Tests u, Fin (r-(probes u+1)))) :=
  ShorManySumRadixFlagReadout.program (siteWork (probes u) r) (relocatedReadout fits q)

def bankPhase (u : ℕ) (z : ℂ) : ℂ := ((List.finRange (u+1)).map (fun _ => z)).prod

theorem bankPhase_unit (u : ℕ) (z : ℂ) (unit : ‖z‖ = 1) : ‖bankPhase u z‖ = 1 := by
  have h (xs : List (Tests u)) : ‖(xs.map (fun _ => z)).prod‖ = 1 := by
    induction xs with
    | nil => simp
    | cons hd tl ih => simp only [List.map_cons,List.prod_cons,norm_mul,unit,ih,mul_one]
  exact h _

/-- Compile a single source-derived site and place the decoded output
in every disjoint physical probe slice. The supported action is the
actual weight-flag XOR and includes clean private compiler work. The
byte decoder in this theorem is for the compiled site. -/
theorem compiledLocal_weightFlags (K H : ℕ) (compiler kernel : Transducer)
    (compiled : CleanOrdinaryCompiler compiler K H) :
    ∃ B G : ℕ, ∀ {u m : ℕ} (pad : Query) (t : Input) (p : Program (Fin m))
      (fits : probes u+1 ≤ m),
      pad.eval t 0 = u → m ≤ 5*(u+2) →
      kernel.output t = Input.ofList (encode p).bits → OrdinaryProgram p →
      (depth p+1)^2 ≤ K*(u+2).log2 →
      (∀ ψ : Ket (Logical (probes u)),
        run p (cleanPrefix fits (relabel (logicalChart (probes u)) ψ)) =
          cleanPrefix fits (relabel (logicalChart (probes u)) (zeroTest ψ))) →
      ∃ (r : ℕ) (fit : probes u+1 ≤ r) (q : Program (Fin r)) (z : ℂ),
        read ((compileLocal compiler kernel pad).output t).toList = some ⟨r,q⟩ ∧
        depth (compiledBank fit q) ≤ H ∧
        Fintype.card (Σ _ : Tests u, Fin (r-(probes u+1))) ≤ B*(u+2)^G ∧
        ‖bankPhase u z‖ = 1 ∧
        (∀ ψ : Ket (Frame u), run (compiledBank fit q) (cleanInput ψ) =
          bankPhase u z • cleanInput (ψ ∘ toggle u)) ∧
        ∀ ψ : Ket (Frame u), Supported ψ → run (compiledBank fit q) (cleanInput ψ) =
          bankPhase u z • cleanInput (ψ ∘ markWord) := by
  obtain ⟨A,E,compute⟩ := compiledLocal_readout K H compiler kernel compiled
  refine ⟨A*6^E,E+1,?_⟩
  intro u m pad t p fits value width bytes ord shallow action
  obtain ⟨r,fit,q,z,output,dep,wide,unit,eq⟩ :=
    compute pad t p fits bytes ord (by rw [value]; exact shallow) action
  let a := siteWork (probes u) r
  let s := relocatedReadout fit q
  refine ⟨r,fit,q,z,output,?_,?_,bankPhase_unit u z unit,?_,?_⟩
  · exact (ShorManySumRadixFlagReadout.program_depth (u := u) a s).trans
      ((relocatedReadout_depth fit q).le.trans dep)
  · rw [value] at wide
    have bound : r ≤ A*(6*(u+2))^E := wide.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    rw [Fintype.card_sigma,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Fintype.card_fin]
    calc
      (u+1)*(r-(probes u+1)) ≤ (u+2)*(A*(6*(u+2))^E) :=
        Nat.mul_le_mul (by omega) ((Nat.sub_le ..).trans bound)
      _ = (A*6^E)*(u+2)^(E+1) := by rw [mul_pow,pow_succ]; ac_rfl
  · exact ShorManySumRadixFlagReadout.program_action a s z eq
  · exact ShorManySumRadixFlagSupport.program_marks_weight a s z eq

end
end DepthReduction.Uniform.ShorCompiledZeroReadout

module

public import DepthReduction.Uniform.ShorManySumRadixFlagScatter
public import DepthReduction.Uniform.TerminalNamedCutEmit

/-! # Source-emitted signed seeds and the first online probe clocks -/

@[expose] public section

namespace DepthReduction.Uniform.ShorManySumRadixFlagPrefix

open Circuit NativeBank CircuitCode ShorUniform ShorManySum
open ShorManySumRadixScatter (rows)
open ShorManySumRadixCountDecode (arity sourceArity sourceArity_eval)
open ShorManySumRadixFlagScatter
open ShorWideCorrectionTape (emitUnary emitUnary_output)
open ShorIntervalSource (idleFrame idleFrame_output parallelFrame parallelFrame_output)
open ShorParityEmit (serialGen serialGen_output)
open TerminalSeedSerialize TerminalNamedCut

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

abbrev onlineWidth (u : ℕ) := controls u+copies u
abbrev seedWidth (u : ℕ) := ShorCountingSeed.width u (probes u)
abbrev width (u : ℕ) := onlineWidth u+seedWidth u

private def total (s : Bool) : Query := .arithAt .add (controlCount s) (copyCount s)

private theorem total_eval (s : Bool) (src : Source) (i : ℕ) :
    (total s).eval src.tape i = onlineWidth (arity (rows s src)) := by
  simp only [total,Query.eval,Arith.eval,controlCount_eval,copyCount_eval]

def probeMask (u : ℕ) (i : Fin (onlineWidth u)) : Bool :=
  decide (u ≤ i.val ∧ i.val < controls u)

def hadLayer (u : ℕ) : Layer (Fin (onlineWidth u)) := NativePauli.gates .H (probeMask u)

theorem probeMask_layout (u : ℕ) (j : Control u ⊕ Copy u) :
    probeMask u (layout u j) = (match j with | .inl (.inr _) => true | _ => false) := by
  rcases j with (i|p)|c
  · have eq : (layout u (.inl (.inl i))).val = i.val := controlChart_data u i
    simp [probeMask,eq,show ¬u ≤ i.val by omega]
  · have eq : (layout u (.inl (.inr p))).val = (controlChart u (.inr p)).val := rfl
    have low : u ≤ (controlChart u (.inr p)).val := by rw [controlChart_probe]; omega
    simp [probeMask,eq,low]
  · have eq : (layout u (.inr c)).val = controls u+(copyChart u c).val := rfl
    simp [probeMask,eq]

private def mask (s : Bool) : Transducer :=
  let pos := positionQuery (total s).outputDegree
  ⟨total s,.arithAt .mul (.arithAt .sub (smallQuery 1) (lessQuery pos (sourceArity s)))
    (lessQuery pos (controlCount s))⟩

private theorem mask_read (s : Bool) (src : Source) (i : Fin (onlineWidth (arity (rows s src)))) :
    ((mask s).output src.tape).read i.val = probeMask _ i := by
  let t := src.tape
  have fit : i.val < (t.length+2)^(total s).outputDegree :=
    i.isLt.trans (total_eval s src 0 ▸ (total s).eval_lt t 0)
  have room : i.val < ((mask s).output t).length := by
    change i.val < (total s).eval t 0
    rw [total_eval]
    exact i.isLt
  rw [Input.read,dite_eq_left room]
  let p := positionQuery (total s).outputDegree
  change (((smallQuery 1).eval t i.val-(lessQuery p (sourceArity s)).eval t i.val)*
    (lessQuery p (controlCount s)).eval t i.val).testBit 0 = _
  have ge : (lessQuery p (sourceArity s)).eval t i.val = (decide (i.val < arity (rows s src))).toNat := by
    rw [lessQuery_eval,positionQuery_eval _ _ _ fit,sourceArity_eval]
  have lt : (lessQuery p (controlCount s)).eval t i.val = (decide (i.val < controls (arity (rows s src)))).toNat := by
    rw [lessQuery_eval,positionQuery_eval _ _ _ fit,controlCount_eval]
  rw [ge,lt,smallQuery_eval]
  have compare (i low high : ℕ) :
      ((1-(decide (i < low)).toNat)*(decide (i < high)).toNat).testBit 0 =
        decide (low ≤ i ∧ i < high) := by
    by_cases a : i < low
    · simp [a,Nat.not_le_of_lt a]
    · by_cases b : i < high <;> simp [a,b,Nat.le_of_not_gt a]
  exact compare i.val (arity (rows s src)) (controls (arity (rows s src)))

private def emitHad (s : Bool) : Transducer :=
  ((emitUnary (total s)).append (emitUnary (smallQuery 1))).append (hadamardRowSerializer.comp (mask s))

private theorem emitHad_output (s : Bool) (src : Source) :
    (emitHad s).output src.tape = Input.ofList (encode [hadLayer (arity (rows s src))]).bits := by
  let u := arity (rows s src)
  have size : ((mask s).output src.tape).length = onlineWidth u := total_eval s src 0
  have sites : cutSites ((mask s).output src.tape) 0 (onlineWidth u) =
      ((List.finRange (onlineWidth u)).filter (probeMask u)).map Fin.val := by
    unfold cutSites
    rw [← List.range_eq_range',← List.map_coe_finRange_eq_range,List.filter_map]
    congr 1
    apply List.filter_congr
    intro i _
    exact mask_read s src i
  rw [emitHad,Transducer.append_output,Transducer.append_output,emitUnary_output,emitUnary_output,
    total_eval,smallQuery_eval,Transducer.comp_output,hadamardRowSerializer_output,
    Input.append_ofList,Input.append_ofList,hadamardRow,size,sites]
  simp only [encode,CircuitCode.bits,hadLayer,NativePauli.gates,NativePauli.Kind.gate,
    putList,List.map_map,List.map_cons,List.map_nil,List.length_cons,List.length_nil,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,Function.comp_def,GateCode.encode,Nat.zero_add]
  rfl

private def seedSize (s : Bool) : Query := .arithAt .mul (siteCount s) (siteCount s)

private theorem seedSize_eval (s : Bool) (src : Source) (i : ℕ) :
    (seedSize s).eval src.tape i = seedWidth (arity (rows s src)) := by
  simp only [seedSize,Query.eval,Arith.eval,siteCount_eval,ShorCountingSeed.width,ShorCountingSeed.side]

private def seedShape (s : Bool) : Transducer :=
  (emitUnary (sourceArity s)).append ((emitUnary (probeCount s)).append (emitUnary (smallQuery 0)))

private def emitSeeds (s : Bool) : Transducer := ShorCountingSeed.emitSeed.comp (seedShape s)

private theorem seedShape_output (s : Bool) (src : Source) :
    (seedShape s).output src.tape = ShorCountingSeed.seedTape (arity (rows s src)) (probes (arity (rows s src))) := by
  simp [seedShape,Transducer.append_output,emitUnary_output,sourceArity_eval,probeCount_eval,smallQuery_eval,
    ShorCountingSeed.seedTape,ShorParityEmit.dimensions,Input.append_ofList,List.append_assoc]

private theorem emitSeeds_output (s : Bool) (src : Source) :
    let u := arity (rows s src)
    (emitSeeds s).output src.tape = Input.ofList (encode (ShorCountingSeed.program u (probes u))).bits := by
  rw [emitSeeds,Transducer.comp_output,seedShape_output,ShorCountingSeed.emitSeed_output]

def place {a b : ℕ} (p : Program (Fin a)) (q : Program (Fin b)) : Program (Fin (a+b)) :=
  (parallel p q).map (Layer.rename finSumFinEquiv.toEmbedding)

private theorem place_output (p q : Transducer) (t : Input) {a b : ℕ}
    (l : Program (Fin a)) (r : Program (Fin b))
    (hl : p.output t = Input.ofList (encode l).bits) (hr : q.output t = Input.ofList (encode r).bits) :
    (parallelFrame p q).output t = Input.ofList (encode (place l r)).bits := by
  rw [parallelFrame_output _ _ _ _ _ hl hr,place,
    TerminalMiddleBank.encode_parallel_offset _ rfl (fun _ => rfl) (fun _ => rfl)]

private theorem serial_output (p q : Transducer) (t : Input) {n : ℕ}
    (l r : Program (Fin n)) (hl : p.output t = Input.ofList (encode l).bits)
    (hr : q.output t = Input.ofList (encode r).bits) :
    (serialGen p q).output t = Input.ofList (encode (l++r)).bits := by
  simpa only [encode,List.map_append] using serialGen_output p q t (encode l) (encode r) rfl hl hr

/-- Place the seed, probe Hadamard, and coherent control-copy clocks on one frame. -/
def program (u : ℕ) : Program (Fin (width u)) :=
  place [] (ShorCountingSeed.program u (probes u)) ++ place [hadLayer u] [] ++ place [layer u] []

@[no_expose] def emit (s : Bool) : Transducer :=
  let seeds := parallelFrame (idleFrame (total s)) (emitSeeds s)
  let had := parallelFrame (emitHad s) (idleFrame (seedSize s))
  let fan := parallelFrame (ShorManySumRadixFlagScatter.emit s) (idleFrame (seedSize s))
  serialGen (serialGen seeds had) fan

theorem emit_output (s : Bool) (src : Source) :
    (emit s).output src.tape = Input.ofList (encode (program (arity (rows s src)))).bits := by
  let u := arity (rows s src)
  have left : (idleFrame (total s)).output src.tape =
      Input.ofList (encode ([] : Program (Fin (onlineWidth u)))).bits := by
    rw [idleFrame_output,total_eval]
    rfl
  have right : (idleFrame (seedSize s)).output src.tape =
      Input.ofList (encode ([] : Program (Fin (seedWidth u)))).bits := by
    rw [idleFrame_output,seedSize_eval]
    rfl
  have seeds := place_output _ _ _ _ _ left (emitSeeds_output s src)
  have had := place_output _ _ _ _ _ (emitHad_output s src) right
  have fan := place_output _ _ _ _ _ (ShorManySumRadixFlagScatter.emit_output s src) right
  have start := serial_output _ _ _ _ _ seeds had
  exact serial_output _ _ _ _ _ start fan

theorem program_depth (u : ℕ) : depth (program u) = 5 := by
  simp only [program,place,depth,List.length_append,List.length_map]
  change depth (parallel [] (ShorCountingSeed.program u (probes u))) +
    depth (parallel [hadLayer u] ([] : Program (Fin (seedWidth u)))) +
      depth (parallel [layer u] ([] : Program (Fin (seedWidth u)))) = 5
  rw [parallel_depth,parallel_depth,parallel_depth,ShorCountingSeed.program_depth]
  rfl

theorem program_width (u : ℕ) : width u ≤ 5*(u+1)^4 := by
  let n := u+1
  have pos : 1 ≤ n := by dsimp [n]; omega
  have k : probes u ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have site : sites u ≤ n^2 := by
    calc
      sites u ≤ n*n := Nat.mul_le_mul_left n k
      _ = n^2 := by ring
  have work : copies u ≤ 2*n^3 := by
    calc
      copies u ≤ (n^2*n)*2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ site)
      _ = 2*n^3 := by ring
  have h₁ : u ≤ n^4 := (Nat.le_succ u).trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right pos (by decide : 1 ≤ 4))
  have h₂ : sites u ≤ n^4 := site.trans (Nat.pow_le_pow_right pos (by decide : 2 ≤ 4))
  have h₃ : copies u ≤ 2*n^4 := work.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by decide : 3 ≤ 4)))
  have h₄ : seedWidth u ≤ n^4 := ShorCountingSeed.counting_seed_width u
  change u+sites u+copies u+seedWidth u ≤ 5*n^4
  omega

private theorem place_action {a b : ℕ} (p : Program (Fin a)) (q : Program (Fin b))
    (ψ : Ket (Fin a)) (φ : Ket (Fin b)) :
    run (place p q) (relabel finSumFinEquiv (tensor ψ φ)) =
      relabel finSumFinEquiv (tensor (run p ψ) (run q φ)) := by
  rw [place,rename_run,parallel_run]

/-- The seed bank factors from the live online computation, including for
entangled input data and probe work. The native seed expression is the
one proved by ShorCountingSeed.program_prepares. -/
theorem program_action (u : ℕ) (ψ : Ket (Fin (onlineWidth u))) :
    let seed : Ket (Fin (seedWidth u)) := basis (fun _ => false)
    run (program u) (relabel finSumFinEquiv (tensor ψ seed)) =
      relabel finSumFinEquiv (tensor (run [hadLayer u,layer u] ψ)
        (run (ShorCountingSeed.program u (probes u)) seed)) := by
  simp only [program,run_append,place_action,run_nil]
  rfl

theorem emit_read (s : Bool) (src : Source) :
    let u := arity (rows s src)
    read ((emit s).output src.tape).toList = some ⟨width u,program u⟩ := by
  dsimp only
  rw [emit_output,Input.toList_ofList,read_encode_bits]

theorem emit_workspace (s : Bool) : ∃ C, ∀ n, (emit s).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emit s).workspaceBits_le⟩

end DepthReduction.Uniform.ShorManySumRadixFlagPrefix

module

public import DepthReduction.Uniform.ShorManySumRadixCountDecode

/-! # Source-numbered control fanout for the radix count probes

One clock copies per-test probes and operand bits to the two controls of
each controlled translation row. The row at index zero copies the probe
onto both controls. Each positive row copies the probe and its own operand
bit. The same clock erases these copies once the translation returns them.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorManySumRadixFlagScatter

open Circuit CircuitCode ShorUniform ShorManySum
open ShorManySumRadixScatter (rows)
open ShorManySumRadixCountDecode (arity sourceArity sourceArity_eval)
open ShorWideCorrectionTape (blankLength)
open ShorFrameSerial (emitScatter emitScatter_output)
open TerminalSeedSerialize TerminalSource

set_option backward.isDefEq.respectTransparency false

abbrev probes (u : ℕ) := Nat.clog 2 (u+1)
abbrev sites (u : ℕ) := (u+1)*probes u
abbrev controls (u : ℕ) := u+sites u
abbrev copies (u : ℕ) := (sites u*(u+1))*2

abbrev TestProbe (u : ℕ) := Fin (u+1) × Fin (probes u)
abbrev Control (u : ℕ) := Fin u ⊕ TestProbe u
abbrev Copy (u : ℕ) := (TestProbe u × Fin (u+1)) × Fin 2

def controlChart (u : ℕ) : Control u ≃ Fin (controls u) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

def copyChart (u : ℕ) : Copy u ≃ Fin (copies u) :=
  ((Equiv.prodCongr (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)) (Equiv.refl _)).trans
    (Equiv.prodCongr finProdFinEquiv (Equiv.refl _))).trans finProdFinEquiv

theorem controlChart_data (u : ℕ) (i : Fin u) : (controlChart u (.inl i)).val = i.val := rfl

theorem controlChart_probe (u : ℕ) (p : TestProbe u) :
    (controlChart u (.inr p)).val = u+(p.1.val*probes u+p.2.val) := by
  change u+(p.2.val+probes u*p.1.val) = _
  ring

theorem copyChart_val (u : ℕ) (a : Copy u) :
    (copyChart u a).val = ((a.1.1.1.val*probes u+a.1.1.2.val)*(u+1)+a.1.2.val)*2+a.2.val := by
  change a.2.val+2*(a.1.2.val+(u+1)*(a.1.1.2.val+probes u*a.1.1.1.val)) = _
  ring

/-- Target order is test, probe, row, then the control slot. -/
def source (u : ℕ) (a : Copy u) : Control u :=
  if a.2.val = 0 then .inr a.1.1
  else Fin.cases (.inr a.1.1) Sum.inl a.1.2

def origin (u : ℕ) (i : Fin (copies u)) : Option (Fin (controls u)) :=
  some (controlChart u (source u ((copyChart u).symm i)))

theorem source_translation (u : ℕ) (site : TestProbe u) (row : Fin (u+1)) (c : Exact.DoubleControlledAddition.Controls) :
    let a : Copy u := ((site,row),Sum.elim (fun _ => 0) (fun _ => 1) c)
    match source u a with
    | .inl i => Exact.WeightProbe.copySource (u:=u) ((site.2,row),c) = .inr (.inl i)
    | .inr p => p.1 = site.1 ∧ Exact.WeightProbe.copySource (u:=u) ((site.2,row),c) =
        Exact.WeightProbe.probeWire p.2 := by
  rcases c with c|c
  · exact ⟨rfl,rfl⟩
  · refine Fin.cases ?_ (fun _ => ?_) row
    · exact ⟨rfl,rfl⟩
    · rfl

private abbrev N := smallQuery
private def add := Query.arithAt .add
private def mul := Query.arithAt .mul
private def div := Query.arithAt .div
private def mod := Query.arithAt .mod

@[no_expose] def probeCount (s : Bool) : Query :=
  .pullback ShorCountingSeed.probeWidthQuery (sourceArity s) (blankLength (sourceArity s)).bitQuery

theorem probeCount_eval (s : Bool) (src : Source) (i : ℕ) :
    (probeCount s).eval src.tape i = probes (arity (rows s src)) := by
  let t := (blankLength (sourceArity s)).output src.tape
  change ShorCountingSeed.probeWidthQuery.eval t i = _
  rw [ShorCountingSeed.probeWidthQuery_eval]
  change Nat.clog 2 ((sourceArity s).eval src.tape 0+1) = _
  rw [sourceArity_eval]

private def side (s : Bool) : Query := add (sourceArity s) (N 1)

@[no_expose] def siteCount (s : Bool) : Query := mul (side s) (probeCount s)

@[no_expose] def controlCount (s : Bool) : Query := add (sourceArity s) (siteCount s)

@[no_expose] def copyCount (s : Bool) : Query := mul (mul (siteCount s) (side s)) (N 2)

theorem siteCount_eval (s : Bool) (src : Source) (i : ℕ) :
    (siteCount s).eval src.tape i = sites (arity (rows s src)) := by
  simp only [siteCount,side,mul,add,Query.eval,Arith.eval,N,smallQuery_eval,probeCount_eval,sourceArity_eval]

theorem controlCount_eval (s : Bool) (src : Source) (i : ℕ) :
    (controlCount s).eval src.tape i = controls (arity (rows s src)) := by
  simp only [controlCount,add,Query.eval,Arith.eval,siteCount_eval,sourceArity_eval]

theorem copyCount_eval (s : Bool) (src : Source) (i : ℕ) :
    (copyCount s).eval src.tape i = copies (arity (rows s src)) := by
  simp only [copyCount,side,mul,add,Query.eval,Arith.eval,N,smallQuery_eval,siteCount_eval,sourceArity_eval]

def position (s : Bool) : Query := positionQuery (copyCount s).outputDegree

@[no_expose] def originField (s : Bool) : Query :=
  let slot := mod (position s) (N 2)
  let pair := div (position s) (N 2)
  let row := mod pair (side s)
  let site := div pair (side s)
  let data := mul slot (.arithAt .less (N 0) row)
  add (mul data row)
    (mul (.arithAt .sub (N 1) data) (add (add (sourceArity s) site) (N 1)))

theorem originField_eval (s : Bool) (src : Source)
    (i : Fin (copies (arity (rows s src)))) :
    (originField s).eval src.tape i.val =
      (origin (arity (rows s src)) i).elim 0 (fun j => j.val+1) := by
  let u := arity (rows s src)
  let t := src.tape
  let a := (copyChart u).symm i
  have fit : i.val < (t.length+2)^(copyCount s).outputDegree :=
    i.isLt.trans (copyCount_eval s src 0 ▸ (copyCount s).eval_lt t 0)
  have ix : i.val = ((a.1.1.1.val*probes u+a.1.1.2.val)*(u+1)+a.1.2.val)*2+a.2.val := by
    rw [← copyChart_val, Equiv.apply_symm_apply]
  have sideVal : (side s).eval t i.val = u+1 := by
    simp [side,add,Query.eval,Arith.eval,N,smallQuery_eval,sourceArity_eval,u,t]
  have slotVal : i.val%2 = a.2.val := by
    rw [ix]
    have := a.2.isLt
    omega
  have pairVal : i.val/2 = (a.1.1.1.val*probes u+a.1.1.2.val)*(u+1)+a.1.2.val := by
    rw [ix]
    have := a.2.isLt
    omega
  have rowVal : i.val/2%(u+1) = a.1.2.val := by
    rw [pairVal,Nat.mul_comm _ (u+1),Nat.mul_add_mod,Nat.mod_eq_of_lt a.1.2.isLt]
  have siteVal : i.val/2/(u+1) = a.1.1.1.val*probes u+a.1.1.2.val := by
    rw [pairVal,Nat.mul_comm _ (u+1),Nat.mul_add_div (by omega : 0 < u+1),Nat.div_eq_of_lt a.1.2.isLt,Nat.add_zero]
  let g := a.1.1.1.val*probes u+a.1.1.2.val
  change (originField s).eval t i.val = (controlChart u (source u a)).val+1
  simp only [originField,add,mul,div,mod,Query.eval,Arith.eval,N,smallQuery_eval,
    position,positionQuery_eval _ _ _ fit,sideVal,slotVal,rowVal,siteVal]
  rw [show (sourceArity s).eval t i.val = u from sourceArity_eval s src i.val]
  have which : a.2.val = 0 ∨ a.2.val = 1 := by have := a.2.isLt; omega
  rcases which with h|h
  · simp [source,h,controlChart_probe]
  · have row : ∀ j : Fin (u+1), a.1.2 = j →
        (if 0 < j.val then 1 else 0)*j.val+(1-(if 0 < j.val then 1 else 0))*(u+g+1) =
          (controlChart u (Fin.cases (.inr a.1.1) Sum.inl j)).val+1 := by
      intro j _
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [controlChart_probe,g]
      · simp [controlChart_data]
    simpa [source,h] using row a.1.2 rfl

def layer (u : ℕ) : Layer (Fin (controls u+copies u)) :=
  (generatedLayer (origin u)).rename finSumFinEquiv.toEmbedding

def layout (u : ℕ) : Control u ⊕ Copy u ≃ Fin (controls u+copies u) :=
  (Equiv.sumCongr (controlChart u) (copyChart u)).trans finSumFinEquiv

/-- The emitted circuit is a reversible XOR copy on arbitrary kets. -/
theorem layer_action (u : ℕ) (ψ : Ket (Control u ⊕ Copy u)) :
    run [layer u] (relabel (layout u) ψ) =
      relabel (layout u) (run [Scatter.layer (fun i => some (source u i))] ψ) := by
  let e := Equiv.sumCongr (controlChart u) (copyChart u)
  change run (List.map (Layer.rename finSumFinEquiv.toEmbedding) [generatedLayer (origin u)])
    (relabel finSumFinEquiv (relabel e ψ)) = _
  rw [rename_run]
  have h : run [generatedLayer (origin u)] (relabel e ψ) =
      relabel e (run [Scatter.layer (fun i => some (source u i))] ψ) :=
    generatedLayer_transport (fun i => some (source u i)) (controlChart u) (copyChart u) ψ
  rw [h]
  rfl

theorem layer_twice (u : ℕ) (ψ : Ket (Control u ⊕ Copy u)) :
    run [layer u,layer u] (relabel (layout u) ψ) = relabel (layout u) ψ := by
  change run ([layer u] ++ [layer u]) _ = _
  rw [run_append,layer_action,layer_action]
  congr 1
  funext x
  simp only [run_singleton,Scatter.layer_act,Scatter.copy_twice]

@[no_expose] def emit (s : Bool) : Transducer :=
  emitScatter (controlCount s) (copyCount s) (originField s)

theorem emit_output (s : Bool) (src : Source) :
    (emit s).output src.tape = Input.ofList (encode [layer (arity (rows s src))]).bits := by
  apply emitScatter_output _ _ _ _ _ (controlCount_eval s src 0) (copyCount_eval s src 0)
  intro j
  simpa [origin] using originField_eval s src j

theorem emit_read (s : Bool) (src : Source) :
    let u := arity (rows s src)
    read ((emit s).output src.tape).toList = some ⟨controls u+copies u,[layer u]⟩ := by
  dsimp only
  rw [emit_output,Input.toList_ofList,read_encode_bits]

theorem emit_workspace (s : Bool) : ∃ C, ∀ n, (emit s).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emit s).workspaceBits_le⟩

end DepthReduction.Uniform.ShorManySumRadixFlagScatter

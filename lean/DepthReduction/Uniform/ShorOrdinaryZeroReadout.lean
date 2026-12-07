module

public import DepthReduction.Uniform.ShorIntervalTreeOffsetQuery
public import DepthReduction.Uniform.ShorCountingSeedEmit
public import DepthReduction.Uniform.ShorCountPrepRadixEmit
public import DepthReduction.Uniform.ShorResidueGateRow
public import DepthReduction.Uniform.SerializedCircuitRoute
public import DepthReduction.Uniform.ShorFrameSerial

/-! # Ordinary zero-readout input copies

Each real probe has its own leaf in a complete postorder tree.
The remaining leaves start at zero and require no copies. This
one-clock load/erase has only disjoint CNOT gates, even when the
number of probes and the tree height grow. -/

@[expose] public section

namespace DepthReduction.Uniform.ShorOrdinaryZeroReadout

open Circuit NativeBank CircuitCode Exact.SmallArithmetic
open TerminalSeedSerialize ShorCountingReadout ShorIntervalTreeClock
open ShorResidueSource (emitIndexedGateRow emitIndexedGateRow_output)
open ShorCountTree (nativeGateFields)
open ShorWideCorrectionTape (blankLength emitUnary emitUnary_output)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

abbrev treeHeight (n : ℕ) := Nat.clog 2 n
abbrev workWidth (n : ℕ) := nodes (treeHeight n)
abbrev width (n : ℕ) := n+1+workWidth n
abbrev Frame (n : ℕ) := Logical n ⊕ Fin (workWidth n)

def layout (n : ℕ) : Frame n ≃ Fin (width n) :=
  (Equiv.sumCongr ((Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv)
    (Equiv.refl _)).trans finSumFinEquiv

theorem layout_data (n : ℕ) (i : Fin n) : (layout n (.inl (.inl i))).val = i.val := rfl
theorem layout_target (n : ℕ) : (layout n (.inl (.inr ()))).val = n := by
  change n+0=n
  omega
theorem layout_work (n : ℕ) (i : Fin (workWidth n)) :
    (layout n (.inr i)).val = n+1+i.val := rfl

theorem workWidth_eq (n : ℕ) : workWidth n = 2*2^treeHeight n-1 := by
  have eq := nodes_formula (treeHeight n)
  rw [pow_succ,Nat.mul_comm] at eq
  change nodes (treeHeight n) = _
  omega

theorem width_le (n : ℕ) : width n ≤ 5*(n+1) := by
  have bound : 2^treeHeight n ≤ 2*(n+1) := by
    cases h : treeHeight n with
    | zero => simp; omega
    | succ k =>
      have lt : k < Nat.clog 2 n := by change k < treeHeight n; rw [h]; omega
      have small := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp lt
      rw [pow_succ]
      omega
  change n+1+workWidth n ≤ _
  rw [workWidth_eq]
  omega

private def bottomPort : (p base j : ℕ) → Fin 3 → (full id (p+1) base).Wires
  | 0, _, _, k => if k.val = 0 then .inl (.inl ())
    else if k.val = 1 then .inl (.inr ()) else .inr ()
  | p+1, base, j, k =>
    if j < 2^p then .inl (.inl (bottomPort p base j k))
    else .inl (.inr (bottomPort p (base+2^(p+1)) (j-2^p) k))

/-- The selected leaf of a height-h complete tree, with left-to-right
leaf index j. Each adjacent pair is a height-one subtree. -/
@[no_expose] def leafAt : (h : ℕ) → Fin (2^h) → (full id h 0).Wires
  | 0, _ => ()
  | p+1, j => bottomPort p 0 (j.val/2) ⟨j.val%2,(Nat.mod_lt _ (by decide : 0 < 2)).trans (by decide)⟩

private theorem bottom_origin (p base j : ℕ) (rank : j < 2^p) (k : Fin 3) (side : k.val < 2) :
    (full id (p+1) base).origin (bottomPort p base j k) = some (base+2*j+k.val) := by
  induction p generalizing base j with
  | zero =>
    have z : j = 0 := by simpa using rank
    subst j
    fin_cases k <;> simp_all [bottomPort,full,AndTree.origin]
  | succ p ih =>
    by_cases left : j < 2^p
    · rw [bottomPort,ite_eq_left left]
      exact ih base j left
    · rw [bottomPort,ite_eq_right left]
      have one : j-2^p < 2^p := by rw [pow_succ] at rank; omega
      change (full id (p+1) (base+2^(p+1))).origin
        (bottomPort p (base+2^(p+1)) (j-2^p) k) = _
      rw [ih _ _ one,pow_succ]
      congr 1
      omega

private theorem bottom_numbered (p base j : ℕ) (k : Fin 3) :
    (ShorCountingReadout.numbered id (p+1) base (bottomPort p base j k)).val =
      subtreeOffset 0 p j+localPort 0 k := by
  induction p generalizing base j with
  | zero => fin_cases k <;> rfl
  | succ p ih =>
    rw [bottomPort,subtreeOffset]
    have same : 0+1+p=p+1 := by omega
    by_cases left : j < 2^p
    · rw [ite_eq_left left,ite_eq_left left]
      exact ih base j
    · rw [ite_eq_right left,ite_eq_right left,same]
      change nodes (p+1)+(ShorCountingReadout.numbered id (p+1) (base+2^(p+1))
        (bottomPort p (base+2^(p+1)) (j-2^p) k)).val = _
      rw [ih]
      omega

theorem leafAt_origin (h : ℕ) (j : Fin (2^h)) : (full id h 0).origin (leafAt h j) = some j.val := by
  cases h with
  | zero =>
    simp [leafAt,full,AndTree.origin]
  | succ p =>
    have bound : j.val/2 < 2^p := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (by simpa only [pow_succ] using j.isLt)
    rw [leafAt,bottom_origin p 0 _ bound _ (Nat.mod_lt _ (by decide : 0 < 2))]
    congr 1
    change 0+2*(j.val/2)+j.val%2 = j.val
    omega

def leafIndex (h j : ℕ) : ℕ :=
  match h with
  | 0 => 0
  | p+1 => subtreeOffset 0 p (j/2)+j%2

theorem leafAt_numbered (h : ℕ) (j : Fin (2^h)) :
    (ShorCountingReadout.numbered id h 0 (leafAt h j)).val = leafIndex h j.val := by
  cases h with
  | zero => rfl
  | succ p =>
    rw [leafAt,bottom_numbered,leafIndex]
    have h := Nat.mod_lt j.val (by decide : 0 < 2)
    rcases (show j.val%2=0 ∨ j.val%2=1 by omega) with z|o
    · simp [localPort,nodes,z]
    · simp [localPort,nodes,o]

def leaf (n : ℕ) (i : Fin n) : Fin (workWidth n) :=
  ShorCountingReadout.numbered id (treeHeight n) 0
    (leafAt (treeHeight n) ⟨i.val,i.isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩)

theorem leaf_val (n : ℕ) (i : Fin n) : (leaf n i).val = leafIndex (treeHeight n) i.val :=
  leafAt_numbered _ _

theorem leaf_injective (n : ℕ) : Function.Injective (leaf n) := by
  intro i j h
  have s := (ShorCountingReadout.numbered id (treeHeight n) 0).injective h
  have e := congrArg (full id (treeHeight n) 0).origin s
  rw [leafAt_origin,leafAt_origin] at e
  exact Fin.ext (Option.some.inj e)

def loadGate (n : ℕ) (i : Fin n) : Gate (Frame n) :=
  .cnot (.inl (.inl i)) (.inr (leaf n i)) (by simp)

def loadLayer (n : ℕ) : Layer (Frame n) where
  gates := (List.finRange n).map (loadGate n)
  disjoint := by
    apply List.Pairwise.map
    · intro a b h
      rw [loadGate,loadGate,Gate.support,Gate.support]
      have distinct : leaf n a ≠ leaf n b := (leaf_injective n).ne h
      simp [Finset.disjoint_left,h,distinct]
    · exact List.nodup_finRange n

def loadProgram (n : ℕ) : Program (Fin (width n)) :=
  [(loadLayer n).rename (layout n).toEmbedding]

theorem load_depth (n : ℕ) : depth (loadProgram n) = 1 := rfl

open Exact.FanoutExpansion in
theorem load_ordinary (n : ℕ) : OrdinaryProgram (loadProgram n) := by
  intro l hl g hg
  rw [loadProgram,List.mem_singleton] at hl
  subst l
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
  simp [loadGate,Gate.rename,IsOrdinary]

@[no_expose] noncomputable def loadOrigin (n : ℕ) (w : Fin (workWidth n)) : Option (Logical n) :=
  if h : ∃ i : Fin n, leaf n i = w then some (.inl h.choose) else none

theorem loadOrigin_eq (n : ℕ) (w : Fin (workWidth n)) :
    loadOrigin n w = if h : ∃ i : Fin n, leaf n i = w then some (.inl h.choose) else none := by
  by_cases h : ∃ i : Fin n, leaf n i = w <;> simp [loadOrigin,h]

private theorem loadOrigin_leaf (n : ℕ) (i : Fin n) :
    loadOrigin n (leaf n i) = some (.inl i) := by
  unfold loadOrigin
  split
  · rename_i h
    rw [show h.choose = i from leaf_injective n h.choose_spec]
  · rename_i h
    exact (h ⟨i,rfl⟩).elim

private theorem loadOrigin_exact (n : ℕ) (w : Fin (workWidth n)) (i : Fin n) :
    loadOrigin n w = some (.inl i) ↔ w = leaf n i := by
  constructor
  · intro h
    unfold loadOrigin at h
    split at h
    · rename_i e
      have q : e.choose = i := by simpa using h
      exact e.choose_spec.symm.trans (congrArg (leaf n) q)
    · contradiction
  · rintro rfl
    exact loadOrigin_leaf n i

private theorem load_action (n : ℕ) (ψ : Ket (Frame n)) :
    run [loadLayer n] ψ = ψ ∘ Scatter.copyWord (loadOrigin n) := by
  let src := loadOrigin n
  let controls := (List.finRange n).map (Sum.inl : Fin n → Logical n)
  have unique : controls.Nodup := (List.nodup_finRange n).map Sum.inl_injective
  have localAct (i : Fin n) :
      (loadGate n i).act = (Scatter.gate src (.inl i)).act := by
    have target : Scatter.targets src (.inl i) = {Sum.inr (leaf n i)} := by
      ext w
      cases w <;> simp [Scatter.targets,loadOrigin_exact,src]
      exact eq_comm
    rw [loadGate,Scatter.gate]
    funext φ y
    change φ (flipTargets (.inl (.inl i)) {.inr (leaf n i)} y) =
      φ (flipTargets (.inl (.inl i)) (Scatter.targets src (.inl i)) y)
    rw [target]
  have sweep_eq (is : List (Fin n)) (v : Ket (Frame n)) :
      sweep (is.map (loadGate n)) v =
        sweep ((is.map (Sum.inl : Fin n → Logical n)).map (Scatter.gate src)) v := by
    induction is generalizing v with
    | nil => rfl
    | cons i is ih =>
      simp only [List.map_cons,sweep_cons,localAct,ih]
  funext v
  rw [run_singleton]
  change sweep ((List.finRange n).map (loadGate n)) ψ v = _
  rw [sweep_eq,Scatter.sweep_copies _ _ unique]
  apply congrArg ψ
  funext j
  rcases j with j|j
  · rfl
  · simp only [Scatter.toggle,Scatter.copyWord,Sum.elim_inr]
    dsimp only [src]
    unfold loadOrigin
    split
    · rename_i h
      have mem : (Sum.inl h.choose : Logical n) ∈ controls :=
        List.mem_map.mpr ⟨_,by simp,rfl⟩
      simp [Option.filter,mem]
    · rfl

/-- Every load preserves the full logical data register. Repeating it
erases precisely the same copies even on entangled inputs. -/
theorem load_exact (n : ℕ) (ψ : Ket (Frame n)) :
    run (loadProgram n) (relabel (layout n) ψ) =
      relabel (layout n) (ψ ∘ Scatter.copyWord (loadOrigin n)) := by
  change run ([loadLayer n].map (Layer.rename (layout n).toEmbedding)) _ = _
  rw [rename_run,load_action]

theorem load_twice (n : ℕ) (ψ : Ket (Frame n)) :
    run (loadProgram n ++ loadProgram n) (relabel (layout n) ψ) = relabel (layout n) ψ := by
  rw [run_append,load_exact,load_exact]
  congr 1
  funext v
  simp [Function.comp_apply,Scatter.copy_twice]

private def bin := Query.arithAt
private def fixed (q : Query) : Query := .reindex q (smallQuery 0)
private def pred (q : Query) : Query := bin .sub (fixed q) (smallQuery 1)
private def heightQuery (q : Query) : Query :=
  .pullback ShorCountingSeed.probeWidthQuery (pred q) (blankLength (pred q)).bitQuery
private def powerTape (q : Query) : Query :=
  bin .mul (smallQuery 2) (bin .add (fixed q) (smallQuery 1))
private def leafCount (q : Query) : Query :=
  .reindex (.pullback ShorCountPrepRadix.twoPowAt (powerTape q) (blankLength (powerTape q)).bitQuery)
    (heightQuery q)
private def totalWidth (q : Query) : Query :=
  bin .add (bin .add (fixed q) (smallQuery 1))
    (bin .sub (bin .mul (smallQuery 2) (leafCount q)) (smallQuery 1))
private def positionForLeaf (q j : Query) : Query :=
  bin .add (bin .mul (smallQuery 3)
    (bin .add (bin .mul (bin .add (leafCount q) (smallQuery 2)) (bin .div (leafCount q) (smallQuery 2)))
      (bin .div j (smallQuery 2)))) (bin .mod j (smallQuery 2))
private def postorderLeaf (q j : Query) : Query :=
  chooseQuery (eqQuery (heightQuery q) (smallQuery 0)) (smallQuery 0)
    (.reindex (.pullback subtreePortAt (leafCount q) (blankLength (leafCount q)).bitQuery)
      (positionForLeaf q j))
private def leafPort (q j : Query) : Query :=
  bin .add (bin .add (fixed q) (smallQuery 1)) (postorderLeaf q j)

private theorem fixed_eval (q : Query) (t : Input) (i : ℕ) :
    (fixed q).eval t i = q.eval t 0 := by simp [fixed,Query.eval,smallQuery_eval]

private theorem heightQuery_eval (q : Query) (t : Input) (i : ℕ) :
    (heightQuery q).eval t i = treeHeight (q.eval t 0) := by
  change ShorCountingSeed.probeWidthQuery.eval ((blankLength (pred q)).output t) i = _
  rw [ShorCountingSeed.probeWidthQuery_eval]
  change Nat.clog 2 ((pred q).eval t 0+1) = _
  rw [show (pred q).eval t 0 = q.eval t 0-1 by simp [pred,bin,Query.eval,Arith.eval,fixed_eval]]
  by_cases zero : q.eval t 0 = 0
  · simp [zero]
  · rw [show q.eval t 0-1+1 = q.eval t 0 by omega]

private theorem powerTape_eval (q : Query) (t : Input) (i : ℕ) :
    (powerTape q).eval t i = 2*(q.eval t 0+1) := by
  simp [powerTape,bin,Query.eval,Arith.eval,fixed_eval,smallQuery_eval]

private theorem leafPower_bound (n : ℕ) : 2^treeHeight n ≤ 2*(n+1) := by
  have b := width_le n
  change n+1+workWidth n ≤ 5*(n+1) at b
  rw [workWidth_eq] at b
  omega

private theorem leafCount_eval (q : Query) (t : Input) (i : ℕ) :
    (leafCount q).eval t i = 2^treeHeight (q.eval t 0) := by
  change ShorCountPrepRadix.twoPowAt.eval ((blankLength (powerTape q)).output t)
    ((heightQuery q).eval t i) = _
  rw [heightQuery_eval,ShorCountPrepRadix.twoPowAt_eval]
  change 2^treeHeight (q.eval t 0) ≤ (powerTape q).eval t 0+2
  rw [powerTape_eval]
  exact (leafPower_bound _).trans (Nat.le_add_right _ _)

private theorem totalWidth_eval (q : Query) (t : Input) (i : ℕ) :
    (totalWidth q).eval t i = width (q.eval t 0) := by
  simp only [totalWidth,bin,Query.eval,Arith.eval,fixed_eval,smallQuery_eval,leafCount_eval,width,workWidth_eq]

private theorem postorderLeaf_eval (q j : Query) (t : Input) (i : ℕ)
    (inside : j.eval t i < 2^treeHeight (q.eval t 0)) :
    (postorderLeaf q j).eval t i = leafIndex (treeHeight (q.eval t 0)) (j.eval t i) := by
  have bit : (eqQuery (heightQuery q) (smallQuery 0)).eval t i ≤ 1 := by
    rw [eqQuery_eval]
    exact Bool.toNat_le _
  rw [postorderLeaf,chooseQuery_eval _ _ _ _ _ bit,eqQuery_eval,heightQuery_eval,smallQuery_eval]
  cases h : treeHeight (q.eval t 0) with
  | zero => simp [leafIndex]
  | succ p =>
    simp only [Nat.succ_ne_zero,decide_false,Bool.toNat_false,zero_ne_one,ite_false,leafIndex]
    let tape := (blankLength (leafCount q)).output t
    have length : tape.length = 2^(0+1+p) := by
      change (leafCount q).eval t 0 = _
      rw [leafCount_eval,h,show 0+1+p=p+1 by omega]
    have fit : j.eval t i/2 < 2^p := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (by simpa only [h,pow_succ] using inside)
    let k : Fin 3 := ⟨j.eval t i%2,(Nat.mod_lt _ (by decide)).trans (by decide)⟩
    have ix : (positionForLeaf q j).eval t i = portPosition tape (2^p) (j.eval t i/2) k := by
      simp only [positionForLeaf,bin,Query.eval,Arith.eval,smallQuery_eval,leafCount_eval,h,portPosition,
        offsetPosition,length,k,show 0+1+p=p+1 by omega,pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2)]
    change subtreePortAt.eval tape ((positionForLeaf q j).eval t i) = _
    rw [ix,subtreePortAt_eval tape 0 p (j.eval t i/2) k length fit]
    have lt := Nat.mod_lt (j.eval t i) (by decide : 0 < 2)
    rcases (show j.eval t i%2=0 ∨ j.eval t i%2=1 by omega) with z|o
    · simp [localPort,nodes,k,z]
    · simp [localPort,nodes,k,o]

private theorem leafPort_eval (q j : Query) (t : Input) (i : ℕ) (inside : j.eval t i < q.eval t 0) :
    (leafPort q j).eval t i = q.eval t 0+1+leafIndex (treeHeight (q.eval t 0)) (j.eval t i) := by
  have fit : j.eval t i < 2^treeHeight (q.eval t 0) := inside.trans_le (Nat.le_pow_clog (by decide) _)
  simp only [leafPort,bin,Query.eval,Arith.eval,fixed_eval,smallQuery_eval,postorderLeaf_eval q j t i fit]

def loadCode (n : ℕ) : CircuitCode :=
  ⟨width n,[(List.range n).map fun i => .cnot i (n+1+leafIndex (treeHeight n) i)]⟩

theorem loadCode_encode (n : ℕ) : loadCode n = encode (loadProgram n) := by
  unfold loadCode encode loadProgram
  congr 2
  have ids : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem (by simp)
    intro i _ _
    simp [List.getElem_range]
  rw [← ids,Layer.rename]
  simp only [loadLayer,List.map_map,Function.comp_def,loadGate,Gate.rename,GateCode.encode,
    Equiv.toEmbedding_apply,layout_data,layout_work,leaf_val]

private def gateField (q j f : Query) : Query :=
  chooseQuery (eqQuery f (smallQuery 0)) (smallQuery 3)
    (chooseQuery (eqQuery f (smallQuery 1)) j (leafPort q j))

private def gateRow (q : Query) : Transducer :=
  emitIndexedGateRow 0 (fixed q) (smallQuery 3) (bin .add (totalWidth q) (smallQuery 4))
    (fun _ _ => smallQuery 3) (fun _ j f => gateField q j f)

/-- Parse the exact CNOT load, in the same numerical positions as the
logical all-zero test and its postorder private tree. -/
@[no_expose] def emitLoad (q : Query) : Transducer :=
  (emitUnary (totalWidth q)).append ((emitUnary (smallQuery 1)).append (gateRow q))

private theorem gateField_eval (q j f : Query) (t : Input) (i : ℕ)
    (inside : j.eval t i < q.eval t 0) :
    (gateField q j f).eval t i = if f.eval t i=0 then 3
      else if f.eval t i=1 then j.eval t i
      else q.eval t 0+1+leafIndex (treeHeight (q.eval t 0)) (j.eval t i) := by
  have cmp (k : ℕ) : (eqQuery f (smallQuery k)).eval t i ≤ 1 := by
    rw [eqQuery_eval]
    exact Bool.toNat_le _
  rw [gateField,chooseQuery_eval _ _ _ _ _ (cmp 0),eqQuery_eval,smallQuery_eval]
  by_cases first : f.eval t i = 0
  · simp [first,smallQuery_eval]
  · simp only [first,decide_false,Bool.toNat_false,zero_ne_one,ite_false]
    rw [chooseQuery_eval _ _ _ _ _ (cmp 1),eqQuery_eval,smallQuery_eval]
    by_cases second : f.eval t i = 1 <;> simp [second,leafPort_eval q j t i inside]

theorem emitLoad_output (q : Query) (t : Input) :
    (emitLoad q).output t = Input.ofList (loadCode (q.eval t 0)).bits := by
  let n := q.eval t 0
  let row : List GateCode := (List.range n).map fun i => .cnot i (n+1+leafIndex (treeHeight n) i)
  have readRow : (gateRow q).output t = Input.ofList (putList putGate row) := by
    rw [← SerializedCircuitRoute.indexedOutput_zero]
    refine emitIndexedGateRow_output 0 (fixed q) (smallQuery 3)
      (bin .add (totalWidth q) (smallQuery 4)) (fun _ _ => smallQuery 3)
      (fun _ j f => gateField q j f) t 0 (by simp) row 3 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [row,fixed_eval,n]
    · exact smallQuery_eval _ _ _
    · change 0 < (totalWidth q).eval t 0+(smallQuery 4).eval t 0
      rw [totalWidth_eval,smallQuery_eval]
      omega
    · intro g hg
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hg
      rfl
    · intro g hg f hf
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
      have jlt := List.mem_range.mp hj
      have w := (leaf n ⟨j,jlt⟩).isLt
      rw [leaf_val] at w
      change leafIndex (treeHeight n) j < workWidth n at w
      change f < (totalWidth q).eval t 0+(smallQuery 4).eval t 0
      rw [totalWidth_eval,smallQuery_eval]
      change f < n+1+workWidth n+4
      change f ∈ [3,j,n+1+leafIndex (treeHeight n) j] at hf
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl|rfl|rfl <;> omega
    · intro j rowQ g i _ _
      simp [row,nativeGateFields,smallQuery_eval,SerializedNativeGateRows.extraFields]
    · intro j f rowQ g v i _ _ address field
      have jlt : j.val < n := by simpa [row] using j.isLt
      have glt : g.eval t i < q.eval t 0 := by rw [address]; exact jlt
      rw [gateField_eval _ _ _ _ _ glt,field,address]
      have flt : f.val < 3 := by
        simpa [row,nativeGateFields,SerializedNativeGateRows.extraFields] using f.isLt
      rcases (show f.val=0 ∨ f.val=1 ∨ f.val=2 by omega) with f0|f1|f2
      · simp [f0,row,nativeGateFields,SerializedScan.opcode]
      · simp [f1,row,nativeGateFields,SerializedScan.primary]
      · simp [f2,row,n,nativeGateFields,SerializedNativeGateRows.extraFields]
  rw [emitLoad,Transducer.append_output,Transducer.append_output,emitUnary_output,emitUnary_output,
    totalWidth_eval,smallQuery_eval,readRow,Input.append_ofList,Input.append_ofList]
  simp [loadCode,CircuitCode.bits,putList,row,n]

theorem emitLoad_read (q : Query) (t : Input) :
    let n := q.eval t 0
    read ((emitLoad q).output t).toList = some ⟨width n,loadProgram n⟩ := by
  rw [emitLoad_output,loadCode_encode,Input.toList_ofList,read_encode_bits]

theorem emitLoad_workspace (q : Query) :
    ∃ C, ∀ n, (emitLoad q).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitLoad q).workspaceBits_le⟩

/-- The actual number of probes for the supplied operand-arity
query. The virtual blank tape provides a length only. -/
@[no_expose] def probeArity (inputArity : Query) : Query :=
  .pullback ShorCountingSeed.probeWidthQuery (fixed inputArity) (blankLength (fixed inputArity)).bitQuery

theorem probeArity_eval (inputArity : Query) (t : Input) (i : ℕ) :
    (probeArity inputArity).eval t i = Nat.clog 2 (inputArity.eval t 0+1) := by
  change ShorCountingSeed.probeWidthQuery.eval ((blankLength (fixed inputArity)).output t) i = _
  rw [ShorCountingSeed.probeWidthQuery_eval]
  change Nat.clog 2 ((fixed inputArity).eval t 0+1) = _
  rw [fixed_eval]

theorem emitProbeLoad_read (inputArity : Query) (t : Input) :
    let n := Nat.clog 2 (inputArity.eval t 0+1)
    read ((emitLoad (probeArity inputArity)).output t).toList = some ⟨width n,loadProgram n⟩ := by
  rw [emitLoad_read,probeArity_eval]

/-- Embed all leaves, including padding leaves. This mask changes
padded zeros to neutral ones before the balanced conjunction. -/
def leafEmbedding (n : ℕ) : Fin (2^treeHeight n) ↪ Fin (width n) where
  toFun j := layout n (.inr (ShorCountingReadout.numbered id (treeHeight n) 0 (leafAt (treeHeight n) j)))
  inj' := by
    intro i j h
    have eq := (ShorCountingReadout.numbered id (treeHeight n) 0).injective (Sum.inr.inj ((layout n).injective h))
    have tag := congrArg (full id (treeHeight n) 0).origin eq
    rw [leafAt_origin,leafAt_origin] at tag
    exact Fin.ext (Option.some.inj tag)

theorem leafEmbedding_val (n : ℕ) (j : Fin (2^treeHeight n)) :
    (leafEmbedding n j).val = n+1+leafIndex (treeHeight n) j.val := by
  change (layout n (.inr (ShorCountingReadout.numbered id (treeHeight n) 0 (leafAt (treeHeight n) j)))).val = _
  rw [layout_work,leafAt_numbered]

def maskProgram (n : ℕ) : Program (Fin (width n)) :=
  (NativePauli.program (fun _ : Fin (2^treeHeight n) => true) (fun _ => false)).map
    (Layer.rename (leafEmbedding n))

theorem mask_depth (n : ℕ) : depth (maskProgram n) = 6 := rfl

open Exact.FanoutExpansion in
theorem mask_ordinary (n : ℕ) : OrdinaryProgram (maskProgram n) := by
  apply ordinary_rename
  have one (k : NativePauli.Kind) (select : Fin (2^treeHeight n) → Bool) :
      ∀ g ∈ (NativePauli.gates k select).gates, IsOrdinary g := by
    intro g hg
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    cases k <;> simp [NativePauli.Kind.gate,IsOrdinary]
  intro l hl
  simp only [NativePauli.program,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl <;> exact one _ _

private theorem local_mask (m : ℕ) (ψ : Ket (Fin m)) :
    run (NativePauli.program (fun _ : Fin m => true) (fun _ => false)) ψ = ψ ∘ (fun x i => !x i) := by
  rw [NativePauli.exact_action]
  funext x
  have shift : PauliRigidity.shift (fun _ : Fin m => true) x = (fun i => !x i) := by
    funext j
    exact Bool.xor_true _
  rw [PauliRigidity.pauli,shift]
  simp [PauliRigidity.weight,Slots.phase]

/-- Mask all leaf bits and preserve the arbitrary spectator, even if
the spectator is entangled with the leaves. -/
theorem mask_exact (n : ℕ)
    (ψ : Ket (Fin (2^treeHeight n) ⊕ Manuscript.Pair.PlaceOut (leafEmbedding n))) :
    run (maskProgram n) (relabel (Manuscript.Pair.placeEquiv (leafEmbedding n)) ψ) =
      relabel (Manuscript.Pair.placeEquiv (leafEmbedding n))
        (ψ ∘ fun x => Sum.elim (fun i => !x (.inl i)) (x ∘ Sum.inr)) := by
  let e := leafEmbedding n
  let q := NativePauli.program (fun _ : Fin (2^treeHeight n) => true) (fun _ => false)
  change run (q.map (Layer.rename e)) _ = _
  rw [← Manuscript.Pair.placeProg_eq]
  unfold Manuscript.Pair.placeProg
  rw [rename_run]
  apply congrArg (relabel (Manuscript.Pair.placeEquiv e))
  funext w
  let a := w ∘ Sum.inl
  let b := w ∘ Sum.inr
  have split : Sum.elim a b = w := by funext j; cases j <;> rfl
  rw [← split]
  have h := congrFun (Spectator.parallel_slice q ψ b) a
  change run (parallel q ([] : Program (Manuscript.Pair.PlaceOut e))) ψ (Sum.elim a b) = _ at h
  rw [h,local_mask]
  rfl

private def allLeafPort (q j : Query) : Query :=
  chooseQuery (lessQuery j (leafCount q)) (leafPort q j) (smallQuery 0)

private theorem allLeafPort_eval (q j : Query) (t : Input) (i : ℕ) :
    (allLeafPort q j).eval t i =
      if j.eval t i < 2^treeHeight (q.eval t 0) then
        q.eval t 0+1+leafIndex (treeHeight (q.eval t 0)) (j.eval t i)
      else 0 := by
  rw [allLeafPort,chooseQuery_eval _ _ _ _ _
    (by rw [lessQuery_eval]; exact Bool.toNat_le _),lessQuery_eval,leafCount_eval]
  by_cases live : j.eval t i < 2^treeHeight (q.eval t 0)
  · simp [live,leafPort,bin,Query.eval,Arith.eval,smallQuery_eval,fixed_eval,postorderLeaf_eval q j t i live]
  · simp [live,smallQuery_eval]

/-- The mask is emitted on the same numbered postorder tree as the
ordinary CNOT load, with a source-computed leaf count. -/
@[no_expose] def emitLeafMask (q : Query) : Transducer :=
  SerializedCircuitRoute.routeCircuit (ShorFrameSerial.emitAllX (leafCount q))
    (totalWidth q) (allLeafPort q)

theorem emitLeafMask_read (q : Query) (t : Input)
    (bound : 2*2^treeHeight (q.eval t 0) ≤ (t.length+2)^4) :
    let n := q.eval t 0
    read ((emitLeafMask q).output t).toList = some ⟨width n,maskProgram n⟩ := by
  let n := q.eval t 0
  let m := 2^treeHeight n
  let q' := NativePauli.program (fun _ : Fin m => true) (fun _ => false)
  let addr := fun j => if j < m then n+1+leafIndex (treeHeight n) j else 0
  have data := ShorFrameSerial.emitAllX_output (leafCount q) t m (leafCount_eval q t 0)
    (by change 2*m ≤ _ at bound; omega)
  change read ((emitLeafMask q).output t).toList = some ⟨width n,q'.map (Layer.rename (leafEmbedding n))⟩
  refine SerializedCircuitRoute.routeCircuit_read _ _ _ t (encode q') _ addr q' (leafEmbedding n)
    data (totalWidth_eval q t) (fun a i => allLeafPort_eval q a t i) ?_ ?_ (decode_encode q')
  · intro j _
    by_cases h : j < m
    · have p := leafEmbedding_val n ⟨j,h⟩
      change (leafEmbedding n ⟨j,h⟩).val = n+1+leafIndex (treeHeight n) j at p
      rw [show addr j = n+1+leafIndex (treeHeight n) j from ite_eq_left h,← p]
      exact (leafEmbedding n ⟨j,h⟩).isLt.le
    · simp [addr,h]
  · intro j
    let j' : Fin (2^treeHeight n) := ⟨j.val,j.isLt⟩
    change addr j'.val = (leafEmbedding n j').val
    exact (ite_eq_left j'.isLt).trans (leafEmbedding_val n j').symm

theorem emitLeafMask_workspace (q : Query) :
    ∃ C, ∀ n, (emitLeafMask q).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitLeafMask q).workspaceBits_le⟩

def rootPort (n : ℕ) : Fin (width n) :=
  ⟨n+1+(workWidth n-1),by
    have pos : 0 < workWidth n := by
      rw [workWidth_eq]
      have := Nat.two_pow_pos (treeHeight n)
      omega
    change n+1+(workWidth n-1) < n+1+workWidth n
    omega⟩

def targetPort (n : ℕ) : Fin (width n) := ⟨n,by change n < n+1+workWidth n; omega⟩

def rootCopy (n : ℕ) : Program (Fin (width n)) :=
  [⟨[.cnot (rootPort n) (targetPort n) (by
    intro h
    have e := congrArg Fin.val h
    change n+1+(workWidth n-1)=n at e
    omega)],by simp⟩]

theorem rootCopy_depth (n : ℕ) : depth (rootCopy n) = 1 := rfl

open Exact.FanoutExpansion in
theorem rootCopy_ordinary (n : ℕ) : OrdinaryProgram (rootCopy n) := by
  intro l hl g hg
  rw [rootCopy,List.mem_singleton] at hl
  subst l
  simp at hg
  subst g
  simp [IsOrdinary]

theorem rootCopy_exact (n : ℕ) (ψ : Ket (Fin (width n))) :
    run (rootCopy n) ψ = ψ ∘ flipTargets (rootPort n) {targetPort n} := by
  rw [rootCopy,run_singleton,sweep_cons,sweep_nil]
  rfl

private def rootPortQuery (q : Query) : Query := bin .sub (totalWidth q) (smallQuery 1)

/-- The root reads out with a single ordinary CNOT into the designated
dirty target. Both ports come from the source dimensions. -/
@[no_expose] def emitRootCopy (q : Query) : Transducer :=
  (emitUnary (totalWidth q)).append
    ((emitUnary (smallQuery 1)).append ((emitUnary (smallQuery 1)).append
      ((emitUnary (smallQuery 3)).append ((emitUnary (rootPortQuery q)).append (emitUnary (fixed q))))))

private def rootCode (n : ℕ) : CircuitCode :=
  ⟨width n,[[.cnot (rootPort n).val n]]⟩

private theorem rootCode_encode (n : ℕ) : rootCode n = encode (rootCopy n) := rfl

theorem emitRootCopy_read (q : Query) (t : Input) :
    let n := q.eval t 0
    read ((emitRootCopy q).output t).toList = some ⟨width n,rootCopy n⟩ := by
  let n := q.eval t 0
  have rt : (rootPortQuery q).eval t 0 = (rootPort n).val := by
    change (totalWidth q).eval t 0-(smallQuery 1).eval t 0 = _
    rw [totalWidth_eval,smallQuery_eval]
    have pos : 0 < workWidth n := by rw [workWidth_eq]; have := Nat.two_pow_pos (treeHeight n); omega
    change n+1+workWidth n-1 = n+1+(workWidth n-1)
    omega
  have payload : (emitRootCopy q).output t = Input.ofList (rootCode n).bits := by
    rw [emitRootCopy]
    simp only [Transducer.append_output,emitUnary_output,totalWidth_eval,smallQuery_eval,
      rt,fixed_eval,Input.append_ofList]
    simp only [rootCode,CircuitCode.bits,putList,putGate,List.length_cons,List.length_nil,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,n]
  rw [payload,rootCode_encode,Input.toList_ofList,read_encode_bits]

theorem emitRootCopy_workspace (q : Query) :
    ∃ C, ∀ n, (emitRootCopy q).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitRootCopy q).workspaceBits_le⟩

end DepthReduction.Uniform.ShorOrdinaryZeroReadout

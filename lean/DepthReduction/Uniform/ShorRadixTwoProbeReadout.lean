module

public import DepthReduction.Uniform.ShorWeightFlagInputEmit
public import DepthReduction.Uniform.SerializedCircuitRoute
public import DepthReduction.Uniform.LiteralTape

/-! # Emit the two-probe readout at the first positive radix exponent

The radix-two column has three data bits and four weight predicates.
Its two-probe all-zero test is an open-control Toffoli with no private
work. All four flag targets may be dirty, and the original source
supplies only the common work padding of the surrounding member layout. -/

@[expose] public section

namespace DepthReduction.Uniform.ShorRadixTwoProbeReadout

open Circuit NativeBank CircuitCode Exact.WeightProbe Exact.WeightFlagBank
open ShorWeightFlagInputEmit (siteWork layout layout_probe_val layout_flag_val)
open Exact.VasconcelosWideCircuit (relabel_basis)
open Manuscript.Pair (placeProg_eq placeProg_run placeEquiv)
open TerminalSeedSerialize SerializedCircuitRoute

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

abbrev MemberWires (s : ℕ) := Physical (siteWork 3 s)
abbrev width (s : ℕ) := ShorWeightFlagInputEmit.width 3 s

private def probesToFlip (j : Fin 3) : Bool := decide (j.val < 2)

def probeMask : Program (Fin 3) :=
  [NativePauli.gates .H fun j => decide (j.val < 2),
    NativePauli.gates .S fun j => decide (j.val < 2),
    NativePauli.gates .S fun j => decide (j.val < 2),
    NativePauli.gates .H fun j => decide (j.val < 2)]

def site : Program (Fin 3) :=
  probeMask ++ toffoliLayers 0 1 2 (by decide) (by decide) (by decide) ++ probeMask

def flipProbes (x : Fin 3 → Bool) : Fin 3 → Bool :=
  fun i => xor (x i) (decide (i.val < 2))

def localMove (x : Fin 3 → Bool) : Fin 3 → Bool :=
  Function.update x 2 (xor (x 2) (!x 0 && !x 1))

theorem site_depth : depth site = 18 := rfl

private theorem flipProbes_twice (x : Fin 3 → Bool) : flipProbes (flipProbes x) = x := by
  funext j
  simp [flipProbes]

private theorem mask_basis (x : Fin 3 → Bool) : run probeMask (basis x) = basis (flipProbes x) := by
  have trim : run probeMask (basis x) =
      run (NativePauli.program probesToFlip (fun _ => false)) (basis x) := rfl
  rw [trim,NativePauli.exact_action]
  funext y
  have eq : flipProbes y = x ↔ y = flipProbes x := by
    constructor <;> intro h
    · rw [← h,flipProbes_twice]
    · rw [h,flipProbes_twice]
  have shift : PauliRigidity.shift probesToFlip y = flipProbes y := rfl
  rw [PauliRigidity.pauli,shift]
  simp [PauliRigidity.weight,Slots.phase,basis,eq]

theorem site_basis (x : Fin 3 → Bool) : run site (basis x) = basis (localMove x) := by
  rw [site,run_append,run_append,mask_basis,toffoliLayers_basis,mask_basis]
  congr 1
  funext j
  fin_cases j <;> simp [flipProbes,localMove,Function.update_of_ne]

private theorem localMove_twice (x : Fin 3 → Bool) : localMove (localMove x) = x := by
  funext j
  fin_cases j <;> simp [localMove,Function.update_of_ne]

abbrev LocalPair := Fin 3 ⊕ Fin 3
abbrev LocalBank := LocalPair ⊕ LocalPair

def paired : Program LocalPair := parallel site site
def grouped : Program LocalBank := parallel paired paired

def localChart : LocalBank ≃ Fin 12 :=
  (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv

def core : Program (Fin 12) := grouped.map (Layer.rename localChart.toEmbedding)

private theorem depth_core : depth core = 18 := by
  change depth (parallel paired paired) = _
  rw [parallel_depth,paired,parallel_depth,site_depth]
  rfl

private def groupMove (f : (Fin 3 → Bool) → (Fin 3 → Bool)) (x : LocalPair → Bool) :
    LocalPair → Bool := Sum.elim (f (x ∘ Sum.inl)) (f (x ∘ Sum.inr))

private def coreMove (x : LocalBank → Bool) : LocalBank → Bool :=
  Sum.elim (groupMove localMove (x ∘ Sum.inl)) (groupMove localMove (x ∘ Sum.inr))

private theorem parallel_basis {A B : Type} [DecidableEq A] [DecidableEq B]
    (p : Program A) (q : Program B) (x : A ⊕ B → Bool) (a : A → Bool) (b : B → Bool)
    (pa : run p (basis (x ∘ Sum.inl)) = basis a) (qb : run q (basis (x ∘ Sum.inr)) = basis b) :
    run (parallel p q) (basis x) = basis (Sum.elim a b) := by
  have split : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext j; cases j <;> rfl
  change run (parallel p q) (basis x) = _
  conv_lhs => rw [← split, tensor_basis, parallel_run, pa, qb, ← tensor_basis]

private theorem paired_basis (x : LocalPair → Bool) : run paired (basis x) = basis (groupMove localMove x) :=
  parallel_basis site site x _ _ (site_basis _) (site_basis _)

private theorem grouped_basis (x : LocalBank → Bool) : run grouped (basis x) = basis (coreMove x) :=
  parallel_basis paired paired x _ _ (paired_basis _) (paired_basis _)

private def readoutChart : Fin 3 ≃ Readout 3 :=
  (@finSumFinEquiv 2 1).symm.trans (Equiv.sumCongr (Equiv.refl _) finOneEquiv)

private def memberPort (s : ℕ) : (Tests 3 × Fin 3) ↪ MemberWires s where
  toFun z := .inr ⟨z.1,.inl (.inl (readoutChart z.2))⟩
  inj' := by
    rintro ⟨a,j⟩ ⟨b,k⟩ h
    have e := Sum.inr.inj h
    have ab : a = b := congrArg Sigma.fst e
    subst b
    have part : (Sum.inl (Sum.inl (readoutChart j)) : Member (siteWork 3 s) a) =
        Sum.inl (Sum.inl (readoutChart k)) := eq_of_heq (Sigma.mk.inj_iff.mp e).2
    have jk : readoutChart j = readoutChart k := Sum.inl.inj (Sum.inl.inj part)
    rw [readoutChart.injective jk]

@[no_expose] def port (s : ℕ) : Fin 12 ↪ MemberWires s :=
  (@finProdFinEquiv 4 3).symm.toEmbedding.trans (memberPort s)

def numbered (s : ℕ) : Program (Fin (width s)) :=
  core.map (Layer.rename ((port s).trans (layout 3 s).toEmbedding))

theorem numbered_depth (s : ℕ) : depth (numbered s) = 18 := by
  simpa only [numbered,depth,List.length_map] using depth_core

private theorem width_eq (s : ℕ) : width s = 15+4*(15+s) := by
  have r : ShorWeightFlagInputEmit.resourceWidth 3 = 12 := by
    rw [ShorWeightFlagInputEmit.resourceWidth_closed]
    decide
  change 15+4*((2+1)+(ShorWeightFlagInputEmit.resourceWidth 3+s)) = _
  rw [r]
  omega

def slotAddress (s i : ℕ) : ℕ := if i < 12 then 15+(i/3)*(15+s)+i%3 else 0

theorem slotAddress_exact (s : ℕ) (i : Fin 12) :
    slotAddress s i.val = (layout 3 s (port s i)).val := by
  let j := (@finProdFinEquiv 4 3).symm i
  change slotAddress s i.val = (layout 3 s (memberPort s j)).val
  have ji : i.val/3 = j.1.val := rfl
  have jj : i.val%3 = j.2.val := rfl
  rw [slotAddress,ite_eq_left i.isLt,ji,jj]
  have side : ShorWeightFlagInputEmit.sideWidth 3 s = 15+s := by
    rw [ShorWeightFlagInputEmit.sideWidth,ShorWeightFlagInputEmit.resourceWidth_closed]
    change 3+(12+s) = _
    omega
  generalize hk : readoutChart j.2 = k
  have move : (memberPort s j) = .inr ⟨j.1,.inl (.inl k)⟩ := by
    change (Sum.inr ⟨j.1,Sum.inl (Sum.inl (readoutChart j.2))⟩ : MemberWires s) = _
    rw [hk]
  rw [move]
  rcases k with k|k
  · rw [layout_probe_val,side]
    have lk : j.2 = Fin.castAdd 1 k := readoutChart.injective (by
      rw [hk]; change _ = readoutChart ((@finSumFinEquiv 2 1) (.inl k))
      simp [readoutChart]
      rfl)
    rw [lk]
    rfl
  · cases k
    rw [layout_flag_val,side]
    have lk : j.2 = 2 := readoutChart.injective (hk.trans rfl)
    rw [lk]
    rfl

/-- Toggle each dirty flag if both of its own probe bits are zero.
Every other physical wire is fixed. -/
def readoutMove {s : ℕ} (x : MemberWires s → Bool) : MemberWires s → Bool := fun w =>
  match w with
  | .inr ⟨j,.inl (.inl (.inr ()))⟩ =>
    xor (x w) (!x (.inr ⟨j,.inl (.inl (.inl (0 : Fin 2)))⟩) && !x (.inr ⟨j,.inl (.inl (.inl (1 : Fin 2)))⟩))
  | _ => x w

theorem readoutMove_flag (s : ℕ) (x : MemberWires s → Bool) (j : Tests 3) :
    readoutMove x (.inr ⟨j,.inl (.inl (.inr ()))⟩) =
      xor (x (.inr ⟨j,.inl (.inl (.inr ()))⟩))
        (decide (∀ k : Probes 3, x (.inr ⟨j,.inl (.inl (.inl k))⟩) = false)) := by
  let probe := fun k : Fin 2 => x (.inr ⟨j,.inl (.inl (.inl k))⟩)
  have both : (∀ k : Fin 2, probe k = false) ↔ probe 0 = false ∧ probe 1 = false := by
    constructor
    · exact fun h => ⟨h 0,h 1⟩
    · intro h k
      fin_cases k
      · exact h.1
      · exact h.2
  change xor _ ((!probe 0) && (!probe 1)) = xor _ (decide (∀ k : Fin 2, probe k = false))
  rw [Bool.decide_congr both]
  have cond (a b : Bool) : ((!a) && (!b)) = decide (a = false ∧ b = false) := by
    cases a <;> cases b <;> decide
  rw [cond]

/-- On the established weight-test support, the physical flag is
therefore XORed with that test's true weight predicate. -/
theorem readoutMove_supported_flag (s : ℕ) (x : MemberWires s → Bool) (bits : Fin 3 → Bool)
    (j : Tests 3)
    (support : (∀ k : Probes 3, x (.inr ⟨j,.inl (.inl (.inl k))⟩) = false) ↔
      weight bits = j.val) :
    readoutMove x (.inr ⟨j,.inl (.inl (.inr ()))⟩) =
      xor (x (.inr ⟨j,.inl (.inl (.inr ()))⟩)) (decide (weight bits = j.val)) := by
  rw [readoutMove_flag,Bool.decide_congr support]

private theorem readoutMove_twice (s : ℕ) : Function.Involutive (readoutMove (s := s)) := by
  intro x
  funext w
  rcases w with w | ⟨j,(((k|_)|v)|a)⟩
  · rfl
  · rfl
  · simp [readoutMove]
  · rfl
  · rfl

private theorem memberPort_move (s : ℕ) (x : MemberWires s → Bool) (j : Tests 3) (z : Fin 3) :
    readoutMove x (memberPort s (j,z)) = localMove (fun i => x (memberPort s (j,i))) z := by
  fin_cases z <;> rfl

private def rawPort (s : ℕ) : LocalBank ↪ MemberWires s :=
  localChart.toEmbedding.trans (port s)

private theorem localChart_member (s : ℕ) (j : Tests 3) (i : Fin 3) :
    port s (finProdFinEquiv (j,i)) = memberPort s (j,i) := by
  change memberPort s (finProdFinEquiv.symm (finProdFinEquiv (j,i))) = _
  rw [Equiv.symm_apply_apply]

private theorem rawPort00 (s : ℕ) (i : Fin 3) : rawPort s (.inl (.inl i)) = memberPort s (0,i) := by
  change port s (localChart (.inl (.inl i))) = _
  rw [show localChart (.inl (.inl i)) = finProdFinEquiv ((0 : Tests 3),i) by apply Fin.ext; rfl,
    localChart_member]

private theorem rawPort01 (s : ℕ) (i : Fin 3) : rawPort s (.inl (.inr i)) = memberPort s (1,i) := by
  change port s (localChart (.inl (.inr i))) = _
  rw [show localChart (.inl (.inr i)) = finProdFinEquiv ((1 : Tests 3),i) by
    apply Fin.ext
    change _ = i.val+3
    change 3+i.val = _
    omega,
    localChart_member]

private theorem rawPort10 (s : ℕ) (i : Fin 3) : rawPort s (.inr (.inl i)) = memberPort s (2,i) := by
  change port s (localChart (.inr (.inl i))) = _
  rw [show localChart (.inr (.inl i)) = finProdFinEquiv ((2 : Tests 3),i) by
    apply Fin.ext
    change _ = i.val+6
    change 6+i.val = _
    omega,
    localChart_member]

private theorem rawPort11 (s : ℕ) (i : Fin 3) : rawPort s (.inr (.inr i)) = memberPort s (3,i) := by
  change port s (localChart (.inr (.inr i))) = _
  rw [show localChart (.inr (.inr i)) = finProdFinEquiv ((3 : Tests 3),i) by
    apply Fin.ext
    change _ = i.val+9
    change 6+(3+i.val) = _
    omega,
    localChart_member]

private theorem coreMove_place (s : ℕ) (x : MemberWires s → Bool) :
    coreMove (x ∘ rawPort s) = readoutMove x ∘ rawPort s := by
  funext j
  rcases j with (i|i)|(i|i)
  · change localMove (fun k => x (rawPort s (.inl (.inl k)))) i =
      readoutMove x (rawPort s (.inl (.inl i)))
    simp only [rawPort00,memberPort_move]
  · change localMove (fun k => x (rawPort s (.inl (.inr k)))) i =
      readoutMove x (rawPort s (.inl (.inr i)))
    simp only [rawPort01,memberPort_move]
  · change localMove (fun k => x (rawPort s (.inr (.inl k)))) i =
      readoutMove x (rawPort s (.inr (.inl i)))
    simp only [rawPort10,memberPort_move]
  · change localMove (fun k => x (rawPort s (.inr (.inr k)))) i =
      readoutMove x (rawPort s (.inr (.inr i)))
    simp only [rawPort11,memberPort_move]

private theorem movesOnlyPorts (s : ℕ) (x : MemberWires s → Bool) (i : MemberWires s)
    (miss : i ∉ Set.range (rawPort s)) : readoutMove x i = x i := by
  rcases i with i | ⟨j,(((k|flag)|v)|a)⟩
  · rfl
  · rfl
  · cases flag
    exfalso
    obtain ⟨z,hz⟩ := localChart.surjective (finProdFinEquiv (j,(2 : Fin 3)))
    refine miss ⟨z,?_⟩
    change port s (localChart z) = _
    rw [hz,localChart_member]
    rfl
  · rfl
  · rfl

private theorem placed_basis {A B : Type} [DecidableEq A] [DecidableEq B] (e : A ↪ B) (p : Program A)
    (x y : B → Bool) (inner : run p (basis (x ∘ e)) = basis (y ∘ e))
    (outer : ∀ i, i ∉ Set.range e → x i = y i) :
    run (p.map (Layer.rename e)) (basis x) = basis y := by
  classical
  have rejoin (x : B → Bool) :
      relabel (placeEquiv e) (tensor (basis (x ∘ e)) (basis (fun i : Manuscript.Pair.PlaceOut e => x i.val))) =
        basis x := by
    rw [← tensor_basis,relabel_basis]
    congr 1
    funext j
    obtain ⟨j,rfl⟩ := (placeEquiv e).surjective j
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    cases j <;> simp
  rw [← placeProg_eq,← rejoin x,placeProg_run,inner]
  have changeOutside : (fun i : Manuscript.Pair.PlaceOut e => x i.val) = fun i => y i.val :=
    funext fun i => outer i.val i.property
  rw [changeOutside,rejoin]

private theorem of_basis {W : Type} [Fintype W] [DecidableEq W]
    (p : Program W) (move : (W → Bool) → (W → Bool)) (inv : Function.Involutive move)
    (action : ∀ x, run p (basis x) = basis (move x)) (ψ : Ket W) :
    run p ψ = ψ ∘ move := by
  classical
  have expand (φ : Ket W) : φ = ∑ x : W → Bool, φ x • basis x := by
    funext j
    simp [basis,Finset.sum_apply,mul_ite]
  conv_lhs => rw [← linearRun_apply,expand ψ,map_sum]
  conv_rhs => rw [expand (ψ ∘ move)]
  simp only [map_smul,linearRun_apply,action]
  exact Fintype.sum_equiv inv.toPerm _ _ (fun x => by
    change ψ x • basis (move x) = ψ (move (move x)) • basis (move x)
    rw [inv x])

/-- The placed readout sees the whole ambient ket. Every system other
than the four flag targets is preserved. -/
theorem numbered_exact (s : ℕ) (ψ : Ket (MemberWires s)) :
    run (numbered s) (relabel (layout 3 s) ψ) =
      relabel (layout 3 s) (ψ ∘ readoutMove) := by
  have combine : numbered s = (grouped.map (Layer.rename (rawPort s))).map
      (Layer.rename (layout 3 s).toEmbedding) := by
    simp only [numbered,core,rawPort,Manuscript.Pair.map_rename_rename]
    congr 2
  rw [combine,rename_run]
  apply congrArg (relabel (layout 3 s))
  refine of_basis _ readoutMove (readoutMove_twice s) (fun x => ?_) ψ
  apply placed_basis
  · rw [grouped_basis,coreMove_place]
  · intro j h
    exact (movesOnlyPorts s x j h).symm

private def bin := Query.arithAt
private def fixed (q : Query) : Query := .reindex q (smallQuery 0)
private def fullSize (scratch : Query) : Query :=
  bin .add (smallQuery 15) (bin .mul (smallQuery 4) (bin .add (smallQuery 15) (fixed scratch)))
private def routePort (scratch j : Query) : Query :=
  chooseQuery (lessQuery j (smallQuery 12))
    (bin .add (bin .add (smallQuery 15)
      (bin .mul (bin .div j (smallQuery 3)) (bin .add (smallQuery 15) (fixed scratch))))
      (bin .mod j (smallQuery 3))) (smallQuery 0)

private theorem fixed_eval (q : Query) (t : Input) (i : ℕ) :
    (fixed q).eval t i = q.eval t 0 := by simp [fixed,Query.eval,smallQuery_eval]

private theorem fullSize_eval (scratch : Query) (t : Input) (i : ℕ) :
    (fullSize scratch).eval t i = width (scratch.eval t 0) := by
  simp [fullSize,bin,Query.eval,Arith.eval,fixed_eval,smallQuery_eval,width_eq]

private theorem routePort_eval (scratch j : Query) (t : Input) (i : ℕ) :
    (routePort scratch j).eval t i = slotAddress (scratch.eval t 0) (j.eval t i) := by
  rw [routePort,chooseQuery_eval _ _ _ _ _
    (by rw [lessQuery_eval]; exact Bool.toNat_le _),lessQuery_eval,smallQuery_eval]
  simp only [slotAddress,bin,Query.eval,Arith.eval,fixed_eval,smallQuery_eval]
  split <;> simp_all

/-- Literal local gates have fixed size. This emitter computes each
physical probe/target address from the source work padding. -/
@[no_expose] def emit (scratch : Query) : Transducer :=
  routeCircuit (literalTape (encode core).bits) (fullSize scratch) (routePort scratch)

theorem emit_read (scratch : Query) (t : Input) :
    let s := scratch.eval t 0
    read ((emit scratch).output t).toList = some ⟨width s,numbered s⟩ := by
  let s := scratch.eval t 0
  refine routeCircuit_read _ _ _ t (encode core) (width s) (slotAddress s) core
    ((port s).trans (layout 3 s).toEmbedding) (literalTape_output _ _) (fullSize_eval scratch t)
    (fun q i => routePort_eval scratch q t i) ?_ (slotAddress_exact s) (decode_encode core)
  intro j _
  by_cases h : j < 12
  · exact (slotAddress_exact s ⟨j,h⟩).trans_le (layout 3 s (port s ⟨j,h⟩)).isLt.le
  · simp [slotAddress,h]

theorem emit_workspace (scratch : Query) :
    ∃ C, ∀ n, (emit scratch).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emit scratch).workspaceBits_le⟩

/-- The nonuniform all-zero route compresses the ordinary AND tree.
At the first positive radix exponent the direct gate sequence uses
only the twelve existing probe/flag wires and leaves all resource and
work wires idle. -/
theorem emitRadixOne_exact (radix scratch : Query) (t : Input) (shape : radix.eval t 0 = 1) :
    let s := scratch.eval t 0
    ShorCountPrepRadix.work (radix.eval t 0) = 3 ∧
      read ((emit scratch).output t).toList = some ⟨width s,numbered s⟩ ∧
      depth (numbered s) = 18 ∧ width s = 75+4*s ∧
      ∀ ψ : Ket (MemberWires s), run (numbered s) (relabel (layout 3 s) ψ) =
        relabel (layout 3 s) (ψ ∘ readoutMove) := by
  refine ⟨by rw [shape]; rfl,emit_read scratch t,numbered_depth _,?_,numbered_exact _⟩
  rw [width_eq]
  omega

end DepthReduction.Uniform.ShorRadixTwoProbeReadout

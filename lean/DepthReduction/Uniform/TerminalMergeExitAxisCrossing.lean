module

public import DepthReduction.Uniform.TerminalMergeCollectedExitSupport
public import DepthReduction.LayeredToffoli

/-! # Exact crossing identities at adjacent extraction ports -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge ExtractionClifford Manuscript.Pair Paper.Composition
open TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

noncomputable section

variable {W : Type} [DecidableEq W]

/-- A single extraction correction with the selected resource as control. -/
def exitAxisClock (port data : W) (ne : port ≠ data) (isX : Bool) : Program W :=
  if isX then serial [.cnot port data ne] else czLayers port data ne

/-- This is exactly the placed gate list of one selected axis, also when the
ambient register contains the other rounds' old and fresh wires. -/
theorem exitAxisClock_placement {A R : Type} [DecidableEq A] [DecidableEq R]
    (e : A ⊕ R ↪ W) (a : Axis A R) :
    (serial a.gates).map (Layer.rename e) =
      exitAxisClock (e (.inr a.port)) (e (.inl a.data)) (e.injective.ne (by simp)) a.x := by
  cases a with | mk data port x => cases x <;> rfl

theorem exitAxisClock_coeff (port data : W) (ne : port ≠ data) (isX : Bool)
    (ψ : Ket W) (x : W → Bool) :
    run (exitAxisClock port data ne isX) ψ x =
      if isX then ψ (flipTargets port {data} x)
      else Slots.phase (x port && x data) * ψ x := by
  cases isX
  · exact czLayers_act port data ne ψ x
  · rfl

/-- A child Z-axis targeting the parent's selected control commutes with
either parent Pauli when the other two endpoints are distinct. -/
theorem exitAxis_childZ_commutes (s v t : W) (sv : s ≠ v) (vt : v ≠ t) (st : s ≠ t)
    (isX : Bool) (ψ : Ket W) :
    run (exitAxisClock v t vt isX) (run (exitAxisClock s v sv false) ψ) =
      run (exitAxisClock s v sv false) (run (exitAxisClock v t vt isX) ψ) := by
  funext x
  cases isX <;> simp only [exitAxisClock_coeff, Bool.false_eq_true, ite_false,ite_true]
  · ring
  · simp [flipTargets,st,vt]

/-- A child X-axis targeting the shared wire crosses a parent extraction
only with a third controlled Pauli, from the child port to the parent's data. -/
theorem exitAxis_childX_crossing (s v t : W) (sv : s ≠ v) (vt : v ≠ t) (st : s ≠ t)
    (isX : Bool) (ψ : Ket W) :
    run (exitAxisClock v t vt isX) (run (exitAxisClock s v sv true) ψ) =
      run (exitAxisClock s t st isX)
        (run (exitAxisClock s v sv true) (run (exitAxisClock v t vt isX) ψ)) := by
  funext x
  cases isX <;> simp only [exitAxisClock_coeff, Bool.false_eq_true, ite_false,ite_true]
  · simp only [flipTargets,Finset.mem_singleton,vt.symm,ite_false,ite_true]
    cases x s <;> cases x v <;> cases x t <;> simp [Slots.phase]
  · apply congrArg ψ
    funext w
    by_cases ht : w = t
    · subst w
      simp [flipTargets,st,vt,Ne.symm vt,Bool.xor_comm,Bool.xor_left_comm]
    · by_cases hv : w = v
      · subst w
        simp [flipTargets,st,vt]
      · simp [flipTargets,ht,hv]

/-- A concrete amplitude distinguishes the two uncorrected orders for
either Pauli on a three-wire crossing. -/
theorem exitAxis_childX_not_commutes (s v t : W) (sv : s ≠ v) (vt : v ≠ t) (_st : s ≠ t)
    (isX : Bool) :
    ∃ ψ : Ket W, run (exitAxisClock v t vt isX) (run (exitAxisClock s v sv true) ψ) ≠
      run (exitAxisClock s v sv true) (run (exitAxisClock v t vt isX) ψ) := by
  cases isX
  · refine ⟨fun _ => 1,fun eq => ?_⟩
    have same := congrFun eq (fun _ => true)
    simp [exitAxisClock_coeff,flipTargets,Slots.phase,vt.symm] at same
    norm_num at same
  · refine ⟨fun y => if y t then 1 else 0,fun eq => ?_⟩
    have same := congrFun eq (fun _ => true)
    simp [exitAxisClock_coeff,flipTargets,vt.symm] at same

/-- Moving a swap through a parent axis requires replacing its shared port
by the other swap endpoint. The correction carries no scalar. -/
theorem exitAxis_swap_retarget (s v t : W) (sv : s ≠ v) (vt : v ≠ t) (st : s ≠ t)
    (isX : Bool) (ψ : Ket W) :
    run (exitAxisClock v t vt isX) (run (swapProg s v sv) ψ) =
      run (swapProg s v sv) (run (exitAxisClock s t st isX) ψ) := by
  funext x
  rw [run_swapProg]
  cases isX <;> simp only [exitAxisClock_coeff, Bool.false_eq_true, ite_false,ite_true,run_swapProg]
  · simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne st.symm vt.symm]
  · apply congrArg ψ
    funext w
    by_cases hw : w = t
    · subst w
      simp [Function.comp_apply,flipTargets,Equiv.swap_apply_of_ne_of_ne st.symm vt.symm]
    · have hsw : Equiv.swap s v w ≠ t := fun eq => hw
        ((Equiv.swap s v).injective (eq.trans (Equiv.swap_apply_of_ne_of_ne st.symm vt.symm).symm))
      simp [Function.comp_apply,flipTargets,hw,hsw]


private theorem register_has_owner (c : ActiveChain) (hd : IsHD c) (ro : NoReadOnly c)
    (a : c.Register) : ∃ o, outOwner c a = some o := by
  obtain ⟨i,hi⟩ := exists_uses a.property
  obtain ⟨t,ht,mem⟩ := (uses_iff i a.val).mp hi
  by_cases even : i%2 = 0
  · have eq : i = 2*(i/2) := by omega
    rw [eq] at ht
    exact outOwner_exists hd (inPair_of_bank0 hd ro ht mem)
  · have eq : i = 2*(i/2)+1 := by omega
    rw [eq] at ht
    exact outOwner_exists hd (inPair_of_bank1 hd ro ht mem)

/-- An actual selected X-axis targets every old active datum, including a
datum inherited from a cut/read parent receiver. -/
theorem selectedExit_every_datum_X (s : RoundState) (hd : IsHD s.chain)
    (ro : NoReadOnly s.chain) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (a : s.chain.Register) :
    ∃ u ∈ (selectedReceiverGadget s h).axes, u.data = .inl a ∧ u.x = true := by
  obtain ⟨⟨j,y⟩,own⟩ := register_has_owner s.chain hd ro a
  have found : ∃ u ∈ axesOf s.spectators.Wire a j y, u.data = .inl a ∧ u.x = true := by
    unfold axesOf
    split <;> exact ⟨_,List.mem_cons_self,rfl,rfl⟩
  obtain ⟨u,mem,dat,x⟩ := found
  have hu : u ∈ mergeAxes s.chain s.spectators.Wire := by
    exact List.mem_flatMap.mpr ⟨a,by simp,by simpa only [own,Option.elim_some] using mem⟩
  exact ⟨selectPort _ u,List.mem_map_of_mem hu,dat,x⟩

private theorem nextOld_of_cutRead (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (copies : Elim.roCopies (factorChildChain rows) ≃ Fin (Fintype.card (Elim.roCopies (factorChildChain rows))))
    {r : Res s.chain} {b : ℕ} (cut : mergeCut s.chain b (.inr r) = true)
    (read : Sum.inr r ∈ (mergeChain s.chain).wires) :
    ∃ w : (Elim.elimChain (factorChildChain rows)).Register,
      successorOldOrigins s h rows order old inj copies (.inl w) = .inr (.inl r) := by
  let a := factorMiddleRegister h rows order ⟨.inr r,read⟩
  have active : ¬ Elim.ReadOnly (factorChildChain rows) a.val := by
    intro ro
    have e := ro b
    change mergeCut s.chain b (receiverRelabel h (.inr r)) = false at e
    rw [receiverRelabel_cut,cut] at e
    contradiction
  let live := Elim.inl_mem_wires a active
  refine ⟨⟨.inl a,live⟩,?_⟩
  apply (successorOriginChart s h rows order old inj copies).injective
  apply Fin.ext
  rw [successorOldOrigins_chart,factorSuccessor_active_old,factorMiddleLayout_active]
  change (extractionAmbient s h rows order old inj (wl ((receiverRelabel h).symm (receiverRelabel h (.inr r))))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

variable {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
variable (k : ℕ)
local notation "ops" => ordinaryPreparationSet p ord k
local notation "ambient" => OrdinaryEntryAmbient p ord k
local notation "frame" => fun i : Fin k => collectedRoundFrame ops n i (ordinaryCollectedRoundOrigins p ord k i)

/-- Conversely to the overlap localization, every cut/read resource really
becomes an old logical coordinate on the next ordinary frame. -/
theorem ordinaryExit_cutRead_nextDatum (i : ℕ) (hk : i+1 < k)
    (r : (ordinaryRoundOriginOperand p ord i).resource) {b : ℕ}
    (cut : mergeCut (ordinaryRoundOriginOperand p ord i).state.chain b (.inr r) = true)
    (read : Sum.inr r ∈ (mergeChain (ordinaryRoundOriginOperand p ord i).state.chain).wires) :
    ∃ x : (ordinaryRoundOriginOperand p ord (i+1)).state.chain.Register,
      frame ⟨i+1,hk⟩ (.inl (.inl x)) = frame ⟨i,by omega⟩ (.inr r) := by
  let a := ordinaryRoundOriginOperand p ord i
  let step := ordinaryRoundOriginStep p ord i
  let h := step.permutation
  let rows := factorExpandedBanks h
  let order := factorExpandedBanks_perm h
  let old := fun w : a.state.chain.Register => a.name w.val
  let inj : Function.Injective old := a.injectiveName.comp Subtype.val_injective
  let copies := eliminationPostCopyNumbering (factorChildChain rows) (factorPositionCode old)
    (factorPositionCode_injective old inj)
  obtain ⟨z,raw⟩ := nextOld_of_cutRead a.state h rows order old inj copies cut read
  let e := Equiv.cast (congrArg ActiveChain.Register step.sameChain)
  let cp := copies.trans (finCongr (ordinaryOriginCopies_eq p ord i).symm)
  refine ⟨e.symm z,?_⟩
  have origin : ordinarySuccessorOriginEmbedding p ord i (.inl (e.symm z)) = .inr (.inl r) := by
    change ((Function.Embedding.refl _).sumMap ((Function.Embedding.refl _).sumMap cp.toEmbedding))
      (successorOldOrigins a.state h rows order old inj copies (.inl (e (e.symm z)))) = _
    rw [Equiv.apply_symm_apply,raw]
    rfl
  change collectedPreviousChart ops n ⟨i+1,hk⟩
    (((Function.Embedding.refl _).sumMap ((Function.Embedding.refl _).sumMap
      (roundOriginExtraPrefix (ordinarySeedExtra p) (ordinaryOriginCopies p) (by omega))))
      (ordinaryRoundOriginPrefix p ord k (i+1) hk (.inl (e.symm z)))) = _
  rw [ordinaryRoundOriginPrefix_succ_apply,origin]
  rfl


abbrev OrdinaryExitAxis (i : ℕ) :=
  let s := (ordinaryRoundOriginOperand p ord i).state
  Axis (s.chain.Register ⊕ s.spectators.Wire) (Res s.chain)

def placedExitAxis (i : Fin k) (u : OrdinaryExitAxis p ord i.val) : Program ambient :=
  (serial u.gates).map (Layer.rename (A := Wl (ops i).state.chain (ops i).state.spectators.Wire) (frame i))

theorem child_port_ne_parent_data (i : ℕ) (hk : i+1 < k)
    (r : (ordinaryRoundOriginOperand p ord (i+1)).resource) (x : (ordinaryRoundOriginOperand p ord i).state.old.Wire) :
    frame ⟨i+1,hk⟩ (.inr r) ≠ frame ⟨i,by omega⟩ (.inl x) := by
  intro eq
  have dat := collectedExit_old_owner p ord k ⟨i,by omega⟩ x
  have fresh := (congrArg (ordinaryEntryRound p ord k) eq).trans dat
  change ordinaryEntryRound p ord k (ordinaryEntryResource p ord k ⟨i+1,hk⟩ r) = i at fresh
  classical
  simp only [ordinaryEntryRound,ordinaryEntryResource,Equiv.symm_apply_apply] at fresh
  split at fresh <;> omega

/-- A cut/read physical port of an actual selected parent axis forces a
noncommuting X correction among the successor's actual selected axes. -/
theorem ordinarySelectedAxis_cutRead_crossing (i : ℕ) (hk : i+1 < k)
    (u : OrdinaryExitAxis p ord i) :
    let a := ordinaryRoundOriginOperand p ord i
    let child := ordinaryRoundOriginOperand p ord (i+1)
    let axes := (selectedReceiverGadget child.state (ordinaryRoundOriginStep p ord (i+1)).permutation).axes
    u ∈ (selectedReceiverGadget a.state (ordinaryRoundOriginStep p ord i).permutation).axes →
    (∃ b, mergeCut a.state.chain b (.inr u.port) = true) → Sum.inr u.port ∈ (mergeChain a.state.chain).wires →
    ∃ z ∈ axes, z.x = true ∧ frame ⟨i+1,hk⟩ (.inl z.data) = frame ⟨i,by omega⟩ (.inr u.port) ∧
      ∃ ψ : Ket ambient,
        run (placedExitAxis p ord k ⟨i,by omega⟩ u) (run (placedExitAxis p ord k ⟨i+1,hk⟩ z) ψ) ≠
        run (placedExitAxis p ord k ⟨i+1,hk⟩ z) (run (placedExitAxis p ord k ⟨i,by omega⟩ u) ψ) := by
  intro a child axes _ ⟨b,cut⟩ read
  obtain ⟨x,origin⟩ := ordinaryExit_cutRead_nextDatum p ord k i hk u.port cut read
  obtain ⟨z,mem,data,xflag⟩ := selectedExit_every_datum_X child.state child.hadamard child.noReadOnly
    (ordinaryRoundOriginStep p ord (i+1)).permutation x
  have shared : frame ⟨i+1,hk⟩ (.inl z.data) = frame ⟨i,by omega⟩ (.inr u.port) := by
    rw [data]; exact origin
  refine ⟨z,mem,xflag,shared,?_⟩
  let src := frame ⟨i+1,hk⟩ (.inr z.port)
  let via := frame ⟨i,by omega⟩ (.inr u.port)
  let dest := frame ⟨i,by omega⟩ (.inl u.data)
  have sv : src ≠ via := fun eq => ((frame ⟨i+1,hk⟩).injective.ne (by simp : Sum.inr z.port ≠ Sum.inl z.data)) (eq.trans shared.symm)
  have vt : via ≠ dest := (frame ⟨i,by omega⟩).injective.ne (by simp)
  have parentEq : placedExitAxis p ord k ⟨i,by omega⟩ u = exitAxisClock via dest vt u.x :=
    exitAxisClock_placement (A := (ops ⟨i,by omega⟩).state.chain.Register ⊕ (ops ⟨i,by omega⟩).state.spectators.Wire) (R := Res (ops ⟨i,by omega⟩).state.chain) (frame ⟨i,by omega⟩) u
  have childEq : placedExitAxis p ord k ⟨i+1,hk⟩ z = exitAxisClock src via sv true := by
    refine (exitAxisClock_placement (A := child.state.chain.Register ⊕ child.state.spectators.Wire)
      (R := Res child.state.chain) (frame ⟨i+1,hk⟩) z).trans ?_
    congr 1
  rw [parentEq,childEq]
  exact exitAxis_childX_not_commutes src via dest sv vt (child_port_ne_parent_data p ord k i hk z.port u.data) u.x


/-- On the physical chart, crossing any matching child axis either leaves
the action unchanged (Z) or adds exactly the endpoint edge (X). -/
theorem ordinaryExitAxis_cross_order (i : ℕ) (hk : i+1 < k)
    (u : OrdinaryExitAxis p ord i) (z : OrdinaryExitAxis p ord (i+1))
    (shared : frame ⟨i+1,hk⟩ (.inl z.data) = frame ⟨i,by omega⟩ (.inr u.port))
    (ψ : Ket ambient) :
    let P := placedExitAxis p ord k ⟨i,by omega⟩ u
    let C := placedExitAxis p ord k ⟨i+1,hk⟩ z
    let E := exitAxisClock (frame ⟨i+1,hk⟩ (.inr z.port)) (frame ⟨i,by omega⟩ (.inl u.data))
      (child_port_ne_parent_data p ord k i hk z.port u.data) u.x
    run P (run C ψ) = (if z.x then run E (run C (run P ψ)) else run C (run P ψ)) := by
  intro P C E
  let src := frame ⟨i+1,hk⟩ (.inr z.port)
  let via := frame ⟨i,by omega⟩ (.inr u.port)
  let dest := frame ⟨i,by omega⟩ (.inl u.data)
  have sv : src ≠ via := fun eq => ((frame ⟨i+1,hk⟩).injective.ne (by simp : Sum.inr z.port ≠ Sum.inl z.data)) (eq.trans shared.symm)
  have vt : via ≠ dest := (frame ⟨i,by omega⟩).injective.ne (by simp)
  have st := child_port_ne_parent_data p ord k i hk z.port u.data
  have ep : P = exitAxisClock via dest vt u.x :=
    exitAxisClock_placement (A := (ops ⟨i,by omega⟩).state.chain.Register ⊕ (ops ⟨i,by omega⟩).state.spectators.Wire)
      (R := Res (ops ⟨i,by omega⟩).state.chain) (frame ⟨i,by omega⟩) u
  have ec : C = exitAxisClock src via sv z.x := by
    refine (exitAxisClock_placement (A := (ops ⟨i+1,hk⟩).state.chain.Register ⊕ (ops ⟨i+1,hk⟩).state.spectators.Wire)
      (R := Res (ops ⟨i+1,hk⟩).state.chain) (frame ⟨i+1,hk⟩) z).trans ?_
    congr 1
  rw [ep,ec]
  cases flag : z.x
  · exact exitAxis_childZ_commutes src via dest sv vt st u.x ψ
  · exact exitAxis_childX_crossing src via dest sv vt st u.x ψ


end
end DepthReduction.Uniform.TerminalMergeReceiver

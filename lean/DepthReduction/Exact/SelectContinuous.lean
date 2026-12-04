module

public import DepthReduction.Exact.SelectPhaseControl
public import DepthReduction.Exact.FastCollapse
public import DepthReduction.Exact.SelectTDepth

/-! # Binary-address SELECT in the native/phase alphabet -/

@[expose] public section

namespace DepthReduction.Exact.Select

open Circuit NativeBank SmallRegister GeneralizedParallel
open SmallRegister.GuardedNative (Bit)
open SmallRegister.CleanClockBatch (bundle_card)
open SmallRegister.IntervalSelect (dispatch)
open Circuit.FamilyPreparation (Bundle)
open Paper.Composition (Register)

noncomputable section

private theorem guarded_product {W : Type} (U : Ket W →ₗ[ℂ] Ket W)
    (ψ : Ket W) (b : Bool) :
    ControlledPauliBlock.controlledMap U (tensor ψ (basis (fun _ : Bit => b))) =
      tensor (if b then U ψ else ψ) (basis (fun _ : Bit => b)) := by
  funext x
  let st := basis (fun _ : Bit => b)
  have sl : Spectator.slice (tensor ψ st) (x ∘ Sum.inr) = st (x ∘ Sum.inr) • ψ := by
    funext y
    simp [Spectator.slice,tensor,Pi.smul_apply,smul_eq_mul,mul_comm]
  have eq : x ∘ Sum.inr = (fun _ : Bit => b) ↔ x (.inr 0) = b := by
    constructor
    · exact fun h => congrFun h 0
    · intro h
      funext i
      have e : i = 0 := Subsingleton.elim _ _
      rwa [e]
  change (if x (.inr 0) then U (Spectator.slice (tensor ψ st) (x ∘ Sum.inr)) (x ∘ Sum.inl)
    else tensor ψ st x) = _
  rw [sl,map_smul]
  cases hx : x (.inr 0) <;> cases b <;> simp [st,basis,eq,hx,tensor,Pi.smul_apply,smul_eq_mul]

private theorem continuous_batch {J I : Type} [Fintype I] [DecidableEq I]
    (F : J → Register) (p : (j : J) → CProgram ((I ⊕ Bit) ⊕ (F j).Wire))
    (U : J → Ket (I ⊕ Bit) → Ket (I ⊕ Bit))
    (ok : ∀ j, NativePhase (p j)) (act : ∀ j ψ, crun (p j) (cleanInput ψ) = cleanInput (U j ψ))
    (is : List J) :
    let A := fun _ : J => I ⊕ Bit
    let R := fun j => (F j).Wire
    ∃ q : CProgram (Bundle A is ⊕ Bundle R is), NativePhase q ∧
      cdepth q = (is.map fun j => cdepth (p j)).foldr max 0 ∧
      ∀ ψ : J → Ket (I ⊕ Bit),
        crun q (cleanInput (FamilyPreparation.product A ψ is)) =
          cleanInput (FamilyPreparation.product A (fun j => U j (ψ j)) is) := by
  induction is with
  | nil => exact ⟨[],nativePhase_ofNative [],rfl,fun _ => rfl⟩
  | cons j is ih =>
    obtain ⟨q,qo,qd,qa⟩ := ih
    let E := parallelLayout (I ⊕ Bit) (Bundle (fun _ : J => I ⊕ Bit) is)
      (F j).Wire (Bundle (fun i => (F i).Wire) is)
    let r := cplace E.toEmbedding (cparallel (p j) q)
    have ro := cparallel_supported (p j) q (ok j) qo
    refine ⟨r,nativePhase_place _ ro,?_,fun ψ => ?_⟩
    · change cdepth r = max (cdepth (p j)) _
      rw [show r = _ from rfl,cplace_depth,cparallel_depth,qd]
    · change crun r (cleanInput (tensor (ψ j) (FamilyPreparation.product _ ψ is))) =
        cleanInput (tensor (U j (ψ j)) (FamilyPreparation.product _ (fun i => U i (ψ i)) is))
      rw [← parallelLayout_clean_tensor,show r = _ from rfl,crun_place_equiv _ _ ro,
        cparallel_tensor _ _ (ok j) qo,act,qa,parallelLayout_clean_tensor]

private def continuousBatchLayout (J I R : Type) [Fintype J] [DecidableEq J] :
    (Bundle (fun _ : J => I ⊕ Bit) Finset.univ.toList ⊕ R) ⊕ I ≃ DemuxWires J I ⊕ R :=
  (branchWorkLayout _ _ I).trans (Equiv.sumCongr (batchDemuxLayout J I) (Equiv.refl R))

theorem continuous_slots_routed :
    ∃ C K : ℕ, ∀ {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
      (p : J → CProgram I) (d : ℕ), (∀ j, NativePhase (p j)) → (∀ j, cdepth (p j) ≤ d) →
      ∃ (R : Register) (q : CProgram (DemuxWires J I ⊕ R.Wire)),
        NativePhase q ∧ cdepth q ≤ K*d ∧
        Fintype.card R.Wire ≤ Fintype.card J*(d*Fintype.card I*(Fintype.card I*C+2)) ∧
        ∀ j ψ, crun q (cleanInput (routedSlotKet j ψ)) =
          cleanInput (routedSlotKet j (crun (p j) ψ)) := by
  classical
  obtain ⟨C,K,build⟩ := controlled_nativePhase_program
  refine ⟨C,K,fun {J I} _ _ _ _ p d ok hd => ?_⟩
  choose R q h using fun j => build (p j) (ok j)
  let W := fun _ : J => I ⊕ Bit
  let is := (Finset.univ : Finset J).toList
  let V := Bundle W is
  let U (j : J) := ControlledPauliBlock.controlledMap (crunLinear (p j))
  obtain ⟨r,ro,rd,ra⟩ := continuous_batch R q (fun j => U j) (fun j => (h j).1)
    (fun j => (h j).2.2.2) is
  let A : Register := ⟨Bundle (fun j => (R j).Wire) is,inferInstance,inferInstance⟩
  let e := continuousBatchLayout J I A.Wire
  let v := cplace e.toEmbedding (cplace Function.Embedding.inl r)
  refine ⟨A,v,nativePhase_place _ (nativePhase_place _ ro),?_,?_,fun j ψ => ?_⟩
  · rw [show v = _ from rfl,cplace_depth,cplace_depth,rd,Nat.mul_comm K d]
    have cap : ∀ js : List J, (js.map fun j => cdepth (q j)).foldr max 0 ≤ d*K := by
      intro js
      induction js with
      | nil => exact Nat.zero_le _
      | cons j js ih => exact max_le ((h j).2.1.trans (Nat.mul_le_mul_right _ (hd j))) ih
    exact cap is
  · change Fintype.card (Bundle (fun j => (R j).Wire) is) ≤ _
    rw [bundle_card,Finset.sum_map_toList]
    exact (Finset.sum_le_sum (fun j _ => (h j).2.2.1.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hd j))))).trans_eq (by simp [Nat.mul_comm])
  · let f (ψ : Ket I) := FamilyPreparation.product W (singleSlot j ψ) is
    have pack (χ : Ket V) : relabel e (cleanInput (A := I) (cleanInput (A := A.Wire) χ)) =
        cleanInput (tensor (A := V) χ (basis (fun _ : I => false)) |> relabel (batchDemuxLayout J I)) := by
      funext x
      simp only [e,continuousBatchLayout,relabel,cleanInput,tensor,Function.comp_def,branchWorkLayout,
        Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,Equiv.refl_apply,
        Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr]
      have zero : (fun i : I => x (.inl ((batchDemuxLayout J I) (.inr i)))) = (fun _ => false) ↔
          ∀ i : I, x (.inl ((batchDemuxLayout J I) (.inr i))) = false := funext_iff
      simp only [basis,zero]
      split_ifs <;> simp <;> rfl
    have prep (χ : Ket I) : relabel e (cleanInput (A := I) (cleanInput (A := A.Wire) (f χ))) =
        cleanInput (routedSlotKet j χ) := pack (f χ)
    rw [← prep ψ,show v = _ from rfl,crun_place_equiv _ _ (nativePhase_place _ ro),
      crun_idle_clean _ ro,ra]
    have each (i : J) : U i (singleSlot j ψ i) = singleSlot j (crun (p j) ψ) i := by
      unfold U singleSlot
      rw [guarded_product]
      by_cases h : i = j <;> simp [h,crunLinear_apply]
    simp only [each]
    exact prep (crun (p j) ψ)

private theorem clean_sum {J W A : Type} [Fintype J] [Fintype A] (ψ : J → Ket W) :
    cleanInput (A := A) (∑ j, ψ j) = ∑ j, cleanInput (A := A) (ψ j) := by
  funext x
  by_cases h : ∀ i : A, x (.inr i) = false <;> simp [cleanInput,h]

/-- Assemble phase-exact continuous branch dispatch with the checked
native demultiplexer and its inverse. -/
theorem nativePhase_select_one_hot :
    ∃ C K B : ℕ, ∀ {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
      (p : J → CProgram I) (d : ℕ), (∀ j, NativePhase (p j)) → (∀ j, cdepth (p j) ≤ d) →
      ∃ (R : Register) (q : CProgram (DemuxWires J I ⊕ R.Wire)),
        NativePhase q ∧ cdepth q ≤ K*d+10*(70*Manuscript.depthBound+246) ∧
        Fintype.card R.Wire ≤ 2*(B*(Fintype.card J*Fintype.card I)) +
          Fintype.card J*(d*Fintype.card I*(Fintype.card I*C+2)) ∧
        ∀ ψ : J → Ket I, crun q (cleanInput (demuxSector demuxInput ψ)) =
          cleanInput (demuxSector demuxInput (fun j => crun (p j) (ψ j))) := by
  obtain ⟨B,H⟩ := coherent_demux_sector
  obtain ⟨C,K,M⟩ := continuous_slots_routed
  refine ⟨C,K,B,fun {J I} _ _ _ _ p d ok hd => ?_⟩
  obtain ⟨A,u,du,wu,hu⟩ := H (J := J) (I := I)
  obtain ⟨S,v,vo,dv,wv,hv⟩ := M p d ok hd
  let f := ofNative u
  let g := ofNative (Inverse.compact u)
  let q := cserial (cserial f v) g
  let R := (A.sum S).sum A
  have sector (ψ : J → Ket I) : demuxSector demuxOutput ψ = ∑ j, routedSlotKet j (ψ j) := by
    simp only [demuxSector,routedSlotKet_expansion]
  have mid (ψ : J → Ket I) : crun v (cleanInput (demuxSector demuxOutput ψ)) =
      cleanInput (demuxSector demuxOutput (fun j => crun (p j) (ψ j))) := by
    simp only [sector,clean_sum]
    rw [← crunLinear_apply,map_sum]
    simp only [crunLinear_apply,hv]
  have fo : NativePhase f := nativePhase_ofNative u
  have go : NativePhase g := nativePhase_ofNative _
  refine ⟨R,q,cserial_supported _ _ (cserial_supported _ _ fo vo) go,?_,?_,fun ψ => ?_⟩
  · unfold q f g
    rw [cserial_depth,cserial_depth,cdepth_ofNative,cdepth_ofNative]
    have undo := Inverse.compact_depth_le u
    omega
  · change Fintype.card ((A.Wire ⊕ S.Wire) ⊕ A.Wire) ≤ _
    rw [Fintype.card_sum,Fintype.card_sum]
    omega
  · have pre : crun f (cleanInput (demuxSector demuxInput ψ)) = cleanInput (demuxSector demuxOutput ψ) :=
      (crun_ofNative ..).trans (hu ψ).1
    have post : crun g (cleanInput (demuxSector demuxOutput (fun j => crun (p j) (ψ j)))) = _ :=
      (crun_ofNative ..).trans (hu (fun j => crun (p j) (ψ j))).2
    exact cserial_exact_at _ _ (cserial_supported _ _ fo vo) go _ _ _
      (cserial_exact_at _ _ fo vo _ _ _ pre (mid ψ)) post


theorem nativePhase_select_binary_slots :
    ∃ C K B A X E : ℕ, ∀ {I : Type} [Fintype I] [DecidableEq I]
      (m M : ℕ) (p : Fin M → CProgram I) (d : ℕ),
      (∀ j, NativePhase (p j)) → (∀ j, cdepth (p j) ≤ d) →
      ∃ (R : Register) (q : CProgram (AddressedSlots m M I ⊕ R.Wire)),
        NativePhase q ∧
        cdepth q ≤ K*d+10*(70*Manuscript.depthBound+246)+2*(2*CatalyticQFT.manySumDepth+70*Manuscript.depthBound+246) ∧
        Fintype.card R.Wire ≤ 2*(B*(M*Fintype.card I)) +
          M*(d*Fintype.card I*(Fintype.card I*C+2)) +
          2*(2*m+2*m*A+(M*(2*(m+1)))*(X*(m+6)^E)) ∧
        ∀ j : Fin M, j.val < 2^m → ∀ ψ : Ket I,
          crun q (cleanInput (binarySlotKet j ψ)) = cleanInput (binarySlotKet j (crun (p j) ψ)) := by
  obtain ⟨C,K,B,H⟩ := nativePhase_select_one_hot
  obtain ⟨A,X,E,flags⟩ := address_flags_on_slots
  refine ⟨C,K,B,A,X,E,fun {I} _ _ m M p d po dp => ?_⟩
  obtain ⟨T,u,uo,du,wu,hu⟩ := H p d po dp
  obtain ⟨R,f,df,wf,hf⟩ := flags (I := I) m M
  let W := DemuxWires (Fin M) I
  let e := (Equiv.sumAssoc (Fin m) W T.Wire).symm
  let base := cparallel ([] : CProgram (Fin m)) u
  let bo := cparallel_supported ([] : CProgram (Fin m)) u (nativePhase_ofNative []) uo
  let v := cplace e.toEmbedding base
  let vo := nativePhase_place e.toEmbedding bo
  let g := ofNative f
  let go := nativePhase_ofNative f
  let q := cserial (cserial g v) g
  let Out := (R.sum T).sum R
  have dv : cdepth v = cdepth u := by
    rw [show v = _ from rfl,cplace_depth,show base = _ from rfl,cparallel_depth]
    exact max_eq_right (Nat.zero_le _)
  have middle (j : Fin M) (ψ : Ket I) : crun v (cleanInput (addressedOneHot j ψ)) =
      cleanInput (addressedOneHot j (crun (p j) ψ)) := by
    let addr := basis (IntervalFlags.addressWord m j.val)
    have place (χ : Ket W) : relabel e (tensor addr (cleanInput χ)) = cleanInput (tensor addr χ) := by
      funext y
      by_cases h : ∀ i : T.Wire, y (.inr i) = false <;>
        simp [e,relabel,tensor,cleanInput,h,Function.comp_def]
    have runOne (χ : Ket I) : (fun k : Fin M => crun (p k) (if k = j then χ else 0)) =
        fun k : Fin M => if k = j then crun (p j) χ else 0 := by
      funext k
      by_cases hk : k = j
      · subst k
        simp
      · simp [hk,← crunLinear_apply]
    change crun v (cleanInput (tensor addr (demuxSector demuxInput (fun k => if k = j then ψ else 0)))) = _
    rw [← place,show v = _ from rfl,crun_place_equiv _ _ bo]
    have ht := cparallel_tensor ([] : CProgram (Fin m)) u (nativePhase_ofNative []) uo
      addr (cleanInput (demuxSector demuxInput (fun k => if k = j then ψ else 0)))
    rw [ht,hu,runOne]
    exact place _
  refine ⟨Out,q,cserial_supported _ _ (cserial_supported _ _ go vo) go,?_,?_,fun j bound ψ => ?_⟩
  · unfold q
    rw [cserial_depth,cserial_depth,dv,show cdepth g = depth f from cdepth_ofNative _]
    omega
  · change Fintype.card ((R.Wire ⊕ T.Wire) ⊕ R.Wire) ≤ _
    rw [Fintype.card_sum,Fintype.card_sum]
    rw [Fintype.card_fin] at wu
    omega
  · have prep (χ : Ket I) : crun g (cleanInput (binarySlotKet j χ)) = cleanInput (addressedOneHot j χ) := by
      rw [show g = _ from rfl,crun_ofNative,hf,decode_binary_slot_ket j bound χ]
    have clear (χ : Ket I) : crun g (cleanInput (addressedOneHot j χ)) = cleanInput (binarySlotKet j χ) := by
      rw [show g = _ from rfl,crun_ofNative,hf,← decode_binary_slot_ket j bound χ]
      congr 1
      funext x
      exact congrArg (binarySlotKet j χ) (decodeSlotAddress_twice x)
    exact cserial_exact_at _ _ (cserial_supported _ _ go vo) go _ _ _
      (cserial_exact_at _ _ go vo _ _ _ (prep ψ) (middle j ψ)) (clear (crun (p j) ψ))

/-- Hide the binary decoder and every inactive branch wire in private
work. The phase-one statement holds on arbitrary joint kets. -/
theorem nativePhase_select_clean :
    ∃ (K D C B A X E : ℕ), ∀ {I : Type} [Fintype I] [DecidableEq I]
      (m : ℕ) (p : Fin (2^m) → CProgram I) (d : ℕ),
      (∀ j, NativePhase (p j)) → (∀ j, cdepth (p j) ≤ d) →
      ∃ (R : Register) (q : CProgram ((I ⊕ Fin m) ⊕ R.Wire)),
        NativePhase q ∧ cdepth q ≤ K*d+D ∧ Fintype.card R.Wire ≤
          2^m+(2^m)*Fintype.card I + 2*(B*((2^m)*Fintype.card I)) +
          (2^m)*(d*Fintype.card I*(Fintype.card I*C+2)) +
          2*(2*m+2*m*A+((2^m)*(2*(m+1)))*(X*(m+6)^E)) ∧
        ∀ ψ, crun q (cleanInput ψ) = cleanInput
          (dispatch (fun a => crunLinear (p (IntervalFlags.addressEquiv m a))) ψ) := by
  obtain ⟨C,K,B,A,X,E,H⟩ := nativePhase_select_binary_slots
  refine ⟨K,10*(70*Manuscript.depthBound+246)+2*(2*CatalyticQFT.manySumDepth+70*Manuscript.depthBound+246),
    C,B,A,X,E,fun {I} _ _ m p d po hd => ?_⟩
  let M := 2^m
  obtain ⟨R,r,ro,dr,wr,hr⟩ := H m M p d po hd
  let e := selectLayout m M I R.Wire
  let Q : Register := ⟨(Fin M ⊕ (Fin M × I)) ⊕ R.Wire,inferInstance,inferInstance⟩
  let q := cplace e.toEmbedding r
  refine ⟨Q,q,nativePhase_place _ ro,?_,?_,fun ψ => ?_⟩
  · rw [show q = _ from rfl,cplace_depth]
    exact dr.trans_eq (by ring)
  · change Fintype.card ((Fin M ⊕ Fin M × I) ⊕ R.Wire) ≤ _
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    exact Nat.add_le_add_left wr _ |>.trans_eq (by dsimp only [M]; ring)
  let U (a : Fin m → Bool) := crunLinear (p (IntervalFlags.addressEquiv m a))
  have per (a : Fin m → Bool) (ξ : Ket I) :
      crun q (cleanInput (tensor ξ (basis a))) = cleanInput (tensor (U a ξ) (basis a)) := by
    let j := IntervalFlags.addressEquiv m a
    have value : IntervalFlags.addressWord m j.val = a := IntervalFlags.addressWord_value m a
    rw [show U a ξ = crun (p j) ξ from crunLinear_apply _ _]
    rw [← value,← selectLayout_input (R := R.Wire)]
    rw [show q = _ from rfl,crun_place_equiv _ _ ro,hr j j.isLt ξ,selectLayout_input]
  let parts (a : Fin m → Bool) := tensor (Spectator.slice ψ a) (basis a)
  have exp : ψ = ∑ a : Fin m → Bool, parts a := by
    funext x
    simp [parts,tensor,Spectator.slice,basis]
  change crun q (cleanInput ψ) = cleanInput (dispatch U ψ)
  have dispatchSum : dispatch U ψ = ∑ a : Fin m → Bool, dispatch U (parts a) := by
    funext x
    unfold dispatch
    have sl : Spectator.slice ψ (x ∘ Sum.inr) = ∑ a : Fin m → Bool, Spectator.slice (parts a) (x ∘ Sum.inr) := by
      conv_lhs => rw [exp]
      funext y
      simp [Spectator.slice,Finset.sum_apply]
    rw [sl,map_sum]
    simp only [Finset.sum_apply]
  rw [dispatchSum,clean_sum,exp,clean_sum,← crunLinear_apply,map_sum]
  simp only [crunLinear_apply,parts,per,dispatch_tensor_basis]


open AbsoluteCollapse in
/-- Compress the full continuous SELECT to 736 clocks with a single
common phase, after selecting each original branch phase-exactly. -/
theorem exact_select_nativePhase_736 (d : ℕ) :
    ∃ C E : ℕ, ∀ {I : Type} [Fintype I] [DecidableEq I]
      (m : ℕ) (p : Fin (2^m) → CProgram I),
      (∀ j, NativePhase (p j)) → (∀ j, cdepth (p j) ≤ d) →
      ∃ (R : Register) (q : CProgram ((I ⊕ Fin m) ⊕ R.Wire)),
        NativePhase q ∧ CClean q (dispatch (fun a => crunLinear (p (IntervalFlags.addressEquiv m a)))) ∧
        cdepth q ≤ 736 ∧ MagicNormalization.nativeTDepth q ≤ 736 ∧
        Fintype.card ((I ⊕ Fin m) ⊕ R.Wire) ≤ C*(Fintype.card I+m+2^m+4)^E := by
  obtain ⟨K,D,C₀,B,A,X,F,build⟩ := nativePhase_select_clean
  obtain ⟨P,Q,fast⟩ := FastCollapse.native_phase_736 (K*d+D)
  let w (s : ℕ) := s+s+s*s+2*(B*(s*s))+s*(d*s*(s*C₀+2))+
    2*(2*s+2*s*A+s*(2*(s+1))*(X*(s+6)^F))
  have poly : PolynomialWidth w := by unfold w; crt_poly
  have fastPol : PolynomialWidth (fun s => P*(s+4)^Q) := ⟨P,Q,fun _ => le_rfl⟩
  obtain ⟨C,E,cap⟩ := fastPol.comp poly
  refine ⟨C,E,fun {I} _ _ m p po dp => ?_⟩
  obtain ⟨R,r,ro,rd,rw,ra⟩ := build m p d po dp
  let W := I ⊕ Fin m
  let n := Fintype.card I
  let M := 2^m
  let s := n+m+M
  have size : Fintype.card (W ⊕ R.Wire) ≤ w s := by
    simp only [W,Fintype.card_sum,Fintype.card_fin]
    apply (Nat.add_le_add_left rw _).trans
    unfold w
    rw [← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc]
    have nn : n ≤ s := (Nat.le_add_right n m).trans (Nat.le_add_right _ M)
    have mm : m ≤ s := (Nat.le_add_left m n).trans (Nat.le_add_right _ M)
    have MM : M ≤ s := Nat.le_add_left M _
    have total : n+m ≤ s := Nat.le_add_right _ M
    gcongr
  obtain ⟨T,q,qo,qc,qd,_,qw⟩ := fast r ro rd
  let e := Equiv.sumAssoc W R.Wire T.Wire
  let out := cplace e.toEmbedding q
  have rd' : cdepth out ≤ 736 := (cplace_depth _ _).le.trans qd
  have rc : CClean r (dispatch (fun a => crunLinear (p (IntervalFlags.addressEquiv m a)))) :=
    ⟨1,by simp,fun ψ => by simpa using ra ψ⟩
  refine ⟨R.sum T,out,nativePhase_place _ qo,nested_clean r q qo rc qc,rd',
    (MagicNormalization.nativeTDepth_le out).trans rd',?_⟩
  change Fintype.card (W ⊕ (R.Wire ⊕ T.Wire)) ≤ _
  rw [← Fintype.card_congr e]
  exact qw.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right size 4) _)).trans (cap s))

/-- A scalar phase on a private zero wire, applied by X, a phase
gate, and X. -/
def privatePhase (θ : ℝ) : CProgram Unit :=
  ofNative (serial (xGate ())) ++ [phaseClock (fun _ => θ)] ++ ofNative (serial (xGate ()))

theorem privatePhase_native (θ : ℝ) : NativePhase (privatePhase θ) := by
  unfold privatePhase
  apply nativePhase_append _ (nativePhase_ofNative _)
  apply nativePhase_append (nativePhase_ofNative _)
  intro l hl g hg
  obtain rfl := List.mem_singleton.mp hl
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hg
  trivial

theorem privatePhase_action (θ : ℝ) :
    crun (privatePhase θ) (basis (fun _ => false)) =
      Complex.exp (Complex.I*(θ : ℂ)) • basis (fun _ => false) := by
  funext x
  simp only [privatePhase,crun_append,crun_ofNative]
  rw [show run (serial (xGate ())) = fun (ψ : Ket Unit) => ψ ∘ (fun y _ => !y ()) from by
    funext ψ y
    rw [run_serial,xGate_act]
    rfl]
  simp only [Function.comp_apply,phaseClock_action]
  by_cases h : x () = false
  · have hx : x = fun _ => false := funext (fun _ => h)
    subst x
    simp [angleValue,basis,Pi.smul_apply,smul_eq_mul]
  · have hx : x = fun _ => true := funext (fun _ => Bool.eq_true_of_not_eq_false h)
    subst x
    have ne : (fun _ : Unit => true) ≠ (fun _ => false) := fun h => by cases congrFun h ()
    simp [angleValue,basis,Pi.smul_apply,smul_eq_mul,ne]

/-- Attach a scalar to a clean continuous program, keeping the work
flat and returning the new phase wire to zero as well. -/
theorem scalar_on_clean {W A : Type} [Fintype W] [Fintype A] [DecidableEq W] [DecidableEq A]
    (p : CProgram (W ⊕ A)) (po : NativePhase p) (θ : ℝ)
    (U : Ket W → Ket W) (h : ∀ ψ, crun p (cleanInput ψ) = cleanInput (U ψ)) :
    ∃ q : CProgram (W ⊕ (A ⊕ Unit)), NativePhase q ∧ cdepth q ≤ max (cdepth p) 9 ∧
      ∀ ψ, crun q (cleanInput ψ) =
        cleanInput (Complex.exp (Complex.I*(θ : ℂ)) • U ψ) := by
  let e := Equiv.sumAssoc W A Unit
  let b := privatePhase θ
  let q := cplace e.toEmbedding (cparallel p b)
  have bo := privatePhase_native θ
  have qo := cparallel_supported p b po bo
  refine ⟨q,nativePhase_place _ qo,?_,fun ψ => ?_⟩
  · rw [show q = _ from rfl,cplace_depth,cparallel_depth]
    have bd : cdepth b = 9 := rfl
    rw [bd]
  · rw [← nested_input (A := A) (B := Unit) ψ,show q = _ from rfl,
      crun_place_equiv _ _ qo,clean_tensor (A := Unit)]
    change relabel e (crun (cparallel p b) (tensor (cleanInput ψ) (basis (fun _ : Unit => false)))) = _
    rw [cparallel_tensor _ _ po bo,h,privatePhase_action]
    let z := Complex.exp (Complex.I*(θ : ℂ))
    have scalar : tensor (cleanInput (A := A) (U ψ)) (z • basis (fun _ : Unit => false)) =
        cleanInput (A := Unit) (cleanInput (A := A) (z • U ψ)) := by
      rw [clean_tensor (A := Unit),Manuscript.cleanInput_smul]
      funext x
      simp only [tensor,Pi.smul_apply,smul_eq_mul]
      ring
    rw [scalar,nested_input]

/-- Correct one known common phase in parallel with a clean program. -/
theorem remove_common_phase {W A : Type} [Fintype W] [Fintype A] [DecidableEq W] [DecidableEq A]
    (p : CProgram (W ⊕ A)) (po : NativePhase p) (U : Ket W → Ket W) (h : CClean p U) :
    ∃ q : CProgram (W ⊕ (A ⊕ Unit)), NativePhase q ∧ cdepth q ≤ max (cdepth p) 9 ∧
      ∀ ψ, crun q (cleanInput ψ) = cleanInput (U ψ) := by
  obtain ⟨z,hz,hr⟩ := h
  have act (ψ : Ket W) : crun p (cleanInput ψ) = cleanInput (z • U ψ) := by
    rw [hr,Manuscript.cleanInput_smul]
  obtain ⟨q,qo,qd,hq⟩ := scalar_on_clean p po (-Complex.arg z) _ act
  refine ⟨q,qo,qd,fun ψ => ?_⟩
  have phase : Complex.exp ((Complex.arg z : ℂ)*Complex.I) = z := by
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
  rw [hq,smul_smul,Complex.ofReal_neg,mul_neg,Complex.exp_neg,mul_comm Complex.I,phase,
    inv_mul_cancel₀ (by intro heq; simp [heq] at hz),one_smul]

/-- Generalized normalization with its phase corrected before branch
control. The fixed workspace depends on the input data width. -/
theorem generalized_branch_phase_exact :
    ∃ C E : ℕ, ∀ {I : Type} [Fintype I] [DecidableEq I]
      (p : CProgram I), Generalized p →
      let A := Fin (Fintype.card I*(C*(Fintype.card I+4)^E)) ⊕ Unit
      ∃ q : CProgram (I ⊕ A), NativePhase q ∧
        cdepth q ≤ GeneralizedParallel.generalizedDepth*cdepth p+9 ∧
        ∀ ψ, crun q (cleanInput ψ) = cleanInput (crun p ψ) := by
  obtain ⟨C,E,H⟩ := GeneralizedCollapse.compile_generalized_uniform
  refine ⟨C,E,fun {I} _ _ p ok => ?_⟩
  obtain ⟨r,ro,hr,rd⟩ := H p ok
  obtain ⟨q,qo,qd,hq⟩ := remove_common_phase r ro _ hr
  refine ⟨q,qo,qd.trans (max_le ?_ (Nat.le_add_left ..)),hq⟩
  exact rd.trans (Nat.le_add_right ..)

/-- Return the internal branch-normalizer workspace along with SELECT's
own private wires. The selected actions have their original phases. -/
theorem cselect_release_branchWork {W A R : Type} [Fintype A] [Fintype R]
    [DecidableEq W] [DecidableEq A] [DecidableEq R] {m : ℕ}
    (F : (Fin m → Bool) → Ket W →ₗ[ℂ] Ket W)
    (G : (Fin m → Bool) → Ket (W ⊕ A) →ₗ[ℂ] Ket (W ⊕ A))
    (h : ∀ a ψ, G a (cleanInput ψ) = cleanInput (F a ψ))
    (p : CProgram (((W ⊕ A) ⊕ Fin m) ⊕ R)) (po : NativePhase p) (act : CClean p (dispatch G)) :
    let e := (Equiv.sumCongr (branchWorkLayout W A (Fin m)) (Equiv.refl R)).trans
      (Equiv.sumAssoc (W ⊕ Fin m) A R)
    CClean (cplace e.toEmbedding p) (dispatch F) := by
  let Z := Fin m
  let e := (Equiv.sumCongr (branchWorkLayout W A Z) (Equiv.refl R)).trans
    (Equiv.sumAssoc (W ⊕ Z) A R)
  have pack (φ : Ket ((W ⊕ A) ⊕ Z)) :
      relabel e (cleanInput (A := R) φ) = relabel (Equiv.sumAssoc (W ⊕ Z) A R)
        (cleanInput (A := R) (relabel (branchWorkLayout W A Z) φ)) := by
    funext x
    rfl
  obtain ⟨z,hz,act⟩ := act
  refine ⟨z,hz,fun ψ => ?_⟩
  let χ := relabel (branchWorkLayout W A Z).symm (cleanInput (A := A) ψ)
  have unwrap : relabel (branchWorkLayout W A Z) χ = cleanInput (A := A) ψ := by
    funext x
    change cleanInput (A := A) ψ (x ∘ (branchWorkLayout W A Z) ∘ (branchWorkLayout W A Z).symm) = _
    apply congrArg (cleanInput (A := A) ψ)
    funext i
    exact congrArg x ((branchWorkLayout W A Z).apply_symm_apply i)
  have initial : relabel e (cleanInput (A := R) χ) = cleanInput (A := A ⊕ R) ψ := by
    rw [pack,unwrap,nested_input]
  change crun (cplace e.toEmbedding p) (cleanInput (A := A ⊕ R) ψ) = _
  rw [← initial,crun_place_equiv _ _ po,act]
  change z • relabel e (cleanInput (A := R) (dispatch G χ)) = _
  rw [pack,show relabel (branchWorkLayout W A Z) (dispatch G χ) =
    cleanInput (A := A) (dispatch F ψ) from dispatch_branchWork F G h ψ,
    nested_input]

/-- Pad the binary address with identities at unused labels. -/
def padContinuous {M : ℕ} {I : Type} [DecidableEq I] (p : Fin M → CProgram I)
    (j : Fin (2^(Nat.clog 2 M))) : CProgram I :=
  if h : j.val < M then p ⟨j.val,h⟩ else []

open AbsoluteCollapse in
/-- Generalized-gate SELECT for arbitrary positive branch count. The
uniform width constants depend on source depth alone. -/
theorem exact_select_generalized_736 (d : ℕ) :
    ∃ C E : ℕ, ∀ {I : Type} [Fintype I] [DecidableEq I]
      {M : ℕ} (p : Fin M → CProgram I), 0 < M →
      (∀ j, Generalized (p j)) → (∀ j, cdepth (p j) ≤ d) →
      let m := Nat.clog 2 M
      let U (a : Fin m → Bool) := crunLinear (padContinuous p (IntervalFlags.addressEquiv m a))
      ∃ (R : Register) (q : CProgram ((I ⊕ Fin m) ⊕ R.Wire)),
        NativePhase q ∧ CClean q (dispatch U) ∧ cdepth q ≤ 736 ∧
        MagicNormalization.nativeTDepth q ≤ 736 ∧
        Fintype.card ((I ⊕ Fin m) ⊕ R.Wire) ≤ C*(Fintype.card I+M+4)^E := by
  obtain ⟨C₀,E₀,normalize⟩ := generalized_branch_phase_exact
  let D := GeneralizedParallel.generalizedDepth*d+9
  obtain ⟨P,Q,build⟩ := exact_select_nativePhase_736 D
  let w (s : ℕ) := P*(s+s*(C₀*(s+4)^E₀)+1+3*s+4)^Q
  have poly : PolynomialWidth w := by unfold w; crt_poly
  obtain ⟨C,E,bound⟩ := poly
  refine ⟨C,E,fun {I} _ _ {M} p pos po pd => ?_⟩
  let n := Fintype.card I
  let m := Nat.clog 2 M
  let A := Fin (n*(C₀*(n+4)^E₀)) ⊕ Unit
  let B : Register := ⟨A,inferInstance,inferInstance⟩
  have arm (j : Fin (2^m)) : ∃ q : CProgram (I ⊕ A), NativePhase q ∧ cdepth q ≤ D ∧
      ∀ ψ, crun q (cleanInput ψ) = cleanInput (crun (padContinuous p j) ψ) := by
    unfold padContinuous
    split
    · obtain ⟨q,qo,qd,qa⟩ := normalize _ (po _)
      exact ⟨q,qo,qd.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (pd _)) _),qa⟩
    · exact ⟨[],nativePhase_ofNative [],Nat.zero_le _,fun _ => rfl⟩
  choose qs qo qd qa using arm
  obtain ⟨R,r,ro,rc,rd,_,rw⟩ := build m qs qo qd
  let F (a : Fin m → Bool) := crunLinear (padContinuous p (IntervalFlags.addressEquiv m a))
  let G (a : Fin m → Bool) := crunLinear (qs (IntervalFlags.addressEquiv m a))
  have act (a : Fin m → Bool) (ψ : Ket I) : G a (cleanInput ψ) = cleanInput (F a ψ) :=
    by simpa only [F,G,crunLinear_apply] using qa (IntervalFlags.addressEquiv m a) ψ
  let e := (Equiv.sumCongr (branchWorkLayout I A (Fin m)) (Equiv.refl R.Wire)).trans
    (Equiv.sumAssoc (I ⊕ Fin m) A R.Wire)
  let q := cplace e.toEmbedding r
  have dq : cdepth q ≤ 736 := (cplace_depth _ _).le.trans rd
  refine ⟨B.sum R,q,nativePhase_place _ ro,cselect_release_branchWork F G act r ro rc,dq,
    (MagicNormalization.nativeTDepth_le q).trans dq,?_⟩
  change Fintype.card ((I ⊕ Fin m) ⊕ (A ⊕ R.Wire)) ≤ _
  rw [← Fintype.card_congr e]
  refine rw.trans (?_ : _ ≤ w (n+M)) |>.trans (bound (n+M))
  have hn : n ≤ n+M := Nat.le_add_right ..
  have hm : m ≤ n+M := (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := M)).le).trans (Nat.le_add_left ..)
  have hp : 2^m ≤ 2*M := by
    by_cases h : M ≤ 1
    · rw [show m = 0 from Nat.clog_of_right_le_one h 2]
      simp only [pow_zero]
      omega
    · have mp : 0 < m := Nat.clog_pos (by decide) (by omega)
      calc
        2^m = 2^(m-1)*2 := by rw [← pow_succ, show m-1+1 = m by omega]
        _ ≤ M*2 := Nat.mul_le_mul_right _ (Nat.pow_pred_clog_lt_self 2 (by omega : 1 < M)).le
        _ = 2*M := Nat.mul_comm _ _
  simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit,A,w]
  apply Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
  have main : n+n*(C₀*(n+4)^E₀)+1 ≤ n+M+(n+M)*(C₀*(n+M+4)^E₀)+1 := by
    gcongr
  omega


open AbsoluteCollapse in
/-- Use a private scalar phase alongside the 736-clock implementation
to obtain a literally phase-one SELECT. -/
theorem exact_select_generalized_phase_one_736 (d : ℕ) :
    ∃ C E : ℕ, ∀ {I : Type} [Fintype I] [DecidableEq I]
      {M : ℕ} (p : Fin M → CProgram I), 0 < M →
      (∀ j, Generalized (p j)) → (∀ j, cdepth (p j) ≤ d) →
      let m := Nat.clog 2 M
      let U (a : Fin m → Bool) := crunLinear (padContinuous p (IntervalFlags.addressEquiv m a))
      ∃ (R : Register) (q : CProgram ((I ⊕ Fin m) ⊕ R.Wire)),
        NativePhase q ∧ cdepth q ≤ 736 ∧ MagicNormalization.nativeTDepth q ≤ 736 ∧
        Fintype.card ((I ⊕ Fin m) ⊕ R.Wire) ≤ C*(Fintype.card I+M+4)^E ∧
        ∀ ψ, crun q (cleanInput ψ) = cleanInput (dispatch U ψ) := by
  obtain ⟨P,Q,build⟩ := exact_select_generalized_736 d
  have poly : PolynomialWidth (fun s => P*(s+4)^Q+1) := by crt_poly
  obtain ⟨C,E,cap⟩ := poly
  refine ⟨C,E,fun {I} _ _ {M} p pos po pd => ?_⟩
  obtain ⟨R,r,ro,rc,rd,_,rw⟩ := build p pos po pd
  obtain ⟨q,qo,qd,qa⟩ := remove_common_phase r ro _ rc
  have dep : cdepth q ≤ 736 := qd.trans (max_le rd (by omega))
  let B : Register := ⟨Unit,inferInstance,inferInstance⟩
  refine ⟨R.sum B,q,qo,dep,(MagicNormalization.nativeTDepth_le q).trans dep,?_,qa⟩
  simp only [Register.sum,Fintype.card_sum,Fintype.card_unit,B] at rw ⊢
  rw [← Nat.add_assoc]
  exact (Nat.add_le_add_right rw 1).trans (cap _)

/-- Package the depth-capped and the separated magic presentations of
the same phase-one arbitrary-gate SELECT. -/
theorem exact_select_generalized_magic_736 (d : ℕ) :
    ∃ C E : ℕ, ∀ {I : Type} [Fintype I] [DecidableEq I]
      {M : ℕ} (p : Fin M → CProgram I), 0 < M →
      (∀ j, Generalized (p j)) → (∀ j, cdepth (p j) ≤ d) →
      let m := Nat.clog 2 M
      let U (a : Fin m → Bool) := crunLinear (padContinuous p (IntervalFlags.addressEquiv m a))
      ∃ (R : Register) (q r : CProgram ((I ⊕ Fin m) ⊕ R.Wire)),
        NativePhase q ∧ cdepth q ≤ 736 ∧
        NativePhase r ∧ MagicLevel r 736 ∧ cdepth r ≤ 1472 ∧
        Fintype.card ((I ⊕ Fin m) ⊕ R.Wire) ≤ C*(Fintype.card I+M+4)^E ∧
        (∀ ψ, crun q (cleanInput ψ) = cleanInput (dispatch U ψ)) ∧
        ∀ ψ, crun r ψ = crun q ψ := by
  obtain ⟨C,E,build⟩ := exact_select_generalized_phase_one_736 d
  refine ⟨C,E,fun p pos po pd => ?_⟩
  obtain ⟨R,q,qo,qd,_,qw,qa⟩ := build p pos po pd
  obtain ⟨r,ro,rm,rd,ra⟩ := FastCollapse.separated_magic_736 q qo qd
  exact ⟨R,q,r,qo,qd,ro,rm,rd,qw,qa,ra⟩

end
end DepthReduction.Exact.Select

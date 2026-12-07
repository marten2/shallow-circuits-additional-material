module

public import DepthReduction.Uniform.TerminalMergePrepWriteEmit

/-! # The aligned physical write interval is clean before and after the writer -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition TerminalInput

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
attribute [local instance] Merge.decRes

/-- The three original pair stages leading to the coherent write. -/
def beforePairWrite (P : PairData) : Program P.PWire :=
  P.uTelProg ++ P.uSwProg ++ P.cQ0Prog

/-- The exact fresh-state action at the input of the pair writer. -/
def beforePairWriteState (P : PairData) : Ket P.Res :=
  P.onRes P.cQ0Op (P.onRes P.uSwOp P.resState)

private theorem run_three {V : Type} [DecidableEq V] (p q r : Program V)
    (v₀ v₁ v₂ v₃ : Ket V)
    (hp : run p v₀ = v₁) (hq : run q v₁ = v₂) (hr : run r v₂ = v₃) :
    run ((p ++ q) ++ r) v₀ = v₃ := by
  rw [run_append,run_append,hp,hq,hr]

private noncomputable def pairPad {L A : Type} (φ : Ket L) : Ket (L ⊕ A) := by
  classical
  exact fun x => if ∀ a, x (.inr a) = false then φ (x ∘ Sum.inl) else 0

private theorem cleanInput_pairPad {L A : Type} [Fintype A] (φ : Ket L) :
    cleanInput (A := A) φ = pairPad (A := A) φ := by
  funext x
  by_cases zero : ∀ a : A, x (.inr a) = false <;> simp [cleanInput,pairPad,zero]

theorem beforePairWrite_exact (P : PairData) :
    @run P.PWire P.pWireDec (beforePairWrite P) (NativeBank.basis fun _ => false) =
      cleanInput (A := P.Scratch) (beforePairWriteState P) := by
  have tel := P.uTel_exact
  have sw := P.uSw_exact P.resState
  have graph := P.cQ0_exact (P.onRes P.uSwOp P.resState)
  simp only [cleanInput_pairPad] at tel sw graph ⊢
  unfold beforePairWrite beforePairWriteState
  exact @run_three P.PWire P.pWireDec _ _ _ _ _ _ _ tel sw graph

/-- The original preparation on the fresh register before the family of
coherent writes. The family placement is the one used by `pairsProg`. -/
def beforeMergeWrite (c : ActiveChain) : Program (Res c) :=
  FamilyPreparation.program (fun J : Fin (nPairs c) => (pairData c J).PWire) (pairPlace c)
    (List.finRange (nPairs c)) (List.nodup_finRange _) fun J => beforePairWrite (pairData c J)

/-- The placed final coherent write of every pair. -/
def manuscriptPairWriteFamily (c : ActiveChain) : Program (Res c) :=
  FamilyPreparation.program (fun J : Fin (nPairs c) => (pairData c J).PWire) (pairPlace c)
    (List.finRange (nPairs c)) (List.nodup_finRange _) fun J => (pairData c J).uFProg

/-- All-pair staging agrees exactly with the original lockstep
individual preparations, even if pairs have different stage depths. -/
theorem beforeMergeWrite_then_write (c : ActiveChain) :
    run (manuscriptPairWriteFamily c)
      (run (beforeMergeWrite c) (NativeBank.basis fun _ => false)) =
        run (pairsProg c) (NativeBank.basis fun _ => false) := by
  let W := fun J : Fin (nPairs c) => (pairData c J).PWire
  let js := List.finRange (nPairs c)
  let nd := List.nodup_finRange (nPairs c)
  let place := pairPlace c
  let before := fun J : Fin (nPairs c) => beforePairWrite (pairData c J)
  let last := fun J : Fin (nPairs c) => (pairData c J).uFProg
  let both := fun J : Fin (nPairs c) => (pairData c J).prepProg
  let init := fun _ : Res c => false
  change run (FamilyPreparation.program W place js nd last)
    (run (FamilyPreparation.program W place js nd before) (NativeBank.basis init)) =
      run (FamilyPreparation.program W place js nd both) (NativeBank.basis init)
  rw [FamilyPreparation.program_basis W place js nd before init, FamilyPreparation.program_exact,
    FamilyPreparation.program_basis W place js nd both init]
  have same (J : Fin (nPairs c)) :
      run (last J) (run (before J) (NativeBank.basis fun w => init (place ⟨J,w⟩))) =
        run (both J) (NativeBank.basis fun w => init (place ⟨J,w⟩)) :=
    (run_append (before J) (last J) _).symm
  have agree : (fun J : Fin (nPairs c) => run (last J) (run (before J)
      (NativeBank.basis fun w => init (place ⟨J,w⟩)))) =
        (fun J : Fin (nPairs c) => run (both J) (NativeBank.basis fun w => init (place ⟨J,w⟩))) :=
    funext same
  rw [agree]


private theorem pairProductZero {c : ActiveChain} (φ : ∀ J : Fin (nPairs c), Ket (pairData c J).Res)
    (js : List (Fin (nPairs c))) (w : FamilyPreparation.Bundle (fun J : Fin (nPairs c) => (pairData c J).PWire) js)
    (x : FamilyPreparation.Bundle (fun J : Fin (nPairs c) => (pairData c J).PWire) js → Bool)
    (off : (FamilyPreparation.index _ js w).2.isRight = true)
    (dirty : x w = true) :
    FamilyPreparation.product (fun J : Fin (nPairs c) => (pairData c J).PWire) (fun J => cleanInput (φ J)) js x = 0 := by
  induction js with
  | nil => exact nomatch w
  | cons J js ih =>
    cases w with
    | inl a =>
      cases a with
      | inl r => cases off
      | inr z =>
        change cleanInput (φ J) (x ∘ Sum.inl) * _ = 0
        have nz : ¬ ∀ a, (x ∘ Sum.inl) (.inr a) = false := by
          intro h
          have atZ := h z
          change x (.inl (.inr z)) = false at atZ
          rw [dirty] at atZ
          contradiction
        rw [cleanInput,ite_eq_right nz,zero_mul]
    | inr w =>
      change _ * FamilyPreparation.product _ (fun J => cleanInput (φ J)) js (x ∘ Sum.inr) = 0
      rw [ih w (x ∘ Sum.inr) off dirty,mul_zero]

/-- Every occupied coefficient of a parallel clean family of pair
preparations is supported only on manuscript pair-resource wires. -/
theorem mergePairFamily_support (c : ActiveChain) (p : ∀ J : Fin (nPairs c), Program (pairData c J).PWire)
    (φ : ∀ J : Fin (nPairs c), Ket (pairData c J).Res)
    (exactLocal : ∀ J, run (p J) (NativeBank.basis fun _ => false) = cleanInput (φ J))
    (x : Res c → Bool) (z : Copy c ⊕ RetT c ⊕ PassScratch c)
    (dirty : x (.inr z) = true) :
    run (FamilyPreparation.program (fun J : Fin (nPairs c) => (pairData c J).PWire) (pairPlace c)
      (List.finRange (nPairs c)) (List.nodup_finRange _) p) (NativeBank.basis fun _ => false) x = 0 := by
  let W := fun J : Fin (nPairs c) => (pairData c J).PWire
  let js := List.finRange (nPairs c)
  let nd := List.nodup_finRange (nPairs c)
  let E := FamilyPreparation.embedding W (pairPlace c) js nd
  let lay := FamilyPreparation.layout W (pairPlace c) js nd
  have action := FamilyPreparation.program_basis W (pairPlace c) js nd p (fun _ => false)
  have act := congrFun action x
  have replace (J : Fin (nPairs c)) : run (p J) (NativeBank.basis fun _ => false) = cleanInput (φ J) := exactLocal J
  change _ = FamilyPreparation.product W (fun J => run (p J) (NativeBank.basis fun _ => false)) js
    (x ∘ lay ∘ Sum.inl) * NativeBank.basis (fun _ : FamilyPreparation.Unused W (pairPlace c) js nd => false)
      (x ∘ lay ∘ Sum.inr) at act
  have agree : (fun J => run (p J) (NativeBank.basis fun _ => false)) = (fun J => cleanInput (φ J)) :=
    funext replace
  rw [agree] at act
  rw [act]
  have atLeft (q : FamilyPreparation.Bundle W js) : lay (.inl q) = E q := rfl
  have atRight (q : FamilyPreparation.Unused W (pairPlace c) js nd) : lay (.inr q) = q.val := rfl
  cases inv : lay.symm (.inr z) with
  | inl q =>
    have atQ : lay (.inl q) = .inr z := by rw [← inv,Equiv.apply_symm_apply]
    have place : pairPlaceFun c (FamilyPreparation.index W js q) = .inr z := (atLeft q).symm.trans atQ
    have right : (FamilyPreparation.index W js q).2.isRight = true := by
      cases spec : FamilyPreparation.index W js q with
      | mk J a =>
        cases a with
        | inl r =>
          rw [spec] at place
          cases place
        | inr y => rfl
    have zero := pairProductZero φ js q (x ∘ lay ∘ Sum.inl) right (by
      change x (lay (.inl q)) = true
      rw [atQ,dirty])
    rw [zero,zero_mul]
  | inr q =>
    have atQ : lay (.inr q) = .inr z := by rw [← inv,Equiv.apply_symm_apply]
    have reads : (x ∘ lay ∘ Sum.inr) q = true := by
      change x (lay (.inr q)) = true
      rw [atQ,dirty]
    have different : x ∘ lay ∘ Sum.inr ≠ (fun _ => false) := by
      intro seq
      have read := congrFun seq q
      rw [reads] at read
      contradiction
    rw [NativeBank.basis,ite_eq_right different,mul_zero]

theorem beforeMergeWrite_support (c : ActiveChain) (x : Res c → Bool)
    (z : Copy c ⊕ RetT c ⊕ PassScratch c) (dirty : x (.inr z) = true) :
    run (beforeMergeWrite c) (NativeBank.basis fun _ => false) x = 0 :=
  mergePairFamily_support c _ _ (fun J => beforePairWrite_exact (pairData c J)) x z dirty

private theorem pairWriteEndpoint_below (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J) (work : Bool) :
    (alignedPrepAmbient s h rows order old inj (.inr (endpointRes s.chain J a work))).val <
      prepWritePrefix s h rows := by
  let r := endpointRes s.chain J a work
  have fixed : resourceRelabel h r = r := resourceRelabel_endpointRes h J a work
  by_cases live : r ∈ retireRoster rows
  · have act : resourceRelabel h r ∈ retireRoster rows := fixed.symm ▸ live
    rw [alignedPrepAmbient_endpoint,show (endpointAmbient s h rows old inj (.inr r)).val =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire +
        (endpointFreshNumbering h rows old inj r).val from rfl,
      endpointFreshNumbering_active h rows old inj r act,retireFreshNumbering_active h rows r act]
    let : BEq (Res s.chain) := @instBEqOfDecidableEq _ (Merge.decRes _)
    have fit := List.idxOf_lt_length_of_mem act
    unfold prepWritePrefix graphTail endpointTail workspacePrefix
    omega
  · let slot : InactiveEndpoint h rows := ⟨⟨r,(inactiveEndpoint_iff h rows J a work).mpr live⟩,
      endpointRes_isEndpoint s.chain J a work⟩
    rw [alignedPrepAmbient_endpoint,show (endpointAmbient s h rows old inj (.inr r)).val = _ from
      endpointAmbient_inactive s h rows old inj slot]
    have rank : (Finset.univ.filter fun q : InactiveEndpoint h rows =>
        endpointDescriptor old q < endpointDescriptor old slot).card < Fintype.card (InactiveEndpoint h rows) :=
      (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,fun same => by
        have self := (Finset.mem_filter.mp (same ▸ (Finset.mem_univ slot))).2
        exact (Nat.lt_irrefl _) self⟩)).trans_le (by rw [Finset.card_univ])
    unfold prepWritePrefix graphTail endpointTail
    omega

/-- All pair-resource wires are in the prefix. This includes unused
ports and read heads that the child does not access. -/
theorem alignedPrepPairRes_below_writePrefix (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (w : PairRes s.chain) :
    (alignedPrepAmbient s h rows order old inj (.inr (.inl w))).val < prepWritePrefix s h rows := by
  let r : Res s.chain := .inl w
  have split : (∃ (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J) (work : Bool), endpointRes s.chain J a work = r) ∨ isCutPairHead r = true := by
    obtain ⟨J,⟨u,nodata⟩⟩ := w
    cases u with
    | data a => cases nodata
    | port a => exact Or.inl ⟨J,a,false,rfl⟩
    | work a => exact Or.inl ⟨J,a,true,rfl⟩
    | pre a => exact Or.inr rfl
    | lab a => exact Or.inr rfl
    | outer1 i x => exact Or.inr rfl
    | outer2 i x => exact Or.inr rfl
    | inner i S τ k x => exact Or.inr rfl
  change (alignedPrepAmbient s h rows order old inj (.inr r)).val < _
  rcases split with ⟨J,a,work,eq⟩ | cut
  · rw [← eq]
    exact pairWriteEndpoint_below s h rows order old inj J a work
  · let before := (resourceRelabel h).symm r
    have read : resourceRelabel h before = r := (resourceRelabel h).apply_symm_apply r
    change (prepHeadAmbient s h rows order old inj (.inr before)).val < _
    by_cases active : resourceRelabel h before ∈ retireRoster rows
    · rw [prepHeadAmbient_active s h rows order old inj before active,retireAmbient_fresh_val,
        retireFreshNumbering_active h rows before active]
      let : BEq (Res s.chain) := @instBEqOfDecidableEq _ (Merge.decRes _)
      have fit := List.idxOf_lt_length_of_mem active
      unfold prepWritePrefix graphTail endpointTail workspacePrefix
      omega
    · have range := (prepHeadNumbering_cover h rows order old inj before).mpr ⟨read.symm ▸ cut,active⟩
      change graphTail h rows ≤ (prepHeadNumbering h rows order old inj before).val ∧
        (prepHeadNumbering h rows order old inj before).val < graphTail h rows +
          Fintype.card (InactiveCutHead rows) at range
      change (activeNames s.chain).length + Fintype.card s.spectators.Wire +
        (prepHeadNumbering h rows order old inj before).val < _
      unfold prepWritePrefix
      omega

/-- Physical suffix coordinates are zero in all occupied coefficients
of the actual pre-write vector, for arbitrary old ambient inputs. -/
theorem beforeMergeWrite_clean_suffix (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (ψ : Ket s.old.Wire)
    (v : Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)) → Bool)
    (q : Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)))
    (late : prepWritePrefix s h rows ≤ q.val) (dirty : v q = true) :
    relabel (alignedPrepAmbient s h rows order old inj) (tensor ψ
      (run (ι := Res s.chain) (beforeMergeWrite s.chain) (NativeBank.basis fun _ => false))) v = 0 := by
  let e := alignedPrepAmbient s h rows order old inj
  cases was : e.symm q with
  | inl a =>
    have below : (e (.inl a)).val < prepWritePrefix s h rows := by
      change (retainedLayout s.chain s.spectators (Fintype.equivFin _) a).val < _
      have fit := (retainedLayout s.chain s.spectators (Fintype.equivFin _) a).isLt
      unfold prepWritePrefix
      omega
    rw [← was,Equiv.apply_symm_apply] at below
    omega
  | inr r =>
    cases r with
    | inl w =>
      have below := alignedPrepPairRes_below_writePrefix s h rows order old inj w
      change (e (.inr (.inl w))).val < _ at below
      rw [← was,Equiv.apply_symm_apply] at below
      omega
    | inr z =>
      have bit : (v ∘ e ∘ Sum.inr) (.inr z) = true := by
        change v (e (.inr (.inr z))) = true
        rw [← was,Equiv.apply_symm_apply,dirty]
      change ψ (v ∘ e ∘ Sum.inl) * run (ι := Res s.chain) (beforeMergeWrite s.chain) _ (v ∘ e ∘ Sum.inr) = 0
      rw [beforeMergeWrite_support _ _ z bit,mul_zero]

end

end DepthReduction.Uniform.TerminalMergeReceiver

module

public import DepthReduction.Uniform.TerminalMergeTerminalChildJoin
public import DepthReduction.Uniform.TerminalMergeSuccessorRecords

/-! # Pack the fixed physical output of a child as a numbered transcript -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain CircuitCode Manuscript Merge Manuscript.Pair Paper.Composition TerminalInput
  TerminalMergeRecords

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- Zero padding after a factored output can be included in the transcript,
without changing the leading logical coordinates. -/
theorem cleanPrefix_withTranscript {m f r : ℕ} (h : f ≤ r)
    (ψ : Ket (Fin m)) (η : Ket (Fin f)) :
    cleanPrefix (Nat.add_le_add_left h m) (withTranscript ψ η) =
      withTranscript ψ (cleanPrefix h η) := by
  let front := writePrefixLayout (m+f) (m+r) (Nat.add_le_add_left h m)
  let tail := writePrefixLayout f r h
  let e : Fin m ⊕ Fin r ≃ Fin (m+r) := finSumFinEquiv
  funext x
  let xR : Fin r → Bool := (x ∘ e) ∘ Sum.inr
  have clear : (∀ j : Fin (m+r-(m+f)), x (front (.inr j)) = false) ↔
      (∀ j : Fin (r-f), xR (tail (.inr j)) = false) := by
    rw [writePrefixClean_iff,writePrefixClean_iff]
    constructor
    · intro hz j late
      exact hz (e (.inr j)) (show m+f ≤ m+j.val by omega)
    · intro hz j late
      obtain ⟨j | k,rfl⟩ := e.surjective j
      · change m+f ≤ j.val at late
        omega
      · exact hz k (show f ≤ k.val from Nat.le_of_add_le_add_left late)
  have old (j : Fin m) : front (.inl (finSumFinEquiv (.inl j))) = e (.inl j) := Fin.ext rfl
  have work (j : Fin f) : front (.inl (finSumFinEquiv (.inr j))) = e (.inr (tail (.inl j))) := Fin.ext rfl
  simp only [withTranscript,cleanPrefix,relabel,cleanInput,tensor]
  split <;> rename_i left
  · split <;> rename_i right
    · change ψ (fun i => x (front (.inl (finSumFinEquiv (.inl i))))) *
          η (fun i => x (front (.inl (finSumFinEquiv (.inr i))))) =
        ψ (fun i => x (e (.inl i))) * η (fun i => x (e (.inr (tail (.inl i)))))
      simp only [old,work]
    · exact (right (clear.mp left)).elim
  · split <;> rename_i right
    · exact (left (clear.mpr right)).elim
    · rw [mul_zero]

/-- Number each factor independently before joining their address intervals. -/
theorem relabel_prefix_product {A B : Type} {m f : ℕ} (a : A ≃ Fin m) (b : B ≃ Fin f)
    (ψ : Ket A) (η : Ket B) :
    relabel ((Equiv.sumCongr a b).trans finSumFinEquiv) (tensor ψ η) =
      withTranscript (relabel a ψ) (relabel b η) := rfl

theorem chart_padding {A R : Type} {m f r W : ℕ} (a : A ≃ Fin m) (b : R ≃ Fin f)
    (chart : A ⊕ R ≃ Fin W) (size : m+f = W)
    (layout : chart = ((Equiv.sumCongr a b).trans finSumFinEquiv).trans (finCongr size))
    (fits : W ≤ m+r) (auxFit : f ≤ r) (ξ : Ket A) (η : Ket R) :
    cleanPrefix fits (relabel chart (tensor ξ η)) =
      withTranscript (relabel a ξ) (cleanPrefix auxFit (relabel b η)) := by
  subst W
  rw [layout]
  change cleanPrefix fits (relabel ((Equiv.sumCongr a b).trans finSumFinEquiv) (tensor ξ η)) = _
  rw [relabel_prefix_product]
  exact cleanPrefix_withTranscript auxFit _ _

private theorem cleanPrefix_zero_basis {m n : ℕ} (fit : m ≤ n) :
    cleanPrefix fit (NativeBank.basis fun _ : Fin m => false) = NativeBank.basis (fun _ : Fin n => false) := by
  show relabel (writePrefixLayout m n fit) (cleanInput (NativeBank.basis fun _ => false)) = _
  rw [Pair.cleanInput_eq_tensor,Exact.ParallelKetFamilies.tensor_zero_basis,Exact.ParallelKetFamilies.relabel_zero_basis]

/-- A reassociation of fixed trailing factors preserves their physical order. -/
theorem withTranscript_assoc {m f r : ℕ} (ψ : Ket (Fin m)) (α : Ket (Fin f)) (β : Ket (Fin r)) :
    relabel (finCongr (Nat.add_assoc m f r)) (withTranscript (withTranscript ψ α) β) =
      withTranscript ψ (withTranscript α β) := by
  funext x
  have data (j : Fin m) :
      finCongr (Nat.add_assoc m f r) (finSumFinEquiv (.inl (finSumFinEquiv (.inl j)))) =
        finSumFinEquiv (.inl j) := Fin.ext rfl
  have first (j : Fin f) :
      finCongr (Nat.add_assoc m f r) (finSumFinEquiv (.inl (finSumFinEquiv (.inr j)))) =
        finSumFinEquiv (.inr (finSumFinEquiv (.inl j))) := Fin.ext rfl
  have second (j : Fin r) :
      finCongr (Nat.add_assoc m f r) (finSumFinEquiv (.inr j)) =
        finSumFinEquiv (.inr (finSumFinEquiv (.inr j))) := Fin.ext (by
      change m+f+j.val = m+(f+j.val)
      omega)
  simp only [withTranscript,relabel,tensor,Function.comp_def,data,first,second,mul_assoc]

theorem cleanPrefix_relabel_cast {n n' N : ℕ} (same : n = n') (fits : n ≤ N)
    (fits' : n' ≤ N) (ψ : Ket (Fin n)) :
    cleanPrefix fits ψ = cleanPrefix fits' (relabel (finCongr same) ψ) := by
  subst n'
  rfl

/-- Pack the parent's numbered records, its already-zero private work, the
child's records, and final zero padding as one trailing transcript. The
left interval with arbitrary logical amplitudes is read in its original order. -/
theorem nestedTranscript_pack {A R : Type} {m f mid child out core : ℕ} (a : A ≃ Fin m) (b : R ≃ Fin f)
    (chart : A ⊕ R ≃ Fin core) (coreSize : m+f = core)
    (layout : chart = ((Equiv.sumCongr a b).trans finSumFinEquiv).trans (finCongr coreSize))
    (inside : core ≤ m+mid) (small : f ≤ mid) (outside : (m+mid)+child ≤ m+out)
    (large : mid+child ≤ out) (ξ : Ket A) (parentRecords : Ket R) (childRecords : Ket (Fin child)) :
    cleanPrefix outside (withTranscript (cleanPrefix inside (relabel chart (tensor ξ parentRecords))) childRecords) =
      withTranscript (relabel a ξ)
        (cleanPrefix large (withTranscript (cleanPrefix small (relabel b parentRecords)) childRecords)) := by
  rw [chart_padding a b chart coreSize layout inside small ξ parentRecords]
  rw [cleanPrefix_relabel_cast (Nat.add_assoc m mid child) outside (Nat.add_le_add_left large m),
    withTranscript_assoc,cleanPrefix_withTranscript]

/-- The actual one-level compiled child is itself an active-only compiler
with a fixed physical output transcript. Its private zero coordinates are
included in that transcript, so an enclosing merge may relocate its whole
non-active interval without encoding an unpreparation operation. -/
theorem rawMergeWithTerminalChild_activeRecords_read (bound : ℕ) (c : ActiveChain)
    (name : c.Name → ℕ) (inj : Function.Injective name) (cuts : List (List ℕ))
    (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c) (degree : DegreeLE c bound)
    (base : pairCount c.banks.length ≤ 4) :
    let t := mergeTape cuts (encodedBanks c name)
    let m := (activeNames c).length
    ∃ (r : ℕ) (p : Program (Fin (m+r))) (records : Ket (Fin r)),
      read ((rawMergeWithTerminalChild bound exteriorOldCount).output t).toList = some ⟨m+r,p⟩ ∧
      ∀ ψ : Ket c.Register,
        run p (withTranscript (relabel (activeDepthLayout c) ψ) (NativeBank.basis fun _ => false)) =
          withTranscript (relabel (activeDepthLayout c) (execute c.steps ψ)) records := by
  let v : Register := ⟨PEmpty,inferInstance,inferInstance⟩
  let s : RoundState := ⟨c,v⟩
  let t := mergeTape cuts (encodedBanks c name)
  let m := (activeNames c).length
  let f := Fintype.card (Res c)
  have noSpectators : Fintype.card s.spectators.Wire = 0 := Fintype.card_pempty
  have oldSize : m+f = CanonicalMergeOldWidth s := by
    change m+f = m + Fintype.card s.spectators.Wire + f
    rw [noSpectators,Nat.add_zero]
  have width : exteriorOldCount.eval t 0 = (activeNames s.chain).length + Fintype.card s.spectators.Wire := by
    rw [noSpectators,Nat.add_zero]
    exact exteriorOldCount_eval c name inj cuts
  obtain ⟨bs,h,N,fit,p,bank,decoded,act⟩ := rawMergeWithTerminalChild_read bound exteriorOldCount s name
    inj cuts table hd hro degree width base
  have small : m ≤ N := (Nat.le_add_right m f).trans (oldSize ▸ fit)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le small
  have auxFit : f ≤ r := by omega
  let rows := factorExpandedBanks h
  let order := factorExpandedBanks_perm h
  let old : c.Register → ℕ := fun x => name x.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let E := alignedPrepAmbient s h rows order old oldInj
  let D := extractionAmbient s h rows order old oldInj
  let a := (Equiv.sumEmpty c.Register PEmpty).trans (activeDepthLayout c)
  let pre := (resourceRelabel h).symm.trans (prepHeadNumbering h rows order old oldInj)
  let post := extractionFreshNumbering h rows order old oldInj
  have eChart : E = ((Equiv.sumCongr a pre).trans finSumFinEquiv).trans (finCongr oldSize) := by
    apply Equiv.ext
    rintro ((u | u) | w)
    · apply Fin.ext
      rfl
    · exact nomatch u
    · apply Fin.ext
      change m + Fintype.card v.Wire + (pre w).val = m + (pre w).val
      rw [show Fintype.card v.Wire = 0 from noSpectators,Nat.add_zero]
  have dChart : D = ((Equiv.sumCongr a post).trans finSumFinEquiv).trans (finCongr oldSize) := by
    apply Equiv.ext
    rintro ((u | u) | w)
    · apply Fin.ext
      rfl
    · exact nomatch u
    · apply Fin.ext
      change m + Fintype.card v.Wire + (post w).val = m + (post w).val
      rw [show Fintype.card v.Wire = 0 from noSpectators,Nat.add_zero]
  let g := mergeGadget s
  let records := cleanPrefix auxFit (relabel post ((g.physical (merge_branches s hd hro)).records))
  refine ⟨r,p,records,decoded,fun ψ => ?_⟩
  let lift (φ : Ket c.Register) : Ket s.old.Wire := fun w => φ (w ∘ Sum.inl)
  have oldPart (φ : Ket c.Register) : relabel a (lift φ) = relabel (activeDepthLayout c) φ := rfl
  have noSpectatorAct : execute s.steps (lift ψ) = lift (execute c.steps ψ) := by
    funext w
    let x := w ∘ Sum.inl
    let z : v.Wire → Bool := fun u => nomatch u
    have split : Sum.elim x z = w := by
      funext q
      cases q with
      | inl a => rfl
      | inr a => exact nomatch a
    have eq := congrFun (retained_slices v c.steps (lift ψ) z) x
    rw [split] at eq
    change execute s.steps (lift ψ) w = _
    have localInput : (fun y => lift ψ (Sum.elim y z)) = ψ := by funext y; rfl
    rw [localInput] at eq
    exact eq
  have input := chart_padding a pre E oldSize eChart fit auxFit (lift ψ)
    (NativeBank.basis fun _ => false)
  rw [oldPart,Exact.ParallelKetFamilies.relabel_zero_basis,cleanPrefix_zero_basis] at input
  have output := chart_padding a post D oldSize dChart fit auxFit (execute s.steps (lift ψ))
    ((g.physical (merge_branches s hd hro)).records)
  conv_rhs at output => rw [noSpectatorAct,oldPart]
  have result := act (lift ψ)
  change run p (cleanPrefix fit (relabel E (tensor (lift ψ) (NativeBank.basis fun _ => false)))) =
    cleanPrefix fit (relabel D (tensor (execute s.steps (lift ψ)) ((g.physical (merge_branches s hd hro)).records)))
    at result
  exact (congrArg (run p) input).symm.trans (result.trans output)

/-- Re-express a decoded physical merge on an active prefix. The new
transcript contains parent records, inner zero padding, child records, and
any final zero padding, in their actual numerical order. -/
theorem packEmptySpectatorMergeRecords (c : ActiveChain)
    (name : c.Name → ℕ) (inj : Function.Injective name) (hd : IsHD c) (hro : NoReadOnly c)
    {bs : List (Poly (Merge.Sym c))} (h : List.Forall₂ List.Perm bs (symBanks c))
    {N r T : ℕ} (p : Program (Fin T)) (records : Ket (Fin r))
    (bytes : List Bool) (decoded : read bytes = some ⟨T,p⟩)
    (fits : let s : RoundState := ⟨c,⟨PEmpty,inferInstance,inferInstance⟩⟩
      CanonicalMergeOldWidth s ≤ N)
    (wide : N+r ≤ T)
    (action :
      let s : RoundState := ⟨c,⟨PEmpty,inferInstance,inferInstance⟩⟩
      let old := fun a : c.Register => name a.val
      let oldInj := inj.comp Subtype.val_injective
      let rows := factorExpandedBanks h
      let order := factorExpandedBanks_perm h
      let entry := alignedPrepAmbient s h rows order old oldInj
      let leave := extractionAmbient s h rows order old oldInj
      ∀ ψ : Ket s.old.Wire,
        run p (cleanPrefix (fits.trans ((Nat.le_add_right N r).trans wide))
          (relabel entry (tensor ψ (NativeBank.basis fun _ : Res c => false)))) =
            cleanPrefix wide (withTranscript (cleanPrefix fits (relabel leave
              (tensor (execute s.steps ψ) ((mergeGadget s).physical (merge_branches s hd hro)).records))) records)) :
    let m := (activeNames c).length
    ∃ (r' : ℕ) (q : Program (Fin (m+r'))) (resultRecords : Ket (Fin r')),
      read bytes = some ⟨m+r',q⟩ ∧
      ∀ ψ : Ket c.Register,
        run q (withTranscript (relabel (activeDepthLayout c) ψ) (NativeBank.basis fun _ => false)) =
          withTranscript (relabel (activeDepthLayout c) (execute c.steps ψ)) resultRecords := by
  let v : Register := ⟨PEmpty,inferInstance,inferInstance⟩
  let s : RoundState := ⟨c,v⟩
  let m := (activeNames c).length
  let f := Fintype.card (Res c)
  have noSpectators : Fintype.card s.spectators.Wire = 0 := Fintype.card_pempty
  have oldSize : m+f = CanonicalMergeOldWidth s := by
    change m+f = m + Fintype.card s.spectators.Wire + f
    rw [noSpectators,Nat.add_zero]
  have small : m ≤ N := (Nat.le_add_right m f).trans (oldSize ▸ fits)
  have large : m ≤ T := small.trans ((Nat.le_add_right N r).trans wide)
  obtain ⟨mid,rfl⟩ := Nat.exists_eq_add_of_le small
  obtain ⟨out,rfl⟩ := Nat.exists_eq_add_of_le large
  have auxInner : f ≤ mid := Nat.le_of_add_le_add_left (show m+f ≤ m+mid from oldSize ▸ fits)
  have auxOuter : mid+r ≤ out := Nat.le_of_add_le_add_left
    (show m+(mid+r) ≤ m+out from by rw [← Nat.add_assoc]; exact wide)
  have auxFit : f ≤ out := auxInner.trans ((Nat.le_add_right mid r).trans auxOuter)
  let rows := factorExpandedBanks h
  let order := factorExpandedBanks_perm h
  let old : c.Register → ℕ := fun x => name x.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let E := alignedPrepAmbient s h rows order old oldInj
  let D := extractionAmbient s h rows order old oldInj
  let a := (Equiv.sumEmpty c.Register PEmpty).trans (activeDepthLayout c)
  let pre := (resourceRelabel h).symm.trans (prepHeadNumbering h rows order old oldInj)
  let post := extractionFreshNumbering h rows order old oldInj
  have eChart : E = ((Equiv.sumCongr a pre).trans finSumFinEquiv).trans (finCongr oldSize) := by
    apply Equiv.ext
    rintro ((u | u) | w)
    · apply Fin.ext
      rfl
    · exact nomatch u
    · apply Fin.ext
      change m + Fintype.card v.Wire + (pre w).val = m + (pre w).val
      rw [show Fintype.card v.Wire = 0 from noSpectators,Nat.add_zero]
  have dChart : D = ((Equiv.sumCongr a post).trans finSumFinEquiv).trans (finCongr oldSize) := by
    apply Equiv.ext
    rintro ((u | u) | w)
    · apply Fin.ext
      rfl
    · exact nomatch u
    · apply Fin.ext
      change m + Fintype.card v.Wire + (post w).val = m + (post w).val
      rw [show Fintype.card v.Wire = 0 from noSpectators,Nat.add_zero]
  let parentRecords := ((mergeGadget s).physical (merge_branches s hd hro)).records
  let resultRecords := cleanPrefix auxOuter (withTranscript (cleanPrefix auxInner (relabel post parentRecords)) records)
  refine ⟨out,p,resultRecords,decoded,fun ψ => ?_⟩
  let lift (φ : Ket c.Register) : Ket s.old.Wire := fun w => φ (w ∘ Sum.inl)
  have oldPart (φ : Ket c.Register) : relabel a (lift φ) = relabel (activeDepthLayout c) φ := rfl
  have noSpectatorAct : execute s.steps (lift ψ) = lift (execute c.steps ψ) := by
    funext w
    let x := w ∘ Sum.inl
    let z : v.Wire → Bool := fun u => nomatch u
    have split : Sum.elim x z = w := by
      funext q
      cases q with
      | inl a => rfl
      | inr a => exact nomatch a
    have eq := congrFun (retained_slices v c.steps (lift ψ) z) x
    rw [split] at eq
    change execute s.steps (lift ψ) w = _
    have localInput : (fun y => lift ψ (Sum.elim y z)) = ψ := by funext y; rfl
    rw [localInput] at eq
    exact eq
  have allFit : CanonicalMergeOldWidth s ≤ m+out := fits.trans ((Nat.le_add_right (m+mid) r).trans wide)
  have input := chart_padding a pre E oldSize eChart allFit auxFit (lift ψ)
    (NativeBank.basis fun _ => false)
  rw [oldPart,Exact.ParallelKetFamilies.relabel_zero_basis,cleanPrefix_zero_basis] at input
  have output := nestedTranscript_pack a post D oldSize dChart fits auxInner wide auxOuter
    (execute s.steps (lift ψ)) parentRecords records
  conv_rhs at output => rw [noSpectatorAct,oldPart]
  have result := action (lift ψ)
  exact (congrArg (run p) input).symm.trans (result.trans output)

end

end DepthReduction.Uniform.TerminalMergeReceiver

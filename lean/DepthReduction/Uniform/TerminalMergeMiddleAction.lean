module

public import DepthReduction.Uniform.TerminalMergeExtractionRetireLayout
public import DepthReduction.Uniform.TerminalMergeRawRecursive
public import DepthReduction.Uniform.TerminalMergeTransportTerminal
public import DepthReduction.Uniform.TerminalRetainedChain
public import DepthReduction.Uniform.TerminalIndexedChain
public import DepthReduction.Manuscript.MergePass

/-! # Exact factor child action on the physical merge allocation -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain Manuscript Paper.Composition
  HadamardFusion

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
  (h : List.Forall₂ List.Perm bs (Merge.symBanks c))

  (rows : List (Poly (Merge.Pos c)))
  (order : List.Forall₂ List.Perm rows (transportedBanks bs h))

include order in
private theorem factor_wires_eq :
    (factorChildChain rows).wires = (transportedChain bs h).wires := by
  ext x
  change x ∈ (rows.flatMap List.flatten).toFinset ↔ x ∈ ((transportedBanks bs h).flatMap List.flatten).toFinset
  simp only [List.mem_toFinset,List.flatMap_def,← List.flatten_flatten]
  exact (flatten_perm_of_bankPerm order).mem_iff

/-- Receiver transport restricted to the support of the emitted factor rows. -/
def factorMiddleRegister :
    (Merge.mergeChain c).Register ≃ (factorChildChain rows).Register :=
  Equiv.subtypeEquiv (receiverRelabel h) fun w => by
    change w ∈ (Merge.mergeChain c).wires ↔ receiverRelabel h w ∈ (factorChildChain rows).wires
    rw [factor_wires_eq h rows order]
    exact (transported_wires h w).symm

private theorem factorMiddleRegister_val (w : (Merge.mergeChain c).Register) :
    (factorMiddleRegister h rows order w).val = receiverRelabel h w.val := rfl
private theorem factor_restrict_perm (p : {q // q ∈ (factorChildChain rows).banks})
    (q : {q // q ∈ (Merge.mergeChain c).banks})
    (hp : p.val.Perm (rename (receiverRelabel h) q.val)) :
    ((factorChildChain rows).restrictBank p).Perm
      (rename (factorMiddleRegister h rows order) ((Merge.mergeChain c).restrictBank q)) := by
  apply (List.map_perm_map_iff (List.map_injective_iff.mpr Subtype.val_injective)).mp
  rw [restrictBank_erase]
  change p.val.Perm (((Merge.mergeChain c).restrictBank q).map
    (List.map (factorMiddleRegister h rows order)) |>.map (List.map Subtype.val))
  rw [List.map_map]
  have renameErase : (List.map Subtype.val) ∘ (List.map (factorMiddleRegister h rows order)) =
      (List.map (receiverRelabel h)) ∘ List.map Subtype.val := by
    funext t
    simp only [Function.comp_apply, List.map_map, Function.comp_def, factorMiddleRegister_val]
  rw [renameErase]
  rw [← List.map_map, restrictBank_erase]
  exact hp

private theorem factorHadamardNames {W : Type} [DecidableEq W] (ls : List W) :
    wires (ls.map Gate.H) = ls := by
  induction ls with
  | nil => rfl
  | cons x xs ih => simp [wires]

private theorem factor_boundary_transport
    (v : Register) (b : ℕ) (p : Poly (factorChildChain rows).Register)
    (q : Poly (Merge.mergeChain c).Register)
    (ψ : Ket ((factorChildChain rows).Register ⊕ v.Wire)) :
    let e := Equiv.sumCongr (factorMiddleRegister h rows order) (Equiv.refl v.Wire)
    let next := retain v (⟨p, boundary (fun x => (factorChildChain rows).cut b x.val)⟩)
    let prev := retain v (⟨q, boundary (fun x => Merge.mergeCut c b x.val)⟩)
    run [next.boundary] ψ = run [(renameStep e prev).boundary] ψ := by
  classical
  let e := factorMiddleRegister h rows order
  let newWires := (Finset.univ.filter (fun x : (factorChildChain rows).Register =>
    (factorChildChain rows).cut b x.val)).toList
  let oldWires := (Finset.univ.filter (fun x : (Merge.mergeChain c).Register =>
    Merge.mergeCut c b x.val)).toList
  let next := retain v (⟨p, boundary (fun x => (factorChildChain rows).cut b x.val)⟩)
  let prev := renameStep (Equiv.sumCongr e (Equiv.refl v.Wire)) (retain v
    (⟨q, boundary (fun x => Merge.mergeCut c b x.val)⟩))
  change run [next.boundary] ψ = run [prev.boundary] ψ
  have hn : next.boundary.gates = (newWires.map Sum.inl).map Gate.H := by
    change (newWires.map Gate.H).map (Gate.rename Function.Embedding.inl) ++ [] = _
    simp only [List.append_nil, List.map_map, Function.comp_def]
    rfl
  have ho : prev.boundary.gates = (oldWires.map (Sum.inl ∘ e)).map Gate.H := by
    change (((oldWires.map Gate.H).map (Gate.rename Function.Embedding.inl)) ++ []).map
      (Gate.rename (Equiv.sumCongr e (Equiv.refl v.Wire)).toEmbedding) = _
    simp only [List.append_nil, List.map_map, Function.comp_def]
    rfl
  apply hadamard_layer_eq
  · rw [HadamardFusion.Pure, hn]
    intro g hg
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg
    exact ⟨w, rfl⟩
  · rw [HadamardFusion.Pure, ho]
    intro g hg
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg
    exact ⟨w, rfl⟩
  · rw [hn, ho, factorHadamardNames, factorHadamardNames]
    ext a
    simp only [List.mem_toFinset, List.mem_map, newWires, oldWires, Finset.mem_toList,
      Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨u, hu, rfl⟩
      let w := e.symm u
      have eq : e w = u := e.apply_symm_apply u
      refine ⟨w, ?_, congrArg Sum.inl eq⟩
      rw [← eq] at hu
      change Merge.mergeCut c b (e w).val = true at hu
      change Merge.mergeCut c b (factorMiddleRegister h rows order w).val = true at hu
      rw [factorMiddleRegister_val, receiverRelabel_cut h] at hu
      exact hu
    · rintro ⟨w, hw, rfl⟩
      refine ⟨e w, ?_, rfl⟩
      change Merge.mergeCut c b (e w).val = true
      change Merge.mergeCut c b (factorMiddleRegister h rows order w).val = true
      rw [factorMiddleRegister_val, receiverRelabel_cut h]
      exact hw

private theorem factor_execute_clocks {W : Type} [DecidableEq W] (as bs : List (Step W))
    (len : as.length = bs.length)
    (eq : ∀ (i : ℕ) {a b}, as[i]? = some a → bs[i]? = some b → ∀ ψ, action a ψ = action b ψ)
    (ψ : Ket W) : execute as ψ = execute bs ψ := by
  induction as generalizing bs ψ with
  | nil => cases bs <;> simp_all
  | cons a as ih =>
      cases bs with
      | nil => simp at len
      | cons b bs =>
          change execute as (action a ψ) = execute bs (action b ψ)
          rw [eq 0 rfl rfl ψ]
          exact ih bs (by simpa using len) (fun i _ _ ha hb => eq (i+1) ha hb) _

private theorem factor_step_transport (v : Register) (b : ℕ)
    (p : {q // q ∈ (factorChildChain rows).banks})
    (q : {q // q ∈ (Merge.mergeChain c).banks})
    (hp : p.val.Perm (rename (receiverRelabel h) q.val))
    (ψ : Ket ((factorChildChain rows).Register ⊕ v.Wire)) :
    let e := Equiv.sumCongr (factorMiddleRegister h rows order) (Equiv.refl v.Wire)
    let next := retain v (⟨(factorChildChain rows).restrictBank p,
      boundary (fun x => (factorChildChain rows).cut b x.val)⟩)
    let prev := retain v (⟨(Merge.mergeChain c).restrictBank q,
      boundary (fun x => Merge.mergeCut c b x.val)⟩)
    action next ψ = action (renameStep e prev) ψ := by
  let e := Equiv.sumCongr (factorMiddleRegister h rows order) (Equiv.refl v.Wire)
  let next := retain v (⟨(factorChildChain rows).restrictBank p,
      boundary (fun x => (factorChildChain rows).cut b x.val)⟩)
  let prev := retain v (⟨(Merge.mergeChain c).restrictBank q,
      boundary (fun x => Merge.mergeCut c b x.val)⟩)
  change action next ψ = action (renameStep e prev) ψ
  have perm : next.bank.Perm (renameStep e prev).bank := by
    have base := (factor_restrict_perm h rows order p q hp).map (List.map (Sum.inl (β := v.Wire)))
    simpa only [next, prev, retain, renameStep, e, rename, List.map_map, Function.comp_def,
      Equiv.sumCongr_apply, Sum.map_inl] using base
  have phase : NativeBank.action next.bank ψ = NativeBank.action (renameStep e prev).bank ψ := by
    funext x
    simp only [NativeBank.action, eval_eq_of_perm perm]
  rw [action, action, phase]
  exact factor_boundary_transport h rows order v b _ _ _

/-- On the transported active register and all the original spectators,
the emitted merge banks implement exactly the actual merged operator. -/
theorem factorMiddle_execute (v : Register)
    (ψ : Ket ((Merge.mergeChain c).Register ⊕ v.Wire)) :
    let e := Equiv.sumCongr (factorMiddleRegister h rows order) (Equiv.refl v.Wire)
    execute ((factorChildChain rows).steps.map (retain v)) (relabel e ψ) =
      relabel e (execute ((Merge.mergeChain c).steps.map (retain v)) ψ) := by
  let e := Equiv.sumCongr (factorMiddleRegister h rows order) (Equiv.refl v.Wire)
  change execute ((factorChildChain rows).steps.map (retain v)) (relabel e ψ) = _
  rw [← rename_execute e]
  apply factor_execute_clocks
  · simp only [List.length_map, ActiveChain.steps_length]
    exact order.length_eq.trans (transportedBanks_length h)
  · intro i a b ha hb φ
    have hi : i < (factorChildChain rows).banks.length := by
      simpa only [List.length_map, ActiveChain.steps_length] using
        (List.getElem?_eq_some_iff.mp ha).1
    change i < rows.length at hi
    let p := (factorChildChain rows).banks[i]
    have hp : rows[i]? = some p := List.getElem?_eq_getElem hi
    have inBounds : i < (transportedBanks bs h).length := by simpa only [← order.length_eq] using hi
    obtain ⟨q,hq,pq⟩ := transportedBanks_at h (List.getElem?_eq_getElem inBounds)
    have perm := (order.get hi inBounds).trans pq
    have aa := retained_step_at (factorChildChain rows) v i hp
    rw [ha, Option.some.injEq] at aa
    have bb := retained_step_at (Merge.mergeChain c) v i
      (show (Merge.mergeChain c).banks[i]? = some q from hq)
    rw [List.getElem?_map, bb, Option.map_some, Option.some.injEq] at hb
    rw [aa, ← hb]
    exact factor_step_transport h rows order v (i+1) _ _ perm φ

section Physical
attribute [local instance] Merge.decRes

open Merge TerminalInput TerminalMergeSchedule TerminalMergeBanks TerminalMergeRecords TerminalNameFlatten

variable (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)

/-- Place the emitted child on the exterior register, using all remaining coordinates as spectators. -/
def factorMiddleLayout :=
  let v := (mergeEmitter.advance s).spectators
  let f := Equiv.sumCongr (factorMiddleRegister h rows order) (Equiv.refl v.Wire)
  f.symm.trans ((mergeEmitter.layout s).trans (extractionAmbient s h rows order old inj))

theorem factorMiddleLayout_active (x : (factorChildChain rows).Register) :
    factorMiddleLayout s h rows order old inj (.inl x) =
      extractionAmbient s h rows order old inj (wl ((receiverRelabel h).symm x.val)) := by
  change extractionAmbient s h rows order old inj (mergeEmitter.layout s (.inl ((factorMiddleRegister h rows order).symm x))) = _
  rw [layout_inl]
  rfl

theorem factorMiddleLayout_old (a : s.chain.Register)
    (live : (Sum.inl a : Pos s.chain) ∈ (factorChildChain rows).wires) :
    (factorMiddleLayout s h rows order old inj (.inl ⟨.inl a,live⟩)).val =
      (activeDepthLayout s.chain a).val := by
  rw [factorMiddleLayout_active]
  rfl

/-- The active fresh-wire coordinate is the value of the physical descriptor scanner
on the emitted banks, including duplicate occurrences. -/
theorem factorMiddleLayout_fresh_query (k : ℕ) (banks : Transducer) (oldWidth target : Query)
    (t : Input) (i : ℕ) (room : i < (t.length+2)^k)
    (bankExact : banks.output t = nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old)))
    (widthExact : oldWidth.eval t 0 = (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (w : Res s.chain) (live : (Sum.inr w : Pos s.chain) ∈ (factorChildChain rows).wires)
    (code : target.eval t i = factorPositionCode old (.inr w)) :
    (mergeFactorDescriptorPositionQuery k banks oldWidth target).eval t i =
      (factorMiddleLayout s h rows order old inj (.inl ⟨.inr w,live⟩)).val := by
  let r := (resourceRelabel h).symm w
  have mapped : resourceRelabel h r = w := (resourceRelabel h).apply_symm_apply _
  have inverse : (receiverRelabel h).symm (.inr w) = .inr r :=
    (Equiv.symm_apply_eq _).mpr (by rw [receiverRelabel_fresh,mapped])
  have occ : (Sum.inr r : Pos s.chain) ∈ (mergeChain s.chain).wires := by
    rw [← transported_wires h, receiverRelabel_fresh,mapped,← factor_wires_eq h rows order]
    exact live
  have used := (retireRoster_mem_of_transport h rows order r).mpr occ
  rw [factorMiddleLayout_active]
  change _ = (extractionAmbient s h rows order old inj (wl ((receiverRelabel h).symm (.inr w)))).val
  rw [inverse]
  change _ = (extractionAmbient s h rows order old inj (.inr r)).val
  rw [extractionAmbient_active s h rows order old inj r used]
  exact mergeFactorDescriptorPositionQuery_retire_eval k s h rows old inj banks oldWidth target t i room
    bankExact widthExact r used (mapped.symm ▸ code)

/-- All input amplitudes, including entanglement with retired wires, are carried through the middle. -/
theorem factorMiddleLayout_execute (ψ : Ket (Wl s.chain s.spectators.Wire)) :
    let v := (mergeEmitter.advance s).spectators
    let e := extractionAmbient s h rows order old inj
    let f := factorMiddleLayout s h rows order old inj
    execute (((factorChildChain rows).steps.map (retain v)).map (renameStep f)) (relabel e ψ) =
      relabel e (execute (W := Wl s.chain s.spectators.Wire) (mergeEmitter.namedSteps s) ψ) := by
  let v := (mergeEmitter.advance s).spectators
  let e := extractionAmbient s h rows order old inj
  let l := mergeEmitter.layout s
  let g := Equiv.sumCongr (factorMiddleRegister h rows order) (Equiv.refl v.Wire)
  let f := factorMiddleLayout s h rows order old inj
  let ξ := relabel l.symm ψ
  have cancel (η : Ket ((mergeEmitter.advance s).old.Wire)) :
      relabel f (relabel g η) = relabel e (relabel l η) := by
    change relabel e (relabel l (relabel g.symm (relabel g η))) = _
    rw [Kernels.relabel_symm_relabel]
  have init : relabel e ψ = relabel f (relabel g ξ) := by
    rw [cancel]
    change _ = relabel e (relabel l (relabel l.symm ψ))
    rw [Kernels.relabel_relabel_symm]
  change execute (((factorChildChain rows).steps.map (retain v)).map (renameStep f)) (relabel e ψ) = _
  rw [init,rename_execute,factorMiddle_execute h rows order v ξ,cancel]
  change _ = relabel e (execute (W := Wl s.chain s.spectators.Wire) (((mergeChain s.chain).steps.map (retain v)).map (renameStep l)) ψ)
  have ψeq : ψ = relabel l ξ := (Kernels.relabel_relabel_symm l ψ).symm
  conv_rhs => rw [ψeq,rename_execute]

/-- The factor tape consumed by the next pass is obtained from the *same* symbolic bank witness
as the numbered exteriors and the physical middle action. -/
theorem rawFactorMiddleWitness (bound : ℕ) (name : s.chain.Name → ℕ) (nameInj : Function.Injective name)
    (cuts : List (List ℕ)) (emitted : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun a : s.chain.Register => name a.val)))))) :
    let old := fun a : s.chain.Register => name a.val
    let d := factorChildChain (factorExpandedBanks h)
    let names := factorPositionCode old
    (rawMergeChildTape bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      mergeTape (encodedCuts d names) (encodedBanks d names) := by
  rw [rawMergeChildTape,Transducer.comp_output,emitted]
  exact (factorPhysicalChild_output (fun a : s.chain.Register => name a.val) (nameInj.comp Subtype.val_injective) h).1

end Physical

end

end DepthReduction.Uniform.TerminalMergeReceiver

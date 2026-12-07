module

public import DepthReduction.Uniform.TerminalMergeFactorPositions
public import DepthReduction.Uniform.TerminalMergeRecursiveCutsEmit

/-! # Exact raw operand and cut table for a factor-coded child merge -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Manuscript Merge TerminalMergeRecords TerminalNameFlatten

noncomputable section

private theorem factorChildBank_at {c : ActiveChain} {bs : List (Poly (Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    {i : ℕ} {p : Poly (Pos c)} (found : rows[i]? = some p) :
    ∃ q, (transportedBanks bs h)[i]? = some q ∧ p.Perm q := by
  obtain ⟨inside,e⟩ := List.getElem?_eq_some_iff.mp found
  have j : i < (transportedBanks bs h).length := by simpa only [← order.length_eq] using inside
  refine ⟨(transportedBanks bs h)[i],List.getElem?_eq_getElem j,?_⟩
  simpa only [List.get_eq_getElem,e] using order.get inside j

def factorChildChain {c : ActiveChain} (rows : List (Poly (Pos c))) : ActiveChain :=
  ⟨Pos c,rows,mergeCut c⟩

theorem factorChildChain_IsHD {c : ActiveChain} {bs : List (Poly (Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h)) : IsHD (factorChildChain rows) where
  unique := (transportedChain_IsHD h).unique
  inRange := by
    intro a i cut
    have bound := (transportedChain_IsHD h).inRange a i cut
    change 1 ≤ i ∧ i ≤ rows.length
    rw [order.length_eq]
    exact bound
  local' := by
    intro i p found x hx a ha b hb
    obtain ⟨q,hq,pq⟩ := factorChildBank_at h rows order found
    exact (transportedChain_IsHD h).local' i q hq x (pq.mem_iff.mp hx) a ha b hb

theorem factorChildChain_degree {c : ActiveChain} {bs : List (Poly (Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h)) : DegreeLE (factorChildChain rows) 10 := by
  intro p found x hx
  obtain ⟨i,inside,e⟩ := List.mem_iff_getElem.mp found
  obtain ⟨q,hq,pq⟩ := factorChildBank_at h rows order (List.getElem?_eq_some_iff.mpr ⟨inside,e⟩)
  exact transportedChain_degree h q (List.mem_of_getElem? hq) x (pq.mem_iff.mp hx)

theorem factorChildCuts {c : ActiveChain} {bs : List (Poly (Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h)) (old : c.Register → ℕ) :
    let d := factorChildChain rows
    [] :: numericMergeCuts (encodedBanks d (factorPositionCode old)) =
      encodedCuts d (factorPositionCode old) := by
  let d := factorChildChain rows
  let name : d.Name → ℕ := factorPositionCode old
  have known (w : d.Name) (mem : w ∈ d.banks.flatMap List.flatten) : ∃ n, positionName old w = some n := by
    change w ∈ rows.flatMap List.flatten at mem
    have flat : rows.flatten.flatten.Perm (transportedBanks bs h).flatten.flatten :=
      flatten_perm_of_bankPerm order
    have past : w ∈ rows.flatten.flatten := by
      rw [List.flatten_flatten,← List.flatMap_def]
      exact mem
    have occurs : w ∈ (transportedChain bs h).banks.flatMap List.flatten := by
      change w ∈ (transportedBanks bs h).flatMap List.flatten
      rw [List.flatMap_def,← List.flatten_flatten]
      exact flat.mem_iff.mp past
    exact ⟨_,transportedPosition_named h old occurs⟩
  have exactCuts : numericMergeCuts (encodedBanks d name) =
      (List.range d.banks.length).map fun i => ((d.banks.flatMap List.flatten).filter (d.cut (i+1))).map name := by
    have size : (encodedBanks d name).length = d.banks.length := List.length_map ..
    unfold numericMergeCuts
    rw [size,flatNames_encodedBanks]
    apply List.map_congr_left
    intro i _
    rw [List.filter_map]
    congr 1
    exact List.filter_congr (fun w live => numericMergeCut_factorPosition old (i+1) (known w live))
  change [] :: numericMergeCuts (encodedBanks d name) = encodedCuts d name
  rw [exactCuts,encodedCuts,List.range_succ_eq_map,List.map_cons,List.map_map]
  congr 1
  have zero (w : d.Name) : d.cut 0 w = false := by
    cases ht : d.cut 0 w
    · rfl
    · exact False.elim (by have bound := (factorChildChain_IsHD h rows order).inRange w 0 ht; omega)
  simp [zero]

/-- The factor-coded emitted bank stream can be re-read as the next raw
operand with a derived cut table. Read-only elimination is a separate pass. -/
theorem factorRecursiveMergeBody_output {c : ActiveChain} {bs : List (Poly (Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : c.Register → ℕ) (inj : Function.Injective old) (t : Input) (banks : Transducer)
    (exactBanks : banks.output t = nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old))) :
    let d := factorChildChain rows
    let names := factorPositionCode old
    let cuts := encodedCuts d names
    (numericMergeBody true banks).output t = mergeTape cuts (encodedBanks d names) ∧
      CutTable d names cuts ∧ IsHD d ∧ DegreeLE d 10 ∧
      List.Forall₂ List.Perm rows ((mergeBanks c).map (rename (receiverRelabel h))) := by
  have body := numericMergeBody_output true banks t _ exactBanks
  rw [ite_eq_left rfl,factorChildCuts h rows order old] at body
  have valid := encodedCuts_valid (factorChildChain rows) (factorPositionCode old)
    (factorPositionCode_injective old inj) (factorChildChain_IsHD h rows order)
  refine ⟨body,valid,factorChildChain_IsHD h rows order,factorChildChain_degree h rows order,?_⟩
  have trans {A : Type} {xs ys zs : List (List A)} (xy : List.Forall₂ List.Perm xs ys)
      (yz : List.Forall₂ List.Perm ys zs) : List.Forall₂ List.Perm xs zs := by
    induction xy generalizing zs with
    | nil => cases yz; exact List.Forall₂.nil
    | cons left _ ih =>
      cases yz with
      | cons right more => exact List.Forall₂.cons (left.trans right) (ih more)
  exact trans order (transportedBanks_perm h)

end

end DepthReduction.Uniform.TerminalMergeReceiver

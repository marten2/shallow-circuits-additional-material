module

public import DepthReduction.PairDataRows

/-! # Reassembling the ordered extracted site operators into the old banks -/

@[expose] public section
namespace DepthReduction.Paper.Composition.RoundState
open Circuit Circuit.OrderedData Circuit.ExtractionClifford Circuit.TerminalChain
open Pairing Pairing.RoundLayout OccurrenceGraph NativeBank Slots
noncomputable section
variable (s : RoundState)
local notation "V" => Site s.chain.banks

def siteQuery (v : V) (i : Fin (term s.chain.banks v).length) := s.entranceData ⟨v,i⟩
def siteX (v : V) := s.roundMask v.1.val ∘ s.siteQuery v
def coordAll (e : Fin k → Bool) := (List.finRange k).all e

noncomputable def extractedRow (r : s.fresh.Wire → Bool) (v : V) :=
  readSite (s.siteQuery v) (s.siteX v) (s.rowControl r v) (s.rowOffset r v) coordAll

noncomputable def signedRow (v : V) := conjugateSign (s.upTo v.1) (s.siteQuery v) coordAll

private theorem controls_word (r : s.fresh.Wire → Bool) (v : V) (ψ : Ket s.old.Wire) :
    word (siteAxes (s.siteQuery v) (s.siteX v) (List.finRange _)) (s.rowControl r v) ψ = word (s.rowAxes v) r ψ := by
  have go (is : List (Fin (term s.chain.banks v).length)) (φ : Ket s.old.Wire) :
      word (siteAxes (s.siteQuery v) (s.siteX v) is) (s.rowControl r v) φ =
      word (is.map fun i => s.terminalAxis ⟨v,i⟩) r φ := by
    induction is generalizing φ with
    | nil => rfl
    | cons i rest ih => exact ih _
  exact go _ _

theorem extracted_frame (r : s.fresh.Wire → Bool) (v : V) (ψ : Ket s.old.Wire) :
    s.extractedRow r v (word (s.priorAxes v) r ψ) = word (s.priorAxes v ++ s.rowAxes v) r (s.signedRow v ψ) := by
  rw [word_append,←controls_word]
  exact local_contract (s.upTo v.1) (s.roundMask v.1) (s.upTo_basis v.1) _ _ _ _ _ _

private theorem framed_rows (r : s.fresh.Wire → Bool) (vs earlier : List V)
    (pos : RoundEntrance.sites s.chain.banks = earlier ++ vs) (ψ : Ket s.old.Wire) :
    vs.foldl (fun φ v => s.extractedRow r v φ) (word (earlier.flatMap s.rowAxes) r ψ) =
      word s.outputAxes r (vs.foldl (fun φ v => s.signedRow v φ) ψ) := by
  induction vs generalizing earlier ψ with
  | nil =>
    have order : earlier = RoundEntrance.sites s.chain.banks := by simpa using pos.symm
    rw [order]; rfl
  | cons v vs ih =>
    have earlier' : v ∉ earlier := by
      have nd := RoundEntrance.sites_nodup s.chain.banks
      rw [pos] at nd
      exact fun h => nd.disjoint h (List.mem_cons_self ..)
    have pre : s.priorAxes v = earlier.flatMap s.rowAxes := by
      rw [priorAxes,pos,List.takeWhile_append_of_pos]
      · simp
      · intro a ha; exact bne_iff_ne.mpr (fun e => earlier' (e ▸ ha))
    change vs.foldl _ (s.extractedRow r v (word _ r ψ)) = _
    rw [←pre,extracted_frame,pre]
    have ext : (earlier++[v]).flatMap s.rowAxes = earlier.flatMap s.rowAxes ++ s.rowAxes v := by simp
    rw [←ext]
    exact ih (earlier++[v]) (by simpa using pos) _

private theorem rays (j : Fin s.chain.banks.length) (vs : List V) (atBank : ∀ v ∈ vs, v.1 = j)
    (ψ : Ket s.old.Wire) :
    vs.foldl (fun φ v => s.signedRow v φ) ψ =
      run (Inverse.program (s.upTo j)) (NativeBank.action (vs.map s.rowTerm) (run (s.upTo j) ψ)) := by
  induction vs generalizing ψ with
  | nil =>
    have one (φ : Ket s.old.Wire) : NativeBank.action [] φ = φ := by funext y; simp [NativeBank.action,Bank.eval,Slots.phase]
    simp only [List.map_nil,List.foldl_nil,one,Inverse.cancel]
  | cons v vs ih =>
    have eq := atBank v (by simp)
    have gone : run (s.upTo j) (s.signedRow v ψ) = phaseLinear
        (fun y => Slots.phase (coordAll (y ∘ s.siteQuery v))) (run (s.upTo j) ψ) := by
      simp only [signedRow,conjugateSign,LinearMap.comp_apply,linearRun_apply,eq,undo]
    rw [List.foldl_cons,ih (fun a ha => atBank _ (List.mem_cons_of_mem _ ha)),gone]
    apply congrArg
    funext y
    have coords : coordAll (y ∘ s.siteQuery v) = (s.rowTerm v).all y := by rw [rowTerm,List.all_map]; rfl
    change Slots.phase (Bank.eval (vs.map s.rowTerm) y) *
      (Slots.phase (coordAll (y ∘ s.siteQuery v)) * _) = Slots.phase (xor ((s.rowTerm v).all y) (Bank.eval (vs.map s.rowTerm) y)) * _
    rw [coords]
    cases (s.rowTerm v).all y <;> cases Bank.eval (vs.map s.rowTerm) y <;> simp [Slots.phase]

private theorem one_bank (j : Fin s.chain.banks.length) (ψ : Ket s.old.Wire) :
    (s.rowSites j).foldl (fun φ v => s.signedRow v φ) ψ =
      run (Inverse.program (s.upTo j)) (NativeBank.action (s.oldStep j).bank (run (s.upTo j) ψ)) := by
  apply rays
  simp [rowSites]

private theorem signed_steps (js : List (Fin s.chain.banks.length)) (t : ℕ)
    (order : ∀ i : Fin js.length, (js.get i).val = t+i.val) (ψ : Ket s.old.Wire) :
    (js.flatMap s.rowSites).foldl (fun φ v => s.signedRow v φ) ψ =
      conjugatedBanks (s.upTo t) (js.map s.oldStep) ψ := by
  induction js generalizing t ψ with
  | nil => rfl
  | cons j js ih =>
    have head : j.val = t := by simpa using order 0
    rw [List.flatMap_cons,List.foldl_append,one_bank,ih (t+1) (fun i => by simpa [Nat.add_assoc,Nat.add_comm 1] using order i.succ)]
    simp only [List.map_cons,conjugatedBanks,upTo,oldStep,head]

theorem extracted_data (r : s.fresh.Wire → Bool) (ψ : Ket s.old.Wire) :
    (RoundEntrance.sites s.chain.banks).foldl (fun φ v => s.extractedRow r v φ) ψ =
      word s.outputAxes r (conjugatedBanks [] s.steps ψ) := by
  have one := s.framed_rows r (RoundEntrance.sites s.chain.banks) [] rfl ψ
  change _ = _ at one
  calc _ = word s.outputAxes r ((RoundEntrance.sites s.chain.banks).foldl (fun φ v => s.signedRow v φ) ψ) := one
       _ = _ := by
          apply congrArg
          rw [actual_old_steps,List.ofFn_eq_map]
          exact s.signed_steps (List.finRange _) 0 (by intro i; simp) ψ

end
end DepthReduction.Paper.Composition.RoundState

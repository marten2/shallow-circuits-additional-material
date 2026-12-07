module

public import DepthReduction.Uniform.ShorCRTTruthSelect
public import DepthReduction.Uniform.ShorResidueBankNumbering

/-! # Cross-site placement of the native CRT truth selectors -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTTruthBank

open Circuit NativeBank ShorUniform
open ShorCRTTruthSelect ShorRawCRTArm ShorResidueSource
open ShorCRTEqualityFlags (Address Candidate)
open ShorManySum (sourceArms)
open Exact.PlacedReversibleRows
open Exact.VasconcelosWideCircuit (relabel_basis)

set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

abbrev Residues (src : Source) := Fin (sourceArms src) × Fin (lookupColumns src)
abbrev Output (wide : Bool) (src : Source) := Fin (sourceArms src) × Fin (digits wide src)
abbrev BankData (wide : Bool) (src : Source) := Residues src ⊕ Output wide src
abbrev BankWork (wide : Bool) (src : Source) := Fin (sourceArms src) × Work (addressWidth src) (digits wide src)
abbrev BankWires (wide : Bool) (src : Source) := BankData wide src ⊕ BankWork wide src
abbrev RowWires (wide : Bool) (src : Source) := Wires (addressWidth src) (digits wide src)

/-- The short address is read directly from the low wires of the sorted residue bank.
Higher residue bits and every other site's registers are spectators. -/
def sitePorts (wide : Bool) (src : Source) :
    (Σ _ : Fin (sourceArms src), RowWires wide src) ↪ BankWires wide src where
  toFun
    | ⟨i,.inl (.inl k)⟩ => .inl (.inl (i,Fin.castLE (addressWidth_le src) k))
    | ⟨i,.inl (.inr j)⟩ => .inl (.inr (i,j))
    | ⟨i,.inr w⟩ => .inr (i,w)
  inj' := by
    rintro ⟨i,(a|a)|a⟩ ⟨j,(b|b)|b⟩ h
    · obtain ⟨rfl,z⟩ := Prod.mk.inj (Sum.inl.inj (Sum.inl.inj h))
      have e : a = b := Fin.ext (congrArg (fun u : Fin (lookupColumns src) => u.val) z)
      subst b
      rfl
    · cases Sum.inl.inj h
    · cases h
    · cases Sum.inl.inj h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inl.inj h))
      rfl
    · cases h
    · cases h
    · cases h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj h)
      rfl

noncomputable def program (wide : Bool) (src : Source) : Program (BankWires wide src) :=
  FamilyPreparation.program (fun _ : Fin (sourceArms src) => RowWires wide src)
    (sitePorts wide src) (List.finRange _) (List.nodup_finRange _)
    (fun s => ShorCRTTruthSelect.program (sourceTable wide src s))

def low (src : Source) (x : Residues src → Bool) (s : Fin (sourceArms src)) :
    Fin (addressWidth src) → Bool :=
  fun i => x (s,Fin.castLE (addressWidth_le src) i)

noncomputable def result (wide : Bool) (src : Source) (x : Residues src → Bool) (j : Output wide src) : Bool :=
  sourceTable wide src j.1 (index (low src x j.1),j.2)

private theorem rowPresent {wide : Bool} {src : Source} (s : Fin (sourceArms src)) (j : RowWires wide src) :
    ∃ q : FamilyPreparation.Bundle (fun _ : Fin (sourceArms src) => RowWires wide src) (List.finRange _),
      FamilyPreparation.index (fun _ : Fin (sourceArms src) => RowWires wide src) (List.finRange _) q = ⟨s,j⟩ := by
  have fact (is : List (Fin (sourceArms src))) (mem : s ∈ is) :
      ∃ q : FamilyPreparation.Bundle (fun _ : Fin (sourceArms src) => RowWires wide src) is,
        FamilyPreparation.index (fun _ : Fin (sourceArms src) => RowWires wide src) is q = ⟨s,j⟩ := by
    induction is with
    | nil => simp at mem
    | cons i is ih =>
      rcases List.mem_cons.mp mem with rfl|mem
      · exact ⟨.inl j,rfl⟩
      · obtain ⟨q,hq⟩ := ih mem
        exact ⟨.inr q,hq⟩
  exact fact _ (List.mem_finRange _)

theorem program_basis (wide : Bool) (src : Source) (x : Residues src → Bool) (out : Output wide src → Bool) :
    run (program wide src) (basis (Sum.elim (Sum.elim x out) (fun _ => false))) =
      basis (Sum.elim (Sum.elim x (fun j => xor (out j) (result wide src x j))) (fun _ => false)) := by
  unfold program
  apply Exact.PlacedReversibleRows.run_basis
  · intro s
    have same (y : Output wide src → Bool) :
        (fun j => Sum.elim (Sum.elim x y) (fun _ => false) (sitePorts wide src ⟨s,j⟩)) =
          state (low src x s) (fun i => y (s,i)) (fun _ => false) (fun _ => false) := by
      funext j
      rcases j with (j|j)|((j|j)|(j|j)) <;> rfl
    rw [same,same]
    exact ShorCRTTruthSelect.program_basis (sourceTable wide src s) (low src x s) (fun i => out (s,i))
  · intro j
    rcases j with ⟨(j|j)|j,off⟩
    · rfl
    · obtain ⟨q,hq⟩ := rowPresent j.1 (Sum.inl (Sum.inr j.2) : RowWires wide src)
      exact (off ⟨q,by
        change sitePorts wide src (FamilyPreparation.index _ _ q) = _
        rw [hq]
        rfl⟩).elim
    · rfl

noncomputable def move (wide : Bool) (src : Source) (x : BankData wide src → Bool) : BankData wide src → Bool :=
  Sum.elim (x ∘ Sum.inl) (fun j => xor (x (.inr j)) (result wide src (x ∘ Sum.inl) j))

theorem move_involutive (wide : Bool) (src : Source) : Function.Involutive (move wide src) := by
  intro x
  funext j
  rcases j with j|j
  · rfl
  · let bit := result wide src (x ∘ Sum.inl) j
    change xor (xor (x (.inr j)) bit) bit = x (.inr j)
    simp

theorem program_clean (wide : Bool) (src : Source) (ψ : Ket (BankData wide src)) :
    run (program wide src) (cleanInput (A := BankWork wide src) ψ) =
      cleanInput (ψ ∘ move wide src) := by
  refine of_basis (program wide src) (move_involutive wide src).toPerm (fun x => ?_) ψ
  rw [clean_basis,clean_basis]
  have z (y : BankData wide src → Bool) : zeroExtend (A := BankWork wide src) y =
      Sum.elim (Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr)) (fun _ => false) := by
    funext j
    rcases j with (i|i)|i <;> rfl
  rw [z,z,program_basis]
  rfl

theorem program_depth (wide : Bool) (src : Source) :
    depth (program wide src) ≤ 40*ShorCountingReadout.height (addressWidth src)+65 := by
  unfold program
  exact FamilyPreparation.program_depth _ _ _ _ _ _
    (fun s _ => ShorCRTTruthSelect.program_depth (sourceTable wide src s))

def workWidth (n d : ℕ) :=
  2^n+(2^n*(n+1)+2^n*ShorCountingReadout.nodes (ShorCountingReadout.height n))+(2^n*d+2^n*d)

def workChart (n d : ℕ) : Work n d ≃ Fin (workWidth n d) :=
  (Equiv.sumCongr
    ((Equiv.sumCongr (Equiv.refl _)
        ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv)
    finSumFinEquiv).trans finSumFinEquiv

def width (wide : Bool) (src : Source) :=
  sourceArms src*lookupColumns src + sourceArms src*digits wide src +
    sourceArms src*workWidth (addressWidth src) (digits wide src)

/-- The input rows, answer rows and site-private work are each contiguous
row-major banks. The exponent can be appended as a common spectator. -/
def chart (wide : Bool) (src : Source) : BankWires wide src ≃ Fin (width wide src) :=
  (Equiv.sumCongr ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)
    ((Equiv.prodCongr (Equiv.refl _) (workChart (addressWidth src) (digits wide src))).trans
      finProdFinEquiv)).trans finSumFinEquiv

theorem chart_input (wide : Bool) (src : Source) (s : Fin (sourceArms src)) (k : Fin (lookupColumns src)) :
    (chart wide src (.inl (.inl (s,k)))).val = s.val*lookupColumns src+k.val := by
  change k.val+lookupColumns src*s.val = _
  ring

theorem chart_output (wide : Bool) (src : Source) (s : Fin (sourceArms src)) (j : Fin (digits wide src)) :
    (chart wide src (.inl (.inr (s,j)))).val =
      sourceArms src*lookupColumns src+s.val*digits wide src+j.val := by
  change sourceArms src*lookupColumns src+(j.val+digits wide src*s.val) = _
  ring

theorem chart_work (wide : Bool) (src : Source) (s : Fin (sourceArms src))
    (j : Work (addressWidth src) (digits wide src)) :
    (chart wide src (.inr (s,j))).val = sourceArms src*lookupColumns src+sourceArms src*digits wide src+
      s.val*workWidth (addressWidth src) (digits wide src)+(workChart _ _ j).val := by
  change sourceArms src*lookupColumns src+sourceArms src*digits wide src+
    ((workChart _ _ j).val+workWidth (addressWidth src) (digits wide src)*s.val)=_
  ring

noncomputable def flatProgram (wide : Bool) (src : Source) : Program (Fin (width wide src)) :=
  (program wide src).map (Layer.rename (chart wide src).toEmbedding)

theorem flatProgram_clean (wide : Bool) (src : Source) (ψ : Ket (BankData wide src)) :
    run (flatProgram wide src) (relabel (chart wide src) (cleanInput (A := BankWork wide src) ψ)) =
      relabel (chart wide src) (cleanInput (ψ ∘ move wide src)) := by
  rw [flatProgram,rename_run,program_clean]

theorem flatProgram_depth (wide : Bool) (src : Source) :
    depth (flatProgram wide src) ≤ 40*ShorCountingReadout.height (addressWidth src)+65 := by
  rw [flatProgram,depth,List.length_map]
  exact program_depth wide src

theorem flatWidth_bound (wide : Bool) (src : Source) :
    width wide src ≤ sourceArms src*
      (lookupColumns src+digits wide src+
        2^addressWidth src*(5*(addressWidth src+1))+2*(2^addressWidth src*digits wide src)) := by
  let n := addressWidth src
  let d := digits wide src
  have card := Fintype.card_congr (workChart n d)
  rw [Fintype.card_fin] at card
  have full := ShorCRTTruthSelect.program_width n d
  simp only [Wires,Data,Address,Fintype.card_sum,Fintype.card_fin,card] at full
  have wb : workWidth n d ≤ 2^n*(5*(n+1))+2*(2^n*d) := by omega
  change sourceArms src*lookupColumns src+sourceArms src*d+sourceArms src*workWidth n d ≤ _
  rw [show sourceArms src*(lookupColumns src+d+
        2^n*(5*(n+1))+2*(2^n*d)) = sourceArms src*lookupColumns src+sourceArms src*d+
          sourceArms src*(2^n*(5*(n+1))+2*(2^n*d)) by ring]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ wb) _

end DepthReduction.Uniform.ShorCRTTruthBank

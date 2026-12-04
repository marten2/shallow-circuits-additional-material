module

public import DepthReduction.SeedNativeContraction
public import DepthReduction.PhysicalPairing
public import DepthReduction.RoundWidth

/-! # The native flagged source and its finite seed and pairing registers

Flag computation uses ordinary zero scratch. Relabeling this entire native
source to a finite ordinal makes the existing spatial seed applicable,
including to superpositions of the flag bits. All preparation widths are
then accounted for through the sequence of native passes.
-/

@[expose] public section
namespace DepthReduction.Paper.Composition.FlaggedSeed
open Circuit NativeBank Seed.Native Spatial Restoration
noncomputable section

variable {L F : Type} [DecidableEq L] [Fintype L] [DecidableEq F] [Fintype F]
variable (label : L → Flags F) (p : Program L)

abbrev Work := FlagEncoding.Work label p
abbrev Ambient := (L ⊕ Flags F) ⊕ Work label p

def number := Fintype.equivFin (Ambient label p)
def program := (FlagEncoding.compile label p).map (Layer.rename (number label p).toEmbedding)

theorem program_length : (program label p).length ≤ 474*p.length := by
  simpa only [program,List.length_map,depth] using (FlagEncoding.compile_cost label p).1

theorem ambient_card : Fintype.card (Ambient label p) ≤
    Fintype.card L + (1 + Fintype.card F) + 8*(p.map fun l => (FlagEncoding.ts l).length).sum := by
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,Fintype.card_unit]
  exact Nat.add_le_add_left (FlagEncoding.compile_cost label p).2 _

def flagPass : Pass (flagged label p) (source (program label p)) where
  resource := ⟨Work label p,inferInstance,inferInstance⟩
  layout := number label p
  prep := []
  before := []
  after := []
  transcript := basis fun _ => false
  correct ψ := by
    change run (program label p) (relabel (number label p) (tensor ψ (basis fun _ => false))) =
      relabel (number label p) (tensor (FlagEncoding.action label p ψ) (basis fun _ => false))
    rw [program,rename_run]
    apply congrArg (relabel (number label p))
    exact (congrArg (run (FlagEncoding.compile label p)) (clean_tensor (A := Work label p) ψ).symm).trans
      ((FlagEncoding.compile_exact label p ψ).trans (clean_tensor (A := Work label p) _))

theorem flagPass_cliffords : (flagPass label p).cliffords :=
  ⟨fun _ h => False.elim (List.not_mem_nil h),fun _ h => False.elim (List.not_mem_nil h)⟩

variable (q : Program (Fin k))

def rounds := passes (roundState q).chain.banks.length

theorem round_arity (j : ℕ) : ArityOK ((RoundState.advance^[j] (roundState q)).chain) := by
  rw [RoundState.chain_after]
  cases j with
  | zero =>
    exact fun t ht => Bank.degree_mono (Seed.emit_degree 0 (fun _ => []) _ (by simp [Bank.degreeLE]) t ht) (by decide)
  | succ j => rw [Function.iterate_succ_apply']; apply step_arity

theorem round_local (j : ℕ) :
    let c := (RoundState.advance^[j] (roundState q)).chain
    CutLocal c.banks c.cut := by
  dsimp only
  rw [RoundState.chain_after]
  cases j with
  | zero => exact Seed.emit_local _
  | succ j => rw [Function.iterate_succ_apply']; apply Pairing.rewrite_local

theorem final_chain : ((RoundState.advance^[rounds q] (roundState q)).chain) =
    ActiveChain.generated q := by
  rw [RoundState.chain_after]
  change step^[passes (sourceChain _).banks.length] (sourceChain (q.map Seed.ofPhysical)) = _
  rw [←actual_chain]; rfl

def preparationDepth :=
  max GeneralClifford.depthBound (Catalyst.SignResource.depthBudget 12 + Pairing.RoundLayout.blockDepthBound)

def preparationDepthBound :=
  max GeneralClifford.depthBound (Catalyst.SignResource.siteDepthLimit + Pairing.RoundLayout.blockDepthBound)

/-- The preparation depth as an explicit number of native layers. -/
theorem preparationDepth_le : preparationDepth ≤ preparationDepthBound :=
  max_le_max (le_refl _) (Nat.add_le_add_right Catalyst.SignResource.depthBudget_small _)

/-- Undo the sign resource, block, and write stages with their
own circuits. The source encoder has a separate inverse budget. -/
def unpreparationDepth :=
  max (4 * GeneralClifford.depthBound) (Catalyst.SignResource.undoBudget 12 + Pairing.RoundLayout.unblockDepthBound)

def unpreparationDepthBound :=
  max (4 * GeneralClifford.depthBound) (Catalyst.SignResource.siteDepthLimit + Pairing.RoundLayout.unblockDepthBound)

theorem unpreparationDepth_le : unpreparationDepth ≤ unpreparationDepthBound :=
  max_le_max (le_refl _) (Nat.add_le_add_right Catalyst.SignResource.undoBudget_small _)

/-- Preparing all fresh registers and returning them to zero. -/
def roundTripDepth := preparationDepth + unpreparationDepth

def roundTripDepthBound := preparationDepthBound + unpreparationDepthBound

theorem roundTripDepth_le : roundTripDepth ≤ roundTripDepthBound :=
  Nat.add_le_add preparationDepth_le unpreparationDepth_le

/-- Fresh registers retained after the requested number of physical pairing passes. -/
noncomputable def pairingSpaceAfter (c : ActiveChain) (r : ℕ) :=
  ∑ j ∈ Finset.range r, let q := step^[j] c; Fintype.card (Pairing.RoundLayout.Fresh q.banks q.cut)

/-- Restore after any physically verified stopping time with at most four banks. -/
theorem from_encoded_after (encoded : Pass (flagged label p) (source q)) (he : encoded.cliffords)
    (prep : depth encoded.prep ≤ GeneralClifford.depthBound)
    (r limit : ℕ) (lim : limit ≤ 4)
    (terminal : (RoundState.advance^[r] (roundState q)).chain.banks.length ≤ limit)
    (branches : ∀ j : Fin r, (RoundState.advance^[j.val] (roundState q)).BasisBranches) :
    let c := (RoundState.advance^[r] (roundState q)).chain
    let size := 12*c.sites + k + Fintype.card (Fresh k q.length) + pairingSpaceAfter (roundState q).chain r
    ∃ (a : Register) (circuit : Program (L ⊕ a.Wire)), Clean circuit (run p) ∧
      depth circuit ≤ roundTripDepth + compiledDepthBound limit ∧
      Fintype.card (L ⊕ a.Wire) ≤ 205*size + 258*size^2 + 25*c.sites := by
  obtain ⟨record,seed⟩ := native_contracts q
  let st := roundState q
  let enc : Pass (flagged label p) (source q) :=
    {encoded with unprep := Inverse.program encoded.prep, restores := Inverse.cancel _ _}
  let init := (Chain.first enc).snoc (Spatial.pass q record seed)
  have hc : init.cliffords := ⟨he,pass_cliffords q record seed⟩
  have seedDepth := pass_depth q record seed
  have hd : init.prepDepths.foldr max 0 ≤ preparationDepth := by
    change max (depth (pass q record seed).prep) (max (depth encoded.prep) 0) ≤ _
    rw [Nat.max_zero]
    exact max_le (seedDepth.trans ((by decide : 7 ≤ GeneralClifford.depthBound).trans (Nat.le_max_left ..)))
      (prep.trans (Nat.le_max_left ..))
  have hu : init.unprepDepths.foldr max 0 ≤ unpreparationDepth := by
    change max (depth (Inverse.program (pass q record seed).prep))
      (max (depth (Inverse.program encoded.prep)) 0) ≤ _
    rw [Nat.max_zero,Inverse.depth_program,Inverse.depth_program]
    exact max_le (le_trans (Nat.mul_le_mul_left _ (seedDepth.trans
      (by decide : 7 ≤ GeneralClifford.depthBound))) (Nat.le_max_left ..))
      (le_trans (Nat.mul_le_mul_left _ prep) (Nat.le_max_left ..))
  let passAt (i : Fin r) := (RoundState.advance^[i.val] st).physicalOfBranches (branches i)
  have dep (i : Fin r) : depth (passAt i).prepare ≤ preparationDepth :=
    ((RoundState.advance^[i.val] st).physicalOfBranches_depth _ 12 (round_arity q i.val)).trans (Nat.le_max_right ..)
  have und (i : Fin r) : depth (passAt i).unprepare ≤ unpreparationDepth :=
    ((RoundState.advance^[i.val] st).physicalOfBranches_undepth _ 12 (round_arity q i.val)).trans (Nat.le_max_right ..)
  obtain ⟨chain,cliff,bound,ubound,work⟩ :=
    st.build init hc preparationDepth hd unpreparationDepth hu r passAt dep und
  let last := RoundState.advance^[r] st
  have bounded : last.chain.Bounded := ⟨terminal.trans lim,round_arity q r⟩
  obtain ⟨a,circuit,correct,depthBound,width⟩ := certified_retained_banks label p last.chain bounded limit terminal last.spectators chain cliff
  refine ⟨a,circuit,correct,depthBound.trans
    (Nat.add_le_add_right (Nat.add_le_add bound ubound) _),width.trans ?_⟩
  have counts : (∑ i : Fin r, Fintype.card (RoundState.advance^[i.val] st).fresh.Wire) = pairingSpaceAfter st.chain r := by
    rw [pairingSpaceAfter,← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro j _
    exact congrArg (fun (c : ActiveChain) => Fintype.card (Pairing.RoundLayout.Fresh c.banks c.cut)) (st.chain_after j.val)
  have startWidth : init.resourceWidths.sum =
      Fintype.card (Fresh k q.length) + Fintype.card encoded.resource.Wire := by
    change Fintype.card (Fresh k q.length) + (Fintype.card encoded.resource.Wire + 0) = _
    rw [Nat.add_zero]
  rw [counts,startWidth] at work
  have total := final_width label p chain
  change Fintype.card (last.chain.Register ⊕ last.spectators.Wire) = _ at total
  rw [Fintype.card_sum,work] at total
  have initial : k =
      Fintype.card L + Fintype.card F + 1 + Fintype.card encoded.resource.Wire := by
    have card := Fintype.card_congr encoded.layout
    change Fintype.card ((L ⊕ Flags F) ⊕ encoded.resource.Wire) = Fintype.card (Fin k) at card
    simp only [Flags,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin] at card
    omega
  change 205 * (12*last.chain.sites + Fintype.card last.spectators.Wire) +
    258 * (12*last.chain.sites + Fintype.card last.spectators.Wire)^2 + 25*last.chain.sites ≤ _
  let m := k + Fintype.card (Fresh k q.length) + pairingSpaceAfter st.chain r
  have lim : Fintype.card last.spectators.Wire ≤ m := by dsimp [m]; omega
  have hsize : 12 * last.chain.sites + Fintype.card last.spectators.Wire ≤
      12*last.chain.sites + k +
        Fintype.card (Fresh k q.length) + pairingSpaceAfter st.chain r := by
    dsimp [m] at lim; omega
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hsize)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsize _))) (le_refl _)

theorem from_encoded (encoded : Pass (flagged label p) (source q)) (he : encoded.cliffords)
    (prep : depth encoded.prep ≤ GeneralClifford.depthBound)
    (branches : ∀ j : Fin (rounds q), (RoundState.advance^[j.val] (roundState q)).BasisBranches) :
    let c := ActiveChain.generated q
    let size := 12*c.sites + k + Fintype.card (Fresh k q.length) + pairingSpace (roundState q).chain
    ∃ (a : Register) (circuit : Program (L ⊕ a.Wire)), Clean circuit (run p) ∧
      depth circuit ≤ roundTripDepth + compiledDepthBound 4 ∧
      Fintype.card (L ⊕ a.Wire) ≤ 205*size + 258*size^2 + 25*c.sites := by
  have count : (RoundState.advance^[rounds q] (roundState q)).chain.banks.length ≤ 4 := by
    rw [final_chain]; exact (ActiveChain.generated_bounds q).1
  have h := from_encoded_after label p q encoded he prep (rounds q) 4 (by decide) count branches
  rw [final_chain] at h
  exact h

/-- Instantiate the reduction with the native clean-scratch flag compiler. -/
theorem reduction (branches : ∀ j : Fin (rounds (program label p)),
    (RoundState.advance^[j.val] (roundState (program label p))).BasisBranches) :
    let k := Fintype.card (Ambient label p)
    let q := program label p
    let c := ActiveChain.generated q
    let size := 12*c.sites + k + Fintype.card (Fresh k q.length) + pairingSpace (roundState q).chain
    ∃ (a : Register) (circuit : Program (L ⊕ a.Wire)), Clean circuit (run p) ∧
      depth circuit ≤ roundTripDepth + compiledDepthBound 4 ∧
      Fintype.card (L ⊕ a.Wire) ≤ 205*size + 258*size^2 + 25*c.sites :=
  from_encoded label p (program label p) (flagPass label p) (flagPass_cliffords label p) (Nat.zero_le _) branches

end
end DepthReduction.Paper.Composition.FlaggedSeed

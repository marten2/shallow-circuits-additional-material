module

public import DepthReduction.Efficient.CodeSeed
public import DepthReduction.Efficient.FactoryCompile
public import DepthReduction.Efficient.CodedContraction

/-! # Native compilation of the coded resource

The binary seed creates the two Bell copies and each one-hot mask row.
A linear parity of the selected physical columns erases the seed. The
controlled reflection belongs to the phase of the encoded word.
-/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Encoded
open Circuit Bank CoherentWrite NativeBank ResourceEncoding
open Catalyst.SignResource SiteCompiler
open CodeSeed (controlledEncode controlledEncodeRows controlledEraseRows
  controlledEncodeRows_degree controlledEraseRows_linear controlledEncodeRows_exact
  controlledEraseRows_exact)

abbrev Seed (k : ℕ) := CodeSeed.ControlledWire (k+1)
abbrev Site (k : ℕ) := CodeSeed.ControlledColumn (k+1)

def resetRows (k : ℕ) (i : Seed k) : Poly (Seed k) := lit i

theorem resetRows_exact (k : ℕ) (x : Bits (Seed k)) :
    values (resetRows k) x = x := by
  funext i
  exact eval_lit _ _

theorem decoder (k : ℕ) : Function.LeftInverse
    (values (resetRows k) ∘ values (controlledEraseRows (k+1)))
    (values (controlledEncodeRows (k+1))) := by
  intro x
  change values (resetRows k) (values (controlledEraseRows (k+1))
    (values (controlledEncodeRows (k+1)) x)) = x
  rw [resetRows_exact,show values (controlledEncodeRows (k+1)) x = _ from controlledEncodeRows_exact _ x]
  exact controlledEraseRows_exact _ _

noncomputable instance seedEq (k : ℕ) : DecidableEq (Seed k) := inferInstance
instance siteEq (k : ℕ) : DecidableEq (Site k) := Catalyst.SignResource.physicalEq k

variable {P : Type} [DecidableEq P] [Fintype P]

abbrev Work (k : ℕ) (phases : P → Poly (Seed k)) :=
  FactoryWork (controlledEncodeRows (k+1)) (controlledEraseRows (k+1)) (resetRows k) phases

noncomputable instance workEq (k : ℕ) (phases : P → Poly (Seed k)) :
    DecidableEq (Work k phases) := by
  unfold Work FactoryWork
  exact @instDecidableEqSum _ _ inferInstance
    (Compressed.workEq (controlledEncodeRows (k+1)) (controlledEraseRows (k+1)) (resetRows k))

noncomputable instance workFinite (k : ℕ) (phases : P → Poly (Seed k)) :
    Fintype (Work k phases) := by
  unfold Work FactoryWork
  exact @instFintypeSum _ _ inferInstance
    (Compressed.workFin (controlledEncodeRows (k+1)) (controlledEraseRows (k+1)) (resetRows k))

noncomputable def prepare (k : ℕ) (phases : P → Poly (Seed k)) :
    Program ((Seed k ⊕ Site k) ⊕ Work k phases) :=
  prepareCode (controlledEncodeRows (k+1)) (controlledEraseRows (k+1)) (resetRows k) phases

noncomputable def unprepare (k : ℕ) (phases : P → Poly (Seed k)) :
    Program ((Seed k ⊕ Site k) ⊕ Work k phases) :=
  unprepareCode (controlledEncodeRows (k+1)) (controlledEraseRows (k+1)) (resetRows k) phases

theorem depth_small (k : ℕ) (hi : k+1 ≤ 10) (phases : P → Poly (Seed k))
    (hp : ∀ j, degreeLE (phases j) 28) :
    depth (prepare k phases) ≤ 264 ∧ depth (unprepare k phases) ≤ 270 :=
  codeDepth (controlledEncodeRows (k+1)) (controlledEraseRows (k+1)) (resetRows k) phases
    (fun j => degree_mono (controlledEncodeRows_degree _ j) (by omega))
    (controlledEraseRows_linear (k+1)) (fun _ => degree_lit _) hp

theorem depth_twelve (k : ℕ) (hi : k+1 ≤ 12) (phases : P → Poly (Seed k))
    (hp : ∀ j, degreeLE (phases j) 100) :
    depth (prepare k phases) ≤ 344 ∧ depth (unprepare k phases) ≤ 350 := by
  have h := codeDepthFor (controlledEncodeRows (k+1)) (controlledEraseRows (k+1))
    (resetRows k) phases 12 100
    (fun j => degree_mono (controlledEncodeRows_degree _ j) (max_le hi (by decide)))
    (controlledEraseRows_linear (k+1)) (fun _ => degree_lit _) hp
  exact ⟨h.1.trans (by decide), h.2.trans (by decide)⟩

theorem unprepare_exact (k : ℕ) (phases : P → Poly (Seed k)) (ψ : Ket (Seed k ⊕ Site k)) :
    run (unprepare k phases) (run (prepare k phases) (cleanInput ψ)) = cleanInput ψ :=
  unprepareCode_exact (controlledEncodeRows (k+1)) (controlledEraseRows (k+1)) (resetRows k) phases ψ

/-- The phase of an encoded word is evaluated on its reflected positions. -/
noncomputable def reflectedPhase (k : ℕ) (x : Bits (Seed k)) : ℂ :=
  totalPhase (k+1) (∑ i : Rows k,
    siteReflect (x ∘ Sum.inl) (CodeSeed.physicalSeedEquiv (k+1) (x ∘ Sum.inr)).val i)

/-- The prepared amplitude when the supplied phase rows implement the
reflected lookup on the binary seed. -/
theorem prepare_basis_exact (k : ℕ) (phases : P → Poly (Seed k))
    (phase_eq : ∀ x, phaseWeight phases x = reflectedPhase k x) :
    run (prepare k phases)
      (cleanInput (cleanInput (A := Site k) (basis (fun _ : Seed k => false)))) =
      cleanInput (∑ x : Bits (Seed k),
        (Slots.scale^Fintype.card (Seed k) * reflectedPhase k x) •
        basis (outputWord (A := Seed k) (controlledEncode (k+1) x))) := by
  rw [prepare,prepareCode_exact _ _ _ _ (decoder k)]
  simp_rw [phase_eq,show ∀ x, values (controlledEncodeRows (k+1)) x = controlledEncode (k+1) x
    from controlledEncodeRows_exact (k+1)]

/-- The natural normalization after separating the Bell controls and the
independent coefficients of the coded tuple. -/
noncomputable def normalization (k : ℕ) : ℂ :=
  Slots.scale^Fintype.card (CodeSeed.Wire (Fin (k+1)) (lowPlanes (k+1)) (k+1))

theorem seed_normalization (k : ℕ) :
    Slots.scale^Fintype.card (Seed k) = Slots.scale^(k+1) * normalization k := by
  simp [Seed,CodeSeed.ControlledWire,normalization,Fintype.card_sum,pow_add]

/-- Separate the Bell control values and the codeword tuple. -/
noncomputable def seedEquiv (k : ℕ) :
    Bits (Seed k) ≃ {t : DataPosition k // physicalCode (k+1) t.2} where
  toFun x := ⟨(x ∘ Sum.inl,(CodeSeed.physicalSeedEquiv (k+1) (x ∘ Sum.inr)).val),
    (CodeSeed.physicalSeedEquiv (k+1) (x ∘ Sum.inr)).property⟩
  invFun t := Sum.elim t.val.1 ((CodeSeed.physicalSeedEquiv (k+1)).symm ⟨t.val.2,t.property⟩)
  left_inv x := by
    funext i
    cases i with
    | inl j => rfl
    | inr a =>
      change (CodeSeed.physicalSeedEquiv (k+1)).symm
        (CodeSeed.physicalSeedEquiv (k+1) (x ∘ Sum.inr)) a = _
      rw [Equiv.symm_apply_apply]
      rfl
  right_inv t := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change (CodeSeed.physicalSeedEquiv (k+1)
        ((CodeSeed.physicalSeedEquiv (k+1)).symm ⟨t.val.2,t.property⟩)).val = _
      rw [Equiv.apply_symm_apply]

noncomputable def imageTerm (k : ℕ) (t : DataPosition k) : Ket (Seed k ⊕ Site k) :=
  (Slots.scale^(k+1) * codedAmplitude k (normalization k) (siteReflect t.1 t.2)) •
    basis (outputWord (A := Seed k) (physicalWord k t.1 t.2))

private theorem reindex_basis (k : ℕ) :
    (∑ x : Bits (Seed k), (Slots.scale^Fintype.card (Seed k) * reflectedPhase k x) •
        basis (outputWord (A := Seed k) (controlledEncode (k+1) x))) =
      ∑ t : DataPosition k, imageTerm k t := by
  classical
  let supported := Finset.univ.filter (fun t : DataPosition k => physicalCode (k+1) t.2)
  have restricted : (∑ t ∈ supported, imageTerm k t) = ∑ t, imageTerm k t := by
    apply Finset.sum_filter_of_ne
    intro t _ nz
    by_contra outside
    have outside' : ¬ physicalCode (k+1) (siteReflect t.1 t.2) :=
      fun h => outside ((physicalCode_site_reflect k t.1 t.2).mp h)
    exact nz (by simp [imageTerm,codedAmplitude,outside'])
  have sub : (∑ t ∈ supported, imageTerm k t) =
      ∑ t : {t : DataPosition k // physicalCode (k+1) t.2}, imageTerm k t.val :=
    Finset.sum_subtype supported (by simp [supported]) _
  rw [← restricted,sub,← Equiv.sum_comp (seedEquiv k)]
  apply Finset.sum_congr rfl
  intro x _
  let t := seedEquiv k x
  have support : physicalCode (k+1) (siteReflect t.val.1 t.val.2) :=
    (physicalCode_site_reflect k t.val.1 t.val.2).mpr t.property
  change (Slots.scale^Fintype.card (Seed k) * totalPhase (k+1) (∑ m, siteReflect t.val.1 t.val.2 m)) •
    basis (outputWord (A := Seed k) (physicalWord k t.val.1 t.val.2)) = imageTerm k t.val
  rw [imageTerm,codedAmplitude,ite_eq_left support,seed_normalization,mul_assoc]

/-- Native preparation of the supported reflected site state. The phase-row
hypothesis is the exact classical lookup certificate on the seed. -/
theorem prepare_site_exact (k : ℕ) (phases : P → Poly (Seed k))
    (phase_eq : ∀ x, phaseWeight phases x = reflectedPhase k x) :
    run (prepare k phases)
      (cleanInput (cleanInput (A := Site k) (basis (fun _ : Seed k => false)))) =
      cleanInput (tensor (basis (fun _ : Seed k => false)) (siteState (codedAmplitude k (normalization k)))) := by
  rw [prepare_basis_exact k phases phase_eq,reindex_basis,siteState_basis_image]
  apply congrArg cleanInput
  funext z
  simp only [tensor,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have product := tensor_basis (fun _ : Seed k => false) (physicalWord k t.1 t.2)
  change basis (outputWord (A := Seed k) (physicalWord k t.1 t.2)) =
    tensor (basis (fun _ : Seed k => false)) (basis (physicalWord k t.1 t.2)) at product
  have point_product := congrFun product z
  simp only [imageTerm,Pi.smul_apply,smul_eq_mul,point_product,tensor]
  ring

/-- A reference exponent on the binary seed, evaluated on the reflected
physical tuple. Its residue is always less than eight. -/
noncomputable def referenceExponent (k : ℕ) (x : Bits (Seed k)) : ℕ :=
  exponent (k+1) ((∑ i : Rows k,
    siteReflect (x ∘ Sum.inl) (CodeSeed.physicalSeedEquiv (k+1) (x ∘ Sum.inr)).val i).val /
      2^lowPlanes (k+1))

/-- The complete truth-table phase encoder for the coded factory. Allocate
up to seven independent targets for the representative modulo eight. -/
noncomputable def referencePhaseRows (k : ℕ) : Fin 7 → Poly (Seed k) :=
  ResourceEncoding.rows fun x j => decide (j.val < referenceExponent k x)

private theorem phaseCopies (n : ℕ) (hn : n ≤ 7) :
    (∏ j : Fin 7, PhaseLayer.Kind.T.factor (decide (j.val < n))) = eighthRoot^n := by
  interval_cases n <;> simp [Fin.prod_univ_succ,PhaseLayer.Kind.factor,PhaseLayer.Kind.root,pow_succ,mul_assoc]

theorem referencePhase_exact (k : ℕ) (x : Bits (Seed k)) :
    phaseWeight (referencePhaseRows k) x = reflectedPhase k x := by
  have hn : referenceExponent k x ≤ 7 := by
    have h := Nat.mod_lt (((∑ i : Rows k,
      siteReflect (x ∘ Sum.inl) (CodeSeed.physicalSeedEquiv (k+1) (x ∘ Sum.inr)).val i).val /
        2^lowPlanes (k+1) % 2^quotientBits (k+1)).choose (lookupOrder (k+1))) (by decide : 0 < 8)
    exact Nat.le_of_lt_succ h
  have row := ResourceEncoding.rows_correct
    (fun x : Bits (Seed k) => fun j : Fin 7 => decide (j.val < referenceExponent k x)) x
  unfold phaseWeight referencePhaseRows
  rw [row]
  exact phaseCopies (referenceExponent k x) hn

/-- A native implementation of the coded preparation from a reference
lookup table, valid without a degree bound on the phase rows. -/
theorem prepare_reference_exact (k : ℕ) :
    run (prepare k (referencePhaseRows k))
      (cleanInput (cleanInput (A := Site k) (basis (fun _ : Seed k => false)))) =
      cleanInput (tensor (basis (fun _ : Seed k => false)) (siteState (codedAmplitude k (normalization k)))) :=
  prepare_site_exact k (referencePhaseRows k) (referencePhase_exact k)

end DepthReduction.Efficient.Factory.Encoded

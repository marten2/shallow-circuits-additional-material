module

public import DepthReduction.Efficient.FactoryCodePhaseBasics
public import DepthReduction.Efficient.FactoryDivisibility
public import DepthReduction.Efficient.FactoryPhaseRows

/-! # Controlled codeword phase

The weighted lookup on the physical Bell controls and the coefficient seed.
-/

@[expose] public section
namespace DepthReduction.Efficient.Factory
open CodeSeed Bank Circuit SiteCompiler

/-- Every high-plane mask contributes a single controlled parity literal. -/
noncomputable def highWeights (k : ℕ) (j : Fin k) : List (WeightedTerm (CodeLiteral k)) :=
  (Finset.univ : Finset (Finset (Fin k))).toList.map fun s =>
    ⟨signedWeight k (decide (s.card % 2 = 0)) (j.val - lowPlanes k), [Sum.inr (j,s)]⟩

noncomputable def planeWeights (k : ℕ) (j : Fin k) : List (WeightedTerm (CodeLiteral k)) :=
  if h : j.val < lowPlanes k then lowPlaneTerms k j.val Finset.univ (lowSources k j h)
  else highWeights k j

noncomputable def codeWeights (k : ℕ) : List (WeightedTerm (CodeLiteral k)) :=
  (Finset.univ : Finset (Fin k)).toList.flatMap (planeWeights k)

theorem codeWeights_bound (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 12)
    (t : WeightedTerm (CodeLiteral k)) (ht : t ∈ codeWeights k) :
    localBound t (lookupOrder k) := by
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp ht
  unfold planeWeights at hj
  split at hj
  · rename_i h
    exact lowPlaneTerms_bound k j.val lo hi h _ (by simp) _
      (lowSources_degree k j h) _ hj
  · obtain ⟨s,_,rfl⟩ := List.mem_map.mp hj
    exact highTerm_bound _ _ (by simp)

noncomputable def integerPlaneQuotient (k : ℕ) (j : Fin k) (x : ControlledWire k → Bool) : ℤ :=
  if h : j.val < lowPlanes k then
    lowPlaneQuotient k j.val Finset.univ (lowSources k j h)
      (fun b => eval (codeLiteralRows k b) x)
  else
    (2:ℤ)^(j.val-lowPlanes k) * ∑ s : Finset (Fin k),
      cubeSign s * (((controlledPlanes k x (point s)).getLsbD j.val).toNat : ℤ)

private theorem highOrientation {A : Type*} (e : ℕ) (s : Finset A) :
    signedInteger (decide (s.card % 2 = 0)) e = (2:ℤ)^e * cubeSign s := by
  simp only [signedInteger, cubeSign, neg_one_pow_eq_ite, Nat.even_iff]
  rcases Nat.mod_two_eq_zero_or_one s.card with h | h
  · have h' : (s.card+1)%2 = 1 := by omega
    simp [h,h']
  · have h' : (s.card+1)%2 = 0 := by omega
    simp [h,h']

private theorem weightSum_plane (k : ℕ) (j : Fin k) (x : ControlledWire k → Bool) :
    (weightSum (planeWeights k j) (fun b => eval (codeLiteralRows k b) x) :
      ZMod (2^quotientBits k)) = integerPlaneQuotient k j x := by
  unfold planeWeights integerPlaneQuotient
  split
  · exact lowPlaneTerms_correct _ _ _ _ _
  · rw [weightSum, highWeights,List.map_map,Finset.sum_map_toList,Nat.cast_sum]
    rw [Finset.mul_sum,Int.cast_sum]
    apply Finset.sum_congr rfl
    intro s _
    simp only [Function.comp_apply,List.all_cons,List.all_nil,Bool.and_true,codeLiteralRows_exact]
    cases hb : (controlledPlanes k x (point s)).getLsbD j.val
    · simp
    · simp [signedWeight_residue, highOrientation]

private theorem planeQuotient_exact (k : ℕ)
    (j : Fin k) (x : ControlledWire k → Bool) :
    (2:ℤ)^lowPlanes k * integerPlaneQuotient k j x =
      (2:ℤ)^j.val * ∑ s : Finset (Fin k),
        cubeSign s * (((controlledPlanes k x (point s)).getLsbD j.val).toNat : ℤ) := by
  unfold integerPlaneQuotient
  split
  · rename_i h
    have eq : (Finset.univ : Finset (Fin k)).powerset = (Finset.univ : Finset (Finset (Fin k))) := by
      ext s
      simp
    have he := lowPlaneQuotient_correct k j.val Finset.univ (by simp) (lowSources k j h)
      (fun _ _ => Finset.subset_univ _) (lowSources_degree k j h) (fun b => eval (codeLiteralRows k b) x)
    rw [eq] at he
    simp_rw [lowSources_exact k j h x] at he
    exact he.symm
  · rw [←mul_assoc,←pow_add]
    rw [show lowPlanes k + (j.val-lowPlanes k) = j.val by omega]

private theorem weightSum_flatMap {A B : Type*} (ps : List A) (f : A → List (WeightedTerm B))
    (x : B → Bool) :
    weightSum (ps.flatMap f) x = (ps.map fun a => weightSum (f a) x).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons,List.map_cons,List.sum_cons]
    have eq (ts us : List (WeightedTerm B)) :
        weightSum (ts ++ us) x = weightSum ts x + weightSum us x := by
      simp [weightSum]
    rw [eq,ih]

noncomputable def codeQuotient (k : ℕ) (x : ControlledWire k → Bool) : ℤ :=
  ∑ j : Fin k, integerPlaneQuotient k j x

theorem codeWeightSum_correct (k : ℕ) (x : ControlledWire k → Bool) :
    (weightSum (codeWeights k) (fun b => eval (codeLiteralRows k b) x) :
      ZMod (2^quotientBits k)) = codeQuotient k x := by
  rw [codeWeights,weightSum_flatMap,Finset.sum_map_toList,Nat.cast_sum,codeQuotient,Int.cast_sum]
  exact Finset.sum_congr rfl fun j _ => weightSum_plane k j x

theorem codeQuotient_exact (k : ℕ) (x : ControlledWire k → Bool) :
    (2:ℤ)^lowPlanes k * codeQuotient k x = integerTotal k (controlledPlanes k x) := by
  rw [codeQuotient,Finset.mul_sum,integerTotal_sum]
  exact Finset.sum_congr rfl fun j _ => planeQuotient_exact k j x

theorem scaled_val (k : ℕ) (v : ℤ) :
    (((2:ℤ)^lowPlanes k*v : ℤ) : ZMod (2^k)).val / 2^lowPlanes k =
      (v : ZMod (2^quotientBits k)).val := by
  have h : lowPlanes k ≤ k := by unfold lowPlanes; omega
  have eq : (2^k : ℕ) = 2^lowPlanes k * 2^quotientBits k := by
    rw [←pow_add,show lowPlanes k + quotientBits k = k by unfold quotientBits; omega]
  have cast : (((2:ℤ)^lowPlanes k*v : ℤ) : ZMod (2^k)).val =
        2^lowPlanes k * (v : ZMod (2^quotientBits k)).val := by
    apply Int.ofNat.inj
    have left := ZMod.val_intCast (n := 2^k) ((2:ℤ)^lowPlanes k*v)
    have right := ZMod.val_intCast (n := 2^quotientBits k) v
    change (((((2:ℤ)^lowPlanes k*v : ℤ) : ZMod (2^k)).val : ℕ) : ℤ) =
      ((2^lowPlanes k * (v : ZMod (2^quotientBits k)).val : ℕ) : ℤ)
    rw [left, Nat.cast_mul, right,eq]
    push_cast
    rw [Int.mul_emod_mul_of_pos _ _ (by positivity)]
  rw [cast,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]

theorem quotient_for_phase (k : ℕ) (x : ControlledWire k → Bool) :
    (∑ s, orient k s ((bitsEquiv k).symm (controlledPlanes k x s))).val / 2^lowPlanes k =
      weightSum (codeWeights k) (fun b => eval (codeLiteralRows k b) x) % 2^quotientBits k := by
  have eq := codeQuotient_exact k x
  rw [← integerTotal_cast, ←eq,scaled_val,←codeWeightSum_correct,ZMod.val_natCast]

/-- The extra half turn is a sign controlled by the OR of the Bell bits. -/
noncomputable def bellOrRows (k : ℕ) : Poly (ControlledWire k) :=
  table ((List.finRange k).map Sum.inl) (fun bits => bits.any id)

theorem bellOrRows_exact (k : ℕ) (x : ControlledWire k → Bool) :
    eval (bellOrRows k) x = decide (x ∘ Sum.inl ≠ (fun _ => false)) := by
  rw [bellOrRows,eval_table]
  apply Bool.eq_iff_iff.mpr
  simp only [List.map_map,List.any_eq_true,List.mem_map,List.mem_finRange,true_and,
    Function.comp_apply, id_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hi⟩ e
    have h := congrFun e i
    change x (Sum.inl i) = false at h
    rw [h] at hi
    cases hi
  · intro h
    by_contra! no
    apply h
    funext i
    change x (Sum.inl i) = false
    cases e : x (Sum.inl i)
    · rfl
    · exact (no _ ⟨i,rfl⟩ e).elim

theorem bellOrRows_degree (k : ℕ) : degreeLE (bellOrRows k) k := by
  simpa [bellOrRows] using
    (degree_table ((List.finRange k).map (Sum.inl : Fin k → ControlledWire k))
      (fun bits => bits.any id))

abbrev ControlledPhaseIndex (k : ℕ) := PhaseRowsIndex (lookupPhase k (codeWeights k)) ⊕ Fin 4

/-- The actual phase rows scheduled on the controlled codeword source. -/
noncomputable def controlledPhaseRows (k : ℕ) : ControlledPhaseIndex k → Poly (ControlledWire k)
  | .inl i => phaseRows (lookupPhase k (codeWeights k)) (codeLiteralRows k) i
  | .inr _ => bellOrRows k

theorem controlledPhaseRows_degree (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10)
    (i : ControlledPhaseIndex k) : degreeLE (controlledPhaseRows k i) 28 := by
  rcases i with i | i
  · exact lookupPhaseRows_degree k lo hi _
      (codeWeights_bound k lo (hi.trans (by decide))) _ (codeLiteralRows_linear k) i
  · exact degree_mono (bellOrRows_degree k) (by omega)

theorem controlledPhaseRows_degree_twelve (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 12)
    (i : ControlledPhaseIndex k) : degreeLE (controlledPhaseRows k i) 100 := by
  rcases i with i | i
  · exact lookupPhaseRows_degree_twelve k lo hi _ (codeWeights_bound k lo hi) _
      (codeLiteralRows_linear k) i
  · exact degree_mono (bellOrRows_degree k) (by omega)

theorem controlledPhaseRows_exact (k : ℕ) (lo : 3 ≤ k)
    (x : ControlledWire k → Bool) :
    PhaseLayer.factor (fun _ : ControlledPhaseIndex k => .T)
      (CoherentWrite.values (controlledPhaseRows k) x) =
      totalPhase k (∑ i, reflectTuple k (x ∘ Sum.inl) (codeword k x) i) := by
  rw [reflected_phase k lo]
  unfold PhaseLayer.factor
  rw [Fintype.prod_sum_type]
  have e : (∏ i : PhaseRowsIndex (lookupPhase k (codeWeights k)),
      PhaseLayer.Kind.T.factor (CoherentWrite.values (controlledPhaseRows k) x (Sum.inl i))) =
      eighthRoot ^ exponent k
        (weightSum (codeWeights k) (fun b => eval (codeLiteralRows k b) x)) :=
    lookupPhaseRows_exact k lo _ _ _
  rw [e]
  have b : (∏ i : Fin 4, PhaseLayer.Kind.T.factor
      (CoherentWrite.values (controlledPhaseRows k) x (Sum.inr i))) =
      if x ∘ Sum.inl = (fun _ => false) then 1 else -1 := by
    simp only [CoherentWrite.values,controlledPhaseRows,bellOrRows_exact,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin,PhaseLayer.Kind.factor,PhaseLayer.Kind.root]
    by_cases h : x ∘ Sum.inl = (fun _ => false) <;> simp [h,root_four]
  rw [b, mul_comm]
  congr 1
  unfold totalPhase
  rw [show xorPlanes k (x ∘ Sum.inl) (oriented k (codeword k x)) = controlledPlanes k x from rfl]
  rw [quotient_for_phase k]
  simp [exponent]

end DepthReduction.Efficient.Factory

module

public import DepthReduction.Uniform.TerminalMergeSecondFactorSupport
public import DepthReduction.Uniform.TerminalMergeReceiverNames

/-! # Arithmetic names for distinct second-stage factors -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeBanks

open Manuscript Pair PairData TerminalMergeReceiver

noncomputable section

/-- Tagged arithmetic identifier independent of the ordinal in hPrime. -/
def factorName {P : PairData} (wire : P.Y → ℕ) : Lit P → ℕ
  | .beta1 a => Nat.pair 0 (wire a)
  | .erase a => Nat.pair 1 (wire a.val)
  | .alpha2 a => Nat.pair 2 (wire a)
  | .pair i T u => Nat.pair 3 (Nat.pair i.val.val (Nat.pair (subsetName T) u.val))
  | .edge i T u v p =>
    Nat.pair 4 (Nat.pair i.val.val (Nat.pair (subsetName T) (Nat.pair u.val (Nat.pair v.val p.val))))

theorem factorName_injective {P : PairData} (wire : P.Y → ℕ) (inj : Function.Injective wire) :
    Function.Injective (factorName wire) := by
  intro a b h
  cases a <;> cases b <;> simp [factorName] at h
  case beta1.beta1 => exact congrArg Lit.beta1 (inj h)
  case erase.erase => exact congrArg Lit.erase (Subtype.ext (inj h))
  case alpha2.alpha2 => exact congrArg Lit.alpha2 (inj h)
  case pair.pair i T u i' T' u' =>
    have eq : i = i' := Subtype.ext (Fin.ext h.1)
    subst i'
    rw [subsetName_injective h.2.1, ZMod.val_injective _ h.2.2]
  case edge.edge i T u v p i' T' u' v' p' =>
    have eq : i = i' := Subtype.ext (Fin.ext h.1)
    subst i'
    rw [subsetName_injective h.2.1,ZMod.val_injective _ h.2.2.1,
      ZMod.val_injective _ h.2.2.2.1,Fin.ext h.2.2.2.2]

/-- The inner-factor ordinal is equivalent to its name in the support. -/
def factorRankEquiv (P : PairData) (wire : P.Y → ℕ) (inj : Function.Injective wire)
    (m : P.T2) (S : CatalystSplitting.Subsets (P.k2 m)) :
    Fin (P.hPrime m S).length ≃ {q : ℕ // q ∈ (P.hPrime m S).map (factorName wire)} :=
  Equiv.ofBijective
    (fun r => ⟨factorName wire ((P.hPrime m S).get r),
      List.mem_map.mpr ⟨_,List.get_mem _ _,rfl⟩⟩)
    ⟨fun r q h => (hPrime_nodup P m S).injective_get (factorName_injective wire inj (congrArg Subtype.val h)),
      fun q => by
        obtain ⟨f, hf, code⟩ := List.mem_map.mp q.property
        obtain ⟨r, hr⟩ := List.mem_iff_get.mp hf
        exact ⟨r,Subtype.ext ((congrArg (factorName wire) hr).trans code)⟩⟩

theorem factorRankEquiv_val (P : PairData) (wire : P.Y → ℕ) (inj : Function.Injective wire)
    (m : P.T2) (S : CatalystSplitting.Subsets (P.k2 m)) (r : Fin (P.hPrime m S).length) :
    (factorRankEquiv P wire inj m S r).val = factorName wire ((P.hPrime m S).get r) := by
  rfl

end

end DepthReduction.Uniform.TerminalMergeBanks

module

public import DepthReduction.SignWordSupport
public import DepthReduction.SignSiteSamples

/-! # Decomposing all independent sign samples into data and one-hot positions -/

@[expose] public section
namespace DepthReduction.Pairing.RoundLayout
open Circuit Catalyst SiteCompiler OccurrenceGraph
noncomputable section

abbrev SignTuple (n : ℕ) := (Fin n → Bool) × (LiveMask n → ZMod (2^n))

def signTupleWord : ∀ n, SignTuple n ↪ (ChoiBits n → Bool)
  | 0 => ⟨(fun _ q => nomatch q),by
      intro a b _
      apply Prod.ext
      · exact Subsingleton.elim _ _
      · funext t; exact @Subsingleton.elim (ZMod 1) inferInstance _ _⟩
  | k+1 => SignResource.physicalEmbedding k

theorem signTuple_support : ∀ n (v : ChoiBits n → Bool), signKet n v ≠ 0 → v ∈ Set.range (signTupleWord n)
  | 0,_v,_ => ⟨⟨(fun i => nomatch i),fun _ => 0⟩,funext fun i => nomatch i⟩
  | k+1,_,nz => SignResource.state_supported k _ nz

variable {A : Type} (ps : List (Bank.Poly A))

abbrev SignTuples := (v : Site ps) → SignTuple (term ps v).length

def tupleSamples : SignTuples ps ↪ Samples ps where
  toFun z v := signTupleWord (term ps v).length (z v)
  inj' := fun _ _ h => funext fun v => (signTupleWord _).injective (congrFun h v)

/-- All nonzero columns of the prepared sign tensor use equal input/output
data halves and one physical position per subset. The continuation may
couple different sites and is evaluated on the same joint sample. -/
theorem sum_signTuples (f : Samples ps → ℂ) :
    (∑ p, sampleWeight ps p * f p) =
      ∑ t : SignTuples ps, sampleWeight ps (tupleSamples ps t) * f (tupleSamples ps t) := by
  classical
  let e := tupleSamples ps
  have only := Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) (f := fun p => sampleWeight ps p * f p)
    (by
      intro p _ away
      have zero : sampleWeight ps p = 0 := by
        by_contra nz
        have each := Finset.prod_ne_zero_iff.mp nz
        have hit (v : Site ps) := signTuple_support _ (p v) (each v (Finset.mem_univ v))
        exact away (Finset.mem_map.mpr ⟨fun v => (hit v).choose,Finset.mem_univ _,funext fun v => (hit v).choose_spec⟩)
      rw [zero,zero_mul])
  rw [←only,Finset.sum_map]

end
end DepthReduction.Pairing.RoundLayout

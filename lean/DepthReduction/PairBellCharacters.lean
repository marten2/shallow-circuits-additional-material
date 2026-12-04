module

public import DepthReduction.EntranceBellKernel
public import DepthReduction.PairInputFourier

/-! # Exact Fourier factors of the physical pairing entrance Bell gates -/

@[expose] public section
namespace DepthReduction.Circuit.EntranceBell
open Slots OrderedData Seed.Native
variable {W : Type} [DecidableEq W]

def signal (a μ : Fin k → Bool) := fun i => xor (a i) (μ i)

private theorem one_char (c z a μ : Bool) :
    scale^2 * Slots.phase (xor c z && xor a μ) =
      (scale * Slots.phase (c && xor a μ)) * (scale * Slots.phase (xor a μ && z)) := by
  cases c <;> cases z <;> cases a <;> cases μ <;> norm_num [Slots.phase,pow_two]

omit [DecidableEq W] in
theorem coeff_walsh (us : Fin k → Pair W) (t z : W → Bool) :
    (∏ i, (us i).coeff t z) =
      walsh (fun i => t (us i).probe) (signal (fun i => t (us i).source) (fun i => z (us i).source)) *
        walsh (signal (fun i => t (us i).source) (fun i => z (us i).source)) (fun i => z (us i).probe) := by
  simp only [Pair.coeff,one_char,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    OrderedData.walsh,Seed.Native.Spatial.walsh,character,signal]

end DepthReduction.Circuit.EntranceBell

namespace DepthReduction.Pairing.RoundEntrance.Placed
open Circuit OrderedData EntranceBell OccurrenceGraph RoundLayout Bank
noncomputable section
variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)

def probeBits (v : Site ps) (z : Fresh ps cut → Bool) (i : Fin (term ps v).length) := z (probePort ps cut ⟨v,i⟩)
def sourceBits (v : Site ps) (z : Fresh ps cut → Bool) (i : Fin (term ps v).length) := z (sourcePort ps cut ⟨v,i⟩)

theorem bell_characters (t z : Fresh ps cut → Bool) :
    ((bellPairs ps cut).map fun u => u.coeff t z).prod = ∏ v : Site ps,
      walsh (probeBits ps cut v t) (signal (sourceBits ps cut v t) (sourceBits ps cut v z)) *
        walsh (signal (sourceBits ps cut v t) (sourceBits ps cut v z)) (probeBits ps cut v z) := by
  classical
  let F := fun v : Site ps =>
    walsh (probeBits ps cut v t) (signal (sourceBits ps cut v t) (sourceBits ps cut v z)) *
      walsh (signal (sourceBits ps cut v t) (sourceBits ps cut v z)) (probeBits ps cut v z)
  have localEq (v : Site ps) :
      ((List.finRange (term ps v).length).map (fun i => (pair ps cut ⟨v,i⟩).coeff t z)).prod = F v := by
    rw [←List.ofFn_eq_map,List.prod_ofFn]
    exact coeff_walsh (fun i => pair ps cut ⟨v,i⟩) t z
  have regroup : ((bellPairs ps cut).map fun u => u.coeff t z).prod = ((sites ps).map F).prod := by
    simp only [bellPairs,allAxes,List.sigma,List.map_flatMap,List.map_map,Function.comp_def]
    generalize sites ps = xs
    induction xs with
    | nil => rfl
    | cons a xs ih => rw [List.flatMap_cons,List.prod_append,localEq,ih,List.map_cons,List.prod_cons]
  rw [regroup]
  let e : Fin (sites ps).length ≃ Site ps := Equiv.ofBijective (sites ps).get
    ⟨List.nodup_iff_injective_get.mp (sites_nodup ps),fun v => List.mem_iff_get.mp (mem_sites ps v)⟩
  calc ((sites ps).map F).prod = ∏ i : Fin (sites ps).length, F (e i) := by
           have eq : List.ofFn (fun i : Fin (sites ps).length => F (e i)) = (sites ps).map F := by
             change List.ofFn (F ∘ (sites ps).get) = _
             rw [←List.map_ofFn,List.ofFn_get]
           rw [←eq,List.prod_ofFn]
       _ = _ := e.prod_comp F

end
end DepthReduction.Pairing.RoundEntrance.Placed

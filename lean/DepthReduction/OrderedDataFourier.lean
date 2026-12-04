module

public import DepthReduction.ExtractionContraction
public import DepthReduction.SeedBellContraction
public import DepthReduction.FiniteExit

/-! # Fourier coefficients of ordered extraction controls on arbitrary old data

A single occurrence may query a wire repeatedly. The normalization includes
both Fourier kernels. Its residual record scalar can therefore be multiplied
over sites independently of the old data.
-/

@[expose] public section
namespace DepthReduction.Circuit.OrderedData
open NativeBank ExtractionClifford Slots

variable {W R : Type} [DecidableEq W] [Fintype W]

noncomputable def walsh (a b : Fin k → Bool) := Seed.Native.Spatial.walsh a b

noncomputable def coefficient (m d c : Fin k → Bool) (g : (Fin k → Bool) → Bool) :=
  ∑ e : Fin k → Bool, walsh c e * walsh m e * Slots.phase (g fun j => xor (e j) (d j))

noncomputable def readSite (q : Fin k → W) (b m d : Fin k → Bool) (g : (Fin k → Bool) → Bool) :
    Ket W →ₗ[ℂ] Ket W :=
  ∑ c : Fin k → Bool, coefficient m d c g • wordLinear (siteAxes q b (List.finRange k)) c

/-- The prefix of old native Hadamard boundaries sends the current
coordinate observable into the diagonal observable of the old bank. -/
def InBasis (P : Program W) (b : W → Bool) :=
  ∀ q ψ, run P (observable q (b q) ψ) = observable q false (run P ψ)

theorem undo (P : Program W) (ψ : Ket W) : run P (run (Inverse.program P) ψ) = ψ := by
  classical
  have inj : Function.Injective (linearRun P) := by
    intro x y e
    rw [linearRun_apply,linearRun_apply] at e
    exact (Inverse.cancel P x).symm.trans ((congrArg (run (Inverse.program P)) e).trans (Inverse.cancel P y))
  obtain ⟨x,e⟩ := LinearMap.surjective_of_injective inj ψ
  rw [linearRun_apply] at e
  rw [←e,Inverse.cancel]

noncomputable def conjugateSign (P : Program W) (q : Fin k → W) (g : (Fin k → Bool) → Bool) :=
  (linearRun (Inverse.program P)).comp ((phaseLinear (fun z => Slots.phase (g (z ∘ q)))).comp (linearRun P))

private theorem mixedEigen (P : Program W) (b : W → Bool) (ok : InBasis P b) (z : W → Bool) (i : W) :
    observable i (b i) (run (Inverse.program P) (basis z)) =
      Slots.phase (z i) • run (Inverse.program P) (basis z) := by
  have compare := ok i (run (Inverse.program P) (basis z))
  rw [undo] at compare
  have e : observable i false (basis z) = Slots.phase (z i) • basis z := by
    funext y; by_cases eq : y=z <;> simp [observable,basis,eq]
  rw [e] at compare
  have pull := congrArg (run (Inverse.program P)) compare
  rw [Inverse.cancel] at pull
  exact pull.trans ((linearRun_apply (Inverse.program P) _).symm.trans
    ((map_smul (linearRun (Inverse.program P)) _ _).trans (congrArg (Slots.phase (z i) • ·) (linearRun_apply _ _))))

private theorem conjEigen (P : Program W) (q : Fin k → W) (g : (Fin k → Bool) → Bool) (z : W → Bool) :
    conjugateSign P q g (run (Inverse.program P) (basis z)) =
      Slots.phase (g (z ∘ q)) • run (Inverse.program P) (basis z) := by
  have e : phaseLinear (fun y => Slots.phase (g (y ∘ q))) (basis z) = Slots.phase (g (z ∘ q)) • basis z := by
    funext y; by_cases eq : y=z <;> simp [phaseLinear,basis,eq]
  simp only [conjugateSign,LinearMap.comp_apply,linearRun_apply,undo]
  rw [e,←linearRun_apply,map_smul,linearRun_apply]

private theorem fourier (m d e : Fin k → Bool) (g : (Fin k → Bool) → Bool) :
    (∑ c : Fin k → Bool, coefficient m d c g * Seed.Native.character e c) =
      Seed.Native.character e m * Slots.phase (g fun i => xor (e i) (d i)) := by
  let K := fun w : Fin k → Bool => Slots.phase (g fun j => xor (w j) (d j))
  have swap (u v : Fin k → Bool) : Seed.Native.character u v = Seed.Native.character v u := by simp [Seed.Native.character,Bool.and_comm]
  have atom (w c : Fin k → Bool) : walsh c w * walsh m w * K w * Seed.Native.character e c =
      (walsh w c * walsh e c) * (Seed.Native.character w m * K w) := by
    simp only [walsh,Seed.Native.Spatial.walsh,swap c w,swap m w]; ring
  unfold coefficient
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  change (∑ w, ∑ c, walsh c w * walsh m w * K w * Seed.Native.character e c) = _
  simp only [atom,←Finset.sum_mul]
  simp only [walsh,Seed.Native.Spatial.walsh_orthogonal]
  simp [basis,ite_mul,K]

omit [Fintype W] in
theorem readSite_eigen (q : Fin k → W) (b m d e : Fin k → Bool) (g : (Fin k → Bool) → Bool)
    (ψ : Ket W) (eig : ∀ i, observable (q i) (b i) ψ = Slots.phase (e i) • ψ) :
    readSite q b m d g ψ = (Seed.Native.character e m * Slots.phase (g fun i => xor (e i) (d i))) • ψ := by
  have wordEq (c : Fin k → Bool) : word (siteAxes q b (List.finRange k)) c ψ = Seed.Native.character e c • ψ := by
    simpa only [one_smul,mul_one,←List.ofFn_eq_map,List.prod_ofFn,Seed.Native.character] using
      site_word q b e c ψ eig (List.finRange k) 1
  simp only [readSite,LinearMap.sum_apply,LinearMap.smul_apply,wordLinear,LinearMap.coe_mk,AddHom.coe_mk,wordEq,smul_smul]
  rw [←Finset.sum_smul,fourier]

/-- A native prefix fixes the conjugation convention. The formula holds for
arbitrary incoming data and ordered terminal axes, including repetitions. -/
theorem local_contract (P : Program W) (b : W → Bool) (ok : InBasis P b) (q : Fin k → W)
    (past : List (Axis W R)) (r : R → Bool) (m : Fin k → Bool) (g : (Fin k → Bool) → Bool) (ψ : Ket W) :
    let x := b ∘ q
    let d := fun i => offset (q i) (x i) past r
    readSite q x m d g (word past r ψ) =
      word (siteAxes q x (List.finRange k)) m (word past r (conjugateSign P q g ψ)) := by
  let x := b ∘ q
  let d := fun i => offset (q i) (x i) past r
  let V := fun z : W → Bool => run (Inverse.program P) (basis z)
  let L := (readSite q x m d g).comp (wordLinear past r)
  let T := (wordLinear (siteAxes q x (List.finRange k)) m).comp ((wordLinear past r).comp (conjugateSign P q g))
  change L ψ = T ψ
  have onBasis (z : W → Bool) : L (V z) = T (V z) := by
    let e := z ∘ q
    let f := fun i => xor (d i) (e i)
    have eig (i) : observable (q i) (x i) (word past r (V z)) = Slots.phase (f i) • word past r (V z) := by
      have eg : observable (q i) (x i) (V z) = Slots.phase (e i) • V z := mixedEigen P b ok z (q i)
      rw [commute_word,eg,word_scale,smul_smul]
      change (Slots.phase (d i) * Slots.phase (e i)) • _ = Slots.phase (xor (d i) (e i)) • _
      congr 1; cases d i <;> cases e i <;> norm_num [Slots.phase]
    have unshift : (fun i => xor (f i) (d i)) = e := by funext i; change xor (xor (d i) (e i)) (d i) = e i; cases d i <;> cases e i <;> rfl
    change readSite q x m d g (word past r (V z)) = word _ m (word past r (conjugateSign P q g (V z)))
    have cg : conjugateSign P q g (V z) = Slots.phase (g e) • V z := conjEigen P q g z
    rw [readSite_eigen _ _ _ _ _ _ _ eig,unshift,cg,word_scale,word_scale]
    have w := site_word q x f m (word past r (V z)) eig (List.finRange k) 1
    rw [one_smul,←List.ofFn_eq_map,List.prod_ofFn,mul_one] at w
    rw [w,smul_smul,mul_comm]; rfl
  have split : ψ = ∑ z : W → Bool, run P ψ z • V z := by
    have base : run P ψ = ∑ z : W → Bool, run P ψ z • basis z := by funext y; simp [Finset.sum_apply,basis,mul_ite]
    have back := congrArg (linearRun (Inverse.program P)) base
    simpa only [map_sum,map_smul,linearRun_apply,Inverse.cancel,V] using back
  rw [split,map_sum,map_sum]
  exact Finset.sum_congr rfl fun z _ => by rw [map_smul,map_smul,onBasis]

end DepthReduction.Circuit.OrderedData

module

public import Mathlib.Tactic
public import Mathlib.Data.ZMod.Basic

/-! # Removing internal adaptivity from a physical block

A late matching can read early outcomes. An external selector can control
any station. Each selected matching contributes its difference from the
default quadratic graph phase. Reindexing the resource absorbs the former
selectors and leaves a single external dot product in the measurement basis.
-/

@[expose] public section

namespace DepthReduction.Flatten

abbrev Bit := ZMod 2
abbrev Word (ι : Type*) := ι → Bit

def dot {ι : Type*} [Fintype ι] (x y : Word ι) := ∑ i, x i * y i

variable (E L V S : Type*)

/-- E and L index the early and late internal Fourier bits, V the external
corrected labels and S the station occurrences. The internal selector uses
only late endpoints in its quadratic difference. -/
structure Block where
  defaultPhase : Word E × Word L → Bit
  earlyIncidence : S → Word E
  externalIncidence : S → Word V
  lateDifference : S → Word L → Bit
  externalDifference : S → Word E × Word L → Bit

namespace Block

variable {E L V S : Type*} [Fintype E] [Fintype L] [Fintype V] [Fintype S]
variable (b : Block E L V S)

def phi (late : Word L) : Word E := fun i => ∑ s, b.earlyIncidence s i * b.lateDifference s late

def external (z : Word E × Word L) : Word V :=
  fun i => ∑ s, b.externalIncidence s i * b.externalDifference s z

/-- The online matching choice is linear in the tapped control bits even
when the eventual route acceptance predicate is a cubic monomial. -/
def adaptive (raw z : Word E × Word L) (v : Word V) :=
  b.defaultPhase z + dot raw.1 z.1 + dot raw.2 z.2 +
  (∑ s, dot raw.1 (b.earlyIncidence s) * b.lateDifference s z.2) +
  (∑ s, dot v (b.externalIncidence s) * b.externalDifference s z)

def transform (z : Word E × Word L) : Word E × Word L :=
  (z.1 + b.phi z.2, z.2)

omit [Fintype E] [Fintype L] [Fintype V] in
theorem involution : Function.Involutive b.transform := by
  rintro ⟨u,w⟩
  refine Prod.ext ?_ rfl
  funext i
  change (u i + b.phi w i) + b.phi w i = u i
  have h : ∀ t : Bit, t + t = 0 := by decide
  rw [add_assoc, h, add_zero]

private theorem collect {I J : Type*} [Fintype I] [Fintype J] (w : Word I)
    (inc : J → Word I) (phase : J → Bit) :
    (∑ j, dot w (inc j) * phase j) = dot w (fun i => ∑ j, inc j i * phase j) := by
  simp only [dot, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- Apply the default phase before permuting the resource by F. The surviving
external phase is q ∘ F⁻¹, evaluated on its new physical coordinates. -/
def flat (raw w : Word E × Word L) (v : Word V) :=
  b.defaultPhase (b.transform w) + dot raw.1 w.1 + dot raw.2 w.2 +
    dot v (b.external (b.transform w))

theorem kernel (raw z : Word E × Word L) (v : Word V) :
    b.flat raw (b.transform z) v = b.adaptive raw z v := by
  unfold flat adaptive
  rw [b.involution z, collect, collect]
  simp [transform, phi, external, dot, mul_add, Finset.sum_add_distrib]
  ring

/-- Equality of the contracted rows of the two measurement operators on an
arbitrary resource amplitude, including complex spectator slices. -/
theorem contracted [DecidableEq E] [DecidableEq L] (raw : Word E × Word L) (v : Word V) (sign : Bit → ℂ)
    (resource : Word E × Word L → ℂ) :
    ∑ w, sign (b.flat raw w v) * resource (b.transform w) =
      ∑ z, sign (b.adaptive raw z v) * resource z := by
  classical
  let perm := b.involution.toPerm _
  rw [← Equiv.sum_comp perm (fun w => sign (b.flat raw w v) * resource (b.transform w))]
  apply Finset.sum_congr rfl
  intro z _
  change sign (b.flat raw (b.transform z) v) * resource (b.transform (b.transform z)) = _
  rw [b.kernel, b.involution]


end Block
end DepthReduction.Flatten

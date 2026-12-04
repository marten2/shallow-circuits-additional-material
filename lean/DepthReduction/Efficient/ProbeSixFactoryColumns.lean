module

public import DepthReduction.Efficient.FiveLevelProbePlacement
public import DepthReduction.Efficient.ProbeSixNumberedColumn
public import DepthReduction.ChoiRoles

/-! # Identify the occupied factory positions with the native detector masks -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix.Placement

open Bank Circuit Pairing RoundLayout OccurrenceGraph SiteCompiler
open Preparation.SiteReadout Preparation.SiteReadout.Right

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)

def maskBlockSite (m : NumberedMask ps) : BlockSite ps := ⟨m.1,.inr m.2.1⟩

/-- Transport a site's catalyst tuple from the original occurrence to its
numbered receiving-site index. -/
def numberedTuple (t : SignTuples ps) (m : NumberedMask ps) : SignTuple (maskSite ps m).axes.length :=
  cast (congrArg (fun a : OldSite A => SignTuple a.axes.length) (occurrence_old ps (maskBlockSite ps m)))
    (t (occurrenceOf ps (maskBlockSite ps m)))

def tupleMaskInput (t : SignTuples ps) : MaskInput ps := fun m =>
  (numberedTuple ps t m).2 (bitsMask (rightSites ps m.1) m.2.1 m.2.2)

private theorem tuple_hot (n : ℕ) (v : SignTuple n) (m : LiveMask n) (j : Fin (2^n)) :
    signTupleWord n v (outputChoi n (.inr (m,j))) = RightReadout.hot (v.2 m) j := by
  cases n with
  | zero => exact (m.property rfl).elim
  | succ k =>
    change decide (v.2 m = (j.val : ZMod (2^(k+1)))) = decide ((j.val : ZMod (2^(k+1))) = v.2 m)
    by_cases h : v.2 m = (j.val : ZMod (2^(k+1)))
    · simp [h]
    · simp [h, Ne.symm h]

omit [DecidableEq A] in
private theorem site_tuple_hot {s t : OldSite A} (e : s = t) (u : SignTuple s.axes.length)
    (m : LiveMask t.axes.length) (j : Fin (2^t.axes.length)) :
    signTupleWord s.axes.length u (siteOutput e (.inr (m,j))) =
      RightReadout.hot ((cast (congrArg (fun a : OldSite A => SignTuple a.axes.length) e) u).2 m) j := by
  subst t
  exact tuple_hot s.axes.length u m j

/-- Read the same one-hot wire in the reflected factory and the detector. -/
theorem mask_choi_address (m : NumberedMask ps) (j : MaskData ps m) :
    let b := maskBlockSite ps m
    let p : SignPorts (maskSite ps m).axes.length := .inr (bitsMask (rightSites ps m.1) m.2.1 m.2.2,j)
    oldWire ps cut (choiAddress ps cut ⟨occurrenceOf ps b,siteOutput (occurrence_old ps b) p⟩) =
      maskPort ps cut ⟨m,j⟩ := by
  intro b p
  obtain ⟨addr, port, addressName⟩ := maskPort_named ps cut ⟨m,j⟩
  rw [port]
  apply congrArg (Sum.inl ∘ Sum.inl)
  apply Subtype.ext
  change choiName (siteId ps (occurrenceOf ps b)) _ (siteOutput (occurrence_old ps b) p) = addr.val
  rw [addressName]
  have name := siteOutput_name (occurrence_old ps b) p
  change _ = signWire (maskSite ps m) (decide ((siteId ps (occurrenceOf ps b)).bank % 2 = 0)) p at name
  rw [occurrence_side ps b] at name
  have odd : isLeft (leftSites ps b.1) (rightSites ps b.1) b.2 = false := rfl
  rw [odd] at name
  change _ = Wire.lateBell (maskSite ps m).id
    ((maskPositions _ (bitsMask (rightSites ps m.1) m.2.1 m.2.2).val).map Fin.val) j.val at name
  rw [bitsMask_sub] at name
  exact name

def placedSampleWord (t : SignTuples ps) : Physical ps cut → Bool :=
  Function.extend (oldWire ps cut) (sampleWord ps cut (tupleSamples ps t)) (fun _ => false)

theorem sample_mask_hot (t : SignTuples ps) (m : NumberedMask ps) (j : MaskData ps m) :
    placedSampleWord ps cut t (maskPort ps cut ⟨m,j⟩) = RightReadout.hot (tupleMaskInput ps t m) j := by
  rw [← mask_choi_address ps cut m j]
  unfold placedSampleWord
  rw [(oldWire ps cut).injective.extend_apply, sample_at]
  exact site_tuple_hot (occurrence_old ps (maskBlockSite ps m)) (t _) _ _

/-- The actual prepared state is the coherent sum of its occupied Choi
tuple columns, with the new detector ports and factory scratch blank. -/
theorem reflected_tuple_expansion (κ : Amplitudes) :
    reflectedState ps cut (tensor (resourceProduct ps cut κ) (NativeBank.basis fun _ => false)) =
      ∑ t : SignTuples ps, tupleWeight ps κ t • reflectedState ps cut
        (tensor (NativeBank.basis (sampleWord ps cut (tupleSamples ps t))) (NativeBank.basis fun _ => false)) := by
  have expand : resourceProduct ps cut κ = ∑ t : SignTuples ps, tupleWeight ps κ t •
      NativeBank.basis (sampleWord ps cut (tupleSamples ps t)) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← sum_resourceTuples ps cut κ (fun a => NativeBank.basis a x), Finset.sum_eq_single x]
    · simp [NativeBank.basis]
    · intro y _ h
      simp [NativeBank.basis,h.symm]
    · simp
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, reflected_state_at, tensor]
  rw [expand]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]

end
end DepthReduction.Efficient.ProbeSix.Placement

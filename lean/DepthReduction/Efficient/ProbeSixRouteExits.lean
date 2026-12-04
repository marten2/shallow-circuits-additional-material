module

public import DepthReduction.Efficient.ProbeSixRouteBlocks
public import DepthReduction.Efficient.ProbeSixTupleSupport
public import DepthReduction.Efficient.ProbeSixRightMaskCoordinates

/-! # Receiving data exits through the physical route -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix

open Circuit NativeBank Pairing RoundLayout CubicPreparation
open Placement

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {A : Type} [DecidableEq A] (ps : List (Bank.Poly A)) (cuts : ℕ → A → Bool)

local notation "D" => innerCut ps cuts
local notation "L" => leftSites ps
local notation "R" => rightSites ps
local notation "U" => bothUnique ps cuts

def rightExitRaw (b : PairIndex ps) (p : RightExitCoordinates (R b)) : SixRoundRaw ps cuts b :=
  rightFourierPorts (D b) (L b) (R b) (right_unique (L b) (R b) (U b)) (.inl ⟨p.1,.inl p.2⟩)

theorem right_exit_raw_name (b : PairIndex ps) (p : RightExitCoordinates (R b)) :
    sixName (D b) (L b) (R b) (rightExitRaw ps cuts b p) =
      .dataExit ((R b).get p.1).id p.2 none :=
  right_fourier_port_name (D b) (L b) (R b) (right_unique (L b) (R b) (U b)) _

/-- The actual reflected tuple contains its original data bit on each
numbered receiving exit. -/
theorem right_exit_sample_raw (t : SignTuples ps) (b : PairIndex ps) (p : RightExitCoordinates (R b)) :
    placedSampleWord ps cuts t (routeRawAddress ps cuts ⟨b,rightExitRaw ps cuts b p⟩) =
      (localTuple ps t ⟨b,.inr p.1⟩).1 p.2 :=
  placed_right_sign ps cuts t b p.1 (right_unique (L b) (R b) (U b)) (.inl p.2)

theorem right_exit_no_warmup (b : PairIndex ps) (p : RightExitCoordinates (R b)) :
    routeRawAddress ps cuts ⟨b,rightExitRaw ps cuts b p⟩ ∉ warmupMask ps cuts := by
  intro hit
  obtain ⟨j,q,_,same⟩ := warmup_mask_aux ps cuts hit
  rw [embed_port] at same
  have name : sixName (D b) (L b) (R b) (rightExitRaw ps cuts b p) = name ps cuts j q :=
    congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj same))
  rw [right_exit_raw_name] at name
  cases name

theorem right_exit_no_odd_cut (b : PairIndex ps) (p : RightExitCoordinates (R b)) :
    routeRawAddress ps cuts ⟨b,rightExitRaw ps cuts b p⟩ ∉ oddBellCut ps cuts := by
  intro hit
  have off := right_exit_no_hot ps cuts b p.1 (right_unique (L b) (R b) (U b)) p.2
  change oneHotBellMask ps cuts (routeRawAddress ps cuts ⟨b,rightExitRaw ps cuts b p⟩) = false at off
  rw [oddBellCut,Finset.mem_filter] at hit
  exact Bool.false_ne_true (off.symm.trans hit.2)

end

end DepthReduction.Efficient.ProbeSix

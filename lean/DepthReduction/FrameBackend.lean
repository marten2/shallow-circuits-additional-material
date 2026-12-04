module

public import DepthReduction.FrameIncidence

/-! # Data used to bound the incidence of a generated block

The two physical probes supply different switches and readouts. The
outer junction and its counting argument are shared.
-/

@[expose] public section
namespace DepthReduction.Pairing
open Bank SiteCompiler Junction

structure FrameBackend (α : Type*) [DecidableEq α] where
  switches : (α → Bool) → List (OldSite α) → List (OldSite α) → List Switch
  read : (α → Bool) → List (OldSite α) → (r : OldSite α) → Fin r.axes.length → FrameTerm Wire
  taps : ∀ cut ls rs test, (selected (switches cut ls rs) test).length ≤
    (selected (blockSwitches cut ls rs) test).length
  full : ∀ {cut ls rs d a}, Interface cut ls rs d a → ∀ r ∈ rs, ∀ i,
    ((read cut ls r i).expand).length ≤ frameConstant d*(a+1)^2
  marked_read : ∀ {cut ls rs d a}, Interface cut ls rs d a → ∀ r ∈ rs, ∀ i w,
    (marked w (read cut ls r i).expand).length ≤ markedFrameConstant d*(a+1)
  receiver : ∀ cut ls r i {t}, t ∈ (read cut ls r i).expand →
    ∀ {w}, w ∈ t → ∀ b, nextCut b w → frameReceiver w = some r.id

variable [DecidableEq α]

def FrameBackend.block (B : FrameBackend α) (outer inner : α → Bool)
    (ls rs : List (OldSite α)) (prev : Frames α) :=
  assembleBlock outer inner ls rs prev (B.switches inner ls rs) (B.read inner ls)

def FrameBackend.frames (B : FrameBackend α) (cut : α → Bool) (ls rs : List (OldSite α)) : Frames α :=
  rs.map fun r => ⟨r,B.read cut ls r⟩

def paperFrames : FrameBackend α where
  switches := blockSwitches
  read := fun cut ls r => (right cut ls r).frame
  taps := fun _ _ _ _ => le_rfl
  full := Interface.frame_size
  marked_read := Interface.marked_frame
  receiver := right_frame_receiver

end DepthReduction.Pairing

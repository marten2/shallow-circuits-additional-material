module

public import DepthReduction.Uniform.ShorResidueBankNative
public import DepthReduction.Uniform.ShorCountTreeReplay

/-! # Exact residue circuit with numbered local count replay -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open Circuit NativeBank ShorUniform ShorCountTree Exact.ShorModExp
open Manuscript.Pair (placeProg placeProg_depth)

set_option backward.isDefEq.respectTransparency false

/-- Each tree node uses the program read from its fixed numbered
local serializer. The same XOR-write nodes clear the tree top down. -/
@[no_expose] noncomputable def residueSiteReplay (src : Source) (i : SiteIndex src) :
    Program (SiteFrame src) :=
  siteScatter src i ++ placeProg (siteTreePorts src) (emittedCountUp (siteHeight src)) ++
    siteBroadcast src ++ siteLookup src i ++ Inverse.compact (siteBroadcast src) ++
    placeProg (siteTreePorts src) (emittedCountDown (siteHeight src)) ++
    Inverse.compact (siteScatter src i)

private theorem replay_up_basis (src : Source) (u : Assignment (siteHeight src))
    (x : Fin src.exponentWidth → Bool) (y : Fin (lookupColumns src) → Bool) :
    run (placeProg (siteTreePorts src) (emittedCountUp (siteHeight src)))
        (basis (siteWord x y (startWord _ u) (fun _ => false))) =
      basis (siteWord x y (readyWord _ u) (fun _ => false)) := by
  apply residuePlaced_basis
  · exact emittedCountUp_basis _ _
  · intro j off
    rcases j with (j|j)|(j|(j|j))
    · rfl
    · rfl
    · exact False.elim (off ⟨j,rfl⟩)
    · rfl
    · rfl

private theorem replay_down_basis (src : Source) (u : Assignment (siteHeight src))
    (x : Fin src.exponentWidth → Bool) (y : Fin (lookupColumns src) → Bool) :
    run (placeProg (siteTreePorts src) (emittedCountDown (siteHeight src)))
        (basis (siteWord x y (readyWord _ u) (fun _ => false))) =
      basis (siteWord x y (startWord _ u) (fun _ => false)) := by
  apply residuePlaced_basis
  · exact emittedCountDown_basis _ _
  · intro j off
    rcases j with (j|j)|(j|(j|j))
    · rfl
    · rfl
    · exact False.elim (off ⟨j,rfl⟩)
    · rfl
    · rfl

theorem residueSiteReplay_basis (src : Source) (i : SiteIndex src)
    (x : Fin src.exponentWidth → Bool) (y : Fin (lookupColumns src) → Bool) :
    run (residueSiteReplay src i) (basis (siteWord x y (fun _ => false) (fun _ => false))) =
      basis (siteWord x (fun j => xor (y j) (residueBit src i x j)) (fun _ => false) (fun _ => false)) := by
  let u := paddedAssignment (siteOccurrencesWord src i x)
  let y' := fun j => xor (y j) (residueBit src i x j)
  have cleanFlags : run (Inverse.compact (siteBroadcast src))
      (basis (siteWord x y' (readyWord _ u) (siteFlags u))) =
        basis (siteWord x y' (readyWord _ u) (fun _ => false)) := by
    rw [← siteBroadcast_basis,Inverse.compact_cancel]
  have cleanScatter : run (Inverse.compact (siteScatter src i))
      (basis (siteWord x y' (startWord _ u) (fun _ => false))) =
        basis (siteWord x y' (fun _ => false) (fun _ => false)) := by
    rw [← siteScatter_basis,Inverse.compact_cancel]
  rw [residueSiteReplay]
  simp only [run_append]
  rw [siteScatter_basis,replay_up_basis,siteBroadcast_basis,siteLookup_basis]
  change run (Inverse.compact (siteScatter src i))
    (run (placeProg (siteTreePorts src) (emittedCountDown (siteHeight src)))
      (run (Inverse.compact (siteBroadcast src)) (basis (siteWord x y' (readyWord _ u) (siteFlags u))))) = _
  rw [cleanFlags,replay_down_basis,cleanScatter]

theorem residueSiteReplay_depth (src : Source) (i : SiteIndex src) :
    depth (residueSiteReplay src i) ≤ 51 + 26*siteHeight src := by
  have up := emittedCountUp_depth (siteHeight src)
  have down := emittedCountDown_depth (siteHeight src)
  have broadcast := Inverse.compact_depth_le (siteBroadcast src)
  have scatter := Inverse.compact_depth_le (siteScatter src i)
  rw [siteBroadcast_depth] at broadcast
  rw [siteScatter_depth] at scatter
  have clocks : depth (residueSiteReplay src i) =
      depth (siteScatter src i)+
      depth (placeProg (siteTreePorts src) (emittedCountUp (siteHeight src)))+
      depth (siteBroadcast src)+depth (siteLookup src i)+
      depth (Inverse.compact (siteBroadcast src))+
      depth (placeProg (siteTreePorts src) (emittedCountDown (siteHeight src)))+
      depth (Inverse.compact (siteScatter src i)) := by
    simp [residueSiteReplay,depth,Nat.add_assoc]
  rw [clocks,siteScatter_depth,siteBroadcast_depth,siteLookup_depth,placeProg_depth,placeProg_depth]
  omega

end DepthReduction.Uniform.ShorResidueSource

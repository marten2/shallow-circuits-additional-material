module

public import DepthReduction.SeedConnections

/-! # Physical Hadamard cuts of the spatial seed

On an idle path the output half of the layer Choi state is passed directly
to the next connection. Although it is also the address reserved for rail
zero of a prospective forward station, no Hadamard is scheduled there.
All eight readouts of a rotating path do change basis.
-/

@[expose] public section
namespace DepthReduction.Seed.Native.Spatial
open Circuit Bank

def rotates (p : Program (Fin n)) (j : ℕ) (q : Fin n) : Bool :=
  (p[j]?.map fun l => decide ((ofPhysical l).rotation q ≠ .identity)).getD false

def allowed (enabled : ℕ → Fin n → Bool) : Wire n → Prop
  | .bell j q .. => enabled j q
  | _ => True

private theorem frame_allowed (l : Layer n) (j : ℕ) (en : ℕ → Fin n → Bool)
    (current : ∀ q, l.rotation q ≠ .identity → en j q) (i : Coord n) :
    Pairing.From (allowed en) (frame l j i) := by
  rcases i with ⟨q,a⟩
  cases hr : l.rotation q with
  | identity => cases a <;> simp [frame,hr,Pairing.From,lit,allowed]
  | T | invT =>
    have h := current q (by simp [hr])
    cases a <;> simp [frame,hr,Pairing.From,seedFrame,select,mul,lit,allowed,h]

private theorem phase_allowed (l : Layer n) (j : ℕ) (en : ℕ → Fin n → Bool)
    (current : ∀ q, l.rotation q ≠ .identity → en j q) (i : Coord n) :
    Pairing.From (allowed en) (Seed.phase l j i) := by
  apply Pairing.from_add (Pairing.from_lit trivial)
  split
  · rename_i h
    simp [switchPhase,quadratic,sum,mul,lit,Pairing.From,allowed,current _ h.2]
  · simp [Pairing.From]

private theorem emit_allowed (ls : List (Layer n)) (j : ℕ) (en : ℕ → Fin n → Bool)
    (clocks : ∀ k l, ls[k]? = some l → ∀ q, l.rotation q ≠ .identity → en (j+k) q)
    (prev : Coord n → Poly (Wire n)) (old : ∀ i, Pairing.From (allowed en) (prev i)) :
    ∀ p ∈ emit j prev ls, Pairing.From (allowed en) p := by
  induction ls generalizing j prev with
  | nil =>
    intro p hp; obtain rfl : p = _ := List.mem_singleton.mp hp
    exact Pairing.from_rows _ _ (fun i _ => Pairing.from_mul (old i) (Pairing.from_lit trivial))
  | cons l ls ih =>
    have now := clocks 0 l rfl
    intro p hp; rcases List.mem_cons.mp hp with e|next
    · subst p
      exact Pairing.from_rows _ _ (fun i _ => Pairing.from_mul
        (Pairing.from_add (Pairing.from_lit trivial) (Pairing.from_rows _ _ (fun i _ => old i)))
        (phase_allowed l j en now i))
    · exact ih (j+1) (fun k t h => by
        simpa only [show j+1+k=j+(k+1) by omega] using clocks (k+1) t h) _
        (frame_allowed l j en now) p next

theorem emitted_allowed (p : Program (Fin n)) (v : (chain p).Register) : allowed (rotates p) v.val := by
  obtain ⟨b,hb,hw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp v.property)
  obtain ⟨word,ht,hw⟩ := List.mem_flatten.mp hw
  apply ((emit_allowed (p.map ofPhysical) 0 (rotates p) ?_ (fun _ => []) (by simp [Pairing.From]) b hb) word ht).2 _ hw
  intro k l h q hq
  simp only [List.getElem?_map] at h
  obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp h
  simp [rotates,hs,hq]

def physicalCut (p : Program (Fin n)) (b : ℕ) (w : Physical n p.length) : Bool :=
  match w with
  | .inl _ => false
  | .inr a =>
    match unname _ a with
    | some (.bell j q ..) => rotates p j q && (b == j+1)
    | some (.write j _) => b == j+1
    | _ => false

theorem physicalCut_active (p : Program (Fin n)) (b : ℕ) (v : (chain p).Register) :
    physicalCut p b (.inr (active p v)) = Seed.cut b v.val := by
  have name : unname _ (active p v) = some v.val := unname_locate _ _ _
  rw [physicalCut,name]
  have en := emitted_allowed p v
  generalize h : v.val = a at en ⊢
  cases a <;> simp_all [allowed,Seed.cut]

/-- All endpoints of an actual station are read, including endpoints absent
from the support of a later frame polynomial. -/
theorem physicalCut_station (p : Program (Fin n)) (side : Bool) (a : GraphPair p) (b : ℕ) :
    physicalCut p b (.inr (stationPort p side a)) = (b == a.1.val.1.val+1) := by
  have on : (ofPhysical p[a.1.val.1.val]).rotation a.1.val.2 ≠ .identity := a.1.property
  simp [physicalCut,stationPort_name,rotates,on]

/-- For a clock without a T on this wire the unused Bell address aliases
its outgoing live data. The full-register Hadamard mask leaves it alone. -/
theorem physicalCut_idleLive (p : Program (Fin n)) (j : Fin p.length) (q : Fin n) (b : ℕ)
    (idle : (ofPhysical (p.get j)).rotation q = .identity) :
    physicalCut p b (.inr (.inl (j,live (p.get j) q))) = false := by
  change (ofPhysical p[j.val]).rotation q = .identity at idle
  simp [live,idle,physicalCut,unname,rotates]

end DepthReduction.Seed.Native.Spatial

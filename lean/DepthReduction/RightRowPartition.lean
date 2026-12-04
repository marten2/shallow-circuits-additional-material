module

public import DepthReduction.RightMeasurementPorts
public import DepthReduction.RoutePathLayout
public import DepthReduction.SiteBellReadout
public import DepthReduction.SeedConnections

/-! # Factor the measured right-site graph into actual spatial route rows -/

@[expose] public section
namespace DepthReduction.Pairing.Preparation.SiteReadout.Right
open Bank Circuit Junction Slots SlotSupport SiteCompiler ProbeProgram
open Seed.Native.Spatial (complete Outside)
variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A)) (i : Fin rs.length)
    (unique : (rs.map OldSite.id).Nodup)

noncomputable def onNames {F : Type} (addr : F ↪ Wire) (z : F → Bool) (w : Wire) : Bool := by
  classical
  exact if h : ∃ t, addr t = w then z h.choose else false

theorem onNames_at {F : Type} (addr : F ↪ Wire) (z : F → Bool) (t : F) : onNames addr z (addr t) = z t := by
  classical
  simp [onNames]

def routeAddr (j : Job cut ls rs i) : Links.Space (route cut ls rs i j).program.length ↪ Wire :=
  ⟨Links.name (key cut ls rs i j) _,Links.name_injective ..⟩

def signAddr : SignPorts (rs.get i).axes.length ↪ Wire := ⟨signWire (rs.get i) false,signWire_inj ..⟩

def maskEdges (m : Links.Masks (rs.get i)) :=
  let s := rs.get i
  (matching (2^s.axes.length) (m.val.length%2 == 1) false).map fun (a,b) =>
    ((right cut ls s).bell m.val a,(right cut ls s).bell m.val b)

noncomputable def signRow (out : Wire → Bool) (z : SignPorts (rs.get i).axes.length → Bool) :=
  let R := right cut ls (rs.get i)
  phase (PreparationGraph.bit (bellEdges _ R.bell) (onNames (signAddr rs i) z)) * coefficient z (out ∘ signAddr rs i)

noncomputable def routeRow (j : Job cut ls rs i) (v : Wire → Bool) (z : Links.Space (route cut ls rs i j).program.length → Bool) :=
  let r := route cut ls rs i j
  let addr := routeAddr cut ls rs i j
  phase (PreparationGraph.bit (Adaptive.routeEdges r v) (onNames addr z)) * coefficient z (v ∘ addr)

abbrev Remainder := Outside (sectors cut ls rs i unique)

noncomputable instance : Fintype (Remainder cut ls rs i unique) := Fintype.ofFinite _

private theorem raw_at (z : Ports cut ls rs i → Bool) (q : Ports cut ls rs i) :
    rawWord cut ls rs (.inr i) z (paperName cut ls rs q.val) = z q := by
  have h := congrFun (physicalWord_named cut ls rs (fun p =>
    if h : owner (paperName cut ls rs p) = (site ls rs (.inr i)).id then z ⟨p,h⟩ else false)) q.val
  exact h.trans (dite_eq_left q.property)

private theorem edge_same (es : PreparationGraph.Edges Wire) (u v : Wire → Bool)
    (same : ∀ e ∈ es, u e.1 = v e.1 ∧ u e.2 = v e.2) : PreparationGraph.bit es u = PreparationGraph.bit es v := by
  apply congrArg parity
  apply List.map_congr_left; intro e he
  rw [(same e he).1,(same e he).2]

private theorem sign_phase (z : Ports cut ls rs i → Bool) :
    let R := right cut ls (rs.get i)
    PreparationGraph.bit (bellEdges _ R.bell) (rawWord cut ls rs (.inr i) z) =
      PreparationGraph.bit (bellEdges _ R.bell) (onNames (signAddr rs i) (z ∘ signPorts cut ls rs (.inr i))) := by
  dsimp only
  apply edge_same; intro e he
  obtain ⟨sub,hsub,hs⟩ := List.mem_flatMap.mp he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
  have bound := List.mem_range.mp ha
  let s := rs.get i
  let M := emittedMaskEquiv s.axes.length
  obtain ⟨m,eq⟩ := M.surjective ⟨sub,hsub⟩
  have subeq : maskPositions _ m.val = sub := congrArg Subtype.val eq
  have equal (j : ℕ) (ok : j < 2^s.axes.length) :
      rawWord cut ls rs (.inr i) z ((right cut ls s).bell sub j) =
        onNames (signAddr rs i) (z ∘ signPorts cut ls rs (.inr i)) ((right cut ls s).bell sub j) := by
    let p : SignPorts s.axes.length := .inr (m,⟨j,ok⟩)
    have pos : signAddr rs i p = (right cut ls s).bell sub j := by
      change Wire.lateBell s.id ((maskPositions _ m.val).map Fin.val) j = _
      rw [subeq]; rfl
    have name : paperName cut ls rs (signPorts cut ls rs (.inr i) p).val = signAddr rs i p := signPorts_name ..
    rw [←pos,onNames_at,←name,raw_at]; rfl
  exact ⟨equal _ (by change 2*a < 2^s.axes.length; change a < 2^s.axes.length / 2 at bound; omega),
    equal _ (Nat.mod_lt _ (by positivity))⟩

private theorem path_phase (j : Job cut ls rs i) (v : Wire → Bool) (z : Ports cut ls rs i → Bool) :
    let r := route cut ls rs i j
    let addr := routeAddr cut ls rs i j
    PreparationGraph.bit (Adaptive.routeEdges r v) (rawWord cut ls rs (.inr i) z) =
      PreparationGraph.bit (Adaptive.routeEdges r v) (onNames addr (fun p => z (pathPort cut ls rs i unique ⟨j,p⟩))) := by
  dsimp only
  apply edge_same; intro e he
  have yes := RoutePath.route_edges_named cut ls (rs.get i) j.1.val j.2.1.val j.2.2 v e he
  have same (w : Wire) (h : w ∈ Set.range (routeAddr cut ls rs i j)) :
      rawWord cut ls rs (.inr i) z w = onNames (routeAddr cut ls rs i j)
        (fun p => z (pathPort cut ls rs i unique ⟨j,p⟩)) w := by
    obtain ⟨p,rfl⟩ := h
    rw [onNames_at]
    have eq : paperName cut ls rs (pathPort cut ls rs i unique ⟨j,p⟩).val = routeAddr cut ls rs i j p := pathPort_name ..
    rw [←eq,raw_at]
  exact ⟨same _ yes.1,same _ yes.2⟩

private theorem phase_join (a b : Bool) : phase (xor a b) = phase a * phase b := by cases a <;> cases b <;> norm_num [phase]

private theorem concat (xs : List α) (f : α → PreparationGraph.Edges Wire) (z : Wire → Bool) :
    phase (PreparationGraph.bit (xs.flatMap f) z) = (xs.map (fun a => phase (PreparationGraph.bit (f a) z))).prod := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.flatMap_cons,PreparationGraph.bit_append,phase_join,ih]; rfl

private theorem atPath (v out : Wire → Bool) (j : Job cut ls rs i) (p : Links.Space (route cut ls rs i j).program.length) :
    Adaptive.record v out (routeAddr cut ls rs i j p) = out (routeAddr cut ls rs i j p) := by
  have own := Links.owner_name (key cut ls rs i j) _ p
  change Links.owner (routeAddr cut ls rs i j p) = some _ at own
  generalize routeAddr cut ls rs i j p = w at own ⊢
  cases w <;> simp_all [Links.owner,Adaptive.record]

private theorem coeff (v out : Wire → Bool) (z : Ports cut ls rs i → Bool) :
    coefficient z (fun p => out (paperName cut ls rs p.val)) =
      coefficient (z ∘ signPorts cut ls rs (.inr i)) (out ∘ signAddr rs i) *
      (∏ j : Job cut ls rs i, coefficient (fun p => z (pathPort cut ls rs i unique ⟨j,p⟩))
        (Adaptive.record v out ∘ routeAddr cut ls rs i j)) *
      coefficient (fun p : Remainder cut ls rs i unique => z p.val) (fun p => out (paperName cut ls rs p.val.val)) := by
  classical
  let e := sectors cut ls rs i unique
  let get (q : Ports cut ls rs i) := scale * phase (z q && out (paperName cut ls rs q.val))
  change (∏ q, get q) = _
  rw [←(complete e).prod_comp get,Fintype.prod_sum_type]
  congr 1
  change (∏ q : Sectors cut ls rs i, get (e q)) = _
  rw [Fintype.prod_sum_type,Fintype.prod_sigma]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl; intro p _
    change scale * phase (_ && out (paperName cut ls rs (signPorts cut ls rs (.inr i) p).val)) = _
    rw [signPorts_name cut ls rs (.inr i) p]; rfl
  · apply Finset.prod_congr rfl; intro j _; apply Finset.prod_congr rfl; intro p _
    change scale * phase (_ && out (paperName cut ls rs (pathPort cut ls rs i unique ⟨j,p⟩).val)) =
      scale * phase (_ && Adaptive.record v out (routeAddr cut ls rs i j p))
    rw [pathPort_name cut ls rs i unique ⟨j,p⟩,atPath]; rfl

/-- Each spatial route has a separate normalized Fourier row on its named
ports. The remaining sign-site coordinates retain their physical row. -/
theorem partition (v out : Wire → Bool) (z : Ports cut ls rs i → Bool) :
    row cut ls rs v out (.inr i) z =
      signRow cut ls rs i out (z ∘ signPorts cut ls rs (.inr i)) *
      (∏ j : Job cut ls rs i, routeRow cut ls rs i j (Adaptive.record v out)
        (fun p => z (pathPort cut ls rs i unique ⟨j,p⟩))) *
      coefficient (fun p : Remainder cut ls rs i unique => z p.val) (fun p => out (paperName cut ls rs p.val.val)) := by
  let R := right cut ls (rs.get i)
  let w := rawWord cut ls rs (.inr i) z
  let read := Adaptive.record v out
  change phase (PreparationGraph.bit (bellEdges _ R.bell ++ (routes R).flatMap (fun p => Adaptive.routeEdges p read)) w) * _ = _
  rw [PreparationGraph.bit_append,phase_join,sign_phase,concat,route_product cut ls rs i,coeff cut ls rs i unique v out z]
  simp only [routeRow,signRow,Finset.prod_mul_distrib]
  dsimp only [w,read] at *
  simp only [path_phase cut ls rs i unique]
  ac_rfl

end DepthReduction.Pairing.Preparation.SiteReadout.Right

module

public import DepthReduction.BlockContraction

/-! # Adaptive matchings of the generated physical block

The two sets of switch differences select an actual matching on each probe
hop. The left subset controls similarly select B or ABA. The accepting
CZ and every fixed right one-hot matching remain in the resulting graph.
-/

@[expose] public section
namespace DepthReduction.Pairing.Preparation.Adaptive
open Junction PreparationGraph SiteCompiler ProbeProgram

private def fold (xs : List α) (f : α → Bool) := parity (xs.map f)

private theorem split (xs : List α) (f g : α → Bool) :
    fold xs (fun x => xor (f x) (g x)) = xor (fold xs f) (fold xs g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change xor (xor (f a) (g a)) (fold xs _) = xor (xor (f a) (fold xs f)) (xor (g a) (fold xs g))
    rw [ih]; simp only [Bool.xor_assoc,Bool.xor_left_comm]

private theorem flat (xs : List α) (es : α → Edges β) (v : β → Bool) :
    bit (xs.flatMap es) v = fold xs (fun i => bit (es i) v) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.flatMap_cons,bit_append,ih]; rfl

private theorem rekey (xs : Edges α) (key : α → β) (v : β → Bool) :
    bit (xs.map (fun (a,b) => (key a,key b))) v = bit xs (v ∘ key) := by
  simp [PreparationGraph.bit,List.map_map,Function.comp_def]

private theorem tests (ss : List Switch) (c : Wire → Bool) (v : Wire → Bool) :
    bit (selected ss c) v = fold ss (fun sw => c sw.control && bit sw.difference v) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    cases hs : c s.control
    · simpa [selected,fold,parity,hs] using ih
    · simpa [selected,bit_append,fold,parity,hs] using congrArg (xor (bit s.difference v)) ih

private theorem switch_xor (ss : List Switch) (a b v : Wire → Bool) :
    bit (selected ss (fun w => xor (a w) (b w))) v =
      xor (bit (selected ss a) v) (bit (selected ss b) v) := by
  rw [tests,tests,tests,←split]
  apply congrArg (fold ss)
  funext s; cases bit s.difference v <;> simp

private theorem tested_groups (xs : List α) (ss : α → List Switch) (c v : Wire → Bool) :
    bit (selected (xs.flatMap ss) c) v = fold xs (fun i => bit (selected (ss i) c) v) := by
  have ap (l k : List Switch) : selected (l++k) c = selected l c ++ selected k c := by
    simp [selected]
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.flatMap_cons,ap,bit_append,ih]; rfl

def routeEdges (r : Route Wire) (control : Wire → Bool) : Edges Wire :=
  (r.program.flatMap fun ch => hopEdges ch.2 (r.program.length+1) (control ch.1)) ++
    [(r.exits false r.program.length,r.exits true r.program.length)]

/-- Each literal selects the matching of both rails at its own station. -/
theorem route_toggle (r : Route Wire) (c v : Wire → Bool) :
    bit (routeEdges r c) v = xor (bit (routeDefault r) v) (bit (selected (routeSwitches r) c) v) := by
  simp only [routeEdges,routeDefault,bit_append,flat,tests]
  let n := r.program.length+1
  let sw (pair : Wire × Hop Wire) : Switch := ⟨pair.1,[false,true].flatMap fun b => (List.range n).flatMap fun j =>
    [(pair.2.incoming b j,pair.2.outgoing b j),(pair.2.incoming b j,pair.2.outgoing b ((j+1)%n))]⟩
  change xor (fold _ _) _ = xor (xor (fold _ _) _) (fold (r.program.map sw) _)
  have fmap {ι κ : Type} (xs : List ι) (f : ι → κ) (g : κ → Bool) :
      fold (xs.map f) g = fold xs (fun a => g (f a)) := by simp [fold,List.map_map,Function.comp_def]
  rw [fmap]
  have hop (p : Wire × Hop Wire) : bit (hopEdges p.2 n (c p.1)) v =
      xor (bit (hopEdges p.2 n false) v) (c (sw p).control && bit (sw p).difference v) := by
    change _ = xor _ (c p.1 && _)
    rw [show bit (sw p).difference v = _ from hop_difference p.2 n v]
    cases c p.1 <;> simp
  change xor (fold r.program (fun p => bit (hopEdges p.2 n (c p.1)) v)) _ = _
  simp only [hop,split]
  simp only [n,Bool.xor_assoc,Bool.xor_comm]

def bells (s : OldSite α) (flip : List (Fin s.axes.length) → Bool) :=
  (subsets s.axes.length).flatMap fun sub =>
    (matching (2^s.axes.length) (sub.length%2 == 1) (flip sub)).map fun (a,b) =>
      ((left s none).bell sub a,(left s none).bell sub b)

def leftDiff (s : OldSite α) (flip : List (Fin s.axes.length) → Bool) (v : Wire → Bool) :=
  parity ((subsets s.axes.length).map fun sub =>
    let odd := sub.length%2 == 1
    flip sub && bit (matching (2^s.axes.length) odd false ++ matching (2^s.axes.length) odd true)
      (v ∘ (left s none).bell sub))

theorem bell_toggle (s : OldSite α) (flip : List (Fin s.axes.length) → Bool) (v : Wire → Bool) :
    bit (bells s flip) v = xor (bit (bellEdges s.axes.length (left s none).bell) v) (leftDiff s flip v) := by
  simp only [bells,bellEdges,flat,rekey]
  change _ = xor (fold _ _) (fold _ _)
  rw [←split]
  apply congrArg (fold _)
  funext sub
  dsimp only
  rw [bit_append]
  cases flip sub <;> simp

def edges [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α))
    (flip : (s : OldSite α) → List (Fin s.axes.length) → Bool) (c : Wire → Bool) :=
  (ls.flatMap (fun s => bells s (flip s))) ++
    (rs.flatMap fun s =>
      let r := right cut ls s
      bellEdges s.axes.length r.bell ++ (routes r).flatMap (fun path => routeEdges path c))

/-- The entire adaptive block graph, with both classes of literals contributing
to selection at their own occurrences. -/
theorem edges_toggle [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α))
    (flip : (s : OldSite α) → List (Fin s.axes.length) → Bool) (a b v : Wire → Bool) :
    bit (edges cut ls rs flip (fun w => xor (a w) (b w))) v =
      xor (xor (bit (defaultEdges cut ls rs) v) (parity (ls.map fun s => leftDiff s (flip s) v)))
        (xor (bit (selected (blockSwitches cut ls rs) a) v) (bit (selected (blockSwitches cut ls rs) b) v)) := by
  rw [←switch_xor]
  simp only [edges,defaultEdges,bit_append,flat,bell_toggle,split,blockSwitches,←routes_switches,tested_groups,route_toggle]
  simp only [fold,Bool.xor_assoc,Bool.xor_comm]

end DepthReduction.Pairing.Preparation.Adaptive

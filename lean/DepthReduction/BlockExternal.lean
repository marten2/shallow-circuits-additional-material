module

public import DepthReduction.PairingFourier
public import DepthReduction.BlockContraction

/-! # External switches of a generated block

A left subset switches its matching once for each enabled axis it contains.
A route switch is controlled by the left write, right write or native Z row
that names its selector. The regrouping below keeps repeated tests and
repeated occurrences in both edge lists.
-/

@[expose] public section

namespace DepthReduction.Pairing.Preparation.External
open Junction Bank PreparationGraph SiteCompiler
variable {A : Type}

def total (xs : List ι) (f : ι → Bool) := parity (xs.map f)

private theorem add (xs : List ι) (f g : ι → Bool) :
    total xs (fun x => xor (f x) (g x)) = xor (total xs f) (total xs g) := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    change xor (xor _ _) (total t _) = xor (xor _ _) (xor _ _)
    rw [ih]
    change xor (xor _ _) (xor (total t f) (total t g)) = xor (xor _ (total t f)) (xor _ (total t g))
    simp only [Bool.xor_assoc,Bool.xor_left_comm]

private theorem cat (xs ys : List ι) (f : ι → Bool) :
    total (xs++ys) f = xor (total xs f) (total ys f) := by
  induction xs with
  | nil => simp [total,parity]
  | cons h t ih => change xor _ (total (t++ys) f) = _; rw [ih]; exact (Bool.xor_assoc ..).symm

private theorem zero (xs : List ι) : total xs (fun _ => false) = false := by
  induction xs with | nil => rfl | cons h t ih => exact (Bool.false_xor _).trans ih

private theorem mul (a : Bool) (xs : List ι) (f : ι → Bool) :
    (a && total xs f) = total xs (fun i => a && f i) := by
  cases a <;> simp [zero]

private theorem exchange (xs : List ι) (ys : List κ) (f : ι → κ → Bool) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => exact (zero ys).symm
  | cons h t ih =>
    change xor (total ys (f h)) (total t _) = total ys (fun y => xor (f h y) (total t _))
    rw [ih,add]

private theorem groups (xs : List ι) (f : ι → List κ) (g : κ → Bool) :
    total (xs.flatMap f) g = total xs (fun x => total (f x) g) := by
  induction xs with
  | nil => rfl
  | cons h t ih => rw [List.flatMap_cons,cat,ih]; rfl

private theorem filtered (xs : List ι) (p f : ι → Bool) :
    total (xs.filter p) f = total xs (fun x => p x && f x) := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    cases hp : p h
    · simpa [total,parity,hp] using ih
    · simpa [total,parity,hp] using congrArg (xor (f h)) ih

private theorem selected_eq (ss : List Switch) (p : Wire → Bool) (z : Wire → Bool) :
    bit (selected ss p) z = total ss (fun sw => p sw.control && bit sw.difference z) := by
  change total ((ss.filter _).flatMap _) _ = _
  rw [groups,filtered]; rfl

def writeTest (s : SiteId) (i : ℕ) : Wire → Bool
  | .write t j _ => t == s && j == i
  | _ => false

def leftLabel [DecidableEq A] (outer : A → Bool) (prev : Frames A) (s : OldSite A)
    (i : Fin s.axes.length) (v : Wire → Bool) :=
  xor (v (.source s.id i)) (parity ((incoming outer prev s.axes[i]).map (fun f => eval f.expand v)))

def subsetFlip (s : OldSite A) (label : Fin s.axes.length → Bool) (sub : List (Fin s.axes.length)) :=
  parity (((List.finRange s.axes.length).filter sub.contains).map label)

def subsetDifference (s : OldSite A) (sub : List (Fin s.axes.length)) (x : ℕ → Bool) :=
  let odd := sub.length % 2 == 1
  bit (matching (2^s.axes.length) odd false ++ matching (2^s.axes.length) odd true) x

def axesTotal (sites : List (OldSite A)) (f : (s : OldSite A) → Fin s.axes.length → Bool) :=
  total sites (fun s => total (List.finRange s.axes.length) (f s))

/-- Parity of the external rows whose selectors address a given switch. -/
def controls [DecidableEq A] (outer : A → Bool) (ls rs : List (OldSite A)) (prev : Frames A)
    (v : Wire → Bool) (w : Wire) :=
  xor (xor
    (axesTotal ls (fun s i => leftLabel outer prev s i v && writeTest s.id i w))
    (axesTotal rs (fun s i => v (.source s.id i) && writeTest s.id i w)))
    (axesTotal ls (fun s i => v (.pauliZ s.id i) && (w == .pauliZ s.id i)))

private theorem route_groups (sites : List (OldSite A)) (lab : (s : OldSite A) → Fin s.axes.length → Bool)
    (test : (s : OldSite A) → Fin s.axes.length → Wire → Bool) (ss : List Switch) (z : Wire → Bool) :
    axesTotal sites (fun s i => lab s i && bit (selected ss (test s i)) z) =
      total ss (fun sw => axesTotal sites (fun s i => lab s i && test s i sw.control) && bit sw.difference z) := by
  unfold axesTotal
  simp only [selected_eq,mul,←Bool.and_assoc]
  conv_lhs =>
    arg 2; ext s
    rw [exchange]
  rw [exchange]
  apply congrArg (total ss); funext sw
  have shift {ι : Type} (xs : List ι) (f : ι → Bool) (k : Bool) : total xs (fun i => f i && k) = (total xs f && k) := by
    cases k <;> simp [zero]
  simp only [shift]

private theorem matching_groups (s : OldSite A) (lab : Fin s.axes.length → Bool)
    (diff : List (Fin s.axes.length) → Bool) :
    total (List.finRange s.axes.length) (fun i => lab i && total ((subsets s.axes.length).filter (·.contains i)) diff) =
      total (subsets s.axes.length) (fun sub => subsetFlip s lab sub && diff sub) := by
  simp only [filtered,mul]
  rw [exchange]
  apply congrArg (total _); funext sub
  change total _ (fun i => lab i && (sub.contains i && diff sub)) =
    (total ((List.finRange s.axes.length).filter sub.contains) lab && diff sub)
  rw [filtered]
  cases diff sub <;> simp [zero,Bool.and_comm]

private theorem plain (w : Wire) (v : Wire → Bool) : eval (literal w).expand v = v w := by
  simp [literal,Endpoint.expand,eval_add,eval_sum,quadratic,eval_lit,parity]

private theorem graph_plain (es : List (Wire × Wire)) (v : Wire → Bool) :
    eval (phasePairs (es.map fun (a,b) => (literal a,literal b))) v = bit es v := by
  simp [phasePairs,eval_sum,quadratic,eval_mul,plain,List.map_map,Function.comp_def,bit]

def leftChoices (ls : List (OldSite A)) (lab : (s : OldSite A) → Fin s.axes.length → Bool)
    (endpoint : (s : OldSite A) → List (Fin s.axes.length) → ℕ → Bool) :=
  total ls fun s => total (subsets s.axes.length) fun sub =>
    subsetFlip s (lab s) sub && subsetDifference s sub (endpoint s sub)

/-- Evaluate row labels on their fixed transcript and the bank graph
endpoints on an independently chosen computational basis word. -/
def weightedGraph (rows : List (Row Wire)) (record endpoints : Wire → Bool) :=
  parity (rows.map fun r => eval r.label record && eval r.graphPhase endpoints)

theorem weighted_regroup_for [DecidableEq A] (outer cut : A → Bool) (ls rs : List (OldSite A)) (prev : Frames A)
    (ss : List Switch) (frame : (s : OldSite A) → Fin s.axes.length → FrameTerm Wire) (record v : Wire → Bool) :
    weightedGraph (assembleBlock outer cut ls rs prev ss frame).rows record v =
      xor (leftChoices ls (fun s i => leftLabel outer prev s i record) (fun s sub j =>
        measuredEndpoint ss s.id (slotReceivers cut s rs) (sub.map Fin.val) j v))
        (bit (selected ss (controls outer ls rs prev record)) v) := by
  let L (s : OldSite A) i := leftLabel outer prev s i record
  let R (s : OldSite A) (i : Fin s.axes.length) := record (.source s.id i)
  let Z (s : OldSite A) (i : Fin s.axes.length) := record (.pauliZ s.id i)
  let wt (s : OldSite A) (i : Fin s.axes.length) := writeTest s.id i.val
  let zt (s : OldSite A) (i : Fin s.axes.length) (w : Wire) := w == .pauliZ s.id i
  let diff (s : OldSite A) (sub : List (Fin s.axes.length)) :=
    subsetDifference s sub (fun j => measuredEndpoint ss s.id (slotReceivers cut s rs) (sub.map Fin.val) j v)
  let lrow (s : OldSite A) (i : Fin s.axes.length) := leftRow s (destinations cut s rs) ss i (incoming outer prev s.axes[i])
  have lh (s : OldSite A) (i : Fin s.axes.length) :
      (eval (lrow s i).label record && eval (lrow s i).graphPhase v) =
      xor (L s i && total ((subsets s.axes.length).filter (·.contains i)) (diff s))
        (L s i && bit (selected ss (wt s i)) v) := by
    change (eval _ record && eval (leftRow _ _ _ _ _).graphPhase v) = _
    rw [left_graph_for cut rs ss]
    have lab : eval (lrow s i).label record = L s i := by
      simp [L,lrow,Row.label,leftRow,leftLabel,eval_add,eval_sum,eval_lit,List.map_map,Function.comp_def]
    rw [lab]; change (_ && xor _ _) = _
    cases L s i <;> simp [diff,total,subsetDifference]
    congr 2
  have rh (s : OldSite A) (i : Fin s.axes.length) :
      (eval (rightRow s ss i).label record && eval (rightRow s ss i).graphPhase v) =
        (R s i && bit (selected ss (wt s i)) v) := by
    have e := graph_plain (selected ss (wt s i)) v
    have eq : direct s ss i = (selected ss (wt s i)).map (fun (a,b) => (literal a,literal b)) := by
      congr 2
    have lab : eval (rightRow s ss i).label record = R s i := by
      simp [Row.label,rightRow,R,eval_add,eval_lit,eval_sum,parity]
    rw [lab]
    change (R s i && eval (phasePairs (direct s ss i)) v) = _
    rw [eq,e]
  have zh (s : OldSite A) (i : Fin s.axes.length) :
      (eval (nativeRow s ss i).label record && eval (nativeRow s ss i).graphPhase v) =
        (Z s i && bit (selected ss (zt s i)) v) := by
    have e := graph_plain (selected ss (zt s i)) v
    have lab : eval (nativeRow s ss i).label record = Z s i := by
      simp [Row.label,nativeRow,Z,eval_add,eval_lit,eval_sum,parity]
    rw [lab]
    exact congrArg (Z s i && ·) e
  let f (r : Row Wire) := eval r.label record && eval r.graphPhase v
  change total (((ls.flatMap fun s => (List.finRange s.axes.length).map (lrow s)) ++
    (rs.flatMap fun s => (List.finRange s.axes.length).map (rightRow s ss))) ++
    (ls.flatMap fun s => (List.finRange s.axes.length).map (nativeRow s ss))) f = _
  have mapT {ι κ : Type} (xs : List ι) (g : ι → κ) (p : κ → Bool) : total (xs.map g) p = total xs (fun x => p (g x)) := by
    simp [total,List.map_map,Function.comp_def]
  simp only [cat,groups,mapT,f,lh,rh,zh,add,matching_groups]
  change xor (xor (xor _ (axesTotal ls _)) (axesTotal rs _)) (axesTotal ls _) = _
  rw [route_groups ls L wt ss v,route_groups rs R wt ss v,route_groups ls Z zt ss v,selected_eq]
  have fusion (h k u z : Bool) : (xor (xor h k) u && z) = xor (xor (h && z) (k && z)) (u && z) := by
    cases z <;> simp
  simp only [controls,fusion,add,L,R,Z,wt,zt,leftChoices,diff]
  simp only [Bool.xor_assoc]

theorem weighted_regroup [DecidableEq A] (outer cut : A → Bool) (ls rs : List (OldSite A)) (prev : Frames A)
    (record v : Wire → Bool) :
    let ss := blockSwitches cut ls rs
    weightedGraph (makeBlock outer cut ls rs prev).rows record v =
      xor (leftChoices ls (fun s i => leftLabel outer prev s i record) (fun s sub j =>
        measuredEndpoint ss s.id (slotReceivers cut s rs) (sub.map Fin.val) j v))
        (bit (selected ss (controls outer ls rs prev record)) v) :=
  weighted_regroup_for outer cut ls rs prev (blockSwitches cut ls rs)
    (fun s => (right cut ls s).frame) record v

theorem regroup [DecidableEq A] (outer cut : A → Bool) (ls rs : List (OldSite A)) (prev : Frames A)
    (v : Wire → Bool) :
    let ss := blockSwitches cut ls rs
    Junction.Fourier.graph (makeBlock outer cut ls rs prev).rows v =
      xor (leftChoices ls (fun s i => leftLabel outer prev s i v) (fun s sub j =>
        measuredEndpoint ss s.id (slotReceivers cut s rs) (sub.map Fin.val) j v))
        (bit (selected ss (controls outer ls rs prev v)) v) := weighted_regroup outer cut ls rs prev v v

private theorem bit_congr (edges : List (ι × ι)) (x y : ι → Bool)
    (agree : ∀ p ∈ edges, x p.1 = y p.1 ∧ x p.2 = y p.2) : bit edges x = bit edges y := by
  unfold bit
  apply congrArg parity
  apply List.map_congr_left; intro p hp
  rw [(agree p hp).1,(agree p hp).2]

private theorem matching_bound (n : ℕ) (positive : 0 < n) (odd flip : Bool) {e : ℕ × ℕ}
    (h : e ∈ matching n odd flip) : e.1 < n ∧ e.2 < n := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  have hi := List.mem_range.mp hj
  constructor
  · change 2*j < n; omega
  · cases flip <;> exact Nat.mod_lt _ positive

/-- Evaluate the emitted rows on the physical slots, then recover their two
external phase contributions on unslotted coordinates after the shear. -/
theorem weighted_physical_graph [DecidableEq A] (outer cut : A → Bool) (ls rs : List (OldSite A))
    (prev : Frames A) (leftUnique : (ls.map OldSite.id).Nodup) (record v : Wire → Bool) :
    let ss := blockSwitches cut ls rs
    let z := mergedWord cut ls rs v
    weightedGraph (makeBlock outer cut ls rs prev).rows record v =
      xor (leftChoices ls (fun s i => leftLabel outer prev s i record)
        (fun s sub i => z (.early s.id (sub.map Fin.val) i none)))
        (bit (selected ss (controls outer ls rs prev record)) z) := by
  intro ss z
  rw [weighted_regroup]
  apply congrArg₂ xor
  · unfold leftChoices total
    apply congrArg parity
    apply List.map_congr_left; intro s hs
    apply congrArg parity
    apply List.map_congr_left; intro sub hsub
    apply congrArg (subsetFlip s _ sub && ·)
    unfold subsetDifference
    apply bit_congr
    intro e he
    have bound := (List.mem_append.mp he).elim (matching_bound _ (by positivity) _ _) (matching_bound _ (by positivity) _ _)
    have same (i : ℕ) (hi : i < 2^s.axes.length) :
        measuredEndpoint ss s.id (slotReceivers cut s rs) (sub.map Fin.val) i v =
          z (.early s.id (sub.map Fin.val) i none) := by
      have a := merged_early cut ls rs v s hs leftUnique sub hsub ⟨i,hi⟩
      exact ((generated_endpoint cut ls rs s (sub.map Fin.val) i v).symm.trans a.symm)
    exact ⟨same _ bound.1,same _ bound.2⟩
  · apply bit_congr
    intro e he
    obtain ⟨sw,hs,he⟩ := List.mem_flatMap.mp he
    have mem := (List.mem_filter.mp hs).1
    have inL (w : Wire) (hw : w ∈ [e.1,e.2]) : w ∈ Shear.lateNames ss :=
      List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨sw,mem,List.mem_flatMap.mpr ⟨e,he,hw⟩⟩)
    exact ⟨(merged_station cut ls rs v _ (inL _ (by simp))).symm,
      (merged_station cut ls rs v _ (inL _ (by simp))).symm⟩

theorem physical_graph [DecidableEq A] (outer cut : A → Bool) (ls rs : List (OldSite A))
    (prev : Frames A) (leftUnique : (ls.map OldSite.id).Nodup) (v : Wire → Bool) :
    let ss := blockSwitches cut ls rs
    let z := mergedWord cut ls rs v
    Junction.Fourier.graph (makeBlock outer cut ls rs prev).rows v =
      xor (leftChoices ls (fun s i => leftLabel outer prev s i v)
        (fun s sub i => z (.early s.id (sub.map Fin.val) i none)))
        (bit (selected ss (controls outer ls rs prev v)) z) := weighted_physical_graph outer cut ls rs prev leftUnique v v

/-- Endpoints outside the physically allocated raw and slot bits may vary
arbitrarily at fixed labels. -/
theorem weighted_congr [DecidableEq A] (outer cut : A → Bool) (ls rs : List (OldSite A))
    (prev : Frames A) (leftUnique : (ls.map OldSite.id).Nodup) (record v w : Wire → Bool)
    (eq : ∀ q, v (SlotSupport.names cut ls rs q) = w (SlotSupport.names cut ls rs q)) :
    weightedGraph (makeBlock outer cut ls rs prev).rows record v =
      weightedGraph (makeBlock outer cut ls rs prev).rows record w := by
  have same : v ∘ SlotSupport.names cut ls rs = w ∘ SlotSupport.names cut ls rs := funext eq
  simp only [weighted_physical_graph outer cut ls rs prev leftUnique,mergedWord,same]

end DepthReduction.Pairing.Preparation.External

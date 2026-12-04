module

public import DepthReduction.StationIncidence
public import DepthReduction.PostIncidence

/-! # Marked terms of a new junction phase -/

@[expose] public section

namespace DepthReduction.Pairing
open Bank SiteCompiler Junction

private theorem single_list (w : Wire) (xs : List Wire) :
    (marked w (sum (xs.map lit))).length = xs.count w := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (marked w (lit x ++ sum (xs.map lit))).length = _
    rw [marked_append,List.length_append,ih]
    by_cases h : x = w <;> simp_all [marked,lit,Nat.add_comm]; exact Ne.symm h

private theorem edge_list (w : Wire) (es : List (Wire × Wire)) :
    (marked w (quadratic (es.map fun (x,y) => (lit x,lit y)))).length = (es.filter (edgeHit w)).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (marked w (mul (lit e.1) (lit e.2) ++ quadratic (es.map fun (x,y) => (lit x,lit y)))).length = _
    rw [marked_append,List.length_append,ih]
    cases e with
    | mk x y => by_cases hx : w = x <;> by_cases hy : w = y <;>
                  simp_all [edgeHit,marked,mul,lit,Nat.add_comm]

private theorem marked_direct_length (w : Wire) (es : List (Wire × Wire)) :
    (marked w (phasePairs (es.map fun (x,y) => (literal x,literal y)))).length = (es.filter (edgeHit w)).length := by
  have eq (u : Wire) : (literal u).expand = lit u := rfl
  simpa [phasePairs,List.map_map,Function.comp_def,eq] using edge_list w es

private theorem destination_unique [DecidableEq α] {cut : α → Bool} {ls rs : List (OldSite α)}
    {d a : ℕ} (I : Interface cut ls rs d a) (s : OldSite α) : (destinations cut s rs).Nodup := by
  unfold destinations
  rw [List.nodup_cons]
  constructor
  · simp
  · have sub := (List.filter_sublist (p := fun r : OldSite α => r.axes.any fun w => cut w && s.axes.contains w)
        (l := rs)).map OldSite.id
    simpa only [List.map_map,Function.comp_def] using (I.rightUnique.sublist sub).map (Option.some_injective SiteId)

def phaseMarkConstant (d : ℕ) :=
  (2^d*(2^d+2^d))*(2*(1+stationConstant d)*(1+switchConstant d))+stationConstant d+1

structure SelectorPin (w : Wire) (all : List Switch) (id : SiteId) : Prop where
  pins : ∀ sw ∈ all, ∀ e ∈ sw.difference, edgeHit w e → owner sw.control = id

namespace SelectorPin

theorem off {w : Wire} {all : List Switch} {id site : SiteId} (pin : SelectorPin w all id)
    (ne : site ≠ id) (test : Wire → Bool) (owners : ∀ u, test u → owner u = site) :
    markedEdges w all test = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro e he hit
  obtain ⟨sw,hm,he⟩ := List.mem_flatMap.mp he
  have hs := List.mem_filter.mp hm
  exact ne ((owners sw.control hs.2).symm.trans (pin.pins sw hs.1 e he hit))

end SelectorPin

/-- Physical switch differences containing a marked endpoint have one
selector owner and arity-bounded total multiplicity. -/
structure SwitchBackend (α : Type*) [DecidableEq α] extends FrameBackend α where
  pin : ∀ {cut ls rs d a}, Interface cut ls rs d a → ∀ w, ∃ id, SelectorPin w (switches cut ls rs) id
  hits : ∀ {cut ls rs d a}, Interface cut ls rs d a → ∀ w test,
    (markedEdges w (switches cut ls rs) test).length ≤ stationConstant d

def paperSwitches [DecidableEq α] : SwitchBackend α where
  toFrameBackend := paperFrames
  pin := fun I w => by obtain ⟨id,h⟩ := station_source I w; exact ⟨id,⟨h⟩⟩
  hits := Interface.station_hits

private theorem marked_pair_sum (w : Wire) (es : List (Endpoint Wire × Endpoint Wire)) (m b : ℕ)
    (h : ∀ e ∈ es, (marked w e.1.expand).length ≤ m ∧ (marked w e.2.expand).length ≤ m ∧
      e.1.expand.length ≤ b ∧ e.2.expand.length ≤ b) :
    (marked w (phasePairs es)).length ≤ es.length*(m*b+b*m) := by
  simp only [phasePairs,quadratic,List.map_map,marked_sum]
  apply sum_map_bound; intro e he
  obtain ⟨x,y,z,t⟩ := h e he
  exact (marked_product w _ _).trans (Nat.add_le_add (Nat.mul_le_mul x t) (Nat.mul_le_mul z y))

variable [DecidableEq α] {cut : α → Bool} {ls rs : List (OldSite α)} {d a : ℕ}

/-- Bounds depend on whether this row's site is a possible owner of the
marked variable or of its station selector. For every other row they vanish. -/
theorem SwitchBackend.marked_left_body (B : SwitchBackend α) (I : Interface cut ls rs d a) (s : OldSite α) (hs : s ∈ ls)
    (i : Fin s.axes.length) (fs : List (FrameTerm Wire)) (w : Wire) (id : SiteId)
    (pin : SelectorPin w (B.switches cut ls rs) id) :
    let row := leftRow s (destinations cut s rs) (B.switches cut ls rs) i fs
    (marked w (rowBody row)).length ≤ if s.id = owner w ∨ s.id = id then phaseMarkConstant d*(a+1) else 0 := by
  let dest := destinations cut s rs
  let all := B.switches cut ls rs
  let es := earlyPairs s dest all i
  let cost := (1+switchConstant d)*(a+1)
  let eligible := s.id = owner w ∨ s.id = id
  let M := if eligible then 1+stationConstant d else 0
  have copies (f : Option SiteId → Wire) (inj : Function.Injective f) (own : ∀ z, owner (f z) = s.id) :
      (dest.map f).count w ≤ if eligible then 1 else 0 := by
    split
    · exact List.nodup_iff_count_le_one.mp ((destination_unique I s).map inj) w
    · rename_i h
      have notMem : w ∉ dest.map f := by
        intro hm; obtain ⟨z,_,rfl⟩ := List.mem_map.mp hm; exact h (Or.inl (own z).symm)
      simp [List.count_eq_zero.mpr notMem]
  have edges (test : Wire → Bool) (own : ∀ u, test u → owner u = s.id) :
      (markedEdges w all test).length ≤ if eligible then stationConstant d else 0 := by
    split
    · exact B.hits I w test
    · rename_i h; rw [pin.off (fun eq => h (Or.inr eq)) test own]; rfl
  have endpoint (sub : List ℕ) (j : ℕ) : (marked w (earlyEndpoint s all dest sub j).expand).length ≤ M := by
    rw [Endpoint.expand,marked_append,List.length_append,single_list,edge_list]
    let test : Wire → Bool := fun | .early v ss h _ => v == s.id && ss == sub && h == j | _ => false
    have h := edges test (by intro u hu; cases u <;> simp_all [test,owner])
    have c := copies (.early s.id sub j ·) (fun _ _ eq => (Wire.early.inj eq).2.2.2) (fun _ => rfl)
    change (dest.map (.early s.id sub j ·)).count w+(markedEdges w all test).length ≤ M
    apply (Nat.add_le_add c h).trans
    dsimp only [M]; split <;> omega
  have pairCost := marked_pair_sum w es M cost (by
    intro e he
    obtain ⟨sub,_,hm⟩ := List.mem_flatMap.mp he
    obtain ⟨⟨x,y⟩,_,rfl⟩ := List.mem_map.mp hm
    exact ⟨endpoint ..,endpoint ..,I.endpoint_size_of_taps s hs _ _ _ (B.taps _ _ _),I.endpoint_size_of_taps s hs _ _ _ (B.taps _ _ _)⟩)
  have matched := pairCost.trans (Nat.mul_le_mul_right _ (I.earlyPairs_size s hs i dest all))
  let dt : Wire → Bool := fun | .write v j _ => v == s.id && j == i | _ => false
  have directHits := edges dt (by intro u hu; cases u <;> simp_all [dt,owner])
  have targets := copies (.write s.id i ·) (fun _ _ eq => (Wire.write.inj eq).2.2) (fun _ => rfl)
  change (marked w (phasePairs (es++direct s all i) ++ sum ((dest.map (.write s.id i ·)).map lit))).length ≤ _
  rw [marked_append,phasePairs_append,marked_append,List.length_append,List.length_append,single_list]
  rw [direct,marked_direct_length]
  apply (Nat.add_le_add (Nat.add_le_add matched directHits) targets).trans
  change _ ≤ if eligible then phaseMarkConstant d*(a+1) else 0
  by_cases ok : eligible <;> simp [M,cost,ok,phaseMarkConstant]; ring_nf; omega

theorem Interface.marked_left_body (I : Interface cut ls rs d a) (s : OldSite α) (hs : s ∈ ls)
    (i : Fin s.axes.length) (fs : List (FrameTerm Wire)) (w : Wire) (id : SiteId)
    (pin : SelectorPin w (blockSwitches cut ls rs) id) :
    let row := leftRow s (destinations cut s rs) (blockSwitches cut ls rs) i fs
    (marked w (rowBody row)).length ≤ if s.id = owner w ∨ s.id = id then phaseMarkConstant d*(a+1) else 0 :=
  paperSwitches.marked_left_body I s hs i fs w id pin

theorem SwitchBackend.marked_right_body (B : SwitchBackend α) (I : Interface cut ls rs d a) (s : OldSite α) (i : Fin s.axes.length)
    (w : Wire) (id : SiteId) (pin : SelectorPin w (B.switches cut ls rs) id) :
    (marked w (rowBody (rightRow s (B.switches cut ls rs) i))).length ≤
      if s.id = owner w ∨ s.id = id then stationConstant d+1 else 0 := by
  let test : Wire → Bool := fun | .write v j _ => v == s.id && j == i | _ => false
  change (marked w (phasePairs (direct s _ i) ++ lit (.write s.id i none))).length ≤ _
  rw [marked_append,List.length_append,direct,marked_direct_length]
  change (markedEdges w _ test).length + (marked w (lit (.write s.id i none))).length ≤ _
  split
  · exact Nat.add_le_add (B.hits I w test) (List.length_filter_le ..)
  · rename_i h
    have ne : w ≠ .write s.id i none := by rintro rfl; exact h (Or.inl rfl)
    rw [pin.off (fun eq => h (Or.inr eq)) test (by intro u hu; cases u <;> simp_all [owner,test])]
    simp [marked,lit,ne]

theorem Interface.marked_right_body (I : Interface cut ls rs d a) (s : OldSite α) (i : Fin s.axes.length)
    (w : Wire) (id : SiteId) (pin : SelectorPin w (blockSwitches cut ls rs) id) :
    (marked w (rowBody (rightRow s (blockSwitches cut ls rs) i))).length ≤
      if s.id = owner w ∨ s.id = id then stationConstant d+1 else 0 :=
  paperSwitches.marked_right_body I s i w id pin

theorem SwitchBackend.marked_native_body (B : SwitchBackend α) (I : Interface cut ls rs d a) (s : OldSite α) (i : Fin s.axes.length)
    (w : Wire) (id : SiteId) (pin : SelectorPin w (B.switches cut ls rs) id) :
    (marked w (rowBody (nativeRow s (B.switches cut ls rs) i))).length ≤
      if s.id = owner w ∨ s.id = id then stationConstant d+1 else 0 := by
  let test := (· == Wire.pauliZ s.id i)
  change (marked w (phasePairs (((selected _ test).map fun (x,y) => (literal x,literal y))) ++ [])).length ≤ _
  rw [List.append_nil,marked_direct_length]
  change (markedEdges w _ test).length ≤ _
  split
  · exact (B.hits I w test).trans (Nat.le_succ _)
  · rename_i h
    rw [pin.off (fun eq => h (Or.inr eq)) test (by intro u hu; simp [test] at hu; simp [hu,owner])]; rfl

theorem Interface.marked_native_body (I : Interface cut ls rs d a) (s : OldSite α) (i : Fin s.axes.length)
    (w : Wire) (id : SiteId) (pin : SelectorPin w (blockSwitches cut ls rs) id) :
    (marked w (rowBody (nativeRow s (blockSwitches cut ls rs) i))).length ≤
      if s.id = owner w ∨ s.id = id then stationConstant d+1 else 0 :=
  paperSwitches.marked_native_body I s i w id pin

end DepthReduction.Pairing

module

public import DepthReduction.Efficient.Pairing
public import DepthReduction.FrameIncidence

/-! # Size of the six-qubit probe frames

Each endpoint meets at most one transposition. Its three record monomials
per predicate therefore cost the same at every site arity.
-/

@[expose] public section

namespace DepthReduction.Efficient
open Bank SiteCompiler Pairing

private theorem reflected_twice (hj : j < n) (b : Bool) : SiteCompiler.A n b (SiteCompiler.A n b j) = j := by
  let c := if b then 0 else 2
  have refl_sum (x : ℕ) (hx : x < n) : SiteCompiler.A n b x + x ≡ n+c [MOD n] := by
    have h := (Nat.mod_modEq (n+c-x) n).add_right x
    simpa only [SiteCompiler.A, Nat.sub_add_cancel (show x ≤ n+c by omega)] using h
  have hA : SiteCompiler.A n b j < n := Nat.mod_lt _ (by omega)
  have hAA : SiteCompiler.A n b (SiteCompiler.A n b j) < n := Nat.mod_lt _ (by omega)
  have cancel := (refl_sum _ hA).trans (refl_sum j hj).symm
  rw [Nat.add_comm (SiteCompiler.A n b j) j] at cancel
  exact (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) cancel).eq_of_lt_of_lt hAA hj

/-- The actual list of routed swaps contains at most one swap touching a given endpoint. -/
theorem endpoint_swaps (n : ℕ) (b : Bool) (v : ℕ) :
    ((transpositions n b).filter (fun (j,k) => v == j || v == k)).length ≤ 1 := by
  let f := SiteCompiler.A n b
  let es := (transpositions n b).filter (fun (j,k) => v == j || v == k)
  have nd : es.Nodup := List.Nodup.filter _ (List.Nodup.map (f := fun j => (j,f j))
    (fun _ _ h => congrArg Prod.fst h) (List.nodup_range.filter _))
  change es.length ≤ 1
  rw [← List.toFinset_card_of_nodup nd, Finset.card_le_one]
  have spec (e : ℕ × ℕ) (he : e ∈ es) :
      e.1 < e.2 ∧ ((e.1 = v ∧ e.2 = f v) ∨ (e.2 = v ∧ e.1 = f v)) := by
    obtain ⟨hs,hv⟩ := List.mem_filter.mp he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hs
    obtain ⟨hj,hlt⟩ := List.mem_filter.mp hj
    simp only [Bool.or_eq_true, beq_iff_eq] at hv
    refine ⟨of_decide_eq_true hlt,?_⟩
    rcases hv with rfl|rfl
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,(reflected_twice (List.mem_range.mp hj) b).symm⟩
  intro e he g hg
  obtain ⟨he',he''⟩ := spec e (List.mem_toFinset.mp he)
  obtain ⟨hg',hg''⟩ := spec g (List.mem_toFinset.mp hg)
  apply Prod.ext <;> rcases he'' with h|h <;> rcases hg'' with k|k <;> omega

private theorem gate_length (c : Option α) (q : Poly α) : (Probe.gate c q).length = q.length := by
  cases c <;> simp [Probe.gate,length_mul,lit]

theorem Probe.correction_length (p : Probe α) (t : List α) (b : Bool) : (p.correction t b).length = 3 := by
  simp [Probe.correction,gate_length,lit]

theorem error_length (r : OldSite α) (R : Right Wire r.axes.length) (sub : List (Fin r.axes.length))
    (b : Bool) (v : ℕ) : (errorAt r R sub b v).length ≤ (R.terms sub).length*3 := by
  let es := (transpositions (2^r.axes.length) (sub.length%2 == 1)).filter
    (fun (j,k) => v == j || v == k)
  let ids := List.finRange (R.terms sub).length
  let groups := es.flatMap fun e => ids.map fun (i : Fin (R.terms sub).length) =>
    (path r.id (sub.map Fin.val) e.1 i).correction ((R.terms sub).get i) b
  have count : groups.length ≤ (R.terms sub).length := by
    exact (flatten_bound es _ _ (fun e _ => by simp [ids])).trans
      ((Nat.mul_le_mul_right _ (endpoint_swaps ..)).trans_eq (Nat.one_mul _))
  have each (q : Poly Wire) (hq : q ∈ groups) : q.length ≤ 3 := by
    obtain ⟨e,_,hi⟩ := List.mem_flatMap.mp hq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hi
    exact (Probe.correction_length ..).le
  change (sum groups).length ≤ _
  exact (by simpa only [sum,List.flatMap_id] using flatten_bound groups id 3 each :
    (sum groups).length ≤ groups.length*3).trans (Nat.mul_le_mul_right 3 count)

/-- The shifted Bell readout has one base literal and at most six record
monomials per predicate, independently of the number of transpositions. -/
theorem shifted_length (r : OldSite α) (R : Right Wire r.axes.length) (sub : List (Fin r.axes.length))
    (b : Bool) (e o : ℕ) : (shifted r R sub b e o).length ≤ 1+6*(R.terms sub).length := by
  have he := error_length r R sub b e
  have ho := error_length r R sub b o
  simp only [shifted,List.length_append,lit,List.length_cons,List.length_nil]
  omega

/-- Length of the actual outgoing optimized frame on an interface of incidence a. -/
theorem frame_size [DecidableEq α] {cut : α → Bool} {ls rs : List (OldSite α)} {d a : ℕ}
    (I : Interface cut ls rs d a) (r : OldSite α) (hr : r ∈ rs) (i : Fin r.axes.length) :
    let z := 1+6*(d*(1+d*leftBudget d)*(a+1))
    ((frame r (right cut ls r) i).expand).length ≤ 2+2^d*((2^d/2)*(z*z)) := by
  let R := right cut ls r
  let z := 1+6*(d*(1+d*leftBudget d)*(a+1))
  have hn : 2^r.axes.length ≤ 2^d := Nat.pow_le_pow_right (by decide) (I.rightArity r hr)
  have shift sub (hs : sub ∈ subsets r.axes.length) b e o : (shifted r R sub b e o).length ≤ z :=
    (shifted_length ..).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 6 (I.terms_size r hr sub hs)) 1)
  let ss := (subsets r.axes.length).filter (·.contains i)
  have total : ss.length ≤ 2^d := (List.length_filter_le ..).trans ((subsets_size _).trans hn)
  have one sub (hs : sub ∈ ss) : (singlet r R sub).length ≤ (2^d/2)*(z*z) := by
    simp only [singlet,quadratic,List.map_map]
    apply (sum_map_bound _ _ (z*z) ?_).trans
    · simp only [matching,List.length_map,List.length_range]
      exact Nat.mul_le_mul_right _ (Nat.div_le_div_right hn)
    · rintro ⟨e,o⟩ _
      have h := (List.mem_filter.mp hs).1
      exact (length_mul ..).le.trans (Nat.mul_le_mul (shift sub h true e o) (shift sub h false e o))
  change (lit (R.z i) ++ lit (R.exit i) ++ sum (ss.map (singlet r R))).length ≤ _
  rw [List.length_append]
  exact Nat.add_le_add_left ((sum_map_bound ss _ _ one).trans (Nat.mul_le_mul_right _ total)) 2

end DepthReduction.Efficient

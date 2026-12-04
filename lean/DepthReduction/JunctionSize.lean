module

public import DepthReduction.PairInterface

/-! # Size of the junction polynomial produced by a pair of old banks -/

@[expose] public section

namespace DepthReduction.Pairing
open Bank SiteCompiler Junction

def phasePairs (pairs : List (Endpoint Wire × Endpoint Wire)) :=
  quadratic (pairs.map fun (x,y) => (x.expand,y.expand))

theorem phasePairs_append (l r : List (Endpoint Wire × Endpoint Wire)) :
    phasePairs (l++r) = phasePairs l ++ phasePairs r := by simp [phasePairs,quadratic,sum]

private theorem phasePairs_bound (es : List (Endpoint Wire × Endpoint Wire)) (b : ℕ)
    (h : ∀ e ∈ es, e.1.expand.length ≤ b ∧ e.2.expand.length ≤ b) :
    (phasePairs es).length ≤ es.length*(b*b) := by
  unfold phasePairs quadratic
  rw [List.map_map]
  apply sum_map_bound
  intro e he
  exact (length_mul ..).le.trans (Nat.mul_le_mul (h e he).1 (h e he).2)

private theorem literal_pairs (es : List (Wire × Wire)) :
    (phasePairs (es.map fun (u,v) => (literal u,literal v))).length = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (mul (literal e.1).expand (literal e.2).expand ++ _).length = _
    rw [List.length_append]
    change 1 + (phasePairs (es.map fun (u,v) => (literal u,literal v))).length = es.length+1
    omega

private theorem endpoint_length (e : Endpoint Wire) :
    e.expand.length = e.literals.length+e.products.length := by
  simp [Endpoint.expand,quadratic,sum,List.length_flatten,List.map_map,Function.comp_def,length_mul,lit]

private theorem direct_budget (s : OldSite α) (all : List Switch) (i : ℕ) (b : ℕ)
    (h : ∀ test : Wire → Bool, (∀ w, test w → owner w = s.id) → (selected all test).length ≤ b) :
    (phasePairs (direct s all i)).length ≤ b := by
  rw [direct,literal_pairs]
  apply h
  intro w key
  cases w <;> simp_all [owner]

def phaseConstant (d : ℕ) := (2^d*(2^d+2^d))*((1+switchConstant d)^2) + switchConstant d + 1

theorem Interface.dest_size {α : Type*} [DecidableEq α] {cut : α → Bool}
    {ls rs : List (OldSite α)} {d a : ℕ} (I : Interface cut ls rs d a)
    (s : OldSite α) (hs : s ∈ ls) :
    (destinations cut s rs).length ≤ a+1 := by
  simp only [destinations,List.length_cons,List.length_map]
  exact Nat.add_le_add_right (I.forward s hs) 1

theorem Interface.endpoint_size_of_taps {α : Type*} [DecidableEq α] {cut : α → Bool}
    {ls rs : List (OldSite α)} {d a : ℕ} (I : Interface cut ls rs d a)
    (s : OldSite α) (hs : s ∈ ls) (sub : List ℕ) (j : ℕ)
    (sw : List Switch) (taps : ∀ test, (selected sw test).length ≤
      (selected (blockSwitches cut ls rs) test).length) :
    (earlyEndpoint s sw (destinations cut s rs) sub j).expand.length ≤
      (1+switchConstant d)*(a+1) := by
  rw [endpoint_length]
  simp only [earlyEndpoint,List.length_map]
  have prod := I.selected_left s hs (fun | .early id ss h _ => id == s.id && ss == sub && h == j | _ => false)
    (by intro w key; cases w <;> simp_all [owner])
  apply (Nat.add_le_add (I.dest_size s hs) ((taps _).trans prod)).trans
  ring_nf; omega

theorem Interface.endpoint_size {α : Type*} [DecidableEq α] {cut : α → Bool}
    {ls rs : List (OldSite α)} {d a : ℕ} (I : Interface cut ls rs d a)
    (s : OldSite α) (hs : s ∈ ls) (sub : List ℕ) (j : ℕ) :
    (earlyEndpoint s (blockSwitches cut ls rs) (destinations cut s rs) sub j).expand.length ≤
      (1+switchConstant d)*(a+1) :=
  I.endpoint_size_of_taps s hs sub j _ (fun _ => le_rfl)


theorem Interface.earlyPairs_size {α : Type*} [DecidableEq α] {cut : α → Bool}
    {ls rs : List (OldSite α)} {d a : ℕ} (I : Interface cut ls rs d a)
    (s : OldSite α) (hs : s ∈ ls) (i : Fin s.axes.length) (dest : List (Option SiteId)) (all : List Switch) :
    (earlyPairs s dest all i).length ≤ 2^d*(2^d+2^d) := by
  have powLe : 2^s.axes.length ≤ 2^d := Nat.pow_le_pow_right (by decide) (I.leftArity s hs)
  unfold earlyPairs
  apply (flatten_bound _ _ (2^d+2^d) ?_).trans (Nat.mul_le_mul_right _
      ((List.length_filter_le ..).trans ((subsets_size _).trans powLe)))
  intro sub _
  simp only [List.length_map,List.length_append]
  exact Nat.add_le_add ((matching_size ..).trans powLe) ((matching_size ..).trans powLe)

/-- Includes the write targets. Up to two endpoints of a matching product
each have linearly many destination copies or tapped edges. -/
theorem Interface.left_phase_of_taps {α : Type*} [DecidableEq α] {cut : α → Bool}
    {ls rs : List (OldSite α)} {d a : ℕ} (I : Interface cut ls rs d a)
    (s : OldSite α) (hs : s ∈ ls) (i : Fin s.axes.length)
    (sw : List Switch) (taps : ∀ test, (selected sw test).length ≤
      (selected (blockSwitches cut ls rs) test).length) :
    let dest := destinations cut s rs
    let all := sw
    (phasePairs (leftPhase s dest all i)).length + dest.length ≤ phaseConstant d*(a+1)^2 := by
  let dest := destinations cut s rs
  let all := sw
  let B := (1+switchConstant d)*(a+1)
  have hdest := I.dest_size s hs
  have tap (test : Wire → Bool) (key : ∀ w, test w → owner w = s.id) := (taps test).trans (I.selected_left s hs test key)
  let es := earlyPairs s dest all i
  have num := I.earlyPairs_size s hs i dest all
  have termBound : (phasePairs es).length ≤ (2^d*(2^d+2^d))*(B*B) := by
    apply (phasePairs_bound es B ?_).trans (Nat.mul_le_mul_right _ num)
    intro e he
    obtain ⟨sub,_,hm⟩ := List.mem_flatMap.mp he
    obtain ⟨⟨u,v⟩,_,rfl⟩ := List.mem_map.mp hm
    exact ⟨I.endpoint_size_of_taps s hs _ _ sw taps,I.endpoint_size_of_taps s hs _ _ sw taps⟩
  change (phasePairs (es ++ direct s all i)).length + dest.length ≤ _
  rw [phasePairs_append,List.length_append]
  have directBound := direct_budget s all i _ tap
  calc
    _ ≤ (2^d*(2^d+2^d))*(B*B) + a*switchConstant d + (a+1) :=
      Nat.add_le_add (Nat.add_le_add termBound directBound) hdest
    _ ≤ _ := by dsimp [B,phaseConstant]; ring_nf; omega

theorem Interface.left_phase {α : Type*} [DecidableEq α] {cut : α → Bool}
    {ls rs : List (OldSite α)} {d a : ℕ} (I : Interface cut ls rs d a)
    (s : OldSite α) (hs : s ∈ ls) (i : Fin s.axes.length) :
    let dest := destinations cut s rs
    let all := blockSwitches cut ls rs
    (phasePairs (leftPhase s dest all i)).length + dest.length ≤ phaseConstant d*(a+1)^2 :=
  I.left_phase_of_taps s hs i _ (fun _ => le_rfl)

/-- The number of old-axis occurrences contributing to a single cut label.
A receiver is charged at most d times for each incident sender. -/
theorem Interface.pred_length [DecidableEq α] {cut : α → Bool} {ls rs : List (OldSite α)} {d a : ℕ}
    (I : Interface cut ls rs d a) (r : OldSite α) (hr : r ∈ rs) (i : Fin r.axes.length) :
    (predecessors cut ls r.axes[i]).length ≤ a*d := by
  unfold predecessors
  apply (sparse_flatMap ls _ (fun s => touches cut s r) d ?_ ?_).trans
    (Nat.mul_le_mul_right _ (I.backward r hr))
  · intro s hs
    rw [List.length_map]
    exact (List.length_filter_le ..).trans (by simpa using I.leftArity s hs)
  · intro s _ off
    apply List.map_eq_nil_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro j h key
    obtain ⟨hc,he⟩ := Bool.and_eq_true_iff.mp key
    have on := (touches_iff cut s r).mpr ⟨_,List.getElem_mem _,hc,of_decide_eq_true he ▸ List.getElem_mem _⟩
    simp_all

theorem Interface.frame_size [DecidableEq α] {cut : α → Bool} {ls rs : List (OldSite α)} {d a : ℕ}
    (I : Interface cut ls rs d a) (r : OldSite α) (hr : r ∈ rs) (i : Fin r.axes.length) :
    (((right cut ls r).frame i).expand).length ≤ frameConstant d*(a+1)^2 := by
  apply (paired_right_size cut ls r i (a*d) (leftBudget d) (I.pred_length r hr) ?_).trans
    (budget_quadratic _ _ _ (I.rightArity r hr))
  intro s hs
  have := I.leftArity s hs
  unfold leftBudget; gcongr

def FramesFit (prev : Frames α) (d a : ℕ) :=
  ∀ z ∈ prev, ∀ i, ((z.2 i).expand).length ≤ frameConstant d*(a+1)^2

theorem Interface.incoming_size [DecidableEq α] {cut : α → Bool} {prev : Frames α}
    {ls : List (OldSite α)} {d a : ℕ} (I : Interface cut (prev.map Sigma.fst) ls d a)
    (fit : FramesFit prev d a) (s : OldSite α) (hs : s ∈ ls) (i : Fin s.axes.length) :
    (sum ((incoming cut prev s.axes[i]).map FrameTerm.expand)).length ≤ (a*d)*(frameConstant d*(a+1)^2) := by
  have eq : (incoming cut prev s.axes[i]).length = (predecessors cut (prev.map Sigma.fst) s.axes[i]).length := by
    simp [incoming,predecessors,List.length_flatMap,List.map_map,Function.comp_def]
  apply (sum_map_bound _ _ _ ?_).trans (Nat.mul_le_mul_right _ (eq.le.trans (I.pred_length s hs i)))
  intro f hf
  obtain ⟨z,hz,hf⟩ := List.mem_flatMap.mp hf
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hf
  exact fit z hz j


private theorem compiled_length (r : Row Wire) :
    r.compile.length = (1+(sum (r.incoming.map FrameTerm.expand)).length)*
      ((phasePairs r.switches).length+r.targets.length) := by
  have targets (ts : List Wire) : (sum (ts.map lit)).length = ts.length := by
    induction ts with
    | nil => rfl
    | cons w ts ih => simpa [sum,lit,List.map_map] using congrArg Nat.succ ih
  simp only [Row.compile,length_mul,Row.label,List.length_append,targets]
  rfl

def rowConstant (d : ℕ) := (1+d*frameConstant d)*phaseConstant d + (switchConstant d+1)

/-- A complete generated row includes both its incoming frame and its switches. -/
theorem Interface.left_row_of_taps [DecidableEq α] {cut leftCut : α → Bool} {prev : Frames α}
    {ls rs : List (OldSite α)} {d a : ℕ} (I : Interface cut ls rs d a)
    (P : Interface leftCut (prev.map Sigma.fst) ls d a) (fit : FramesFit prev d a)
    (s : OldSite α) (hs : s ∈ ls) (i : Fin s.axes.length)
    (sw : List Switch) (taps : ∀ test, (selected sw test).length ≤
      (selected (blockSwitches cut ls rs) test).length) :
    (leftRow s (destinations cut s rs) sw i
      (incoming leftCut prev s.axes[i])).compile.length ≤ rowConstant d*(a+1)^5 := by
  rw [compiled_length]
  simp only [leftRow,List.length_map]
  have h := P.incoming_size fit s hs i
  have lab : 1+(sum ((incoming leftCut prev s.axes[i]).map FrameTerm.expand)).length ≤
      (1+d*frameConstant d)*(a+1)^3 := by
    apply (Nat.add_le_add_left h 1).trans
    ring_nf; omega
  apply (Nat.mul_le_mul lab (I.left_phase_of_taps s hs i sw taps)).trans
  calc
    _ = ((1+d*frameConstant d)*phaseConstant d)*(a+1)^5 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right ..)

theorem Interface.left_row [DecidableEq α] {cut leftCut : α → Bool} {prev : Frames α}
    {ls rs : List (OldSite α)} {d a : ℕ} (I : Interface cut ls rs d a)
    (P : Interface leftCut (prev.map Sigma.fst) ls d a) (fit : FramesFit prev d a)
    (s : OldSite α) (hs : s ∈ ls) (i : Fin s.axes.length) :
    (leftRow s (destinations cut s rs) (blockSwitches cut ls rs) i
      (incoming leftCut prev s.axes[i])).compile.length ≤ rowConstant d*(a+1)^5 :=
  I.left_row_of_taps P fit s hs i _ (fun _ => le_rfl)


theorem Interface.native_row_of_taps [DecidableEq α] {cut : α → Bool}
    {ls rs : List (OldSite α)} {d a : ℕ} (I : Interface cut ls rs d a)
    (s : OldSite α) (hs : s ∈ ls) (i : Fin s.axes.length)
    (sw : List Switch) (taps : ∀ test, (selected sw test).length ≤
      (selected (blockSwitches cut ls rs) test).length) :
    (nativeRow s sw i).compile.length ≤ rowConstant d*(a+1)^5 := by
  rw [compiled_length]
  simpa only [nativeRow,literal_pairs,List.length_nil,Nat.add_zero,Nat.one_mul,
    show (sum ([] : List (Poly Wire))).length = 0 from rfl,List.map_nil] using
    ((taps _).trans (I.selected_left s hs (· == Wire.pauliZ s.id i) (by intro w hw; simp at hw; simp [hw,owner]))).trans
      (show a*switchConstant d ≤ rowConstant d*(a+1)^5 by
        calc
          _ = switchConstant d*a := Nat.mul_comm ..
          _ ≤ _ := Nat.mul_le_mul (by unfold rowConstant; omega)
            (by calc a ≤ a+1 := by omega
                     _ ≤ (a+1)^5 := Nat.le_self_pow (by decide) _))

theorem Interface.native_row [DecidableEq α] {cut : α → Bool}
    {ls rs : List (OldSite α)} {d a : ℕ} (I : Interface cut ls rs d a)
    (s : OldSite α) (hs : s ∈ ls) (i : Fin s.axes.length) :
    (nativeRow s (blockSwitches cut ls rs) i).compile.length ≤ rowConstant d*(a+1)^5 :=
  I.native_row_of_taps s hs i _ (fun _ => le_rfl)


theorem Interface.right_row_of_taps [DecidableEq α] {cut : α → Bool}
    {ls rs : List (OldSite α)} {d a : ℕ} (I : Interface cut ls rs d a)
    (s : OldSite α) (hs : s ∈ rs) (i : Fin s.axes.length)
    (sw : List Switch) (taps : ∀ test, (selected sw test).length ≤
      (selected (blockSwitches cut ls rs) test).length) :
    (rightRow s sw i).compile.length ≤ rowConstant d*(a+1)^5 := by
  rw [compiled_length]
  change 1*((phasePairs (direct s _ i)).length + 1) ≤ _
  rw [Nat.one_mul]
  apply (Nat.add_le_add_right (direct_budget s _ i _ (fun test key => (taps test).trans (I.selected_right s hs test key))) 1).trans
  calc
    _ ≤ rowConstant d := by unfold rowConstant; omega
    _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)

theorem Interface.right_row [DecidableEq α] {cut : α → Bool}
    {ls rs : List (OldSite α)} {d a : ℕ} (I : Interface cut ls rs d a)
    (s : OldSite α) (hs : s ∈ rs) (i : Fin s.axes.length) :
    (rightRow s (blockSwitches cut ls rs) i).compile.length ≤ rowConstant d*(a+1)^5 :=
  I.right_row_of_taps s hs i _ (fun _ => le_rfl)


end DepthReduction.Pairing

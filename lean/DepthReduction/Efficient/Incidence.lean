module

public import DepthReduction.Efficient.StationIncidence
public import DepthReduction.RewritePost

/-! # Incidence of the output of an optimized pass -/

@[expose] public section
namespace DepthReduction.Efficient
open Bank Pairing OccurrenceGraph SiteCompiler

private theorem budget_le (d : ℕ) : markedFrameBudget d ≤ markedFrameConstant d := by
  let N := 2^d
  let p := d*(1+d*leftBudget d)
  have Npos : 1 ≤ N := Nat.one_le_pow _ _ (by decide)
  have rail (t : ℕ) : 1+6*t ≤ 1+2*(N*t*189) := by
    have := Nat.mul_le_mul_right t Npos
    simp only [Nat.one_mul] at this; omega
  change 2+N*(N/2*(2*(1+6*(p+1))*(1+6*p))) ≤
    2+N*(N*(2*(1+2*(N*((p+1)*189)))*(1+2*(N*p*189))))
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.div_le_self ..)
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by simpa only [Nat.mul_assoc] using rail (p+1))) (rail p)))) 2

private def backend [DecidableEq α] : SwitchBackend α where
  switches := sixSwitches
  read := fun cut ls r => frame r (right cut ls r)
  taps := selected_size
  full := frame_fit
  marked_read := fun I r hr i w => (marked_frame I r hr i w).trans (Nat.mul_le_mul_right _ (budget_le _))
  receiver := frame_receiver
  pin := selector_pin
  hits := station_hits

def incidenceConstant (d : ℕ) := postConstant d+beforeConstant d+Pairing.writeConstant d

private theorem write_bound [DecidableEq α] {inner outer : α → Bool} {ls rs : List (OldSite α)} {d a : ℕ}
    (I : Interface inner ls rs d a) (prev : Frames α) (w : Wire) (b : ℕ) (hw : nextCut b w) :
    (marked w (writes (block outer inner ls rs prev).outputs)).length ≤ Pairing.writeConstant d*(a+1)^4 := by
  apply (backend.marked_writes I prev w b hw).trans
  calc
    _ ≤ Pairing.writeConstant d*(a+1) := by unfold Pairing.writeConstant; ring_nf; omega
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)

variable {α : Type} [DecidableEq α]

private theorem bank_bound {inner outer priorInner priorOuter : α → Bool} {ls rs ps qs : List (OldSite α)}
    {d a : ℕ} (prev : Frames α) (prior : Interface priorInner ps qs d a)
    (cross : Interface outer qs ls d a) (current : Interface inner ls rs d a)
    (w : Wire) (b : ℕ) (hw : nextCut b w) :
    let old := block priorOuter priorInner ps qs prev
    let new := block outer inner ls rs old.outgoing
    (marked w (Junction.compile new.rows ++ writes old.outputs)).length ≤ incidenceConstant d*(a+1)^4 := by
  dsimp only; rw [marked_append,List.length_append,incidenceConstant,Nat.add_mul]
  exact Nat.add_le_add (backend.marked_junction prior cross current w b hw) (write_bound prior prev w b hw)

private theorem emit_marked (cut : ℕ → α → Bool) (ps : List (Poly α)) (j d a : ℕ)
    {priorInner priorOuter : α → Bool} {ls rs : List (OldSite α)} (prev : Frames α)
    (prior : Interface priorInner ls rs d a) (arity : ∀ p ∈ ps, degreeLE p d)
    (edges : neighborsFit cut j d a ps)
    (first : ∀ p ∈ ps.head?, Interface (cut j) rs (number j p) d a)
    (w : Wire) (b : ℕ) (hw : nextCut b w) :
    ∀ p ∈ emit cut j (block priorOuter priorInner ls rs prev) ps,
      (marked w p).length ≤ incidenceConstant d*(a+1)^4 := by
  have write {outer inner : α → Bool} {xs ys : List (OldSite α)} (I : Interface inner xs ys d a)
      (f : Frames α) : (marked w (writes (block outer inner xs ys f).outputs)).length ≤ incidenceConstant d*(a+1)^4 :=
    (write_bound I f w b hw).trans (Nat.mul_le_mul_right _ (by unfold incidenceConstant; omega))
  induction ps using List.twoStepInduction generalizing j priorInner priorOuter ls rs prev with
  | nil => simpa [emit] using write (outer := priorOuter) prior prev
  | singleton l =>
    have I := Interface.emptyRight (cut (j+1)) (number j l) d a
      (numbered_arity _ j (arity l (by simp))) (number_unique ..)
    intro p hp
    simp only [emit,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact bank_bound prev prior (first l (by simp)) I w b hw
    · exact write I _
  | cons_cons l r tail ih =>
    have I : Interface (cut (j+1)) (number j l) (number (j+1) r) d a := by simpa using edges [] l r tail rfl
    intro p hp
    simp only [emit,List.mem_cons] at hp
    rcases hp with rfl|hp
    · exact bank_bound prev prior (first l (by simp)) I w b hw
    · apply ih (j+2) _ I (fun q h => arity q (by simp [h])) _ _ p hp
      · intro pre x y rest eq
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using edges (l::r::pre) x y rest (by simp [eq])
      · intro x hx
        cases tail with
        | nil => simp at hx
        | cons v vs =>
          obtain rfl : v = x := by simpa using hx
          simpa [Nat.add_assoc] using edges [l] r v vs rfl

/-- Both sides of every actual output cut have quartic marked multiplicity.
Terminal writes are included in this bound. -/
theorem rewrite_hits (ps : List (Poly α)) (cut : ℕ → α → Bool) (d : ℕ)
    (arity : ∀ p ∈ ps, degreeLE p d) (w : Wire) (b : ℕ) (hw : nextCut b w) (k : ℕ) :
    (hits (rewrite cut ps) k w).card ≤ incidenceConstant d*((graph ps cut).degree+1)^4 := by
  let a := (graph ps cut).degree
  let c := fun _ : α => false
  have empty : Interface c [] [] d a := Interface.emptyRight _ _ _ _ (by simp) (by simp)
  have first : ∀ l ∈ ps.head?, Interface (cut 0) [] (number 0 l) d a := by
    intro l hl
    have mem : l ∈ ps := by cases ps <;> simp_all
    exact ⟨by simp,numbered_arity _ _ (arity l mem),by simp,number_unique ..,by simp,by simp,by simp⟩
  apply hits_bound
  intro p hp
  have h := emit_marked cut ps 0 d a (priorOuter := c) [] empty arity (all_neighbors ps cut d arity)
    first w b hw p hp
  convert h using 2
  congr 1
  funext t
  apply Bool.eq_iff_iff.mpr
  simp

theorem rewrite_degree (ps : List (Poly α)) (cut : ℕ → α → Bool) (d : ℕ)
    (arity : ∀ p ∈ ps, degreeLE p d) :
    (graph (rewrite cut ps) nextCut).degree ≤ (20*incidenceConstant d)*((graph ps cut).degree+1)^4 := by
  apply (degree_bound _ _ 10 _ (rewrite_bounds cut ps).2
    (fun j w hw => rewrite_hits ps cut d arity w (j+1) hw j)
    (fun j w hw => rewrite_hits ps cut d arity w (j+1) hw (j+1))).trans
  ring_nf; rfl

end DepthReduction.Efficient

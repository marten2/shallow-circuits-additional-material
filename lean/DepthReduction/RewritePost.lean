module

public import DepthReduction.PreIncidence
public import DepthReduction.RewriteSize

/-! # Incidence on both sides of every cut of the paper rewrite -/

@[expose] public section

namespace DepthReduction.Pairing
open Bank OccurrenceGraph SiteCompiler

def writeConstant (d : ℕ) := d*(leftBudget d+markedFrameConstant d)
def afterConstant (d : ℕ) := postConstant d+writeConstant d

private theorem write_budget (d a : ℕ) :
    d*(leftBudget d+markedFrameConstant d*(a+1)) ≤ writeConstant d*(a+1)^4 := by
  calc
    _ ≤ writeConstant d*(a+1) := by unfold writeConstant; ring_nf; omega
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)

private theorem owner_before (w : Wire) (b : ℕ) (hw : nextCut b w) : (owner w).bank < 2*b := by
  cases w <;> simp_all [owner,nextCut] <;> omega

private theorem fresh_number (p : Poly α) (j b : ℕ) (hj : 2*b ≤ j) (w : Wire) (hw : nextCut b w) :
    ∀ s ∈ number j p, s.id ≠ owner w := by
  intro s hs he
  obtain ⟨i,rfl⟩ := numbered_site p j hs
  have h := congrArg SiteId.bank he
  have := owner_before w b hw
  change j = (owner w).bank at h
  omega

variable {α : Type} [DecidableEq α]

private theorem head_bound (cut : ℕ → α → Bool) (b d a : ℕ)
    {oldOuter oldInner : α → Bool} {oldL oldR l r : List (OldSite α)}
    (prev : Frames α) (prior : Interface oldInner oldL oldR d a)
    (cross : Interface (cut (2*b)) oldR l d a) (current : Interface (cut (2*b+1)) l r d a)
    (w : Wire) (hw : nextCut b w) (hl : ∀ s ∈ l, s.id ≠ owner w) (hr : ∀ s ∈ r, s.id ≠ owner w) :
    let previous := makeBlock oldOuter oldInner oldL oldR prev
    let next := makeBlock (cut (2*b)) (cut (2*b+1)) l r previous.outgoing
    (marked w (Junction.compile next.rows ++ writes previous.outputs)).length ≤ afterConstant d*(a+1)^4 := by
  dsimp only
  rw [marked_append,List.length_append]
  rw [afterConstant,Nat.add_mul]
  apply Nat.add_le_add
  · change (marked w (Junction.compile (makeBlock _ _ l r (rightFrames oldInner oldL oldR)).rows)).length ≤ _
    exact post_junction prior cross current w b hw hl hr
  · exact (prior.marked_writes (outer := oldOuter) prev w b hw).trans (write_budget d a)

/-- On the bank before a cut, both the incoming-label and current-phase
counts are retained. After the cut the freshly allocated phases drop out. -/
def cutConstant (d shift : ℕ) := afterConstant d + (if shift = 0 then 0 else beforeConstant d)

private theorem head_at (cut : ℕ → α → Bool) (b d a shift : ℕ)
    {oldOuter oldInner : α → Bool} {oldL oldR l r : List (OldSite α)}
    (prev : Frames α) (prior : Interface oldInner oldL oldR d a)
    (cross : Interface (cut (2*b)) oldR l d a) (current : Interface (cut (2*b+1)) l r d a)
    (w : Wire) (hw : nextCut (b+shift) w)
    (hl : nextCut b w → ∀ s ∈ l, s.id ≠ owner w) (hr : nextCut b w → ∀ s ∈ r, s.id ≠ owner w) :
    let previous := makeBlock oldOuter oldInner oldL oldR prev
    let next := makeBlock (cut (2*b)) (cut (2*b+1)) l r previous.outgoing
    (marked w (Junction.compile next.rows ++ writes previous.outputs)).length ≤ cutConstant d shift*(a+1)^4 := by
  by_cases h : shift = 0
  · subst shift
    simpa only [cutConstant,ite_true,Nat.add_zero] using
      head_bound cut b d a (oldOuter := oldOuter) prev prior cross current w hw (hl hw) (hr hw)
  · dsimp only
    rw [marked_append,List.length_append]
    have hrow := marked_junction prior cross current w (b+shift) hw
    have hwrite := (prior.marked_writes (outer := oldOuter) prev w (b+shift) hw).trans (write_budget d a)
    apply (Nat.add_le_add hrow hwrite).trans
    simp only [cutConstant,h,ite_false,afterConstant]; ring_nf; rfl

private theorem tail_write {inner outer : α → Bool} {ls rs : List (OldSite α)} (I : Interface inner ls rs d a) (prev : Frames α) (w : Wire) (b : ℕ)
    (shift : ℕ) (hw : nextCut b w) :
    (marked w (writes (makeBlock outer inner ls rs prev).outputs)).length ≤ cutConstant d shift*(a+1)^4 :=
  ((I.marked_writes prev w b hw).trans (write_budget d a)).trans
    (Nat.mul_le_mul_right _ (by unfold cutConstant afterConstant; omega))

private theorem emit_hits (cut : ℕ → α → Bool) (bs : List (Poly α)) (b d a shift : ℕ)
    {oldInner oldOuter : α → Bool} {oldL oldR : List (OldSite α)} (oldFrames : Frames α)
    (prior : Interface oldInner oldL oldR d a)
    (arity : ∀ p ∈ bs, degreeLE p d) (edges : neighborsFit cut (2*b) d a bs)
    (first : ∀ l ∈ bs.head?, Interface (cut (2*b)) oldR (number (2*b) l) d a) :
    let out := emit cut (2*b) (makeBlock oldOuter oldInner oldL oldR oldFrames) bs
    ∀ k p, out[k]? = some p → ∀ w, nextCut (b+k+shift) w → (marked w p).length ≤ cutConstant d shift*(a+1)^4 := by
  induction bs using List.twoStepInduction generalizing b oldInner oldOuter oldL oldR oldFrames with
  | nil =>
    intro out k p hp w hw
    cases k with
    | zero =>
      change some _ = some p at hp
      cases hp; exact tail_write prior oldFrames w (b+shift) shift hw
    | succ k => simp [out,emit] at hp
  | singleton l =>
    intro out k p hp w hw
    have I := Interface.emptyRight (cut (2*b+1)) (number (2*b) l) d a
      (numbered_arity _ _ (arity l (by simp))) (number_unique ..)
    cases k with
    | zero =>
      change some _ = some p at hp
      cases hp
      exact head_at cut b d a shift oldFrames prior (first l (by simp)) I w hw
        (fresh_number l _ b (by omega) w) (by simp)
    | succ k =>
      cases k with
      | zero =>
        change some _ = some p at hp
        cases hp; exact tail_write I _ w (b+1+shift) shift hw
      | succ k => simp [out,emit] at hp
  | cons_cons l r rest ih =>
    intro out k p hp w hw
    have I : Interface (cut (2*b+1)) (number (2*b) l) (number (2*b+1) r) d a := by
      simpa using edges [] l r rest rfl
    cases k with
    | zero =>
      change some _ = some p at hp
      cases hp
      exact head_at cut b d a shift oldFrames prior (first l (by simp)) I w hw
        (fresh_number l _ b (by omega) w) (fresh_number r _ b (by omega) w)
    | succ k =>
      have subEdges : neighborsFit cut (2*(b+1)) d a rest := by
        intro pre x y tail eq
        simpa [Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
          edges (l::r::pre) x y tail (by simp [eq])
      have next : ∀ x ∈ rest.head?, Interface (cut (2*(b+1))) (number (2*b+1) r) (number (2*(b+1)) x) d a := by
        intro x hx
        cases rest with
        | nil => simp at hx
        | cons v vs =>
          obtain rfl : v = x := by simpa using hx
          simpa [Nat.mul_add,Nat.add_assoc] using edges [l] r v vs rfl
      exact ih (b+1) (oldOuter := cut (2*b)) (makeBlock oldOuter oldInner oldL oldR oldFrames).outgoing I (fun t ht => arity t (by simp [ht])) subEdges next k p
        (by simpa only [out,emit,List.getElem?_cons_succ,Nat.mul_add,Nat.mul_one] using hp) w
        (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hw)

private theorem hits_at_shift (ps : List (Poly α)) (cut : ℕ → α → Bool) (d : ℕ)
    (arity : ∀ p ∈ ps, degreeLE p d) (j shift : ℕ) (w : Wire) (hw : nextCut (j+shift) w) :
    (hits (rewrite cut ps) j w).card ≤ cutConstant d shift*((graph ps cut).degree+1)^4 := by
  let a := (graph ps cut).degree
  let c : α → Bool := fun _ => false
  have empty : Interface c [] [] d a := Interface.emptyRight _ _ _ _ (by simp) (by simp)
  have first : ∀ l ∈ ps.head?, Interface (cut 0) [] (number 0 l) d a := by
    intro l hl
    have mem : l ∈ ps := by cases ps <;> simp_all
    exact ⟨by simp,numbered_arity _ _ (arity l mem),by simp,number_unique ..,by simp,by simp,by simp⟩
  apply hits_bound_at
  intro p hp
  have h := emit_hits cut ps 0 d a shift (oldOuter := c) [] empty arity (all_neighbors ps cut d arity) first
    j p hp w (by simpa using hw)
  apply le_trans _ h
  apply le_of_eq
  congr 2
  funext t
  apply Bool.eq_iff_iff.mpr
  simp

/-- Every changing wire has quartically many readers in the bank immediately
after its Hadamards. The graph and all bank addresses here are those emitted
by the executable rewrite, including the write-only terminal bank. -/
theorem rewrite_after (ps : List (Poly α)) (cut : ℕ → α → Bool) (d : ℕ)
    (arity : ∀ p ∈ ps, degreeLE p d) (j : ℕ) (w : Wire) (hw : nextCut (j+1) w) :
    (hits (rewrite cut ps) (j+1) w).card ≤ afterConstant d*((graph ps cut).degree+1)^4 := by
  simpa [cutConstant] using hits_at_shift ps cut d arity (j+1) 0 w (by simpa using hw)

/-- The bank immediately before the same Hadamards also has quartic marked multiplicity. -/
theorem rewrite_before (ps : List (Poly α)) (cut : ℕ → α → Bool) (d : ℕ)
    (arity : ∀ p ∈ ps, degreeLE p d) (j : ℕ) (w : Wire) (hw : nextCut (j+1) w) :
    (hits (rewrite cut ps) j w).card ≤ cutConstant d 1*((graph ps cut).degree+1)^4 :=
  hits_at_shift ps cut d arity j 1 w hw

def degreeConstant (d : ℕ) := 24*cutConstant d 1

/-- Quartic recurrence for the graph actually produced by one paper pass.
Both marked-variable estimates count positions prior to any cancellation. -/
theorem rewrite_degree (ps : List (Poly α)) (cut : ℕ → α → Bool) (d : ℕ)
    (arity : ∀ p ∈ ps, degreeLE p d) :
    (graph (rewrite cut ps) nextCut).degree ≤ degreeConstant d*((graph ps cut).degree+1)^4 := by
  apply (degree_bound _ _ 12 _ (emit_arity cut 0 _ ps) (rewrite_before ps cut d arity) ?_).trans
  · dsimp [degreeConstant]; ring_nf; rfl
  · intro j w h
    apply (rewrite_after ps cut d arity j w h).trans
    apply Nat.mul_le_mul_right
    unfold cutConstant; omega

end DepthReduction.Pairing

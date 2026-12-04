module

public import DepthReduction.LeftMeasurementLayout
public import DepthReduction.SiteBellReadout

/-! # The adaptive readout row on a complete left sign site -/

@[expose] public section
namespace DepthReduction.Pairing.Preparation.SiteReadout.Left
open Bank Junction Circuit SiteCompiler Slots SlotSupport SiteBellReadout
variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A))
    (unique : ((ls++rs).map OldSite.id).Nodup) (i : Fin ls.length)

abbrev Ports := Fiber cut ls rs (.inl i)
abbrev Axes := Fin (ls.get i).axes.length
abbrev Masks := LiveMask (ls.get i).axes.length
abbrev Hot := Fin (2^(ls.get i).axes.length)
abbrev Samples := (Axes ls i → Bool) × (Masks ls i → Hot ls i → Bool)

noncomputable def exit (d : Axes ls i) : Ports cut ls rs i := signPorts cut ls rs (.inl i) (.inl d)
noncomputable def hot (m : Masks ls i) (p : Hot ls i) : Ports cut ls rs i := signPorts cut ls rs (.inl i) (.inr (m,p))

/-- The site exit word followed by all its one-hot register words. -/
noncomputable def assignment : Samples ls i ≃ (Ports cut ls rs i → Bool) where
  toFun u q := (Sum.elim u.1 (fun (m,j) => u.2 m j)) ((leftLayout cut ls rs unique i).symm q)
  invFun z := (fun d => z (exit cut ls rs i d),fun m j => z (hot cut ls rs i m j))
  left_inv u := by
    apply Prod.ext
    · funext d
      change Sum.elim _ _ ((leftLayout cut ls rs unique i).symm ((leftLayout cut ls rs unique i) (.inl d))) = _
      rw [Equiv.symm_apply_apply]; rfl
    · funext m j
      change Sum.elim _ _ ((leftLayout cut ls rs unique i).symm ((leftLayout cut ls rs unique i) (.inr (m,j)))) = _
      rw [Equiv.symm_apply_apply]; rfl
  right_inv z := by
    funext q
    obtain ⟨t,rfl⟩ := (leftLayout cut ls rs unique i).surjective q
    dsimp only
    rw [Equiv.symm_apply_apply]
    cases t <;> rfl

theorem assignment_exit (u : Samples ls i) (d : Axes ls i) :
    assignment cut ls rs unique i u (exit cut ls rs i d) = u.1 d :=
  congrFun (congrArg Prod.fst ((assignment cut ls rs unique i).left_inv u)) d

theorem assignment_hot (u : Samples ls i) (m : Masks ls i) (p : Hot ls i) :
    assignment cut ls rs unique i u (hot cut ls rs i m p) = u.2 m p :=
  congrFun (congrFun (congrArg Prod.snd ((assignment cut ls rs unique i).left_inv u)) m) p

noncomputable def prePorts := Finset.univ.filter fun q : Ports cut ls rs i =>
  BlockBasis.select false (paperName cut ls rs q.val)

include unique in
private theorem partition (f : Ports cut ls rs i → ℂ) :
    (∏ q, f q) = (∏ j, f (exit cut ls rs i j)) * (∏ m, ∏ p, f (hot cut ls rs i m p)) := by
  rw [←(leftLayout cut ls rs unique i).prod_comp f,Fintype.prod_sum_type,Fintype.prod_prod_type]; rfl

private theorem mask_prod {n : ℕ} (f : List (Fin n) → ℂ) :
    (∏ m : LiveMask n, f (maskPositions n m.val)) = ((subsets n).map f).prod := by
  let e := emittedMaskEquiv n
  have eq : ∀ m : LiveMask n, (e m).val = maskPositions n m.val := fun _ => rfl
  simp_rw [←eq]
  rw [Equiv.prod_comp e (fun s => f s.val),← Finset.prod_subtype (subsets n).toFinset (by simp) f]
  exact List.prod_toFinset f (((List.nodup_finRange n).sublists).filter _)

private theorem phase_cat (es : List α) (g : α → PreparationGraph.Edges Wire) (w : Wire → Bool) :
    phase (PreparationGraph.bit (es.flatMap g) w) = (es.map fun i => phase (PreparationGraph.bit (g i) w)).prod := by
  induction es with
  | nil => rfl
  | cons q es ih =>
    rw [List.flatMap_cons,PreparationGraph.bit_append,List.map_cons,List.prod_cons,←ih]
    cases PreparationGraph.bit (g q) w <;> cases PreparationGraph.bit (es.flatMap g) w <;> norm_num [phase]

private theorem named (z : Ports cut ls rs i → Bool) (q : Ports cut ls rs i) :
    rawWord cut ls rs (.inl i) z (paperName cut ls rs q.val) = z q := by
  have h := congrFun (physicalWord_named cut ls rs (fun p =>
    if h : owner (paperName cut ls rs p) = (site ls rs (.inl i)).id then z ⟨p,h⟩ else false)) q.val
  exact h.trans (dite_eq_left q.property)

private theorem hot_named (u : Samples ls i) (m : Masks ls i) (p : Hot ls i) :
    rawWord cut ls rs (.inl i) (assignment cut ls rs unique i u) ((left (ls.get i) none).bell (maskPositions _ m.val) p) = u.2 m p := by
  have h := signPorts_name cut ls rs (.inl i) (.inr (m,p))
  change paperName cut ls rs (hot cut ls rs i m p).val = (left (ls.get i) none).bell (maskPositions _ m.val) p at h
  rw [←h,named,assignment_hot]

private theorem match_bounds (n : ℕ) (hn : 0<n) (odd fire : Bool) {e : ℕ × ℕ} (h : e ∈ matching n odd fire) :
    e.1 < n ∧ e.2 < n := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp ha
  exact ⟨by change 2*a < n; omega, by cases fire <;> exact Nat.mod_lt _ hn⟩

private def chosen (out : Wire → Bool) (sub : List (Axes ls i)) := parity (sub.map (fun j : Axes ls i => out (.write (ls.get i).id j none)))

private def pairs (out : Wire → Bool) (m : Masks ls i) :=
  let sub := maskPositions _ m.val
  matching (2^(ls.get i).axes.length) (sub.length%2 == 1) (chosen ls i out sub)

private theorem graph (v out : Wire → Bool) (u : Samples ls i) :
    phase (PreparationGraph.bit (siteEdges cut ls rs v out (.inl i))
      (rawWord cut ls rs (.inl i) (assignment cut ls rs unique i u))) =
    ∏ m : Masks ls i, phase (PreparationGraph.bit (pairs ls i out m) (atNat (u.2 m))) := by
  let z := rawWord cut ls rs (.inl i) (assignment cut ls rs unique i u)
  let pos := (left (ls.get i) none).bell
  change phase (PreparationGraph.bit ((subsets _).flatMap (fun sub =>
    (matching (2^(ls.get i).axes.length) (sub.length%2==1) (chosen ls i out sub)).map
      (fun (a,b) => (pos sub a,pos sub b)))) z) = _
  rw [phase_cat,←mask_prod]
  apply Finset.prod_congr rfl; intro m _
  apply congrArg phase
  unfold PreparationGraph.bit
  rw [List.map_map]
  apply congrArg parity
  apply List.map_congr_left; intro pair hp
  have bounds := match_bounds _ (by positivity) _ _ hp
  let a : Hot ls i := ⟨pair.1,bounds.1⟩
  let b : Hot ls i := ⟨pair.2,bounds.2⟩
  change (z (pos _ a.val) && z (pos _ b.val)) = (atNat (u.2 m) a.val && atNat (u.2 m) b.val)
  rw [atNat_val,atNat_val]
  exact congrArg₂ (· && ·) (hot_named cut ls rs unique i u m a) (hot_named cut ls rs unique i u m b)

private def bellOut (out : Wire → Bool) (m : Masks ls i) (j : ℕ) :=
  out ((left (ls.get i) none).bell (maskPositions _ m.val) j)

private theorem prep_entries (x : Ports cut ls rs i → Bool) (u : Samples ls i) :
    CutKernel.entries (prePorts cut ls rs i) x (assignment cut ls rs unique i u) =
      (if u.1 = x ∘ exit cut ls rs i then 1 else 0) *
        ∏ m, CutKernel.entries (oddPorts (2^(ls.get i).axes.length)) (fun p => x (hot cut ls rs i m p)) (u.2 m) := by
  classical
  rw [CutKernel.entries,partition cut ls rs unique i]
  have exitName (j : Axes ls i) : paperName cut ls rs (exit cut ls rs i j).val = .dataExit (ls.get i).id j none := signPorts_name ..
  have hotName (m : Masks ls i) (p : Hot ls i) : paperName cut ls rs (hot cut ls rs i m p).val =
      (left (ls.get i) none).bell (maskPositions _ m.val) p := signPorts_name ..
  have off (d : Axes ls i) : exit cut ls rs i d ∉ prePorts cut ls rs i := by
    rw [prePorts,Finset.mem_filter,exitName]; simp [BlockBasis.select]
  have on (m : Masks ls i) (p : Hot ls i) : hot cut ls rs i m p ∈ prePorts cut ls rs i ↔ p ∈ oddPorts _ := by
    rw [prePorts,Finset.mem_filter,hotName]; simp [oddPorts,left,BlockBasis.select]
  simp only [off,ite_false,on,assignment_exit,assignment_hot,CutKernel.entries]
  rw [Finset.prod_ite_zero]
  simp [funext_iff,Function.comp_def]
  rfl

private theorem read_coeff (out : Wire → Bool) (u : Samples ls i) :
    coefficient (assignment cut ls rs unique i u) (fun q => out (paperName cut ls rs q.val)) =
      coefficient u.1 (fun j => out (.dataExit (ls.get i).id j none)) *
        ∏ m, coefficient (u.2 m) (fun p => bellOut ls i out m p.val) := by
  rw [coefficient,partition cut ls rs unique i]
  simp only [assignment_exit,assignment_hot]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl; intro j _; rw [show paperName cut ls rs (exit cut ls rs i j).val = _ from signPorts_name cut ls rs (.inl i) (.inl j)]; rfl
  · apply Finset.prod_congr rfl; intro m _; apply Finset.prod_congr rfl; intro p _
    rw [show paperName cut ls rs (hot cut ls rs i m p).val = _ from signPorts_name cut ls rs (.inl i) (.inr (m,p))]; rfl

include unique in
/-- A full physical left-site column, for arbitrary basis data on all exits
and hot registers before the odd-endpoint basis layer. -/
theorem column (v out : Wire → Bool) (x : Ports cut ls rs i → Bool) :
    (∑ z, row cut ls rs v out (.inl i) z * CutKernel.entries (prePorts cut ls rs i) x z) =
      coefficient (x ∘ exit cut ls rs i) (fun j => out (.dataExit (ls.get i).id j none)) *
      ∏ m : Masks ls i, path (2^(ls.get i).axes.length) ((maskPositions _ m.val).length%2 == 1)
        ((left (ls.get i) none).subsetFlip (maskPositions _ m.val) out)
        (fun p => x (hot cut ls rs i m p)) (fun j => out ((left (ls.get i) none).bell (maskPositions _ m.val) j)) := by
  classical
  rw [←(assignment cut ls rs unique i).sum_comp,Fintype.sum_prod_type]
  simp only [row,graph cut ls rs unique i,read_coeff cut ls rs unique i,prep_entries cut ls rs unique i]
  let exitW := x ∘ exit cut ls rs i
  let outW := fun j : Axes ls i => out (.dataExit (ls.get i).id j none)
  let g (m : Masks ls i) (u : Hot ls i → Bool) := CutKernel.entries (oddPorts (2^(ls.get i).axes.length)) (fun p => x (hot cut ls rs i m p)) u *
    (phase (PreparationGraph.bit (pairs ls i out m) (atNat u)) * coefficient u (fun p => bellOut ls i out m p.val))
  calc
    _ = ∑ a : Axes ls i → Bool, ∑ y : Masks ls i → Hot ls i → Bool,
        (if a = exitW then coefficient a outW else 0) * ∏ m, g m (y m) := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro y _
      by_cases hit : a = exitW
      · simp only [hit,ite_true,one_mul,g,Finset.prod_mul_distrib,exitW,outW]; ring
      · simp [hit,exitW] at *
    _ = _ := by
      simp only [ite_mul,zero_mul]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      rw [←Finset.mul_sum,←Fintype.prod_sum]
      apply congrArg (_ * ·)
      apply Finset.prod_congr rfl; intro m _
      unfold path Left.subsetFlip
      simp [g,bellOut,pairs,chosen,Bank.eval_lit,Junction.eval_sum,List.map_map,Function.comp_def,left]
      rfl


/-- Occupied positions in each actual mask and an arbitrary data-exit word
specify a column of the signed site's Choi resource. The measured column
is the exact normalized product of its exit-H and selected Bell bras. -/
theorem occupied (v out : Wire → Bool) (a : Axes ls i → Bool)
    (q : Masks ls i → ZMod (2^(ls.get i).axes.length)) :
    let x := assignment cut ls rs unique i (a,fun m p => decide ((p.val : ZMod (2^(ls.get i).axes.length)) = q m))
    (∑ z, row cut ls rs v out (.inl i) z * CutKernel.entries (prePorts cut ls rs i) x z) =
      coefficient a (fun d => out (.dataExit (ls.get i).id d none)) *
        ∏ m, Catalyst.SignResource.rawLeft (left (ls.get i) none) out m (q m) := by
  intro x
  rw [column cut ls rs unique i]
  have ex : x ∘ exit cut ls rs i = a := funext fun d => assignment_exit cut ls rs unique i _ d
  rw [ex]
  apply congrArg (_ * ·)
  apply Finset.prod_congr rfl; intro m _
  have h := fun p => assignment_hot cut ls rs unique i (a,fun m p => decide ((p.val : ZMod (2^(ls.get i).axes.length)) = q m)) m p
  change path _ _ _ (fun p => x (hot cut ls rs i m p)) _ = _
  have col : (fun p => x (hot cut ls rs i m p)) = _ := funext h
  rw [col]
  have actual {n : ℕ} (l : SiteCompiler.Left Wire n) (b : LiveMask n) (pos : ZMod (2^n)) :
      path (2^n) ((maskPositions n b.val).length%2 == 1) (l.subsetFlip (maskPositions n b.val) out)
        (fun j => decide ((j.val : ZMod (2^n)) = pos)) (fun j => out (l.bell (maskPositions n b.val) j))
        = Catalyst.SignResource.rawLeft l out b pos := by
    cases n with
    | zero => exact False.elim (b.property rfl)
    | succ n => exact left_one_hot l out b pos
  exact actual _ _ _

end DepthReduction.Pairing.Preparation.SiteReadout.Left

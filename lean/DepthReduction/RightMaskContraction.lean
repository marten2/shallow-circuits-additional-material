module

public import DepthReduction.RightRouteReadout
public import DepthReduction.RightSiteReadout

/-! # Contract all physical predicate routes at each transposition in a subset -/

@[expose] public section
namespace DepthReduction.Pairing.Preparation.SiteReadout.Right
open Circuit NativeBank Slots SlotSupport SiteCompiler ProbeProgram RightReadout
variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A)) (i : Fin rs.length)
    (m : Links.Masks (rs.get i))

abbrev spec := right cut ls (rs.get i)
abbrev Occurrences := Fin ((spec cut ls rs i).terms m.val).length

def headOf (e : Swap m.val) : Links.Swaps (rs.get i) m :=
  ⟨e.val.1,List.mem_toFinset.mpr (List.mem_map.mpr ⟨e.val,List.mem_toFinset.mp e.property,rfl⟩)⟩

abbrev jobOf (e : Swap m.val) (t : Occurrences cut ls rs i m) : Job cut ls rs i := ⟨m,headOf rs i m e,t⟩

/-- A whole native copy matrix column followed by every physical route
row on its endpoint pair. The rails and all dummy and relay coordinates
are explicitly summed here. -/
noncomputable def nativePair (e : Swap m.val) (v : Wire → Bool) (ψ : SwapReadout.PairKet) (a b : Bool) :=
  let R := spec cut ls rs i
  ∑ z : (t : Occurrences cut ls rs i m) → Links.Space (route cut ls rs i (jobOf cut ls rs i m e t)).program.length → Bool,
    run (Load.circuit (selector R m.val e.val.1)) (tensor (fun y => ψ (y false) (y true)) (basis fun _ => false))
      (Sum.elim (Load.bits a b) (fun p => z p.1 (.inl p.2))) *
      ∏ t, RoutePath.linkWord (z t) * routeRow cut ls rs i (jobOf cut ls rs i m e t) v (z t)

private theorem pack_routes {n : ℕ} (P : Fin n → Type) [∀ t, Fintype (P t)] [∀ t, DecidableEq (P t)]
    (f : (((t : Fin n) × P t) → Bool) → ℂ) (g : (t : Fin n) → (P t → Bool) → ℂ) :
    (∑ w : (t : Fin n) → P t → Bool, f (fun q => w q.1 q.2) * ∏ t, g t (w t)) =
      ∑ z : ((t : Fin n) × P t) → Bool, ((List.finRange n).map (fun t => g t (fun p => z ⟨t,p⟩))).prod * f z := by
  let pack := Equiv.piCurry (fun (t : Fin n) (_ : P t) => Bool)
  let weight := fun w : (t : Fin n) → P t → Bool => f (fun q => w q.1 q.2) * ∏ t, g t (w t)
  refine (pack.sum_comp weight).symm.trans ?_
  apply Finset.sum_congr rfl; intro w _
  rw [←List.ofFn_eq_map,List.prod_ofFn,mul_comm]; rfl

theorem nativePair_eq (e : Swap m.val) (v : Wire → Bool) (ψ : SwapReadout.PairKet) (a b : Bool) :
    nativePair cut ls rs i m e v ψ a b = loadedPair (spec cut ls rs i) m.val e.val.1 v ψ a b := by
  let R := spec cut ls rs i
  let jobs := jobOf cut ls rs i m e
  let P := fun t : Occurrences cut ls rs i m => Links.Port (R.route m.val e.val.1 t).program.length
  let h := fun w : ((t : Occurrences cut ls rs i m) × P t) → Bool =>
    run (Load.circuit (selector R m.val e.val.1)) (tensor (fun y => ψ (y false) (y true)) (basis fun _ => false))
      (Sum.elim (Load.bits a b) w)
  exact (routes_with_input cut ls rs i jobs v (fun w => h (fun q => w q.1 q.2))).trans
    (pack_routes P h (fun t => routeColumn (R.route m.val e.val.1 t) v))

noncomputable def nativeMatrix (v : Wire → Bool) (q : ZMod (2^(rs.get i).axes.length)) (y : Fin (2^(rs.get i).axes.length) → Bool) :=
  (∏ e : Swap m.val, nativePair cut ls rs i m e v
    (fun a b => delta (RightReadout.hot q (endpoint e false)) a * delta (RightReadout.hot q (endpoint e true)) b)
    (y (endpoint e false)) (y (endpoint e true))) *
    ∏ p : Idle m.val, delta (RightReadout.hot q p.val) (y p.val)

theorem nativeMatrix_eq (v : Wire → Bool) (q : ZMod (2^(rs.get i).axes.length)) :
    nativeMatrix cut ls rs i m v q = loadedMatrix (spec cut ls rs i) m.val v q := by
  funext y
  simp only [nativeMatrix,loadedMatrix,nativePair_eq]

/-- The complete default one-hot measurement after all physical pair and
route columns, for an actual subset of the numbered right site. -/
noncomputable def nativeMask (v : Wire → Bool) (q : ZMod (2^(rs.get i).axes.length)) :=
  let n := 2^(rs.get i).axes.length
  ∑ y : Fin n → Bool,
    SiteBellReadout.path n (m.val.length % 2 == 1) false y (fun p => v ((spec cut ls rs i).bell m.val p)) *
      nativeMatrix cut ls rs i m v q y

noncomputable def genericRead {n : ℕ} (r : SiteCompiler.Right α n) (s : List (Fin n)) (v : α → Bool) (y : Fin (2^n) → Bool) :=
  ((matching (2^n) false false).map fun p => Teleportation.bra (v (r.bell s p.2)) (v (r.bell s p.1))
    (SiteBellReadout.atNat y p.1) (SiteBellReadout.atNat y p.2)).prod

theorem nativeMask_eq (v : Wire → Bool) (q : ZMod (2^(rs.get i).axes.length)) :
    nativeMask cut ls rs i m v q =
      ∑ y : Fin (2^(rs.get i).axes.length) → Bool,
        genericRead (spec cut ls rs i) m.val v y * loadedMatrix (spec cut ls rs i) m.val v q y := by
  unfold nativeMask
  rw [nativeMatrix_eq]
  apply Finset.sum_congr rfl; intro y _
  apply congrArg (· * _)
  have nz : 0 < (rs.get i).axes.length := by
    have nonempty : m.val ≠ [] := by simpa using (List.mem_filter.mp (List.mem_toFinset.mp m.property)).2
    obtain ⟨a,_⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact Nat.zero_lt_of_lt a.isLt
  have base (n : ℕ) (x : Fin n → Bool) (o : ℕ → Bool) (odd : Bool) (h : ∃ k, n=2*k) :
      SiteBellReadout.path n odd false x o = ((matching n false false).map fun p =>
        Teleportation.bra (o p.2) (o p.1) (SiteBellReadout.atNat x p.1) (SiteBellReadout.atNat x p.2)).prod := by
    obtain ⟨k,rfl⟩ := h
    exact SiteBellReadout.generated k odd false x o
  apply base
  refine ⟨2^((rs.get i).axes.length-1),?_⟩
  have eq : (rs.get i).axes.length = (rs.get i).axes.length-1+1 := by omega
  nth_rw 1 [eq]
  rw [pow_succ']

theorem genericRead_correct {k : ℕ} (r : SiteCompiler.Right α (k+1)) (s : List (Fin (k+1))) (v : α → Bool)
    (y : Fin (2^(k+1)) → Bool) : genericRead r s v y = RightReadout.read r s v y := by
  apply congrArg List.prod
  apply List.map_congr_left; intro p hp
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
  have lo : 2*u < 2^(k+1) := by have := List.mem_range.mp hu; omega
  have hi : SiteCompiler.B (2^(k+1)) (2*u) < 2^(k+1) := Nat.mod_lt _ (by positivity)
  have eq (j : ℕ) (h : j < 2^(k+1)) : SiteBellReadout.atNat y j = y (Fin.ofNat _ j) :=
    congrArg y (show (⟨j,h⟩ : Fin (2^(k+1))) = Fin.ofNat _ j from Fin.ext (Nat.mod_eq_of_lt h).symm) ▸ by simp [SiteBellReadout.atNat,h]
  exact congrArg₂ (Teleportation.bra _ _) (eq _ lo) (eq _ hi)

end DepthReduction.Pairing.Preparation.SiteReadout.Right

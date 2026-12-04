module

public import DepthReduction.RightRowPartition
public import DepthReduction.RightMaskContraction

/-! # Exit Hadamards and default Bell readout on the right sign sector

The basis layer on this register applies a Hadamard to each odd hot
position. The default CZ matching and the final Fourier row then factor
by emitted subset, independently of the input amplitudes across masks.
-/

@[expose] public section
namespace DepthReduction.Pairing.Preparation.SiteReadout.Right
open Bank Junction Circuit SiteCompiler Slots SlotSupport SiteBellReadout ProbeProgram
noncomputable section
variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A)) (i : Fin rs.length)

def signPre (s : OldSite A) := Finset.univ.filter (fun u : SignPorts s.axes.length => BlockBasis.select false (signWire s false u))

def maskId (s : OldSite A) (m : LiveMask s.axes.length) : Links.Masks s :=
  ⟨maskPositions s.axes.length m.val,List.mem_toFinset.mpr ((emittedMaskEquiv s.axes.length m).property)⟩

def signAssignment (n : ℕ) :
    (Fin n → Bool) × (LiveMask n → Fin (2^n) → Bool) ≃ (SignPorts n → Bool) where
  toFun u := Sum.elim u.1 fun (m,p) => u.2 m p
  invFun z := (z ∘ Sum.inl,fun m p => z (.inr (m,p)))
  left_inv := fun _ => rfl
  right_inv z := funext fun q => by cases q <;> rfl

private theorem assignedHot (a : Fin n → Bool) (y : LiveMask n → Fin (2^n) → Bool) (m p) :
    signAssignment n (a,y) (.inr (m,p)) = y m p := rfl

private theorem masks {n : ℕ} (f : List (Fin n) → ℂ) :
    ((subsets n).map f).prod = ∏ m : LiveMask n, f (maskPositions n m.val) := by
  let e := emittedMaskEquiv n
  change _ = ∏ m, f (e m).val
  rw [Equiv.prod_comp e (fun s => f s.val),← Finset.prod_subtype (subsets n).toFinset (by simp) f]
  exact (List.prod_toFinset f (((List.nodup_finRange n).sublists).filter _)).symm

private theorem concat (xs : List α) (g : α → PreparationGraph.Edges Wire) (w : Wire → Bool) :
    phase (PreparationGraph.bit (xs.flatMap g) w) = (xs.map fun i => phase (PreparationGraph.bit (g i) w)).prod := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    rw [List.flatMap_cons,PreparationGraph.bit_append,List.map_cons,List.prod_cons,←ih]
    cases PreparationGraph.bit (g q) w <;> cases PreparationGraph.bit (xs.flatMap g) w <;> norm_num [phase]

private theorem graphSplit (z : SignPorts (rs.get i).axes.length → Bool) :
    let s := rs.get i
    phase (PreparationGraph.bit (bellEdges _ (right cut ls s).bell) (onNames (signAddr rs i) z)) =
      ∏ m : LiveMask s.axes.length, phase (PreparationGraph.bit
        (matching (2^s.axes.length) ((maskPositions _ m.val).length%2 == 1) false)
        (atNat (fun p : Fin (2^s.axes.length) => z (.inr (m,p))))) := by
  intro s
  rw [bellEdges,concat,masks]
  apply Finset.prod_congr rfl; intro m _
  apply congrArg phase
  unfold PreparationGraph.bit
  rw [List.map_map]
  apply congrArg parity; apply List.map_congr_left; intro e he
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
  have lo : 2*u < 2^s.axes.length := by have := List.mem_range.mp hu; omega
  have hi : SiteCompiler.B (2^s.axes.length) (2*u) < 2^s.axes.length := Nat.mod_lt _ (by positivity)
  let l : Fin (2^s.axes.length) := ⟨_,lo⟩
  let r : Fin (2^s.axes.length) := ⟨_,hi⟩
  change (onNames (signAddr rs i) z (signAddr rs i (.inr (m,l))) &&
    onNames (signAddr rs i) z (signAddr rs i (.inr (m,r)))) = (atNat _ l.val && atNat _ r.val)
  rw [onNames_at,onNames_at,atNat_val,atNat_val]

omit [DecidableEq A] in
private theorem signEntries (s : OldSite A) (x z : SignPorts s.axes.length → Bool) :
    CutKernel.entries (signPre s) x z =
    (if z ∘ Sum.inl = x ∘ Sum.inl then 1 else 0) *
      ∏ m : LiveMask s.axes.length, CutKernel.entries (oddPorts (2^s.axes.length))
        (fun p => x (.inr (m,p))) (fun p => z (.inr (m,p))) := by
  classical
  have off (d : Fin s.axes.length) : (.inl d : SignPorts _) ∉ signPre s  := by
    simp only [signPre,Finset.mem_filter,Finset.mem_univ,true_and]; exact Bool.noConfusion
  have on (m : LiveMask s.axes.length) (p : Fin (2^s.axes.length)) :
      (.inr (m,p) : SignPorts _) ∈ signPre s ↔ p ∈ oddPorts _ := by
    simp only [signPre,oddPorts,Finset.mem_filter,Finset.mem_univ,true_and]; rfl
  rw [CutKernel.entries,Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp only [off,on,ite_false,CutKernel.entries]
  rw [Finset.prod_ite_zero]
  simp [funext_iff,Function.comp_def]

private theorem signCoeff (out : Wire → Bool) (z : SignPorts (rs.get i).axes.length → Bool) :
    let s := rs.get i
    coefficient z (out ∘ signAddr rs i) = coefficient (z ∘ Sum.inl) (fun d => out (.dataExit s.id d none)) *
      ∏ m : LiveMask s.axes.length, coefficient (fun p => z (.inr (m,p)))
          (fun p => out ((right cut ls s).bell (maskPositions _ m.val) p)) := by
  intro s
  rw [coefficient,Fintype.prod_sum_type,Fintype.prod_prod_type]; rfl

/-- Arbitrary post-copy hot words are admitted. Each physical matrix column
has one exit Fourier coefficient and one normalized Bell row per subset. -/
theorem sign_column (out : Wire → Bool) (x : SignPorts (rs.get i).axes.length → Bool) :
    let s := rs.get i
    (∑ z, signRow cut ls rs i out z * CutKernel.entries (signPre s) x z) =
      coefficient (x ∘ Sum.inl) (fun d => out (.dataExit s.id d none)) *
        ∏ m : LiveMask s.axes.length, SiteBellReadout.path (2^s.axes.length) ((maskPositions _ m.val).length%2 == 1)
          false (fun p => x (.inr (m,p))) (fun j => out ((right cut ls s).bell (maskPositions _ m.val) j)) := by
  classical
  intro s
  let exitW := x ∘ Sum.inl
  let outW := fun d : Fin s.axes.length => out (.dataExit s.id d none)
  let g (m : LiveMask s.axes.length) (u : Fin (2^s.axes.length) → Bool) :=
    CutKernel.entries (oddPorts (2^s.axes.length)) (fun p => x (.inr (m,p))) u *
      (phase (PreparationGraph.bit (matching (2^s.axes.length) ((maskPositions _ m.val).length%2 == 1) false) (atNat u)) *
        coefficient u (fun p => out ((right cut ls s).bell (maskPositions _ m.val) p)))
  refine ((signAssignment s.axes.length).sum_comp _).symm.trans ?_
  rw [Fintype.sum_prod_type]
  simp only [signRow,graphSplit,signCoeff cut ls,signEntries]
  calc
    _ = ∑ a : Fin s.axes.length → Bool, ∑ y : LiveMask s.axes.length → Fin (2^s.axes.length) → Bool,
      (if a = exitW then coefficient a outW else 0) * ∏ m, g m (y m) := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro y _
      change (_ * (coefficient a outW * _)) * ((if a = exitW then 1 else 0) * _) = _
      by_cases hit : a=exitW
      · simp only [hit,ite_true,one_mul,g,Finset.prod_mul_distrib,outW,assignedHot,s]; ring
      · simp [hit]
    _ = _ := by
      simp only [ite_mul,zero_mul]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      rw [←Finset.mul_sum,←Fintype.prod_sum]
      rfl

/-- Contracting the occupied right resource with the pair-loaded matrices
therefore recovers precisely the native subset branches. -/
theorem sign_loaded (v : Wire → Bool) (a : Fin (rs.get i).axes.length → Bool)
    (q : LiveMask (rs.get i).axes.length → ZMod (2^(rs.get i).axes.length)) :
    let s := rs.get i
    (∑ y : LiveMask s.axes.length → Fin (2^s.axes.length) → Bool,
      (∑ z, signRow cut ls rs i v z * CutKernel.entries (signPre s) (signAssignment _ (a,y)) z) *
        ∏ m, nativeMatrix cut ls rs i (maskId s m) v (q m) (y m)) =
      coefficient a (fun d => v (.dataExit s.id d none)) * ∏ m, nativeMask cut ls rs i (maskId s m) v (q m) := by
  classical
  intro s
  let outW := fun d : Fin s.axes.length => v (.dataExit s.id d none)
  let bell (m : LiveMask s.axes.length) (u : Fin (2^s.axes.length) → Bool) := path (2^s.axes.length)
    ((maskPositions _ m.val).length%2 == 1) false u (fun j => v ((right cut ls s).bell (maskPositions _ m.val) j))
  let load (m : LiveMask s.axes.length) := nativeMatrix cut ls rs i (maskId s m) v (q m)
  have col (y : LiveMask s.axes.length → Fin (2^s.axes.length) → Bool) :
      (∑ z, signRow cut ls rs i v z * CutKernel.entries (signPre s) (signAssignment _ (a,y)) z) =
        coefficient a outW * ∏ m, bell m (y m) := sign_column cut ls rs i v (signAssignment _ (a,y))
  calc
    _ = ∑ y : LiveMask s.axes.length → Fin (2^s.axes.length) → Bool,
        coefficient a outW * ∏ m, bell m (y m) * load m (y m) := by
      apply Finset.sum_congr rfl; intro y _
      rw [col,Finset.prod_mul_distrib,mul_assoc]
    _ = _ := by
      rw [←Finset.mul_sum,←Fintype.prod_sum (fun m u => bell m u * load m u)]
      rfl

end
end DepthReduction.Pairing.Preparation.SiteReadout.Right

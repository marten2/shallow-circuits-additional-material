module

public import DepthReduction.RightLinkCopy
public import DepthReduction.RightAllPaths
public import DepthReduction.RightSignReadout

/-! # Identify every idle bit of the native link/copy column -/

@[expose] public section
namespace DepthReduction.Pairing.Preparation.SiteReadout.Right
open Circuit NativeBank OwnerKernels ProbeProgram SiteCompiler RightReadout
open Seed.Native.Spatial (complete)
noncomputable section
variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A)) (i : Fin rs.length)
    (unique : (rs.map OldSite.id).Nodup)

def covered (q : Ports cut ls rs i) : Prop :=
  q ∈ Set.range (copyLoc cut ls rs unique i) ∨ q ∈ Set.range (relay cut ls rs unique i)

def busy (p : SignPorts (rs.get i).axes.length) : Prop :=
  ∃ (g : Group rs i) (b : Bool), signEndpoint rs i g.1 g.2 b = p

theorem covered_sign (u : SignPorts (rs.get i).axes.length) :
    covered cut ls rs i unique (signPorts cut ls rs (.inr i) u) ↔ busy rs i u := by
  constructor
  · rintro (⟨⟨⟨m,s⟩,b|⟨t,p⟩⟩,eq⟩|⟨⟨j,p⟩,eq⟩)
    · rw [copyLoc_sign] at eq
      exact ⟨⟨m,s⟩,b,(signPorts cut ls rs (.inr i)).injective eq⟩
    · rw [copyLoc_path] at eq
      cases (sectors cut ls rs i unique).injective (a₁ := .inr ⟨⟨m,s,t⟩,.inl p⟩) (a₂ := .inl u) eq
    · cases (sectors cut ls rs i unique).injective (a₁ := .inr ⟨j,.inr p⟩) (a₂ := .inl u) eq
  · rintro ⟨⟨m,s⟩,b,rfl⟩
    exact Or.inl ⟨⟨⟨m,s⟩,.inl b⟩,copyLoc_sign ..⟩

theorem covered_path (p : Paths cut ls rs i) : covered cut ls rs i unique (pathPort cut ls rs i unique p) := by
  rcases p with ⟨⟨m,s,t⟩,b|r⟩
  · exact Or.inl ⟨⟨⟨m,s⟩,.inr ⟨t,b⟩⟩,copyLoc_path ..⟩
  · exact Or.inr ⟨⟨⟨m,s,t⟩,r⟩,rfl⟩

theorem uncovered_remainder (p : Remainder cut ls rs i unique) : ¬ covered cut ls rs i unique p.val := by
  rintro (⟨⟨⟨m,s⟩,b|⟨t,x⟩⟩,eq⟩|⟨⟨j,r⟩,eq⟩)
  · exact p.property ⟨.inl (signEndpoint rs i m s b),(copyLoc_sign cut ls rs unique i m s b).symm.trans eq⟩
  · exact p.property ⟨.inr ⟨⟨m,s,t⟩,.inl x⟩,(copyLoc_path cut ls rs unique i m s t x).symm.trans eq⟩
  · exact p.property ⟨.inr ⟨j,.inr r⟩,eq⟩

omit [DecidableEq A] in
theorem maskId_bits (m : Links.Masks (rs.get i)) : maskId (rs.get i) (bitsMask rs i m) = m := Subtype.ext (bitsMask_sub ..)

omit [DecidableEq A] in
theorem bitsMask_id (m : LiveMask (rs.get i).axes.length) : bitsMask rs i (maskId (rs.get i) m) = m :=
  (emittedMaskEquiv (rs.get i).axes.length).injective (Subtype.ext (bitsMask_sub ..))

omit [DecidableEq A] in
private theorem busy_exit (d : Fin (rs.get i).axes.length) : ¬ busy rs i (.inl d) := by
  rintro ⟨g,b,eq⟩; cases eq

omit [DecidableEq A] in
theorem busy_hot (m : LiveMask (rs.get i).axes.length) (p : Fin (2^(rs.get i).axes.length)) :
    busy rs i (.inr (m,p)) ↔ p ∈ Set.range (RightReadout.ports _ ((maskPositions _ m.val).length%2 == 1)) := by
  let s := rs.get i
  let h := maskId s m
  have coords (e : Swap h.val) (b : Bool) : signEndpoint rs i h (headOf rs i h e) b = .inr (m,endpoint e b) := by
    apply congrArg Sum.inr
    apply Prod.ext (bitsMask_id rs i m)
    apply Fin.ext
    cases b
    · rfl
    · exact (edge_spec e).2.2.1.symm
  constructor
  · rintro ⟨⟨k,sw⟩,b,eq⟩
    have bm : bitsMask rs i k = m := congrArg Prod.fst (Sum.inr.inj eq)
    have kh : k = h := (maskId_bits rs i k).symm.trans (congrArg (maskId s) bm)
    cases kh
    obtain ⟨e,rfl⟩ := (swapEquiv rs i h).surjective sw
    exact ⟨(e,b),congrArg Prod.snd (Sum.inr.inj ((coords e b).symm.trans eq))⟩
  · rintro ⟨⟨e,b⟩,rfl⟩
    exact ⟨⟨h,headOf rs i h e⟩,b,coords e b⟩

private theorem delta_prod {T : Type} [Fintype T] (x y : T → Bool) : (∏ t, delta (x t) (y t)) = basis x y := by
  classical
  by_cases eq : y = x
  · simp [eq,delta,basis]
  · rw [basis,ite_eq_right eq]
    obtain ⟨t,ne⟩ := not_forall.mp (fun h => eq (funext h))
    exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ne)

open scoped Classical in
theorem keep_sectors (x y : Ports cut ls rs i → Bool) :
    let S := signPorts cut ls rs (.inr i)
    keep cut ls rs unique i x y =
      (basis (fun d => x (S (.inl d))) (fun d => y (S (.inl d))) *
        ∏ m : LiveMask (rs.get i).axes.length, ∏ p : Idle (maskPositions _ m.val),
          delta (x (S (.inr (m,p.val)))) (y (S (.inr (m,p.val))))) *
      basis (fun p : Remainder cut ls rs i unique => x p.val) (fun p => y p.val) := by
  classical
  intro S
  let k (q : Ports cut ls rs i) : ℂ := if covered cut ls rs i unique q then 1 else delta (x q) (y q)
  change (∏ q, k q) = _
  rw [←(complete (sectors cut ls rs i unique)).prod_comp k,Fintype.prod_sum_type]
  apply congrArg₂ (· * ·)
  · change (∏ t : Sectors cut ls rs i, k (sectors cut ls rs i unique t)) = _
    rw [Fintype.prod_sum_type]
    have live (p : Paths cut ls rs i) : k (sectors cut ls rs i unique (.inr p)) = 1 := ite_eq_left (covered_path cut ls rs i unique p)
    simp only [live,Finset.prod_const_one,mul_one]
    rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
    apply congrArg₂ (· * ·)
    · refine Eq.trans (Finset.prod_congr rfl (fun d _ => ite_eq_right (mt (covered_sign cut ls rs i unique (.inl d)).mp (busy_exit rs i d)))) (delta_prod _ _)
    · apply Finset.prod_congr rfl; intro m _
      let P := Set.range (RightReadout.ports (2^(rs.get i).axes.length) ((maskPositions _ m.val).length%2 == 1))
      let f (p : Fin (2^(rs.get i).axes.length)) := k (S (.inr (m,p)))
      change (∏ p, f p) = _
      rw [←(Equiv.sumCompl (· ∈ P)).prod_comp f,Fintype.prod_sum_type]
      have all (p : P) : f p.val = 1 :=
        ite_eq_left ((covered_sign cut ls rs i unique _).mpr ((busy_hot rs i m p.val).mpr p.property))
      change (∏ p : P, f p.val) * _ = _
      simp only [all,Finset.prod_const_one,one_mul]
      apply Finset.prod_congr rfl; intro p _
      exact ite_eq_right (mt (fun h => (busy_hot rs i m p.val).mp ((covered_sign cut ls rs i unique _).mp h)) p.property)
  · refine Eq.trans (Finset.prod_congr rfl (fun p _ => ite_eq_right (uncovered_remainder cut ls rs i unique p))) (delta_prod _ _)

end
end DepthReduction.Pairing.Preparation.SiteReadout.Right

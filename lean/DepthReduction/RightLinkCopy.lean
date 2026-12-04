module

public import DepthReduction.RightPreparedLinks

/-! # Contract the unique intermediate word between route links and Bell copies -/

@[expose] public section
namespace DepthReduction.Pairing.Preparation.SiteReadout.Right
open Circuit NativeBank OwnerKernels ProbeProgram
noncomputable section
variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A)) (unique : (rs.map OldSite.id).Nodup)
variable (i : Fin rs.length) (uniq : ((ls++rs).map OldSite.id).Nodup)

abbrev Relay := (j : Job cut ls rs i) ×
    (Links.Link (route cut ls rs i j).program.length ⊕ Links.Link (route cut ls rs i j).program.length)

def relay (p : Relay cut ls rs i) := pathPort cut ls rs i unique ⟨p.1,.inr p.2⟩

private theorem sign_not_path (s : SignPorts (rs.get i).axes.length) :
    signPorts cut ls rs (.inr i) s ∉ Set.range (pathPort cut ls rs i unique) := by
  rintro ⟨p,h⟩
  have eq := (sectors cut ls rs i unique).injective (a₁ := .inr p) (a₂ := .inl s) h
  cases eq

private theorem copy_not_relay (g : Group rs i) (w : Load.Area cut ls rs ⟨i,g⟩) :
    copyLoc cut ls rs unique i ⟨g,w⟩ ∉ Set.range (relay cut ls rs unique i) := by
  rintro ⟨⟨j,p⟩,eq⟩
  rcases g with ⟨m,sw⟩; rcases w with b|⟨t,b⟩
  · rw [copyLoc_sign] at eq
    exact sign_not_path cut ls rs unique i _ ⟨⟨j,.inr p⟩,eq⟩
  · rw [copyLoc_path] at eq
    have eq' := (pathPort cut ls rs i unique).injective eq
    cases eq'

private theorem relay_not_copy (j : Job cut ls rs i) (p) : relay cut ls rs unique i ⟨j,p⟩ ∉ Set.range (copyLoc cut ls rs unique i) :=
  fun ⟨⟨g,w⟩,eq⟩ => copy_not_relay cut ls rs unique i g w ⟨_,eq.symm⟩

private theorem entry_copy (j : Job cut ls rs i) (p) :
    pathPort cut ls rs i unique ⟨j,.inl p⟩ ∈ Set.range (copyLoc cut ls rs unique i) :=
  ⟨⟨⟨j.1,j.2.1⟩,.inr ⟨j.2.2,p⟩⟩,copyLoc_path ..⟩

open scoped Classical in
def middle (x y : Ports cut ls rs i → Bool) : Ports cut ls rs i → Bool :=
  fun q => if q ∈ Set.range (relay cut ls rs unique i) then y q else x q

private theorem middle_entry (x y : Ports cut ls rs i → Bool) (j : Job cut ls rs i) (p) :
    middle cut ls rs unique i x y (pathPort cut ls rs i unique ⟨j,.inl p⟩) = x (pathPort cut ls rs i unique ⟨j,.inl p⟩) := by
  obtain ⟨⟨g,w⟩,eq⟩ := entry_copy cut ls rs unique i j p
  rw [←eq,middle,ite_eq_right (copy_not_relay cut ls rs unique i g w)]

private theorem middle_relay (x y : Ports cut ls rs i → Bool) (j : Job cut ls rs i) (p) :
    middle cut ls rs unique i x y (relay cut ls rs unique i ⟨j,p⟩) = y (relay cut ls rs unique i ⟨j,p⟩) := by
  rw [middle,ite_eq_left ⟨_,rfl⟩]

private theorem idle_agree {B T : Type} [Fintype B] (e : T ↪ B) {x y : B → Bool} (nz : idle e x y ≠ 0)
    (q : B) (off : q ∉ Set.range e) : y q = x q := by
  classical
  rw [idle_eq,basis] at nz
  by_contra bad
  have ne : (fun p : Seed.Native.Spatial.Outside e => y p.val) ≠ (fun p => x p.val) := fun h => bad (congrFun h ⟨q,off⟩)
  exact nz (ite_eq_right ne)

private theorem possible (x y z : Ports cut ls rs i → Bool) (clean : ∀ p, x (pathPort cut ls rs i unique p) = false)
    (nz : linkKernel cut ls rs uniq unique (.inr i) x z * copyKernel cut ls rs uniq unique (.inr i) z y ≠ 0) :
    z = middle cut ls rs unique i x y := by
  classical
  rw [link_clean cut ls rs unique i uniq x z clean,copy_entry] at nz
  have l := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp nz).1)
  have c := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp nz).2).2
  funext q
  by_cases h : q ∈ Set.range (pathPort cut ls rs i unique)
  · obtain ⟨⟨j,p|p⟩,rfl⟩ := h
    · rw [middle_entry,clean]
      have ne := (mul_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp l.1 j (Finset.mem_univ _))).1
      by_contra bad
      have off : pathBits cut ls rs unique i z j ∘ Sum.inl ≠ (fun _ => false) := fun eq => bad (congrFun eq p)
      exact ne (ite_eq_right off)
    · change z (relay cut ls rs unique i ⟨j,p⟩) = middle cut ls rs unique i x y (relay cut ls rs unique i ⟨j,p⟩)
      rw [middle_relay]
      exact (idle_agree _ c _ (relay_not_copy cut ls rs unique i j p)).symm
  · have away : q ∉ Set.range (relay cut ls rs unique i) := fun ⟨⟨j,p⟩,eq⟩ => h ⟨⟨j,.inr p⟩,eq⟩
    rw [middle,ite_eq_right away]
    exact idle_agree _ l.2 _ h

/-- Composing both physically placed families has one possible intermediate
assignment on every physical qubit. This also fixes all spectator wires. -/
theorem join (x y : Ports cut ls rs i → Bool) (clean : ∀ p, x (pathPort cut ls rs i unique p) = false) :
    convolve (linkKernel cut ls rs uniq unique (.inr i)) (copyKernel cut ls rs uniq unique (.inr i)) x y =
      let m := middle cut ls rs unique i x y
      linkKernel cut ls rs uniq unique (.inr i) x m * copyKernel cut ls rs uniq unique (.inr i) m y := by
  classical
  apply Finset.sum_eq_single
  · intro z _ ne; exact not_ne_iff.mp (fun nz => ne (possible cut ls rs unique i uniq x y z clean nz))
  · simp

open scoped Classical in
def keep (x y : Ports cut ls rs i → Bool) : ℂ :=
  ∏ q : Ports cut ls rs i, if q ∈ Set.range (copyLoc cut ls rs unique i) ∨ q ∈ Set.range (relay cut ls rs unique i)
    then 1 else if y q = x q then 1 else 0

set_option maxHeartbeats 400000 in
/-- Only link phases, the per-transposition native load columns, and the
identity on each untouched endpoint and spectator survive the join. -/
theorem joined_column (x y : Ports cut ls rs i → Bool) (clean : ∀ p, x (pathPort cut ls rs i unique p) = false) :
    convolve (linkKernel cut ls rs uniq unique (.inr i)) (copyKernel cut ls rs uniq unique (.inr i)) x y =
      (∏ j : Job cut ls rs i, RoutePath.linkWord (pathBits cut ls rs unique i y j)) *
        (∏ g : Group rs i, run (Load.localProgram cut ls rs ⟨i,g⟩) (basis fun w => x (copyLoc cut ls rs unique i ⟨g,w⟩))
          (fun w => y (copyLoc cut ls rs unique i ⟨g,w⟩))) * keep cut ls rs unique i x y := by
  classical
  let z := middle cut ls rs unique i x y
  have input (j : Job cut ls rs i) : pathBits cut ls rs unique i z j ∘ Sum.inl = fun _ => false :=
    funext fun p => (middle_entry cut ls rs unique i x y j p).trans (clean _)
  have graph (j : Job cut ls rs i) : RoutePath.linkWord (pathBits cut ls rs unique i z j) =
      RoutePath.linkWord (pathBits cut ls rs unique i y j) := by
    unfold RoutePath.linkWord
    apply congrArg (_ * ·)
    apply Finset.prod_congr rfl; intro p _
    exact congrArg Slots.phase (congrArg₂ (· && ·) (middle_relay cut ls rs unique i x y j (.inl p))
      (middle_relay cut ls rs unique i x y j (.inr p)))
  have copies (g : Group rs i) : (fun w => z (copyLoc cut ls rs unique i ⟨g,w⟩)) = fun w => x (copyLoc cut ls rs unique i ⟨g,w⟩) := by
    funext w; exact ite_eq_right (copy_not_relay cut ls rs unique i g w)
  have outside : idle (pathPort cut ls rs i unique) x z = 1 := by
    apply Finset.prod_eq_one; intro q _
    by_cases h : q ∈ Set.range (pathPort cut ls rs i unique)
    · exact ite_eq_left h
    · have miss : q ∉ Set.range (relay cut ls rs unique i) := fun ⟨⟨j,p⟩,eq⟩ => h ⟨⟨j,.inr p⟩,eq⟩
      have eq : z q = x q := ite_eq_right miss
      simp [h,eq]
  have fixed : idle (copyLoc cut ls rs unique i) z y = keep cut ls rs unique i x y := by
    unfold idle keep
    apply Finset.prod_congr rfl; intro q _
    by_cases on : q ∈ Set.range (copyLoc cut ls rs unique i)
    · simp [on]
    · by_cases off : q ∈ Set.range (relay cut ls rs unique i)
      · have eq : z q = y q := ite_eq_left off
        simp [on,off,eq]
      · have eq : z q = x q := ite_eq_right off
        simp [on,off,eq]
  have link : linkKernel cut ls rs uniq unique (.inr i) x z =
      ∏ j : Job cut ls rs i, RoutePath.linkWord (pathBits cut ls rs unique i y j) := by
    rw [link_clean cut ls rs unique i uniq x z clean,outside,mul_one]
    apply Finset.prod_congr rfl; intro j _
    simp only [input,basis,ite_true,one_mul,graph]
  have copy := copy_entry cut ls rs unique i uniq z y
  simp only [copies,fixed] at copy
  exact (join cut ls rs unique i uniq x y clean).trans ((congrArg₂ (· * ·) link copy).trans (mul_assoc _ _ _).symm)


end
end DepthReduction.Pairing.Preparation.SiteReadout.Right

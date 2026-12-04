module

public import DepthReduction.BlockOccurrences
public import DepthReduction.SiteMeasurementPorts
public import DepthReduction.EntranceOrder
public import DepthReduction.PhysicalPairing

/-! # Exhaustive physical addresses of the sampled pairing Choi registers -/

@[expose] public section
namespace DepthReduction.Pairing.RoundLayout
open Circuit Bank OccurrenceGraph Catalyst SiteCompiler Preparation SiteReadout RoundEntrance.Placed
noncomputable section
variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)

def inputChoi : (n : ℕ) → Fin n → ChoiBits n
  | 0, i => nomatch i
  | _+1, i => .inl (.inl i)

def outputChoi : (n : ℕ) → SignPorts n → ChoiBits n
  | 0, .inl i => nomatch i
  | 0, .inr (m,_) => False.elim (m.property rfl)
  | _+1, .inl i => .inl (.inr i)
  | _+1, .inr (m,j) => .inr (m,(j.val : ZMod _))

theorem choi_roles : ∀ n (q : ChoiBits n),
    (∃ i, q = inputChoi n i) ∨ ∃ w, q = outputChoi n w
  | 0, q => nomatch q
  | _+1, .inl (.inl i) => .inl ⟨i,rfl⟩
  | _+1, .inl (.inr i) => .inr ⟨.inl i,rfl⟩
  | _+1, .inr (m,j) => .inr ⟨.inr (m,⟨j.val,ZMod.val_lt j⟩),by simp [outputChoi]; rfl⟩

theorem inputChoi_name (id : SiteId) : ∀ n (i : Fin n), choiName id n (inputChoi n i) = .source id i
  | 0, i => nomatch i
  | _+1, _ => rfl

omit [DecidableEq A] in
theorem outputChoi_name (s : OldSite A) (x : SignPorts s.axes.length) :
    choiName s.id _ (outputChoi _ x) = signWire s (decide (s.id.bank % 2 = 0)) x := by
  have gen (id : SiteId) : ∀ n (w : SignPorts n), choiName id n (outputChoi n w) =
      match w with
      | .inl d => .dataExit id d none
      | .inr (m,j) => if id.bank % 2 = 0 then .early id ((maskPositions n m.val).map Fin.val) j none
                        else .lateBell id ((maskPositions n m.val).map Fin.val) j := by
    rintro (_|n) (d|⟨m,j⟩)
    · exact nomatch d
    · exact False.elim (m.property rfl)
    · rfl
    · simp [choiName,outputChoi,signName,ZMod.val_natCast,Nat.mod_eq_of_lt j.isLt]
  rw [gen]
  rcases x with d|⟨m,j⟩
  · rfl
  · simp [signWire,BlockBasis.hotName]

abbrev atSite (q : BlockSite ps) := site (leftSites ps q.1) (rightSites ps q.1) q.2

omit [DecidableEq A] in
theorem occurrence_old (q : BlockSite ps) : oldSite ps (occurrenceOf ps q) = atSite ps q := by
  obtain ⟨b,i|i⟩ := q <;> exact bankOccurrence_old ps i

omit [DecidableEq A] in
theorem occurrence_side (q : BlockSite ps) :
    decide ((siteId ps (occurrenceOf ps q)).bank % 2 = 0) = isLeft (leftSites ps q.1) (rightSites ps q.1) q.2 := by
  obtain ⟨b,i|i⟩ := q
  · change decide (2*b.val%2 = 0) = true; simp
  · change decide ((2*b.val+1)%2 = 0) = false; simp

def siteOutput {s t : OldSite A} (e : s = t) (w : SignPorts t.axes.length) : ChoiBits s.axes.length :=
  outputChoi _ (cast (congrArg (fun u : OldSite A => SignPorts u.axes.length) e.symm) w)

omit [DecidableEq A] in
theorem siteOutput_name {s t : OldSite A} (e : s = t) (w : SignPorts t.axes.length) :
    choiName s.id _ (siteOutput e w) = signWire t (decide (s.id.bank % 2 = 0)) w := by
  subst t; exact outputChoi_name s w

omit [DecidableEq A] in
theorem siteOutput_surj {s t : OldSite A} (e : s = t) (w : SignPorts s.axes.length) :
    ∃ w', siteOutput e w' = outputChoi _ w := by subst t; exact ⟨w,rfl⟩

theorem sourceAddress (v : Site ps) (d : Fin (term ps v).length) :
    Sum.inl (choi ps cut ⟨v,inputChoi _ d⟩) = sourcePort ps cut ⟨v,d⟩ := by
  apply congrArg Sum.inl
  apply Subtype.ext; exact inputChoi_name _ _ _

abbrev siteFiber (q : BlockSite ps) := Fiber (innerCut ps cut q.1) (leftSites ps q.1) (rightSites ps q.1) q.2

def signAt (q : BlockSite ps) := signPorts (innerCut ps cut q.1) (leftSites ps q.1) (rightSites ps q.1) q.2

def siteRaw (q : BlockSite ps) (r : siteFiber ps cut q) : Fresh ps cut := rawBlocks ps cut ⟨q.1,r.val⟩

theorem siteOutput_address (q : BlockSite ps) (w : SignPorts (atSite ps q).axes.length) :
    Sum.inl (choi ps cut ⟨occurrenceOf ps q,siteOutput (occurrence_old ps q) w⟩) =
      siteRaw ps cut q (signAt ps cut q w) := by
  apply congrArg Sum.inl
  apply Subtype.ext
  exact (siteOutput_name (occurrence_old ps q) w).trans (by
    rw [show (oldSite ps (occurrenceOf ps q)).id = siteId ps (occurrenceOf ps q) from rfl,occurrence_side]
    exact (signPorts_name _ _ _ _ _).symm)

theorem choi_cases (u : Choi ps) :
    (∃ a : Axis ps, Sum.inl (choi ps cut u) = sourcePort ps cut a) ∨
      ∃ (q : BlockSite ps) (w : SignPorts (atSite ps q).axes.length),
        Sum.inl (choi ps cut u) = siteRaw ps cut q (signAt ps cut q w) := by
  obtain ⟨v,y⟩ := u
  obtain ⟨d,rfl⟩|⟨w,rfl⟩ := choi_roles _ y
  · exact .inl ⟨⟨v,d⟩,sourceAddress ps cut v d⟩
  obtain ⟨q,rfl⟩ := occurrence_surjective ps v
  obtain ⟨w',same⟩ := siteOutput_surj (occurrence_old ps q) w
  exact .inr ⟨q,w',same ▸ siteOutput_address ps cut q w'⟩

end
end DepthReduction.Pairing.RoundLayout

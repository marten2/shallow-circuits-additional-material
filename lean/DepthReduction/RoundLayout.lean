module

public import DepthReduction.BlockPreparation
public import DepthReduction.PairInterface
public import DepthReduction.SignResource
public import DepthReduction.GeneratedMiddle

/-! # Physical wires for one pairing round

Occurrence and block registers share a qubit exactly when they use the same
emitted wire name. Temporary gates use a separate finite register for each
block and each site. The old data register remains available for extraction
and its final Pauli corrections.
-/

@[expose] public section

namespace DepthReduction.Pairing.RoundLayout
open Bank SiteCompiler OccurrenceGraph Catalyst

variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)

abbrev PairIndex := Fin ((ps.length + 1) / 2)

def bankAt (j : ℕ) := ps[j]?.getD []
def sitesAt (j : ℕ) := number j (bankAt ps j)
abbrev leftSites (b : PairIndex ps) := sitesAt ps (2*b.val)
abbrev rightSites (b : PairIndex ps) := sitesAt ps (2*b.val+1)
abbrev innerCut (b : PairIndex ps) := cut (2*b.val+1)

def siteId (v : Site ps) : SiteId := ⟨v.1.val,v.2.val⟩
def oldSite (v : Site ps) : OldSite A := ⟨siteId ps v, term ps v⟩

omit [DecidableEq A] in
theorem siteId_injective : Function.Injective (siteId ps) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ h
  have e : i = i' := Fin.ext (congrArg SiteId.bank h)
  subst i'
  exact congrArg (Sigma.mk i) (Fin.ext (congrArg SiteId.occurrence h))

omit [DecidableEq A] in
theorem site_bank {j : ℕ} {s : OldSite A} (hs : s ∈ sitesAt ps j) : s.id.bank = j := by
  obtain ⟨i,rfl⟩ := numbered_site _ _ hs
  rfl

theorem interface (b : PairIndex ps) : ∃ d a,
    Interface (innerCut ps cut b) (leftSites ps b) (rightSites ps b) d a := by
  let both := leftSites ps b ++ rightSites ps b
  let d := (both.map (fun s => s.axes.length)).sum
  have arity (s : OldSite A) (hs : s ∈ both) : s.axes.length ≤ d :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨s,hs,rfl⟩)
  refine ⟨d, (leftSites ps b).length + (rightSites ps b).length,
    fun s hs => arity s (List.mem_append_left _ hs),
    fun s hs => arity s (List.mem_append_right _ hs),number_unique ..,number_unique ..,?_,?_,?_⟩
  · intro s hs t ht eq
    have h := (site_bank ps hs).symm.trans ((congrArg SiteId.bank eq).trans (site_bank ps ht))
    omega
  · intro s _; exact (List.length_filter_le ..).trans (by omega)
  · intro s _; exact (List.length_filter_le ..).trans (by omega)

abbrev BlockBits (b : PairIndex ps) :=
  Preparation.PaperRaw (innerCut ps cut b) (leftSites ps b) (rightSites ps b) ⊕
  Preparation.Port (innerCut ps cut b) (leftSites ps b) (rightSites ps b)

abbrev Blocks := (b : PairIndex ps) × BlockBits ps cut b

def blockName (z : Blocks ps cut) : Wire :=
  Sum.elim (Preparation.paperName (innerCut ps cut z.1) (leftSites ps z.1) (rightSites ps z.1))
    (Preparation.portName (innerCut ps cut z.1) (leftSites ps z.1) (rightSites ps z.1)) z.2

theorem block_owner (z : Blocks ps cut) : (owner (blockName ps cut z)).bank / 2 = z.1.val := by
  obtain ⟨s,hs,eq⟩ := Preparation.name_owner (innerCut ps cut z.1) (leftSites ps z.1) (rightSites ps z.1) z.2
  unfold blockName
  rw [eq]
  rcases List.mem_append.mp hs with hs|hs <;> have := site_bank ps hs <;> omega

theorem blockName_injective : Function.Injective (blockName ps cut) := by
  rintro ⟨b,x⟩ ⟨c,y⟩ h
  have eq : b = c := Fin.ext ((block_owner ps cut ⟨b,x⟩).symm.trans
    ((congrArg (fun w => (owner w).bank / 2) h).trans (block_owner ps cut ⟨c,y⟩)))
  subst c
  obtain ⟨d,a,I⟩ := interface ps cut b
  exact congrArg (Sigma.mk b) (Preparation.all_names_injective I h)

/-- Positive-arity Choi halves and one-hot amplitudes on the actual endpoint names. -/
def signName (id : SiteId) (k : ℕ) : SignResource.Physical k → Wire
  | .inl (.inl i) => .source id i
  | .inl (.inr i) => .dataExit id i none
  | .inr (m,j) =>
    let sub := (maskPositions (k+1) m.val).map Fin.val
    if id.bank % 2 = 0 then .early id sub j.val none else .lateBell id sub j.val

theorem sign_owner (id : SiteId) (k : ℕ) (q : SignResource.Physical k) :
    owner (signName id k q) = id := by
  rcases q with (i|i)|⟨m,j⟩ <;> by_cases h : id.bank % 2 = 0 <;> simp [signName,h,owner]

theorem signName_injective (id : SiteId) (k : ℕ) : Function.Injective (signName id k) := by
  have row : Function.Injective (fun m : SignResource.Rows k => (maskPositions (k+1) m.val).map Fin.val) :=
    fun _ _ h => Subtype.ext (mask_injective _ (List.map_injective_iff.mpr Fin.val_injective h))
  rintro ((i|i)|⟨m,j⟩) ((i'|i')|⟨m',j'⟩) h <;>
    by_cases e : id.bank % 2 = 0 <;> simp [signName,e] at h ⊢
  all_goals first | exact Fin.ext h | exact ⟨row h.1,ZMod.val_injective _ h.2⟩

abbrev Axis := (v : Site ps) × Fin (term ps v).length

def axisData (a : Axis ps) : A := (term ps a.1).get a.2

def axisNames (a : Axis ps) : List Wire :=
  let id := siteId ps a.1
  let i := a.2.val
  [.source id i,.pauliZ id i,.terminal id i,.dataExit id i none] ++
    (if id.bank % 2 = 0 then destinations (cut (id.bank+1)) (oldSite ps a.1) (sitesAt ps (id.bank+1))
    else [none]).map (.write id i ·)

/-- Empty words contribute a scalar and have no Choi resource. -/
def ChoiBits : ℕ → Type
  | 0 => Empty
  | k+1 => SignResource.Physical k

instance choiFinite (n : ℕ) : Fintype (ChoiBits n) := by cases n <;> unfold ChoiBits <;> infer_instance

def choiName (id : SiteId) : (n : ℕ) → ChoiBits n → Wire
  | 0, q => nomatch q
  | k+1, q => signName id k q

abbrev Choi := (v : Site ps) × ChoiBits (term ps v).length

def choiWire (q : Choi ps) := choiName (siteId ps q.1) _ q.2

private theorem choi_owner (id : SiteId) : ∀ n (q : ChoiBits n), owner (choiName id n q) = id
  | 0, q => nomatch q
  | _+1, q => sign_owner _ _ q

omit [DecidableEq A] in
theorem choiWire_injective : Function.Injective (choiWire ps) := by
  rintro ⟨v,x⟩ ⟨v',y⟩ eq
  have h : v = v' := siteId_injective ps ((choi_owner _ _ x).symm.trans
    ((congrArg owner eq).trans (choi_owner _ _ y)))
  subst v'
  apply congrArg (Sigma.mk v)
  have inj (n : ℕ) : Function.Injective (choiName (siteId ps v) n) := by
    cases n with
    | zero => intro x; exact nomatch x
    | succ k => exact signName_injective _ _
  exact inj _ eq

/-- The named register is a union so a preparation endpoint and a readout
in the generated bank denote the same qubit whenever their names coincide. -/
noncomputable def names : Finset Wire := by
  classical
  exact ((rewrite cut ps).flatten.flatten.toFinset ∪ Finset.univ.biUnion (fun a : Axis ps => (axisNames ps cut a).toFinset)) ∪
    (Finset.univ.image (blockName ps cut) ∪ Finset.univ.image (choiWire ps))

abbrev Named := ↥(names ps cut)

def active {p t w} (hp : p ∈ rewrite cut ps) (ht : t ∈ p) (hw : w ∈ t) : Named ps cut :=
  ⟨w,Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr
    (List.mem_flatten.mpr ⟨t,List.mem_flatten.mpr ⟨p,hp,ht⟩,hw⟩)))⟩

noncomputable def block : Blocks ps cut ↪ Named ps cut := by
  classical
  exact ⟨fun q => ⟨_,Finset.mem_union_right _ (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩))⟩,
    fun _ _ h => blockName_injective ps cut (congrArg Subtype.val h)⟩

noncomputable def choi : Choi ps ↪ Named ps cut := by
  classical
  exact ⟨fun q => ⟨_,Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩))⟩,
    fun _ _ h => choiWire_injective ps (congrArg Subtype.val h)⟩

noncomputable def axis (a : Axis ps) {w : Wire} (hw : w ∈ axisNames ps cut a) : Named ps cut := by
  classical
  exact ⟨w,Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,List.mem_toFinset.mpr hw⟩))⟩

/-- The block scratch is exactly the private register of its native graph,
coherent shear and Fourier slot preparation. -/
abbrev BlockWork (b : PairIndex ps) :=
  let f := innerCut ps cut b
  let ls := leftSites ps b
  let rs := rightSites ps b
  Fin (defaultEdges f ls rs).length ⊕
    Preparation.Scratch (blockSwitches f ls rs) (defaultEdges f ls rs) (Preparation.readouts f ls rs)

def SiteWork : ℕ → Type
  | 0 => Empty
  | k+1 => SignResource.SeedBit k ⊕ SignResource.Work k

noncomputable instance workFinite (n : ℕ) : Fintype (SiteWork n) := by
  cases n <;> unfold SiteWork <;> infer_instance

abbrev Private := ((b : PairIndex ps) × BlockWork ps cut b) ⊕ ((v : Site ps) × SiteWork (term ps v).length)
abbrev Fresh := Named ps cut ⊕ Private ps cut
abbrev overRegister (O : Type) := O ⊕ Fresh ps cut
abbrev Register := overRegister ps cut A

set_option synthInstance.maxSize 2048 in
noncomputable instance privateFinite : Fintype (Private ps cut) := by
  unfold Private BlockWork
  infer_instance

/-- Embed the disjoint union of all native block preparation registers. -/
noncomputable def blockRegisters :
    ((b : PairIndex ps) × (BlockBits ps cut b ⊕ BlockWork ps cut b)) ↪ Fresh ps cut where
  toFun z := match z with
    | ⟨b,.inl q⟩ => .inl (block ps cut ⟨b,q⟩)
    | ⟨b,.inr w⟩ => .inr (.inl ⟨b,w⟩)
  inj' := by
    rintro ⟨b,x|x⟩ ⟨c,y|y⟩ eq
    · obtain h := (block ps cut).injective (Sum.inl.inj eq)
      exact congrArg (fun q : Blocks ps cut => (⟨q.1,Sum.inl q.2⟩ :
        (b : PairIndex ps) × (BlockBits ps cut b ⊕ BlockWork ps cut b))) h
    · cases eq
    · cases eq
    · exact congrArg (fun q : (b : PairIndex ps) × BlockWork ps cut b => (⟨q.1,Sum.inr q.2⟩ :
        (b : PairIndex ps) × (BlockBits ps cut b ⊕ BlockWork ps cut b))) (Sum.inl.inj (Sum.inr.inj eq))

/-- All site preparations are mutually disjoint, also when two occurrences
have identical lists of data axes. -/
noncomputable def siteRegisters :
    ((v : Site ps) × (ChoiBits (term ps v).length ⊕ SiteWork (term ps v).length)) ↪ Fresh ps cut where
  toFun z := match z with
    | ⟨v,.inl q⟩ => .inl (choi ps cut ⟨v,q⟩)
    | ⟨v,.inr w⟩ => .inr (.inr ⟨v,w⟩)
  inj' := by
    rintro ⟨b,x|x⟩ ⟨c,y|y⟩ eq
    · obtain h := (choi ps cut).injective (Sum.inl.inj eq)
      exact congrArg (fun q : Choi ps => (⟨q.1,Sum.inl q.2⟩ :
        (v : Site ps) × (ChoiBits (term ps v).length ⊕ SiteWork (term ps v).length))) h
    · cases eq
    · cases eq
    · exact congrArg (fun q : (v : Site ps) × SiteWork (term ps v).length => (⟨q.1,Sum.inr q.2⟩ :
        (v : Site ps) × (ChoiBits (term ps v).length ⊕ SiteWork (term ps v).length))) (Sum.inr.inj (Sum.inr.inj eq))

/-- Interpret an actual native positive-arity preparation in its site register. -/
def signLayout (k : ℕ) : SignResource.Wires k ≃ ChoiBits (k+1) ⊕ SiteWork (k+1) where
  toFun
    | .inl (.inl s) => .inr (.inl s)
    | .inl (.inr q) => .inl q
    | .inr w => .inr (.inr w)
  invFun
    | .inl q => .inl (.inr q)
    | .inr (.inl s) => .inl (.inl s)
    | .inr (.inr w) => .inr w
  left_inv z := by rcases z with (s|q)|w <;> rfl
  right_inv z := by rcases z with q|(s|w) <;> rfl

/-- Selecting a record by its active bank occurrence and by its preparation
port gives exactly the same physical qubit when the emitted names agree. -/
theorem active_block {p t w} (hp : p ∈ rewrite cut ps) (ht : t ∈ p) (hw : w ∈ t)
    (q : Blocks ps cut) : active ps cut hp ht hw = block ps cut q ↔ w = blockName ps cut q :=
  Subtype.ext_iff

theorem active_choi {p t w} (hp : p ∈ rewrite cut ps) (ht : t ∈ p) (hw : w ∈ t)
    (q : Choi ps) : active ps cut hp ht hw = choi ps cut q ↔ w = choiWire ps q :=
  Subtype.ext_iff

theorem choi_block (q : Choi ps) (r : Blocks ps cut) :
    choi ps cut q = block ps cut r ↔ choiWire ps q = blockName ps cut r :=
  Subtype.ext_iff

/-- The retained old data location of an extraction axis. -/
def data (a : Axis ps) : Register ps cut := .inl (axisData ps a)

/-- Probe carrying the native Bell Z record. -/
noncomputable def probe (a : Axis ps) : Register ps cut :=
  .inr (.inl (axis ps cut a (w := .pauliZ (siteId ps a.1) a.2) (by simp [axisNames])))

/-- Distinct terminal qubits retain the ordered final Pauli controls. -/
noncomputable def terminal (a : Axis ps) : Register ps cut :=
  .inr (.inl (axis ps cut a (w := .terminal (siteId ps a.1) a.2) (by simp [axisNames])))

theorem terminal_injective : Function.Injective (terminal ps cut) := by
  rintro ⟨u,i⟩ ⟨v,j⟩ h
  have namesEq := congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj h))
  change Wire.terminal (siteId ps u) i.val = Wire.terminal (siteId ps v) j.val at namesEq
  have eq := siteId_injective ps (Wire.terminal.inj namesEq).1
  subst v
  exact congrArg (Sigma.mk u) (Fin.ext (Wire.terminal.inj namesEq).2)

def nextChain : ActiveChain := ⟨Wire,rewrite cut ps,nextCut⟩

/-- Every wire of the existing native middle compiler has its canonical place
in the complete physical register. -/
noncomputable def activeFresh : (nextChain ps cut).Register ↪ Fresh ps cut where
  toFun w := .inl ⟨w.val,by
    obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp w.property)
    obtain ⟨t,ht,hw⟩ := List.mem_flatten.mp h
    exact (active ps cut hp ht hw).property⟩
  inj' := by
    intro x y h
    have eq : (_ : Named ps cut) = _ := Sum.inl.inj h
    exact Subtype.ext (congrArg (fun q : Named ps cut => q.val) eq)

noncomputable def activeOver (O : Type) : (nextChain ps cut).Register ↪ overRegister ps cut O :=
  (activeFresh ps cut).trans Function.Embedding.inr

noncomputable abbrev activeRegister := activeOver ps cut A
abbrev SpectatorOver (O : Type) := {w : overRegister ps cut O // w ∉ Set.range (activeOver ps cut O)}
abbrev OverSpectator := SpectatorOver ps cut
abbrev Spectator := SpectatorOver ps cut A

noncomputable instance spectatorOverFinite (O : Type) [Fintype O] : Fintype (SpectatorOver ps cut O) := by
  classical
  unfold SpectatorOver
  infer_instance

/-- Retain a finite old register independently of the (possibly infinite)
alphabet used by the symbolic rewrite. -/
noncomputable def splitOver (O : Type) : (nextChain ps cut).Register ⊕ SpectatorOver ps cut O ≃ overRegister ps cut O := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective _ (activeOver ps cut O).injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range (activeOver ps cut O)))

noncomputable abbrev splitRegister := splitOver ps cut A

@[simp] theorem splitOver_apply_inl (O : Type) (w : (nextChain ps cut).Register) :
    splitOver ps cut O (.inl w) = activeOver ps cut O w := rfl

def oldSpectatorOver {O : Type} (w : O) : SpectatorOver ps cut O :=
  ⟨.inl w,by rintro ⟨q,eq⟩; cases eq⟩

def privateSpectatorOver (O : Type) (w : Private ps cut) : SpectatorOver ps cut O :=
  ⟨.inr (.inr w),by rintro ⟨q,eq⟩; simp [activeOver,activeFresh] at eq⟩

set_option synthInstance.maxSize 2048 in
/-- Count the allocated register. Identifications between readouts, catalysts
and active coordinates only improve this bound. -/
theorem fresh_width :
    Fintype.card (Fresh ps cut) ≤ (nextChain ps cut).wires.card +
      (∑ a : Axis ps, (axisNames ps cut a).length) +
      (∑ b : PairIndex ps, (Fintype.card (BlockBits ps cut b) + Fintype.card (BlockWork ps cut b))) +
      (∑ v : Site ps, (Fintype.card (ChoiBits (term ps v).length) + Fintype.card (SiteWork (term ps v).length))) := by
  classical
  have axes := (Finset.card_biUnion_le (s := (Finset.univ : Finset (Axis ps)))
    (t := fun a => (axisNames ps cut a).toFinset)).trans
    (Finset.sum_le_sum fun a _ => List.toFinset_card_le (axisNames ps cut a))
  have bs := (Finset.card_image_le (s := (Finset.univ : Finset (Blocks ps cut))) (f := blockName ps cut))
  have cs := (Finset.card_image_le (s := (Finset.univ : Finset (Choi ps))) (f := choiWire ps))
  rw [Finset.card_univ,Fintype.card_sigma] at bs cs
  have ac : (rewrite cut ps).flatten.flatten.toFinset = (nextChain ps cut).wires := by
    change (rewrite cut ps).flatten.flatten.toFinset = ((rewrite cut ps).flatMap List.flatten).toFinset
    apply congrArg List.toFinset
    induction rewrite cut ps with
    | nil => rfl
    | cons p qs ih =>
      change (p ++ qs.flatten).flatten = p.flatten ++ (qs.flatMap List.flatten)
      rw [List.flatten_append, show qs.flatten.flatten = qs.flatMap List.flatten by exact ih]

  have bounds : (names ps cut).card ≤ _ := (Finset.card_union_le ..).trans
    (Nat.add_le_add (Finset.card_union_le ..) (Finset.card_union_le ..))
  rw [show Fintype.card (Fresh ps cut) = (names ps cut).card +
    ((∑ b : PairIndex ps, Fintype.card (BlockWork ps cut b)) +
    ∑ v : Site ps, Fintype.card (SiteWork (term ps v).length)) by
      rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_sum,Fintype.card_sigma,Fintype.card_sigma]]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  simp only [ac] at bounds
  have nameBound := bounds.trans (Nat.add_le_add (Nat.add_le_add (le_refl _) axes) (Nat.add_le_add bs cs))
  apply (Nat.add_le_add_right nameBound _).trans
  apply le_of_eq
  ac_rfl

end DepthReduction.Pairing.RoundLayout

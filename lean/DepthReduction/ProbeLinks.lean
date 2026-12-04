module

public import DepthReduction.NativeProbeRoute
public import DepthReduction.FamilyPreparation
public import DepthReduction.BlockPreparation

/-! # Spatial preparation of the Bell links in a paper probe

Each hop consumes the outgoing half at its own station and passes the
other half to the next incoming station, or to the physical probe exit.
The two input bits occupy path zero; all other initial paths are zero.
-/

@[expose] public section
namespace DepthReduction.ProbeProgram.Links
open Circuit NativeBank Seed.Native Slots Pairing

/-- The address fields shared by all stations in a single predicate route. -/
structure Id where
  site : SiteId
  subset : List ℕ
  swap : ℕ
  predicate : ℕ
  deriving DecidableEq

abbrev Port (k : ℕ) := Bool × Fin (k+1)
abbrev Link (k : ℕ) := Fin k × Port k
abbrev Space (k : ℕ) := Port k ⊕ (Link k ⊕ Link k)

def inputName (r : Id) (k t : ℕ) (p : Port k) : Wire :=
  if t < k then .station r.site r.subset r.swap r.predicate t true p.1 p.2
  else .probeExit r.site r.subset r.swap r.predicate p.1 p.2

def name (r : Id) (k : ℕ) : Space k → Wire
  | .inl p => inputName r k 0 p
  | .inr (.inl (h,p)) => .station r.site r.subset r.swap r.predicate h false p.1 p.2
  | .inr (.inr (h,p)) => inputName r k (h.val+1) p

private def address (k : ℕ) : Wire → ℕ × Bool × Bool × ℕ
  | .station _ _ _ _ h side rail p => (h,side,rail,p)
  | .probeExit _ _ _ _ rail p => (k,true,rail,p)
  | _ => (0,false,false,0)

private theorem input_address (r : Id) {k t : ℕ} (hle : t ≤ k) (p : Port k) :
    address k (inputName r k t p) = (t,true,p.1,p.2.val) := by
  by_cases h : t < k
  · simp [inputName,h,address]
  · have h' : t=k := by omega
    simp [inputName,h',address]

private def code : Space k → ℕ × Bool × Bool × ℕ
  | .inl p => (0,true,p.1,p.2)
  | .inr (.inl (i,p)) => (i,false,p.1,p.2)
  | .inr (.inr (i,p)) => (i.val+1,true,p.1,p.2)

private theorem name_code (r : Id) (k : ℕ) (q : Space k) : address k (name r k q) = code q := by
  rcases q with p|⟨i,p⟩|⟨i,p⟩
  · exact input_address _ (Nat.zero_le _) _
  · rfl
  · exact input_address _ i.isLt _

theorem name_injective (r : Id) (k : ℕ) : Function.Injective (name r k) := by
  intro a b h
  have eq := congrArg (address k) h
  rw [name_code,name_code] at eq
  rcases a with ⟨a,p⟩|⟨i,a,p⟩|⟨i,a,p⟩ <;> rcases b with ⟨b,q⟩|⟨j,b,q⟩|⟨j,b,q⟩ <;>
    simp [code,Fin.ext_iff] at eq ⊢ <;> exact eq

abbrev Region (r : Id) (k : ℕ) := Set.range (name r k)
noncomputable def region (r : Id) (k : ℕ) := Equiv.ofInjective (name r k) (name_injective r k)

abbrev Count (k : ℕ) := Fintype.card (Link k)

noncomputable def ordering (k : ℕ) : Fin (Count k) ≃ Link k := (Fintype.equivFin _).symm
noncomputable def linkOrder (k : ℕ) := Equiv.sumCongr (ordering k) (ordering k)

/-- In the graph basis the halves form (I ⊗ H)|Φ⟩.  Its amplitudes
are symmetric under exchange of the two halves. -/
noncomputable def links (k : ℕ) : Program (Link k ⊕ Link k) :=
  (choiProgram [allH (Count k)]).map (Layer.rename (linkOrder k).toEmbedding)

theorem links_exact (k : ℕ) (x : Link k ⊕ Link k → Bool) :
    run (links k) (basis fun _ => false) x =
      scale^(2*Count k) * ∏ i : Link k, phase (x (.inl i) && x (.inr i)) := by
  let z : Fin (Count k) ⊕ Fin (Count k) → Bool := fun _ => false
  have vac : relabel (linkOrder k) (basis z) = basis (fun _ => false) := by
    funext w
    have hz : w ∘ linkOrder k = z ↔ w = fun _ => false := by
      constructor
      · intro h; funext q; simpa [z] using congrFun h ((linkOrder k).symm q)
      · rintro rfl; rfl
    simp [relabel,basis,hz]
  change run ((choiProgram [allH (Count k)]).map _) _ x = _
  rw [←vac,rename_run]
  change run (choiProgram _) (basis z) (x ∘ linkOrder k) = _
  rw [choi_amplitude,run_singleton,hadamard_basis]
  have idx := Equiv.prod_comp (ordering k) (fun i => phase (x (.inl i) && x (.inr i)))
  rw [two_mul,pow_add,mul_assoc]
  exact congrArg (scale^Count k * ·) (congrArg (scale^Count k * ·) idx)

noncomputable instance regionEq (r : Id) (k : ℕ) : DecidableEq (Region r k) := Classical.decEq _

noncomputable def prepare (r : Id) (k : ℕ) : Program (Region r k) :=
  (parallel ([] : Program (Port k)) (links k)).map (Layer.rename (region r k).toEmbedding)

def live (ab : Bool → Bool) (p : Port k) := if p.2 = 0 then ab p.1 else false

noncomputable def initial (r : Id) (k : ℕ) (ab : Bool → Bool) : Ket (Region r k) :=
  relabel (region r k) (tensor (basis (live ab)) (basis fun _ => false))

/-- The simultaneous three native layers prepare every physical link of both
rails, and keep the zero dummy inputs at the entrance. -/
theorem prepare_exact (r : Id) (k : ℕ) (ab : Bool → Bool) (v : Wire → Bool) :
    run (prepare r k) (initial r k ab) (v ∘ Subtype.val) =
      basis (live ab) (fun p => v (inputName r k 0 p)) *
        (scale^(2*Count k) * ∏ i : Link k,
          phase (v (name r k (.inr (.inl i))) && v (inputName r k (i.1.val+1) i.2))) := by
  rw [prepare,initial,rename_run,parallel_run,run_nil]
  change _ * run (links k) _ _ = _
  rw [links_exact]
  rfl

theorem costs (r : Id) (k : ℕ) :
    depth (prepare r k) = 3 ∧ Fintype.card (Space k) = 2*(k+1)*(2*k+1) := by
  constructor
  · rfl
  · simp [Space,Port,Link,Fintype.card_sum,Fintype.card_prod]; ring

open Preparation SiteCompiler

private theorem hasStation {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A))
    (s : OldSite A) (hs : s ∈ rs) (r : Route Wire) (hr : r ∈ routes (right cut ls s))
    (h : Fin r.program.length) (rail : Bool) (p : Fin (r.program.length+1)) :
    let hop := (r.program.get h).2
    (∃ q, paperName cut ls rs q = hop.incoming rail p) ∧
      (∃ q, paperName cut ls rs q = hop.outgoing rail p) := by
  let hop := (r.program.get h).2
  let edge := (hop.incoming rail p,hop.outgoing rail p)
  have matchEdge : edge ∈ hopEdges hop (r.program.length+1) false :=
    List.mem_flatMap.mpr ⟨rail,by cases rail <;> simp,
      List.mem_map.mpr ⟨p.val,List.mem_range.mpr p.isLt,rfl⟩⟩
  have defEdge : edge ∈ defaultEdges cut ls rs :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨s,hs,List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨r,hr,List.mem_append_left _ (List.mem_flatMap.mpr ⟨r.program.get h,r.program.get_mem h,matchEdge⟩)⟩)⟩)
  have named (w : Wire) (hw : w ∈ [edge.1,edge.2]) : ∃ q, paperName cut ls rs q = w := by
    let bit : PreparationGraph.Register (defaultEdges cut ls rs) :=
      ⟨w,List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨edge,defEdge,hw⟩)⟩
    exact ⟨Preparation.place _ _ _ bit,Preparation.name_place _ _ _ bit⟩
  exact ⟨named edge.1 (List.mem_cons_self ..),named edge.2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩

variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A))
  (s : OldSite A) (sub : List (Fin s.axes.length)) (sw : ℕ)
  (j : Fin ((right cut ls s).terms sub).length)

abbrev emitted := (right cut ls s).route sub sw j
def header : Id := ⟨s.id,sub.map Fin.val,sw,j.val⟩

/-- Every incoming half, outgoing half and accepting or dummy exit in this
preparation has a physical slot in the actual block register. -/
theorem located (hs : s ∈ rs) (hr : emitted cut ls s sub sw j ∈ routes (right cut ls s))
    (q : Space (emitted cut ls s sub sw j).program.length) :
    ∃ i, paperName cut ls rs i = name (header cut ls s sub sw j) _ q := by
  let r := emitted cut ls s sub sw j
  let id := header cut ls s sub sw j
  have station (h : Fin r.program.length) (p : Port r.program.length) :
      (∃ i, paperName cut ls rs i = Wire.station id.site id.subset id.swap id.predicate h true p.1 p.2) ∧
        (∃ i, paperName cut ls rs i = Wire.station id.site id.subset id.swap id.predicate h false p.1 p.2) := by
    have h' := hasStation cut ls rs s hs r hr h p.1 p.2
    dsimp only at h'
    have shape : (r.program.get h).2 = (right cut ls s).station sub sw j h.val := by
      change (((((right cut ls s).terms sub)[j]).zipIdx.map
        (fun (x : Wire × ℕ) => (x.1,(right cut ls s).station sub sw j x.2)))[h.val]).2 = _
      simp only [List.getElem_map,List.getElem_zipIdx,Nat.zero_add]
    rw [shape] at h'
    exact h'
  have atNode (t : ℕ) (p : Port r.program.length) : ∃ i, paperName cut ls rs i = inputName id _ t p := by
    by_cases h : t < r.program.length
    · simpa [inputName,h] using (station ⟨t,h⟩ p).1
    · rw [inputName,ite_eq_right h]; exact has_probe_exit cut ls rs s hs r hr p.1 p.2
  cases q with
  | inl p => exact atNode 0 p
  | inr q => cases q with
    | inl hp => exact (station hp.1 hp.2).2
    | inr hp => exact atNode (hp.1.val+1) hp.2

abbrev RouteArea := Region (header cut ls s sub sw j) (emitted cut ls s sub sw j).program.length

variable (hs : s ∈ rs) (hr : emitted cut ls s sub sw j ∈ routes (right cut ls s))

include hs hr in
theorem located_region (w : RouteArea cut ls s sub sw j) : ∃ i, paperName cut ls rs i = w.val := by
  obtain ⟨q,h⟩ := w.property
  exact h ▸ located cut ls rs s sub sw j hs hr q

noncomputable def location : RouteArea cut ls s sub sw j ↪ PaperRaw cut ls rs := by
  let lift := located_region cut ls rs s sub sw j hs hr
  exact ⟨fun w => (lift w).choose, fun a b eq => Subtype.ext <|
    ((lift a).choose_spec).symm.trans ((congrArg (paperName cut ls rs) eq).trans (lift b).choose_spec)⟩

theorem location_name (w : RouteArea cut ls s sub sw j) :
    paperName cut ls rs (location cut ls rs s sub sw j hs hr w) = w.val := by
  exact (located_region cut ls rs s sub sw j hs hr w).choose_spec

abbrev Other := {i : PaperRaw cut ls rs // i ∉ Set.range (location cut ls rs s sub sw j hs hr)}

noncomputable def layout : RouteArea cut ls s sub sw j ⊕ Other cut ls rs s sub sw j hs hr ≃ PaperRaw cut ls rs :=
  let e := location cut ls rs s sub sw j hs hr
  (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range e))

noncomputable def onBlock : Program (PaperRaw cut ls rs) := by
  classical
  exact (parallel (prepare (header cut ls s sub sw j) (emitted cut ls s sub sw j).program.length)
    ([] : Program (Other cut ls rs s sub sw j hs hr))).map
      (Layer.rename (layout cut ls rs s sub sw j hs hr).toEmbedding)

/-- The preparation acts on the actual block register and factors from its
complement, including spectator registers in superposition. -/
theorem block_amplitude (ab : Bool → Bool) (φ : Ket (Other cut ls rs s sub sw j hs hr)) (v : Wire → Bool) :
    let k := (emitted cut ls s sub sw j).program.length
    let addr := header cut ls s sub sw j
    let e := layout cut ls rs s sub sw j hs hr
    run (onBlock cut ls rs s sub sw j hs hr) (relabel e (tensor (initial addr k ab) φ)) (v ∘ paperName cut ls rs) =
      (basis (live ab) (fun p => v (inputName addr k 0 p)) *
        (scale^(2*Count k) * ∏ i : Link k,
          phase (v (name addr k (.inr (.inl i))) && v (inputName addr k (i.1.val+1) i.2)))) *
        φ (fun q => v (paperName cut ls rs q.val)) := by
  intro k addr e
  rw [onBlock,rename_run,parallel_run,run_nil]
  change run (prepare addr k) (initial addr k ab) (fun i => v (paperName cut ls rs (location cut ls rs s sub sw j hs hr i))) * _ = _
  simp only [location_name]
  exact congrArg (· * _) (prepare_exact addr k ab v)

end DepthReduction.ProbeProgram.Links

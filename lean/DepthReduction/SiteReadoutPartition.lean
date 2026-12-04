module

public import DepthReduction.AdaptiveSelectors

/-! # Separating a physical block into its actual site registers

The copy and routing stages of one sign site can entangle its local readout
wires. Once all selectors are fixed, each adaptive graph edge stays within
one site. The cut path sum therefore acts as a tensor product of site rows.
-/

@[expose] public section
namespace DepthReduction.Pairing.Preparation.SiteReadout
open Bank Circuit Junction SiteCompiler Slots Adaptive SlotSupport
variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A))

abbrev Index (ls rs : List (OldSite A)) := Fin ls.length ⊕ Fin rs.length
def site : Index ls rs → OldSite A := Sum.elim ls.get rs.get

omit [DecidableEq A] in
private theorem getId (ss : List (OldSite A)) (nd : (ss.map OldSite.id).Nodup) :
    Function.Injective (fun i => (ss.get i).id) := by
  intro i j h
  let a : Fin (ss.map OldSite.id).length := ⟨i,by simp⟩
  let b : Fin (ss.map OldSite.id).length := ⟨j,by simp⟩
  have e : (ss.map OldSite.id).get a = (ss.map OldSite.id).get b := by simpa [a,b] using h
  exact Fin.ext (congrArg (fun a : Fin (ss.map OldSite.id).length => a.val) (nd.get_inj_iff.mp e))

omit [DecidableEq A] in
theorem site_unique (uniq : ((ls++rs).map OldSite.id).Nodup) :
    Function.Injective (fun i => (site ls rs i).id) := by
  rw [List.map_append,List.nodup_append'] at uniq
  have apart (i : Fin ls.length) (j : Fin rs.length) : (ls.get i).id ≠ (rs.get j).id :=
    List.disjoint_iff_ne.mp uniq.2.2 _ (List.mem_map.mpr ⟨_,ls.get_mem i,rfl⟩) _ (List.mem_map.mpr ⟨_,rs.get_mem j,rfl⟩)
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (getId ls uniq.1 h)
  · exact (apart i j h).elim
  · exact (apart j i h.symm).elim
  · exact congrArg Sum.inr (getId rs uniq.2.1 h)

abbrev Fiber (i : Index ls rs) := {q : PaperRaw cut ls rs // owner (paperName cut ls rs q) = (site ls rs i).id}

/-- The site partition covers every allocated raw address, including dummy
paths and axes that never control a switch. -/
noncomputable def layout (uniq : ((ls++rs).map OldSite.id).Nodup) : ((i : Index ls rs) × Fiber cut ls rs i) ≃ PaperRaw cut ls rs :=
  Equiv.ofBijective (fun p => p.2.val) ⟨by
    rintro ⟨i,q⟩ ⟨j,z⟩ h
    obtain rfl := site_unique ls rs uniq (q.property.symm.trans ((congrArg (fun u => owner (paperName cut ls rs u)) h).trans z.property))
    exact congrArg (Sigma.mk i) (Subtype.ext h), by
    intro q
    obtain ⟨s,hs,h⟩ := name_owner cut ls rs (.inl q)
    rcases List.mem_append.mp hs with l|r
    · obtain ⟨i,rfl⟩ := List.get_of_mem l; exact ⟨⟨.inl i,⟨q,h⟩⟩,rfl⟩
    · obtain ⟨i,rfl⟩ := List.get_of_mem r; exact ⟨⟨.inr i,⟨q,h⟩⟩,rfl⟩⟩

noncomputable def rawWord (i : Index ls rs) (f : Fiber cut ls rs i → Bool) :=
  physicalWord cut ls rs (fun q => if h : owner (paperName cut ls rs q) = (site ls rs i).id then f ⟨q,h⟩ else false)

private theorem rawWord_agree (i : Index ls rs) (z : PaperRaw cut ls rs → Bool) (w : Wire)
    (h : owner w = (site ls rs i).id) :
    rawWord cut ls rs i (fun q => z q.val) w = physicalWord cut ls rs z w := by
  classical
  by_cases ex : ∃ q, paperName cut ls rs q = w
  · have inSite := (congrArg owner ex.choose_spec).trans h
    simp [rawWord,physicalWord,ex,inSite]
  · simp [rawWord,physicalWord,ex]

def rightEdges (s : OldSite A) (read : Wire → Bool) :=
  let r := right cut ls s
  bellEdges s.axes.length r.bell ++ (routes r).flatMap (fun path => routeEdges path read)

def siteEdges (v out : Wire → Bool) : Index ls rs → PreparationGraph.Edges Wire :=
  Sum.elim (fun i => bells (ls.get i) (fun sub => parity (sub.map fun (j : Fin (ls.get i).axes.length) => out (.write (ls.get i).id j none))))
    (fun i => rightEdges cut ls (rs.get i) (record v out))

private theorem owned (v out : Wire → Bool) (i : Index ls rs) (e : Wire × Wire) (he : e ∈ siteEdges cut ls rs v out i) :
    owner e.1 = (site ls rs i).id ∧ owner e.2 = (site ls rs i).id := by
  cases i with
  | inl i =>
    obtain ⟨sub,_,h⟩ := List.mem_flatMap.mp he
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
    exact ⟨rfl,rfl⟩
  | inr i =>
    rcases List.mem_append.mp he with bell|path
    · obtain ⟨sub,_,h⟩ := List.mem_flatMap.mp bell
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
      exact ⟨rfl,rfl⟩
    obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp path
    obtain ⟨sub,_,hsub⟩ := List.mem_flatMap.mp hr
    obtain ⟨ij,_,hh⟩ := List.mem_flatMap.mp hsub
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hh
    rcases List.mem_append.mp h with h|ex
    · obtain ⟨⟨w,k⟩,hh,h⟩ := List.mem_flatMap.mp h
      obtain ⟨⟨a,k⟩,_,eq⟩ := List.mem_map.mp hh; cases eq
      obtain ⟨b,_,h⟩ := List.mem_flatMap.mp h
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      exact ⟨rfl,rfl⟩
    · obtain rfl := List.mem_singleton.mp ex; exact ⟨rfl,rfl⟩

private theorem concatPhase (l : List ι) (f : ι → PreparationGraph.Edges Wire) (w : Wire → Bool) :
    phase (PreparationGraph.bit (l.flatMap f) w) = ∏ i : Fin l.length, phase (PreparationGraph.bit (f (l.get i)) w) := by
  rw [←List.prod_ofFn]
  have hm : List.ofFn (fun i : Fin l.length => phase (PreparationGraph.bit (f (l.get i)) w)) =
      l.map (fun p => phase (PreparationGraph.bit (f p) w)) := by
    change List.ofFn ((fun a => phase (PreparationGraph.bit (f a) w)) ∘ l.get) = _
    rw [←List.map_ofFn,List.ofFn_get]
  rw [hm]
  clear hm
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,PreparationGraph.bit_append,List.map_cons,List.prod_cons,←ih]
    cases PreparationGraph.bit (f x) w <;> cases PreparationGraph.bit (xs.flatMap f) w <;> norm_num [phase]

private theorem phase_split (v out : Wire → Bool) (z : PaperRaw cut ls rs → Bool) :
    phase (PreparationGraph.bit (recordedEdges cut ls rs v out) (physicalWord cut ls rs z)) =
      ∏ i : Index ls rs, phase (PreparationGraph.bit (siteEdges cut ls rs v out i)
        (rawWord cut ls rs i (fun q => z q.val))) := by
  let w := physicalWord cut ls rs z
  have fs (i : Index ls rs) : PreparationGraph.bit (siteEdges cut ls rs v out i)
      (rawWord cut ls rs i (fun q => z q.val)) = PreparationGraph.bit (siteEdges cut ls rs v out i) w := by
    unfold PreparationGraph.bit
    apply congrArg parity
    apply List.map_congr_left; intro e he
    obtain ⟨h,t⟩ := owned cut ls rs v out i e he
    rw [rawWord_agree cut ls rs i z _ h,rawWord_agree cut ls rs i z _ t]
  simp only [fs,Fintype.prod_sum_type]
  rw [recordedEdges,edges,PreparationGraph.bit_append]
  have ph (a b : Bool) : phase (xor a b) = phase a * phase b := by cases a <;> cases b <;> norm_num [phase]
  rw [ph,concatPhase,concatPhase]
  rfl

private theorem coeff_split (uniq : ((ls++rs).map OldSite.id).Nodup) (z r : PaperRaw cut ls rs → Bool) :
    coefficient z r = ∏ i : Index ls rs, coefficient (fun q : Fiber cut ls rs i => z q.val) (fun q => r q.val) := by
  classical
  let e := layout cut ls rs uniq
  rw [coefficient,←e.prod_comp (fun q => scale * phase (z q && r q)),Fintype.prod_sigma]
  rfl

noncomputable def row (v out : Wire → Bool) (i : Index ls rs) (z : Fiber cut ls rs i → Bool) :=
  phase (PreparationGraph.bit (siteEdges cut ls rs v out i) (rawWord cut ls rs i z)) *
    coefficient z (fun q => out (paperName cut ls rs q.val))

/-- Every matrix element of the generated adaptive row factors by site;
the resource state can be entangled across the site registers. -/
theorem kernel (v out : Wire → Bool) (uniq : ((ls++rs).map OldSite.id).Nodup) (z : PaperRaw cut ls rs → Bool) :
    phase (PreparationGraph.bit (recordedEdges cut ls rs v out) (physicalWord cut ls rs z)) *
        coefficient z (out ∘ paperName cut ls rs) =
      ∏ i : Index ls rs, row cut ls rs v out i (fun q => z q.val) := by
  rw [phase_split,coeff_split cut ls rs uniq,←Finset.prod_mul_distrib]
  rfl

noncomputable def words (uniq : ((ls++rs).map OldSite.id).Nodup) :
    (PaperRaw cut ls rs → Bool) ≃ ((i : Index ls rs) → Fiber cut ls rs i → Bool) :=
  ((layout cut ls rs uniq).symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.piCurry (fun (i : Index ls rs) (_ : Fiber cut ls rs i) => Bool))

@[simp] theorem words_apply (uniq : ((ls++rs).map OldSite.id).Nodup) (z : PaperRaw cut ls rs → Bool) (i : Index ls rs)
    (q : Fiber cut ls rs i) : words cut ls rs uniq z i q = z q.val := rfl

/-- On a product of sign-site resources the full readout sum is the product
of their actual spatial site amplitudes. -/
theorem product_sum (v out : Wire → Bool) (uniq : ((ls++rs).map OldSite.id).Nodup)
    (f : (i : Index ls rs) → Ket (Fiber cut ls rs i)) :
    (∑ z : PaperRaw cut ls rs → Bool,
      phase (PreparationGraph.bit (recordedEdges cut ls rs v out) (physicalWord cut ls rs z)) *
        (∏ i, f i (fun q => z q.val)) * coefficient z (out ∘ paperName cut ls rs)) =
      ∏ i : Index ls rs, ∑ z : Fiber cut ls rs i → Bool, row cut ls rs v out i z * f i z := by
  classical
  rw [Fintype.prod_sum]
  rw [←(words cut ls rs uniq).sum_comp]
  apply Finset.sum_congr rfl; intro z _
  simp only [Finset.prod_mul_distrib]
  rw [mul_right_comm, kernel cut ls rs v out uniq]
  rfl


set_option synthInstance.maxSize 2048 in
theorem native_sites (outer : A → Bool) (j : ℕ) (same : ∀ s ∈ ls++rs, s.id.bank/2 = j)
    (prev : Block A) (old : PrevAt j prev) (I : Interface cut ls rs d a)
    (unique : ((ls++rs).map OldSite.id).Nodup) (v out : Wire → Bool)
    (writes : out ∘ Subtype.val = Junction.Fourier.labels (Function.Embedding.subtype
      (· ∈ Fourier.targetNames (makeBlock outer cut ls rs prev.outgoing).rows)) (makeBlock outer cut ls rs prev.outgoing).rows v)
    (f : (i : Index ls rs) → Ket (Fiber cut ls rs i)) :
    let obs := out ∘ names cut ls rs
    let ψ := fun z : PaperRaw cut ls rs → Bool => ∏ i, f i (fun q => z q.val)
    run (parallel [SignedCube.uniformLayer] []) (fun z =>
      phase (Junction.Fourier.graph (makeBlock outer cut ls rs prev.outgoing).rows (sample cut ls rs v (z ∘ Sum.inl))) *
        run (slottedPaper cut ls rs) (cleanInput (cleanInput ψ)) z) (Sum.elim obs (fun _ => false)) =
      if agrees (fun p : Port cut ls rs => p.1) obs then
        ∏ i : Index ls rs, ∑ z : Fiber cut ls rs i → Bool, row cut ls rs v out i z * f i z
      else 0 := by
  dsimp only
  rw [recorded_contraction outer cut ls rs j same prev old I unique v out writes,product_sum cut ls rs v out unique]

end DepthReduction.Pairing.Preparation.SiteReadout

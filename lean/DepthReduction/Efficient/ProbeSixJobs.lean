module

public import DepthReduction.Efficient.ProbeSixBranch
public import DepthReduction.ProbeFamily

/-! # Physical addresses for all six-qubit detector occurrences -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix
open Circuit Pairing SiteCompiler ProbeProgram.Links

/-- Each rail has an endpoint, an intermediate qubit and a central qubit. -/
def portIndex : Ports ≃ Bool × Fin 3 where
  toFun := ![(false,0),(true,0),(false,1),(true,1),(false,2),(true,2)]
  invFun x := ⟨2*x.2.val+x.1.toNat, by have := x.2.isLt; cases x.1 <;> simp <;> omega⟩
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by rintro ⟨b,i⟩; cases b <;> fin_cases i <;> rfl

def address (id : ProbeProgram.Links.Id) (r : Bool × Fin 3) : Wire :=
  .probeExit id.site id.subset id.swap id.predicate r.1 r.2

theorem address_injective : Function.Injective (fun r : ProbeProgram.Links.Id × (Bool × Fin 3) => address r.1 r.2) := by
  rintro ⟨⟨s,m,j,p⟩,b,i⟩ ⟨⟨t,n,k,q⟩,c,h⟩ eq
  simp only [address,Wire.probeExit.injEq] at eq
  rcases eq with ⟨rfl,rfl,rfl,rfl,rfl,last⟩
  cases Fin.ext last
  rfl

variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A))

/-- Pairing readouts use these names for their original detector occurrences. -/
def jobAddress (j : Jobs cut ls rs) (i : Ports) : Wire :=
  address (jobKey cut ls rs j) (portIndex i)

theorem jobs_injective (unique : (rs.map OldSite.id).Nodup) :
    Function.Injective (fun x : Jobs cut ls rs × Ports => jobAddress cut ls rs x.1 x.2) := by
  intro a b h
  have eq :
      (jobKey cut ls rs a.1, portIndex a.2) = (jobKey cut ls rs b.1, portIndex b.2) :=
    address_injective h
  exact Prod.ext (key_injective cut ls rs unique (congrArg Prod.fst eq))
    (portIndex.injective (congrArg Prod.snd eq))

def jobSelectors (j : Jobs cut ls rs) : List Wire :=
  ((right cut ls (rs.get j.1)).terms j.2.1.val).get j.2.2.2

theorem job_selectors_degree (j : Jobs cut ls rs) : (jobSelectors cut ls rs j).length ≤ 3 := by
  let R := right cut ls (rs.get j.1)
  have mem : jobSelectors cut ls rs j ∈ R.terms j.2.1.val := List.get_mem ..
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp mem
  exact R.cubic i _ hi

def jobProbe (j : Jobs cut ls rs) : Efficient.Probe Wire :=
  let id := jobKey cut ls rs j
  Efficient.path id.site id.subset id.swap id.predicate

/-- The local column for a detector occurrence, read with the same wire names
as the symbolic optimized pairing construction. -/
def jobWord (j : Jobs cut ls rs) (v : Wire → Bool) : Ports → Bool :=
  v ∘ jobAddress cut ls rs j

theorem job_address_port (j : Jobs cut ls rs) (b : Bool) (q : Fin 3) :
    jobAddress cut ls rs j (portIndex.symm (b,q)) =
      .probeExit (jobKey cut ls rs j).site (jobKey cut ls rs j).subset
        (jobKey cut ls rs j).swap (jobKey cut ls rs j).predicate b q := by
  simp [jobAddress,address]

/-- Read a selector through its private copy. Missing selectors act as one. -/
theorem selector_copy (t : List Wire) (v : Wire → Bool) (i : ℕ) :
    ((((List.finRange t.length)[i]?).map (v ∘ t.get)).getD true) =
      ((t[i]?).map v).getD true := by
  rw [← List.getElem?_map, ← List.map_map, List.map_get_finRange, List.getElem?_map]

theorem selector_product (t : List Wire) (v : Wire → Bool) (h : t.length ≤ 3) :
    (((t[0]?.map v).getD true && (t[1]?.map v).getD true) && (t[2]?.map v).getD true) =
      t.all v := by
  rcases t with _ | ⟨a,_ | ⟨b,_ | ⟨c,ts⟩⟩⟩
  · rfl
  · simp
  · simp
  · cases ts with
    | nil => simp [Bool.and_assoc]
    | cons z ts =>
      simp only [List.length_cons] at h
      omega

/-- On a generated detector occurrence, the physical swap is controlled by
the selected monomial and its errors are the emitted correction rows. -/
theorem job_native_swap (j : Jobs cut ls rs) (v : Wire → Bool) (ψ : SwapReadout.PairKet) :
    let t := jobSelectors cut ls rs j
    let y := jobWord cut ls rs j v
    let probe := jobProbe cut ls rs j
    let h₃ := (t[2]?.map v).getD true
    SwapReadout.decode (fun a b =>
      run (runReadout (List.finRange t.length)) (cleanInput (readoutInput (fun _ => 1) a b))
        (Sum.elim (Sum.elim (v ∘ t.get) y) fun _ => false) * SwapReadout.encode ψ a b) =
      fun i l => (Slots.phase (Efficient.Probe.scalar h₃ (y 2) (y 3) (y 4) (y 5)) / 8) *
        SwapReadout.action (t.all v) (Bank.eval (probe.correction t false) v)
          (Bank.eval (probe.correction t true) v) ψ i l := by
  dsimp only
  rw [swap_action]
  simp only [selector_copy]
  rw [selector_product _ _ (job_selectors_degree cut ls rs j),
    Efficient.Probe.correction_eval, Efficient.Probe.correction_eval]
  rfl

end DepthReduction.Efficient.ProbeSix

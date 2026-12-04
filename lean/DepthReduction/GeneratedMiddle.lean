module

public import DepthReduction.TerminalChain

/-! # The native middle circuit of the depth reduction

Wire constructors have infinitely many possible addresses. Restricting to
the names that occur in this output yields a finite physical register. The
cut is evaluated on the original wire names.
-/

@[expose] public section

namespace DepthReduction
open Bank Circuit TerminalChain

structure ActiveChain where
  Name : Type
  [eqName : DecidableEq Name]
  banks : List (Poly Name)
  cut : ℕ → Name → Bool

attribute [instance] ActiveChain.eqName

namespace ActiveChain

def generated (source : Circuit.Program (Fin n)) : ActiveChain :=
  match Seed.fromCircuit source with
  | .inl ps => ⟨Seed.Wire n,ps,Seed.cut⟩
  | .inr ps => ⟨Pairing.Wire,ps,Pairing.nextCut⟩

def Bounded (c : ActiveChain) := c.banks.length ≤ 4 ∧ ∀ p ∈ c.banks, degreeLE p 12

theorem generated_bounds (source : Circuit.Program (Fin n)) : (generated source).Bounded := by
  have h := Seed.fromCircuit_bounds source
  unfold generated
  split <;> rename_i ps eq <;> rw [eq] at h
  · exact ⟨h.1,fun p hp => degree_mono (h.2 p hp) (by decide)⟩
  · exact h

variable (c : ActiveChain)

def sites := (c.banks.map List.length).sum
def wires := (c.banks.flatMap List.flatten).toFinset
abbrev Register := ↥c.wires

theorem mem_wires {p : Poly c.Name} (hp : p ∈ c.banks) {t : List c.Name}
    (ht : t ∈ p) {a : c.Name} (ha : a ∈ t) : a ∈ c.wires :=
  List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨p,hp,List.mem_flatten.mpr ⟨t,ht,ha⟩⟩)

def restrictBank (p : {p // p ∈ c.banks}) : Poly c.Register :=
  p.val.attach.map fun t => t.val.attach.map fun a => ⟨a.val,c.mem_wires p.property t.property a.property⟩

theorem restrict_length (p : {p // p ∈ c.banks}) : (c.restrictBank p).length = p.val.length := by
  simp [restrictBank]

theorem restrict_degree (p : {p // p ∈ c.banks}) (d : ℕ) (h : degreeLE p.val d) :
    degreeLE (c.restrictBank p) d := by
  intro t ht
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp ht
  simpa using h s.val s.property

theorem restrict_eval (p : {p // p ∈ c.banks}) (x : c.Name → Bool) :
    eval (c.restrictBank p) (x ∘ Subtype.val) = eval p.val x := by
  have erases : (c.restrictBank p).map (List.map Subtype.val) = p.val := by
    simp only [restrictBank,List.map_map,Function.comp_def,List.attach_map_subtype_val]
  have ev {A B : Type} (f : A → B) (q : Poly A) (y : B → Bool) :
      eval q (y ∘ f) = eval (q.map (List.map f)) y := by
    induction q with
    | nil => rfl
    | cons t q ih =>
      change xor _ (eval q _) = xor _ (eval (q.map (List.map f)) y)
      rw [ih]; simp [List.all_map]
  exact (ev Subtype.val (c.restrictBank p) x).trans (congrArg (fun q => eval q x) erases)

noncomputable def steps : List (Step c.Register) :=
  c.banks.attach.zipIdx.map fun (p,i) =>
    ⟨c.restrictBank p,boundary (fun a => c.cut (i+1) a.val)⟩

theorem steps_length : c.steps.length = c.banks.length := by simp [steps]

theorem steps_hadamard : ∀ s ∈ c.steps, s.HadamardOnly := by
  intro s hs g hg
  obtain ⟨⟨p,i⟩,_,rfl⟩ := List.mem_map.mp hs
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hg
  exact ⟨w,rfl⟩

theorem steps_by_arity (d : ℕ) (h : ∀ p ∈ c.banks, degreeLE p d) : ∀ s ∈ c.steps, degreeLE s.bank d := by
  intro s hs
  obtain ⟨⟨p,i⟩,_,rfl⟩ := List.mem_map.mp hs
  exact c.restrict_degree p d (h _ p.property)

theorem steps_degree (h : c.Bounded) : ∀ s ∈ c.steps, degreeLE s.bank 12 := c.steps_by_arity 12 h.2

theorem steps_sites : (c.steps.map (fun s => s.bank.length)).sum = c.sites := by
  simp only [steps,List.map_map,Function.comp_def,restrict_length,sites]
  have h := congrArg (List.map fun p : {p // p ∈ c.banks} => p.val.length)
    (List.zipIdx_map_fst 0 c.banks.attach)
  exact congrArg List.sum (by simpa only [List.map_map,Function.comp_def,List.attach_map_val] using h)

private theorem occurrences_bound {A : Type*} (ps : List (Poly A)) (d : ℕ)
    (h : ∀ p ∈ ps, degreeLE p d) :
    (ps.flatMap List.flatten).length ≤ d*(ps.map List.length).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have sub (q : Poly A) (hq : degreeLE q d) : q.flatten.length ≤ d*q.length := by
      induction q with
      | nil => simp
      | cons t q ih =>
        have ht := hq t (by simp)
        have hr := ih (fun u hu => hq u (List.mem_cons_of_mem _ hu))
        simp only [List.flatten_cons,List.length_append,List.length_cons,Nat.mul_succ]
        omega
    have hp := sub p (h p (by simp))
    have tail := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add hp tail

theorem register_by_arity (d : ℕ) (h : ∀ p ∈ c.banks, degreeLE p d) : Fintype.card c.Register ≤ d*c.sites :=
  (Fintype.card_coe _).le.trans ((List.toFinset_card_le _).trans (occurrences_bound c.banks d h))

theorem register_width (h : c.Bounded) : Fintype.card c.Register ≤ 12*c.sites := c.register_by_arity 12 h.2

theorem bounded_middle (h : c.Bounded) :
    Clean (compile c.steps) (execute c.steps) ∧ depth (compile c.steps) ≤ 4*bankDepthBound ∧
      Fintype.card (c.Register ⊕ Aux c.steps) ≤ 37*c.sites := by
  have deg := c.steps_degree h
  have dep := depth_bound c.steps deg
  have width := width_bound c.steps deg
  rw [c.steps_length] at dep
  rw [c.steps_sites] at width
  refine ⟨⟨1,norm_one,fun ψ => by rw [one_smul,exact_action]⟩,?_,?_⟩
  · exact dep.trans (Nat.mul_le_mul_right bankDepthBound h.1)
  · rw [Fintype.card_sum]
    have := c.register_width h
    change Fintype.card c.Register + Fintype.card (Aux c.steps) ≤ 37*c.sites
    omega

/-- Exact native circuit for the emitted middle operator. The size parameter
counts actual generated monomials over all banks, including the terminal write. -/
theorem generated_middle (source : Circuit.Program (Fin n)) :
    let c := generated source
    let ss := c.steps
    Clean (compile ss) (execute ss) ∧ depth (compile ss) ≤ 4*bankDepthBound ∧
      Fintype.card (c.Register ⊕ Aux ss) ≤ 37*c.sites :=
  (generated source).bounded_middle (generated_bounds source)

end ActiveChain
end DepthReduction

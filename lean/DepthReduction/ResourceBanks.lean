module

public import DepthReduction.SignResource
public import DepthReduction.RewritePost

/-! # Tensor of native sign resources for an emitted bank chain

One fresh circuit is prepared for each nonconstant monomial occurrence in
the old banks. The circuits run concurrently; the list retains repetitions.
-/

@[expose] public section

namespace DepthReduction.Catalyst.SignResource
open Circuit NativeBank

def positiveArities (ps : List (Bank.Poly α)) :=
  ps.flatMap fun p => p.filterMap fun t => match t with | [] => none | _::u => some u.length

abbrev Chip : List ℕ → Type
  | [] => Empty
  | k::ks => Wires k ⊕ Chip ks

noncomputable instance chipEq : (ks : List ℕ) → DecidableEq (Chip ks)
  | [] => inferInstanceAs (DecidableEq Empty)
  | k::ks => letI := chipEq ks; inferInstanceAs (DecidableEq (Wires k ⊕ Chip ks))

noncomputable instance chipFin : (ks : List ℕ) → Fintype (Chip ks)
  | [] => inferInstanceAs (Fintype Empty)
  | k::ks => letI := chipFin ks; inferInstanceAs (Fintype (Wires k ⊕ Chip ks))

noncomputable def programs : (ks : List ℕ) → Program (Chip ks)
  | [] => []
  | k::ks => parallel (prepare k) (programs ks)

noncomputable def prepared : (ks : List ℕ) → Ket (Chip ks)
  | [] => basis (fun _ => false)
  | k::ks => tensor (cleanInput (tensor (basis fun _ : SeedBit k => false) (state k))) (prepared ks)

private theorem vacuum_clean {A B : Type} [Fintype B] :
    basis (fun _ : A ⊕ B => false) = cleanInput (A := B) (basis fun _ : A => false) := by
  rw [clean_tensor,← tensor_basis]
  congr 1
  funext i; cases i <;> rfl

theorem programs_exact (ks : List ℕ) :
    run (programs ks) (basis (fun _ => false)) = prepared ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have vac : basis (fun _ : Wires k ⊕ Chip ks => false) =
        tensor (basis fun _ => false) (basis fun _ => false) := by
      rw [← tensor_basis]; congr 1; funext i; cases i <;> rfl
    change run (parallel _ _) (basis (fun _ : Wires k ⊕ Chip ks => false)) = _
    rw [vac,parallel_run,ih]
    rw [vacuum_clean (A := SeedBit k ⊕ Physical k) (B := Work k),vacuum_clean (A := SeedBit k) (B := Physical k),prepare_exact]
    rfl

noncomputable def depthBudget (d : ℕ) := (Finset.range d).sup fun k => depth (prepare k)
noncomputable def wireBudget (d : ℕ) := (Finset.range d).sup fun k => Fintype.card (Wires k)

noncomputable def undoBudget (d : ℕ) := (Finset.range d).sup fun k => depth (unprepare k)

theorem undoBudget_small : undoBudget 12 ≤ siteDepthLimit :=
  Finset.sup_le fun k hk => unprepare_small k (Finset.mem_range.mp hk)

/-- The explicit preparation depth of all sign resources at arity at most twelve. -/
theorem depthBudget_small : depthBudget 12 ≤ siteDepthLimit :=
  Finset.sup_le fun k hk => depth_small k (Finset.mem_range.mp hk)

private theorem list_cost (d : ℕ) (ks : List ℕ) (arity : ∀ k ∈ ks, k < d) :
    depth (programs ks) ≤ depthBudget d ∧ Fintype.card (Chip ks) ≤ ks.length*wireBudget d := by
  induction ks with
  | nil => simp [programs,depth,Chip]
  | cons k ks ih =>
    obtain ⟨dep,wid⟩ := ih (fun a ha => arity a (by simp [ha]))
    have hk := Finset.mem_range.mpr (arity k (List.mem_cons_self ..))
    change depth (parallel _ _) ≤ _ ∧ Fintype.card (Wires k ⊕ Chip ks) ≤ _
    rw [parallel_depth,max_le_iff,Fintype.card_sum,List.length_cons,Nat.succ_mul,Nat.add_comm (ks.length*_)]
    exact ⟨⟨Finset.le_sup (f := fun k => depth (prepare k)) hk,dep⟩,Nat.add_le_add (Finset.le_sup (f := fun k => Fintype.card (Wires k)) hk) wid⟩

/-- This includes the binary seed, both Choi halves, the physical one-hot
wires and all reversible lookup scratch, before any block shears or slots. -/
theorem bank_resources (d : ℕ) (ps : List (Bank.Poly α)) (arity : ∀ p ∈ ps, Bank.degreeLE p d) :
    let ks := positiveArities ps
    run (programs ks) (basis (fun _ => false)) = prepared ks ∧ depth (programs ks) ≤ depthBudget d ∧
      Fintype.card (Chip ks) ≤ (ps.map List.length).sum * wireBudget d := by
  refine ⟨programs_exact _,?_⟩
  have countAux (qs : List (Bank.Poly α)) : (positiveArities qs).length ≤ (qs.map List.length).sum := by
    induction qs with
    | nil => exact le_rfl
    | cons p qs ih =>
      simp only [positiveArities,List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
      exact Nat.add_le_add (List.length_filterMap_le ..) ih
  have h : ∀ k ∈ positiveArities ps, k < d := by
    intro k hk
    obtain ⟨p,hp,ht⟩ := List.mem_flatMap.mp hk
    obtain ⟨t,ht,e⟩ := List.mem_filterMap.mp ht
    have hd := arity p hp t ht
    cases t with
    | nil => cases e
    | cons i t => change some t.length = some k at e; simp only [Option.some.injEq] at e; simpa [← e] using hd
  obtain ⟨dep,wid⟩ := list_cost d _ h
  exact ⟨dep,wid.trans (Nat.mul_le_mul_right _ (countAux ps))⟩

end DepthReduction.Catalyst.SignResource

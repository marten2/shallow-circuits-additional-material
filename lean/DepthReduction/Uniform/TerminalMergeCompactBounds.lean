module

public import DepthReduction.Uniform.TerminalMergeCompactSuccessor
public import DepthReduction.Uniform.TerminalMergeSuccessorCounts

/-! # A polynomial encoding envelope for the compact merge tape -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open CircuitCode Bank Manuscript Manuscript.Merge TerminalMergeRecords TerminalNameFlatten

/-- A common numerical bound for bank headers, term headers and compact names. -/
def mergeTapeScale (banks arity sites : ℕ) : ℕ := banks + arity + sites + arity * sites + 4

private theorem putList_power {A : Type} (out : A → List Bool) (xs : List A) {B k : ℕ}
    (count : xs.length ≤ B) (kPos : 1 ≤ k)
    (field : ∀ a ∈ xs, (out a).length + 2 ≤ (B+2)^k) :
    (putList out xs).length + 2 ≤ (B+2)^(k+1) := by
  let W := (B+2)^k
  have Wbig : B+2 ≤ W := by
    change B+2 ≤ (B+2)^k
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < B+2) kPos
  have len : (xs.flatMap out).length ≤ xs.length * W := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have tail := ih (by simp at count; omega) (fun b hb => field b (List.mem_cons_of_mem _ hb))
      have ha := field a (by simp)
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  simp only [putList,putNat,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  change xs.length + (0+1) + (xs.flatMap out).length + 2 ≤ _
  rw [pow_succ]
  change _ ≤ W * (B+2)
  rw [Nat.mul_add,Nat.mul_comm W B,Nat.mul_succ,Nat.mul_one]
  have cap := Nat.mul_le_mul_right W count
  omega

private theorem termCount_le {A : Type} (banks : List (List A)) (p : List A) (inside : p ∈ banks) :
    p.length ≤ (banks.map List.length).sum := by
  induction banks with
  | nil => cases inside
  | cons a banks ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp inside with eq | mem
    · subst a; omega
    · exact (ih mem).trans (Nat.le_add_left _ _)

private theorem literals_le {A : Type} (banks : List (Poly A)) (k : ℕ)
    (arity : ∀ bank ∈ banks, degreeLE bank k) :
    (banks.flatMap List.flatten).length ≤ k * (banks.map List.length).sum := by
  have row (bank : Poly A) (fit : degreeLE bank k) : bank.flatten.length ≤ k * bank.length := by
    induction bank with
    | nil => simp
    | cons t rest ih =>
      simp only [List.flatten_cons,List.length_append,List.length_cons,Nat.mul_succ]
      have head := fit t (List.mem_cons_self ..)
      have tail := ih (fun q hq => fit q (List.mem_cons_of_mem _ hq))
      omega
  induction banks with
  | nil => simp
  | cons bank banks ih =>
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (row bank (arity bank (by simp)))
      (ih (fun p hp => arity p (List.mem_cons_of_mem _ hp)))

/-- The accounting includes the unary headers, repeated cut entries and
repeated gate occurrences. `smallNames` only constrains names actually used. -/
theorem compactMergeTape_length {c : ActiveChain} (name : c.Name → ℕ) {k : ℕ}
    (arity : DegreeLE c k) (smallNames : ∀ a : c.Register, name a.val < Fintype.card c.Register) :
    (mergeTape (encodedCuts c name) (encodedBanks c name)).length + 2 ≤
      (mergeTapeScale c.banks.length k c.sites + 2)^4 := by
  let B := mergeTapeScale c.banks.length k c.sites
  have room : k*c.sites+1 ≤ B := by unfold B mergeTapeScale; omega
  have vars : Fintype.card c.Register ≤ k*c.sites := c.register_by_arity k arity
  have occ : (c.banks.flatMap List.flatten).length ≤ k*c.sites := literals_le c.banks k arity
  have bankFit : c.banks.length+1 ≤ B := by unfold B mergeTapeScale; omega
  have termFit : c.sites ≤ B := by unfold B mergeTapeScale; omega
  have arityFit : k ≤ B := by unfold B mergeTapeScale; omega
  have placedName (a : c.Name) (mem : a ∈ c.banks.flatMap List.flatten) :
      (putNat (name a)).length + 2 ≤ (B+2)^1 := by
    have bound : name a < k*c.sites := (smallNames ⟨a,List.mem_toFinset.mpr mem⟩).trans_le vars
    simp only [putNat,List.length_append,List.length_replicate,List.length_cons,List.length_nil,pow_one]
    omega
  have cutLen : (putBank (encodedCuts c name)).length + 2 ≤ (B+2)^3 := by
    apply putList_power (k := 2)
    · simpa only [encodedCuts,List.length_map,List.length_range] using bankFit
    · decide
    · intro row present
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp present
      apply putList_power (k := 1)
      · rw [List.length_map]
        exact (List.length_filter_le ..).trans (occ.trans (by omega))
      · decide
      · intro w hw
        obtain ⟨a,ma,rfl⟩ := List.mem_map.mp hw
        exact placedName a (List.mem_of_mem_filter ma)
  have banksLen (p : List (List ℕ)) (present : p ∈ encodedBanks c name) :
      (putBank p).length + 2 ≤ (B+2)^3 := by
    obtain ⟨bank,mb,rfl⟩ := List.mem_map.mp present
    apply putList_power (k := 2)
    · rw [List.length_map]
      exact (termCount_le c.banks bank mb).trans termFit
    · decide
    · intro term mem
      obtain ⟨row,mr,rfl⟩ := List.mem_map.mp mem
      apply putList_power (k := 1)
      · rw [List.length_map]
        exact (arity bank mb row mr).trans arityFit
      · decide
      · intro w hw
        obtain ⟨a,ma,rfl⟩ := List.mem_map.mp hw
        exact placedName a (List.mem_flatMap.mpr ⟨bank,mb,List.mem_flatten.mpr ⟨row,mr,ma⟩⟩)
  change (putList putBank (encodedCuts c name :: encodedBanks c name)).length + 2 ≤ (B+2)^4
  apply putList_power (k := 3)
  · simpa only [encodedBanks,List.length_cons,List.length_map] using bankFit
  · decide
  · intro p present
    rcases List.mem_cons.mp present with rfl | mem
    · exact cutLen
    · exact banksLen p mem

end DepthReduction.Uniform.TerminalMergeReceiver

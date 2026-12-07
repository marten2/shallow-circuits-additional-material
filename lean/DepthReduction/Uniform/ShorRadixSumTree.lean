module

public import DepthReduction.Exact.SumTree
public import DepthReduction.Uniform.ShorRadixNodeProgram

/-! # Explicit level order for the padded radix sum tree -/

@[expose] public section

namespace DepthReduction.Uniform.ShorRadixSumTree

open Circuit Exact.SumTree Exact.RadixNode Exact.ParallelKetFamilies

noncomputable section

set_option synthInstance.maxSize 1024

def Work (B : ℕ) (A : Type) : ℕ → Type
  | 0 => Empty
  | h+1 => (Σ _ : Fin B, Work B A h) ⊕ A

instance workEq (B : ℕ) (A : Type) [DecidableEq A] : (h : ℕ) → DecidableEq (Work B A h)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | h+1 => letI := workEq B A h
    inferInstanceAs (DecidableEq ((Σ _ : Fin B, Work B A h) ⊕ A))

instance workFin (B : ℕ) (A : Type) [Fintype A] : (h : ℕ) → Fintype (Work B A h)
  | 0 => inferInstanceAs (Fintype Empty)
  | h+1 => letI := workFin B A h
    inferInstanceAs (Fintype ((Σ _ : Fin B, Work B A h) ⊕ A))

def resource (B : ℕ) {A : Type} [DecidableEq A] (ρ : Ket A) :
    (h : ℕ) → Ket (Work B A h)
  | 0 => fun _ => 1
  | h+1 => tensor (productKet (fun _ : Fin B => resource B ρ h)) ρ

def parentEmbedding {b r : ℕ} (h : ℕ) : (Digits b r ⊕ Output b r) ↪ Wire b r (h+1) :=
  ⟨parentPort h,parent_injective h⟩

def parentPermutation {b r : ℕ} (h : ℕ) : Equiv.Perm (Wire b r (h+1) → Bool) := by
  let ports := parentEmbedding (b:=b) (r:=r) h
  let f := placedMove ports radixMove
  have involutive : Function.Involutive f := by
    intro v
    funext j
    by_cases found : j ∈ Set.range ports
    · obtain ⟨k,rfl⟩ := found
      have atPorts (w : Wire b r (h+1) → Bool) : f w ∘ ports = radixMove (w ∘ ports) :=
        placedMove_on ports radixMove w
      have h : f (f v) ∘ ports = v ∘ ports := by rw [atPorts,atPorts,node_involutive]
      exact congrFun h k
    · exact (placedMove_off ports radixMove (f v) j found).trans (placedMove_off ports radixMove v j found)
  exact ⟨f,f,involutive,involutive⟩

def permutation (b r : ℕ) : (h : ℕ) → Equiv.Perm (Wire b r h → Bool)
  | 0 => Equiv.refl _
  | h+1 => (extendPerm (familyPerm (I := Fin (2^b)) (fun _ => permutation b r h))).trans
    (parentPermutation h)

def childLayout (b r : ℕ) (h : ℕ) (C : Type) :
    (((Σ _ : Fin (2^b), Wire b r h) ⊕ Output b r) ⊕ C) ≃ (Wire b r (h+1) ⊕ C) :=
  Equiv.refl _

def program {b r : ℕ} {A : Type} [DecidableEq A]
    (node : Program ((Digits b r ⊕ Output b r) ⊕ A)) :
    (h : ℕ) → Program (Wire b r h ⊕ Work (2^b) A h)
  | 0 => []
  | h+1 =>
    let order := List.finRange (2^b)
    let children := suppliedFamilyProgram order (List.nodup_finRange _) (fun _ : Fin (2^b) => program node h)
    let ready := spectatorProgram (J := Output b r) children
    let prepared := ready.map (Layer.rename (childLayout b r h _).toEmbedding)
    onSharedData prepared (placedProgram (parentEmbedding h) node)

theorem program_depth {b r : ℕ} {A : Type} [DecidableEq A]
    (node : Program ((Digits b r ⊕ Output b r) ⊕ A)) (h : ℕ) :
    depth (program node h) ≤ h*depth node := by
  induction h with
  | zero => simp [program,depth]
  | succ h ih =>
    let order := List.finRange (2^b)
    let children := suppliedFamilyProgram order (List.nodup_finRange _) (fun _ : Fin (2^b) => program node h)
    have bound : depth children ≤ h*depth node :=
      suppliedFamilyProgram_depth order (List.nodup_finRange _) _ _ (fun _ => ih)
    change depth (onSharedData ((spectatorProgram (J:=Output b r) children).map
      (Layer.rename (childLayout b r h _).toEmbedding)) (placedProgram (parentEmbedding h) node)) ≤ _
    rw [onSharedData_depth,placedProgram_depth,Nat.succ_mul]
    have placedDepth : depth ((spectatorProgram (J:=Output b r) children).map
        (Layer.rename (childLayout b r h _).toEmbedding)) = depth children :=
      (List.length_map _).trans (spectatorProgram_depth children)
    rw [placedDepth]
    exact Nat.add_le_add_right bound _

theorem work_card (B h : ℕ) (A : Type) [Fintype A] :
    Fintype.card (Work B A h) = nodes B h * Fintype.card A := by
  induction h with
  | zero =>
    letI : IsEmpty (Work B A 0) := inferInstanceAs (IsEmpty Empty)
    simp [nodes]
  | succ h ih =>
    change Fintype.card ((Σ _ : Fin B, Work B A h) ⊕ A) = _
    simp only [Fintype.card_sum,Fintype.card_sigma,Finset.sum_const,Fintype.card_fin,
      Finset.card_univ,nsmul_eq_mul,ih,nodes,Nat.cast_id]
    ring

theorem program_exact {b r : ℕ} {A : Type} [DecidableEq A] (ρ : Ket A)
    (node : Program ((Digits b r ⊕ Output b r) ⊕ A))
    (act : ∀ ψ, run node (tensor ψ ρ) = tensor (ψ ∘ radixMove) ρ)
    (h : ℕ) (ψ : Ket (Wire b r h)) :
    run (program node h) (tensor ψ (resource (2^b) ρ h)) =
      tensor (ψ ∘ (permutation b r h).symm) (resource (2^b) ρ h) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    let order := List.finRange (2^b)
    let states := resource (2^b) ρ h
    let family := suppliedFamilyProgram order (List.nodup_finRange _) (fun _ : Fin (2^b) => program node h)
    let e := familyPerm (I:=Fin (2^b)) (fun _ => permutation b r h)
    have familyExact := suppliedFamilyProgram_exact order (List.nodup_finRange _) List.mem_finRange
      (fun _ : Fin (2^b) => program node h) (fun _ => permutation b r h)
      (fun _ => states) (fun _ => ih)
    have child := spectatorProgram_exact (J := Output b r) family e.symm
      (productKet (fun _ : Fin (2^b) => states)) familyExact
    have parent := placedProgram_exact (parentEmbedding h) node radixMove ρ act
    let layout := childLayout b r h (Σ _ : Fin (2^b), Work (2^b) A h)
    let ready := spectatorProgram (J:=Output b r) family
    let prep := ready.map (Layer.rename layout.toEmbedding)
    have iden (φ : Ket (((Σ _ : Fin (2^b), Wire b r h) ⊕ Output b r) ⊕
        (Σ _ : Fin (2^b), Work (2^b) A h))) : relabel layout φ = φ := rfl
    have child' (ω : Ket (Wire b r (h+1))) :
        run prep (tensor ω (productKet (fun _ : Fin (2^b) => states))) =
          tensor (ω ∘ (extendPerm e (Y:=Output b r)).symm)
            (productKet (fun _ : Fin (2^b) => states)) := by
      let φ := tensor ω (productKet (fun _ : Fin (2^b) => states))
      exact (congrArg (run prep) (iden φ).symm).trans
        ((rename_run layout ready φ).trans ((iden (run ready φ)).trans (child ω)))
    have together := onSharedData_supplied prep
      (placedProgram (parentEmbedding h) node)
      (fun ω => ω ∘ (extendPerm e (Y:=Output b r)).symm)
      (fun ω => ω ∘ (parentPermutation (b:=b) (r:=r) h).symm)
      (productKet (fun _ : Fin (2^b) => states)) ρ child' parent ψ
    exact together

theorem permutation_root {b r : ℕ} (h : ℕ) (x : Leaf b r h → Bool) (j : Output b r) :
    permutation b r h (initialWord h x) (root h j) = rootValue h x j := by
  induction h generalizing j with
  | zero => rfl
  | succ h ih =>
    let e := familyPerm (I:=Fin (2^b)) (fun _ => permutation b r h)
    let ports := parentEmbedding (b:=b) (r:=r) h
    let v := extendPerm (Y:=Output b r) e (initialWord (h+1) x)
    change placedMove ports radixMove v (ports (.inr j)) = _
    have select := congrFun (placedMove_on ports radixMove v) (.inr j)
    change placedMove ports radixMove v (ports (.inr j)) = radixMove (v ∘ ports) (.inr j) at select
    rw [select]
    apply congrArg (fun w => radixMove w (.inr j))
    funext k
    rcases k with ⟨row,i,digit⟩ | k
    · exact ih (fun z => x ⟨i,z⟩) (row,digit)
    · rfl

end

end DepthReduction.Uniform.ShorRadixSumTree

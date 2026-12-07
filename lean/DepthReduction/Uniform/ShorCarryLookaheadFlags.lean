module

public import DepthReduction.Uniform.ShorIntervalTreeCode
public import DepthReduction.Exact.PlacedReversibleRows

/-! # Phase-exact generate and propagate clocks of the clean lookahead adder -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCarryLookahead

open Circuit NativeBank ShorIntervalTreeClock
open Exact.VasconcelosWideCircuit (relabel_basis)
open Manuscript.Pair (gate_rename_rename)
open CircuitCode

set_option backward.isDefEq.respectTransparency false

noncomputable section

/-- Left operand, right operand, possibly dirty answer, generate flag and
propagate flag, numbered in five consecutive banks. -/
def flagChart (n : ℕ) : Fin n × Fin 5 ≃ Fin (5*n) :=
  (Equiv.prodComm _ _).trans finProdFinEquiv

theorem flagChart_value (n : ℕ) (j : Fin n) (k : Fin 5) :
    (flagChart n (j,k)).val = k.val*n+j.val := by
  change j.val+n*k.val = _
  ring

def flagPorts (n : ℕ) : (Σ _ : Fin n, Fin 5) ↪ Fin (5*n) where
  toFun x := flagChart n (x.1,x.2)
  inj' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((flagChart n).injective eq)
    rfl

def flagSite : Program (Fin 5) :=
  toffoliLayers 0 1 3 (by decide) (by decide) (by decide) ++
    serial [.cnot 0 4 (by decide),.cnot 1 4 (by decide)]

theorem flagSite_depth : depth flagSite = 12 := rfl

def flagSiteMove (x : Fin 5 → Bool) : Fin 5 → Bool :=
  Function.update (Function.update x 3 (xor (x 3) (x 0 && x 1))) 4
    (xor (x 4) (xor (x 0) (x 1)))

private theorem cnot_basis {W : Type*} [DecidableEq W] (c t : W) (ne : c ≠ t) (x : W → Bool) :
    run (serial [.cnot c t ne]) (basis x) = basis (Function.update x t (xor (x t) (x c))) := by
  classical
  have act (y : W → Bool) : cnotWord c t y = Function.update y t (xor (y t) (y c)) := by
    funext j
    by_cases h : j = t
    · subst j; rw [cnotWord_at,Function.update_self]
    · rw [cnotWord_off h,Function.update_of_ne h]
  have inv (y : W → Bool) : cnotWord c t (cnotWord c t y) = y := by
    rw [act,act]
    simp [Function.update_of_ne ne]
  funext y
  rw [run_serial,sweep_cons,sweep_nil]
  change basis x (cnotWord c t y) = _
  rw [← act x]
  have eq : cnotWord c t y = x ↔ y = cnotWord c t x :=
    ⟨fun h => by rw [← h,inv],fun h => by rw [h,inv]⟩
  simp [basis,eq]

theorem flagSite_basis (x : Fin 5 → Bool) :
    run flagSite (basis x) = basis (flagSiteMove x) := by
  unfold flagSite
  rw [run_append,toffoliLayers_basis]
  rw [show (serial [.cnot 0 4 (by decide),.cnot 1 4 (by decide)] : Program (Fin 5)) =
    serial [.cnot 0 4 (by decide)] ++ serial [.cnot 1 4 (by decide)] from rfl,run_append]
  rw [cnot_basis,cnot_basis]
  simp only [flagSiteMove,Function.update_idem,Function.update_self,Function.update_of_ne (by decide : (0 : Fin 5) ≠ 3),
    Function.update_of_ne (by decide : (1 : Fin 5) ≠ 4),Function.update_of_ne (by decide : (1 : Fin 5) ≠ 3),
    Function.update_of_ne (by decide : (4 : Fin 5) ≠ 3),Bool.xor_assoc]

/-- Every flag pair uses its own disjoint five-wire site. -/
def flagProgram (n : ℕ) : Program (Fin (5*n)) :=
  FamilyPreparation.program (fun _ => Fin 5) (flagPorts n)
    (List.finRange n) (List.nodup_finRange _) (fun _ => flagSite)

def flagMove (n : ℕ) (x : Fin (5*n) → Bool) (k : Fin (5*n)) : Bool :=
  let p := (flagChart n).symm k
  flagSiteMove (fun m => x (flagChart n (p.1,m))) p.2

theorem flagMove_at (n : ℕ) (x : Fin (5*n) → Bool) (j : Fin n) (k : Fin 5) :
    flagMove n x (flagChart n (j,k)) = flagSiteMove (fun m => x (flagChart n (j,m))) k := by
  simp [flagMove]

private theorem index_surj_aux {I : Type} {W : I → Type} (ls : List I) (i : I) (a : W i)
    (hi : i ∈ ls) :
    ∃ b : FamilyPreparation.Bundle W ls, FamilyPreparation.index W ls b = ⟨i,a⟩ := by
  induction ls with
  | nil => simp at hi
  | cons j js ih =>
    rcases List.mem_cons.mp hi with rfl|hs
    · exact ⟨.inl a,rfl⟩
    · obtain ⟨b,hb⟩ := ih hs
      exact ⟨.inr b,hb⟩

private theorem flagPorts_cover (n : ℕ) (q : Fin (5*n)) :
    q ∈ Set.range (FamilyPreparation.embedding (fun _ : Fin n => Fin 5) (flagPorts n)
      (List.finRange n) (List.nodup_finRange n)) := by
  obtain ⟨⟨j,k⟩,rfl⟩ := (flagChart n).surjective q
  obtain ⟨a,ha⟩ := index_surj_aux (W := fun _ : Fin n => Fin 5) (List.finRange n) j k (by simp)
  refine ⟨a,?_⟩
  change flagPorts n (FamilyPreparation.index _ _ a) = _
  rw [ha]
  rfl

/-- All flags and spectators follow the prescribed basis permutation. -/
theorem flagProgram_basis (n : ℕ) (x : Fin (5*n) → Bool) :
    run (flagProgram n) (basis x) = basis (flagMove n x) := by
  unfold flagProgram
  rw [FamilyPreparation.program_basis]
  simp only [flagSite_basis]
  have q (z : (i : Fin n) × Fin 5) :
      flagSiteMove (fun w => x (flagPorts n ⟨z.1,w⟩)) z.2 = flagMove n x (flagPorts n z) := by
    rcases z with ⟨j,k⟩
    exact (flagMove_at n x j k).symm
  have convert (j : Fin n) :
      basis (flagSiteMove (fun w => x (flagPorts n ⟨j,w⟩))) =
      basis (fun w => flagMove n x (flagPorts n ⟨j,w⟩)) :=
    congrArg basis (funext fun w => q ⟨j,w⟩)
  simp only [convert]
  rw [FamilyPreparation.product_basis (fun _ : Fin n => Fin 5)
    (fun z => flagMove n x (flagPorts n z)) (List.finRange n),← tensor_basis,relabel_basis]
  congr 1
  funext j
  obtain ⟨b,rfl⟩ := (FamilyPreparation.layout (fun _ : Fin n => Fin 5) (flagPorts n)
    (List.finRange n) (List.nodup_finRange n)).surjective j
  rw [Function.comp_apply,Equiv.symm_apply_apply]
  rcases b with b|b
  · rfl
  · exact (b.property (flagPorts_cover n b.val)).elim

end
end DepthReduction.Uniform.ShorCarryLookahead

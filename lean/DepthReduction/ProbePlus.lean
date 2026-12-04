module

public import DepthReduction.PassWriteContraction
public import DepthReduction.ResourceProduct

/-! # The uniform private control bits of every ordered Pauli interaction -/

@[expose] public section
namespace DepthReduction.Circuit
open NativeBank
noncomputable section
variable {W : Type} [DecidableEq W]

/-- Applying one Hadamard to each clean control gives a flat superposition
on those bits even when the rest of the register is entangled. -/
theorem clean_controls (ws : List W) (nd : ws.Nodup) (η : Ket W)
    (clean : ∀ q ∈ ws, ∀ x, x q = true → η x = 0) (y : W → Bool) :
    sweep (ws.map Gate.H) η y = Slots.scale ^ ws.length * η (fun w => if w ∈ ws then false else y w) := by
  induction ws generalizing η y with
  | nil => simp [sweep]
  | cons q qs ih =>
    have out := (List.nodup_cons.mp nd).1
    have single (v : W → Bool) : (Gate.H q).act η v = Slots.scale * η (Function.update v q false) := by
      simp only [Gate.act,Slots.H]
      rw [clean q (by simp) (Function.update v q true) (Function.update_self ..),mul_zero,add_zero]
    have keep (w) (hw : w ∈ qs) (x : W → Bool) (hx : x w = true) : (Gate.H q).act η x = 0 := by
      have ne : w ≠ q := fun eq => out (eq ▸ hw)
      rw [single,clean w (List.mem_cons_of_mem _ hw) _ (by simpa [Function.update_of_ne ne] using hx),mul_zero]
    rw [List.map_cons,sweep_cons,ih nd.of_cons _ keep,single]
    let tint := fun w => if w ∈ qs then false else y w
    have eq : Function.update tint q false = fun w => if w ∈ q::qs then false else y w := by
      funext w; by_cases h : w=q <;> simp [tint,h,Function.update_of_ne]
    change _ * (_ * η (Function.update tint q false)) = _
    rw [eq,List.length_cons,pow_succ,mul_assoc]

end
end DepthReduction.Circuit

namespace DepthReduction.Pairing.RoundEntrance.Placed
open Bank Circuit RoundLayout
noncomputable section
variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)
noncomputable local instance : DecidableEq (Fresh ps cut) := Classical.typeDecidableEq _

def probePorts := (allAxes ps).map (probePort ps cut)

def clearProbes (y : Fresh ps cut → Bool) : Fresh ps cut → Bool := fun w => if w ∈ probePorts ps cut then false else y w

theorem beforeWriteFront_value (y : Fresh ps cut → Bool) :
    beforeWriteFront ps cut y = Slots.scale ^ (allAxes ps).length * beforeWrite ps cut (clearProbes ps cut y) := by
  let ws := probePorts ps cut
  have gates : ws.map Gate.H = freshHs ps cut := by
    simp only [ws,probePorts,allAxes,List.sigma,List.map_flatMap,List.map_map,Function.comp_def,freshHs]
  have nd : ws.Nodup := (axes_unique ps).map (fun _ _ eq => probe_injective (O := A) ps cut (congrArg Sum.inr eq))
  have clean (q) (hq : q ∈ ws) (x : Fresh ps cut → Bool) (bad : x q = true) : beforeWrite ps cut x = 0 := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hq
    by_contra nz
    have eq := beforeWrite_named_clean ps cut (axis ps cut a (w := .pauliZ (siteId ps a.1) a.2) (by simp [axisNames]))
      rfl (by intro h; exact h) x nz
    exact Bool.noConfusion (bad.symm.trans eq)
  change run (serial _) _ _ = _
  rw [run_serial,← gates]
  have result := clean_controls ws nd _ clean y
  simp only [ws,probePorts,List.length_map] at result
  convert! result using 1

end
end DepthReduction.Pairing.RoundEntrance.Placed

namespace DepthReduction.Paper.Composition.RoundState
open Circuit ExtractionClifford Pairing RoundLayout NativeBank RoundEntrance.Placed
noncomputable section
variable (s : RoundState)

/-- The complete data and Bell input-half dependence of the bare entrance.
The resource factor can now be evaluated by site and block, and the outer
signed Pauli word retains the literal order of the paper. -/
theorem bare_source_column (x y : s.old.Wire → Bool) (z : s.fresh.Wire → Bool) :
    s.bareEntrance x (Sum.elim y z) =
      ∑ t : s.fresh.Wire → Bool, (Slots.scale ^ (allAxes s.chain.banks).length *
          beforeWrite s.chain.banks s.chain.cut (clearProbes s.chain.banks s.chain.cut t)) *
        (word s.inputAxes t (basis x) y *
          (((bellPairs s.chain.banks s.chain.cut).map (fun u => u.coeff t z)).prod *
            EntranceBell.idleFactor (bellPairs s.chain.banks s.chain.cut) t z)) := by
  rw [s.bareExpansion]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl; intro t _
  change beforeWriteFront s.chain.banks s.chain.cut t * (word s.inputAxes t (basis x) y * s.freshColumn t z) = _
  rw [beforeWriteFront_value]
  exact congrArg (fun c => _ * (word s.inputAxes t (basis x) y * c)) (bell_columns s.chain.banks s.chain.cut t z)

end
end DepthReduction.Paper.Composition.RoundState

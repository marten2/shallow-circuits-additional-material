module

public import DepthReduction.Efficient.RelayOutput

/-! # Five cleanup clocks on the retired Clifford relay wires -/

@[expose] public section
namespace DepthReduction.Efficient.Relay
open Circuit Circuit.CoherentWrite Seed Seed.Native

set_option synthInstance.maxSize 4096

variable {n : ℕ}

abbrev RetiredCore (n : ℕ) := MaskPort n ⊕ (LivePorts n ⊕ PhasePorts n)
abbrev Retired (n : ℕ) := Register n ⊕ RetiredCore n

/-- The retired wires exclude the entire live register. -/
def retiredLayout : RelayRegister n ≃ Fin n ⊕ Retired n where
  toFun
    | .inl r => .inr (.inl r)
    | .inr (.inl (.inl j)) => .inl j
    | .inr (.inl (.inr z)) => .inr (.inr (.inl z))
    | .inr (.inr a) => .inr (.inr (.inr a))
  invFun
    | .inl j => .inr (.inl (.inl j))
    | .inr (.inl r) => .inl r
    | .inr (.inr (.inl z)) => .inr (.inl (.inr z))
    | .inr (.inr (.inr a)) => .inr (.inr a)
  left_inv := by rintro (r|((j|z)|a)) <;> rfl
  right_inv := by rintro (j|(r|(z|a))) <;> rfl

def retiredEmbed : RetiredCore n → Core n
  | .inl z => .inl (.inr z)
  | .inr a => .inr a

noncomputable def retiredFill (p : Program (Fin n)) (r : Bits (Register n)) :
    Bits (RetiredCore n) := filled p r (fun _ => false) ∘ retiredEmbed

noncomputable def retiredState (p : Program (Fin n)) : Ket (Retired n) := fun x =>
  if x ∘ Sum.inr = retiredFill p (x ∘ Sum.inl) then Slots.scale^(2*n) else 0

/-- The seven-clock output factors, with one common state on the retired wires. -/
theorem live_factorization (p : Program (Fin n)) (cl : GeneralClifford.IsClifford p)
    (ψ : Ket (Fin n)) :
    relabel retiredLayout (run (liveProgram p) (correctionInput (Spread.attach p ψ))) =
      tensor (run p ψ) (retiredState p) := by
  classical
  funext w
  let r : Bits (Register n) := fun j => w (.inr (.inl j))
  let x : Bits (Core n) := fun j => w (retiredLayout (.inr j))
  have w_eq : w ∘ retiredLayout = Sum.elim r x := by funext j; cases j <;> rfl
  have hb (j : RetiredCore n) : filled p r (live x) (retiredEmbed j) = retiredFill p r j := by
    rcases j with z|((m|a)|((b|c)|s)) <;> rfl
  have support : x = filled p r (live x) ↔ (fun j => w (.inr (.inr j))) = retiredFill p r := by
    constructor
    · intro h
      funext j
      calc
        _ = x (retiredEmbed j) := by cases j <;> rfl
        _ = filled p r (live x) (retiredEmbed j) := congrFun h _
        _ = _ := hb j
    · intro h
      funext j
      rcases j with (i|z)|a
      · rfl
      · exact (congrFun h (.inl z)).trans (hb (.inl z)).symm
      · exact (congrFun h (.inr a)).trans (hb (.inr a)).symm
  change run (liveProgram p) _ (w ∘ retiredLayout) = _
  rw [w_eq,liveProgram_exact p cl]
  change (if x = filled p r (live x) then Slots.scale^(2*n)*run p ψ (live x) else 0) =
    run p ψ (live x) * (if (fun j => w (.inr (.inr j))) = retiredFill p r then Slots.scale^(2*n) else 0)
  by_cases h : x = filled p r (live x)
  · rw [ite_eq_left h,ite_eq_left (support.mp h),mul_comm]
  · rw [ite_eq_right h,ite_eq_right (h ∘ support.mpr),mul_zero]

/-- No live-data wire is in this restoration program. -/
noncomputable def cleanup (p : Program (Fin n)) : Program (Retired n) :=
  parallel [] (parallel [] (parallel writeMask [])) ++
    [Scatter.layer (((·.map recordWire) ∘ roleSource p) ∘ retiredEmbed)] ++
    parallel [Inverse.reversed SignedCube.uniformLayer] []

theorem cleanup_depth (p : Program (Fin n)) : depth (cleanup p) = 5 := rfl

noncomputable def retiredMaskWord (x : Bits (RetiredCore n)) : Bits (RetiredCore n) :=
  Sum.elim (x ∘ Sum.inl) (Sum.elim
    (LinearWriteFast.faninWord Prod.fst (fun j => x (.inr (.inl j))))
    (fun j => x (.inr (.inr j))))

private theorem mask_involutive : Function.Involutive (retiredMaskWord (n := n)) := by
  intro x
  have h := LinearWriteFast.faninWord_involutive
    (Prod.fst : MaskPort n → Fin n) (fun j => x (.inr (.inl j)))
  funext j
  rcases j with j|(j|j)
  · rfl
  · exact congrFun h j
  · rfl

def retiredCopy (p : Program (Fin n)) (r : Bits (Register n)) (x : Bits (RetiredCore n)) :
    Bits (RetiredCore n) :=
  Scatter.copyWord (((·.map recordWire) ∘ roleSource p) ∘ retiredEmbed)
    (Sum.elim r x) ∘ Sum.inr

private theorem copy_involutive (p : Program (Fin n)) (r : Bits (Register n)) :
    Function.Involutive (retiredCopy p r) := by
  intro x
  have h := Scatter.copy_twice (((·.map recordWire) ∘ roleSource p) ∘ retiredEmbed) (Sum.elim r x)
  have h' : Sum.elim r (retiredCopy p r x) =
      Scatter.copyWord (((·.map recordWire) ∘ roleSource p) ∘ retiredEmbed) (Sum.elim r x) := by
    funext j; cases j <;> rfl
  funext j
  change Scatter.copyWord _ (Sum.elim r (retiredCopy p r x)) (.inr j) = x j
  rw [h']
  exact congrFun h (.inr j)

private theorem unfill (p : Program (Fin n)) (r : Bits (Register n)) :
    retiredCopy p r (retiredMaskWord (retiredFill p r)) = fun _ => false := by
  funext j
  have h := congrFun (filled_copy p r (fun _ => false)) (.inr (retiredEmbed j))
  rcases j with z|(a|b) <;> exact h

private theorem mask_reset (φ : Ket (Retired n)) (r : Bits (Register n))
    (x : Bits (RetiredCore n)) :
    run (parallel [] (parallel [] (parallel writeMask []))) φ (Sum.elim r x) =
      φ (Sum.elim r (retiredMaskWord x)) := by
  change Spectator.rightSlice (run (parallel [] _) φ) r x = _
  rw [Spectator.parallel_right_slice]
  let z := x ∘ Sum.inl
  let t := x ∘ Sum.inr
  have xt : Sum.elim z t = x := by funext j; cases j <;> rfl
  conv_lhs => rw [← xt]
  change Spectator.rightSlice (run (parallel [] _) (Spectator.rightSlice φ r)) z t = _
  rw [Spectator.parallel_right_slice]
  let a := t ∘ Sum.inl
  let b := t ∘ Sum.inr
  have ab : Sum.elim a b = t := by funext j; cases j <;> rfl
  conv_lhs => rw [← ab]
  change Spectator.slice (run (parallel writeMask []) _) b a = _
  rw [Spectator.parallel_slice,writeMask,LinearWriteFast.fanin_action]
  rfl

private theorem reset_records :
    run [Inverse.reversed (SignedCube.uniformLayer (A := Register n))]
      (fun _ => Slots.scale^(2*n)) = NativeBank.basis (fun _ => false) := by
  have uniform :
      run [SignedCube.uniformLayer (A := Register n)] (NativeBank.basis (fun _ => false)) =
        (fun _ => Slots.scale^(2*n)) := by
    funext z
    rw [SignedCube.uniform_action]
    congr 1
    simp [Register,Fintype.card_sum,two_mul]
  have empty (b : Bool) :
      (Inverse.correctionLayer (Inverse.reversed (SignedCube.uniformLayer (A := Register n))) b).gates = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro g hg
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg)
    rfl
  rw [← uniform]
  simpa only [Inverse.layer,run_cons,run_nil,empty,sweep_nil] using
    Inverse.cancel_layer SignedCube.uniformLayer (NativeBank.basis (fun _ : Register n => false))

/-- All five independent cleanup clocks return their wires to zero. -/
theorem cleanup_exact (p : Program (Fin n)) :
    run (cleanup p) (retiredState p) = NativeBank.basis (fun _ => false) := by
  let roll : Program (Retired n) := parallel ([] : Program (Register n))
    (parallel ([] : Program (MaskPort n)) (parallel writeMask ([] : Program (PhasePorts n))))
  let uncopy := Scatter.layer (((·.map recordWire) ∘ roleSource p) ∘ retiredEmbed)
  have before_reset : run [uncopy] (run roll (retiredState p)) =
      tensor (fun _ => Slots.scale^(2*n)) (NativeBank.basis (fun _ => false)) := by
    funext w
    let r := w ∘ Sum.inl
    let x := w ∘ Sum.inr
    have split : Sum.elim r x = w := by funext j; cases j <;> rfl
    rw [← split,run_singleton]
    change sweep (Scatter.layer _).gates _ _ = _
    rw [Scatter.layer_act]
    change run roll (retiredState p) (Sum.elim r (retiredCopy p r x)) = _
    rw [mask_reset]
    have condition : retiredMaskWord (retiredCopy p r x) = retiredFill p r ↔ x = fun _ => false := by
      constructor
      · intro h
        rw [← unfill p r,← h,mask_involutive,copy_involutive]
      · intro h
        apply mask_involutive.injective
        apply (copy_involutive p r).injective
        rw [mask_involutive,copy_involutive,h,unfill]
    let z := retiredMaskWord (retiredCopy p r x)
    have test : Sum.elim r z ∘ Sum.inr = retiredFill p (Sum.elim r z ∘ Sum.inl) ↔
        x = fun _ => false := condition
    have zeros : Sum.elim r x ∘ Sum.inr = (fun _ => false) ↔ x = fun _ => false := Iff.rfl
    simp only [retiredState,tensor,NativeBank.basis,zeros]
    split_ifs
    · simp
    · rename_i hfilled hzero
      exact False.elim (hzero (test.mp hfilled))
    · rename_i hfilled hzero
      exact False.elim (hfilled (test.mpr hzero))
    · simp
  change run ((roll ++ [uncopy]) ++ parallel [Inverse.reversed SignedCube.uniformLayer] [])
    (retiredState p) = _
  rw [run_append,run_append,before_reset,parallel_run,reset_records,run_nil]
  rw [← NativeBank.tensor_basis]
  congr 1
  funext j
  cases j <;> rfl

end DepthReduction.Efficient.Relay

module

public import DepthReduction.LinearNetwork
public import DepthReduction.Uniform.ShorParityComposition

/-! # Thirteen native clocks for a reversible binary transfer

The two triangular XORs reuse the same incidence bank. Each write
restores that bank before the next stage.
-/

@[expose] public section

namespace DepthReduction.Uniform.LinearExitCircuit

open Circuit TerminalSource ShorParityEmit

noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev Data (w : ℕ) := Fin w ⊕ Fin w
abbrev Incidence (w : ℕ) := Fin (w*w)
abbrev Wires (w : ℕ) := Data w ⊕ Incidence w
abbrev width (w : ℕ) := w+w+w*w

def frame (w : ℕ) : Wires w ≃ Fin (width w) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv

def gatherChart (w : ℕ) : Fin (w+w*w+w) ≃ Fin (width w) :=
  (layout w w w).symm.trans ((Equiv.sumAssoc (Fin w) (Fin w) (Incidence w)).symm.trans (frame w))

def loadOrigin {w : ℕ} (b : Incidence w → Bool) (i : Incidence w) : Option (Fin (w+w)) :=
  if b i then some (finSumFinEquiv (.inl ((finProdFinEquiv.symm i).1 : Fin w))) else none

def load {w : ℕ} (b : Incidence w → Bool) : Program (Fin (width w)) :=
  [(generatedLayer (loadOrigin b)).rename finSumFinEquiv.toEmbedding]

def gather (w : ℕ) : Program (Fin (width w)) :=
  (nativeProgram w w w).map (Layer.rename (gatherChart w).toEmbedding)

def write {w : ℕ} (b : Incidence w → Bool) : Program (Fin (width w)) :=
  load b ++ (gather w ++ load b)

def loadWord {w : ℕ} (b : Incidence w → Bool) (x : Wires w → Bool) : Wires w → Bool :=
  Sum.elim (x ∘ Sum.inl) fun i => xor (x (.inr i))
    (b i && x (.inl (.inl (finProdFinEquiv.symm i).1)))

private theorem load_action {w : ℕ} (b : Incidence w → Bool) (ψ : Ket (Wires w)) :
    run (load b) (relabel (frame w) ψ) = relabel (frame w) (ψ ∘ loadWord b) := by
  let e := Equiv.sumCongr (finSumFinEquiv : Data w ≃ Fin (w+w)) (Equiv.refl (Incidence w))
  let s := loadOrigin b
  change run (([generatedLayer s] : Program _).map (Layer.rename finSumFinEquiv.toEmbedding))
    (relabel finSumFinEquiv (relabel e ψ)) = _
  rw [rename_run,generatedLayer_action,run_singleton]
  funext y
  let x := y ∘ (frame w)
  let z := y ∘ (finSumFinEquiv : Fin (w+w) ⊕ Incidence w ≃ Fin (width w))
  change sweep (Scatter.layer s).gates (relabel e ψ) z = ψ (loadWord b x)
  rw [Scatter.layer_act]
  change ψ (Scatter.copyWord s z ∘ e) = _
  congr 1
  funext i
  cases i with
  | inl i => rfl
  | inr i =>
    change Scatter.copyWord s z (.inr i) = _
    cases h : b i <;> simp [Scatter.copyWord,s,loadOrigin,loadWord,x,z,frame,h]

private theorem gather_action (w : ℕ) (ψ : Ket (Wires w)) :
    run (gather w) (relabel (frame w) ψ) =
      relabel (frame w) (ψ ∘ LinearWriteFast.placeWord (target w w)) := by
  let e := (Equiv.sumAssoc (Fin w) (Fin w) (Incidence w))
  let f := layout w w w
  let g := gatherChart w
  have glue : relabel (frame w) ψ = relabel g (relabel f (relabel e ψ)) := by
    funext y
    unfold relabel
    congr 1
    funext j
    simp [f,g,e,gatherChart,Function.comp_apply]
  rw [gather,glue,rename_run,nativeProgram_action]
  funext y
  let x := y ∘ (frame w)
  let z := (y ∘ g) ∘ f
  change ψ (Sum.elim (z ∘ Sum.inl) (LinearWriteFast.faninWord (target w w) (z ∘ Sum.inr)) ∘ e) =
    ψ (LinearWriteFast.placeWord (target w w) x)
  have link (j : SourceWires w w w) : z j = x (e.symm j) := by
    simp [z,x,f,g,e,gatherChart,Function.comp_apply]
  congr 1
  funext j
  rcases j with (i|i)|i
  · exact link (.inl i)
  · change xor (z (.inr (.inl i))) (LinearWriteFast.parityAt (target w w)
      (z ∘ Sum.inr ∘ Sum.inr) i) = _
    rw [link (.inr (.inl i))]
    congr 1
    congr 1
    funext j
    exact link (.inr (.inr j))
  · exact link (.inr (.inr i))

def value {w : ℕ} (b : Incidence w → Bool) (x : Fin w → Bool) : Fin w → Bool :=
  fun j => Nat.bodd (∑ i : Fin w, (b (finProdFinEquiv (i,j)) && x i).toNat)

def writeMove {w : ℕ} (b : Incidence w → Bool) (x : Data w → Bool) : Data w → Bool :=
  Sum.elim (x ∘ Sum.inl) (fun j => xor (x (.inr j)) (value b (x ∘ Sum.inl) j))

/-- The selected row parities are XORed into an arbitrary dirty target.
The only clean hypothesis is on the restored incidence bank. -/
theorem write_clean {w : ℕ} (b : Incidence w → Bool) (ψ : Ket (Data w)) :
    run (write b) (relabel (frame w) (cleanInput ψ)) =
      relabel (frame w) (cleanInput (ψ ∘ writeMove b)) := by
  rw [write,run_append,run_append,load_action,gather_action,load_action]
  congr 1
  funext x
  let y := loadWord b (LinearWriteFast.placeWord (target w w) (loadWord b x))
  have occ (i : Incidence w) : y (.inr i) = x (.inr i) := by
    change xor (xor (x (.inr i)) (b i && x (.inl (.inl (finProdFinEquiv.symm i).1))))
      (b i && x (.inl (.inl (finProdFinEquiv.symm i).1))) = _
    simp
  change cleanInput ψ y = cleanInput (ψ ∘ writeMove b) x
  by_cases h : ∀ i, x (.inr i) = false
  · simp only [cleanInput,occ,ite_eq_left h,Function.comp_apply]
    apply congrArg ψ
    funext j
    cases j with
    | inl j => rfl
    | inr j =>
      change xor (x (.inl (.inr j))) (LinearWriteFast.parityAt (target w w)
        (fun i => xor (x (.inr i)) (b i && x (.inl (.inl (finProdFinEquiv.symm i).1)))) j) = _
      rw [parityAt_column]
      simp only [h,Bool.false_xor,Equiv.symm_apply_apply]
      rfl
  · simp only [cleanInput,occ,ite_eq_right h]

/-- Swap the data and duplicate using three numbered scatter clocks. -/
def swapLocal (w : ℕ) : Program (Data w) :=
  let copy := generatedLayer (some : Fin w → Option (Fin w))
  [copy,copy.rename (Equiv.sumComm (Fin w) (Fin w)).toEmbedding,copy]

def swap (w : ℕ) : Program (Fin (width w)) :=
  (parallel (swapLocal w) ([] : Program (Incidence w))).map (Layer.rename (frame w).toEmbedding)

private theorem swap_local_action (w : ℕ) (ψ : Ket (Data w)) :
    run (swapLocal w) ψ = ψ ∘ Reversible.swapWord := by
  have fwd (φ : Ket (Data w)) :
      run [generatedLayer (some : Fin w → Option (Fin w))] φ =
        run [Scatter.layer (some : Fin w → Option (Fin w))] φ :=
    generatedLayer_action _ _
  let e := Equiv.sumComm (Fin w) (Fin w)
  have rev (φ : Ket (Data w)) :
      run [(generatedLayer (some : Fin w → Option (Fin w))).rename e.toEmbedding] φ =
        run [(Scatter.layer (some : Fin w → Option (Fin w))).rename e.toEmbedding] φ := by
    let χ := relabel e.symm φ
    have eq : relabel e χ = φ := by
      funext x
      change φ ((x ∘ e) ∘ e.symm) = φ x
      congr 1
      funext j
      simp [Function.comp_apply]
    change run (([generatedLayer (some : Fin w → Option (Fin w))] : Program _).map
      (Layer.rename e.toEmbedding)) φ = run (([Scatter.layer (some : Fin w → Option (Fin w))] : Program _).map
      (Layer.rename e.toEmbedding)) φ
    rw [← eq,rename_run,rename_run,fwd]
  have same : run (swapLocal w) ψ = run Reversible.swapRegisters ψ := by
    simp only [swapLocal,Reversible.swapRegisters,run_cons,run_nil]
    have acting (φ : Ket (Data w)) := fwd φ
    have middle (φ : Ket (Data w)) := rev φ
    simp only [run_singleton] at acting middle
    rw [acting,middle,acting]
  rw [same]
  funext x
  exact Reversible.swap_action ψ x

theorem swap_clean (w : ℕ) (ψ : Ket (Data w)) :
    run (swap w) (relabel (frame w) (cleanInput ψ)) =
      relabel (frame w) (cleanInput (ψ ∘ Reversible.swapWord)) := by
  rw [swap,rename_run,clean_tensor,parallel_run,run_nil,swap_local_action,← clean_tensor]

def program {w : ℕ} (f g : Incidence w → Bool) : Program (Fin (width w)) :=
  write f ++ (swap w ++ write g)

theorem program_depth {w : ℕ} (f g : Incidence w → Bool) : depth (program f g) = 13 := by
  have h : (nativeProgram w w w).length = 3 := nativeProgram_depth _ _ _
  simp [program,write,swap,gather,load,swapLocal,depth,parallel,h]

theorem width_bound (w : ℕ) : width w ≤ w+10*w^2 := by
  change w+w+w*w ≤ w+10*w^2
  cases w <;> first | decide | nlinarith

/-- The two incidence matrices describe mutually inverse Boolean maps.
All duplicate and incidence work returns to zero on arbitrary kets. -/
theorem program_clean {w : ℕ} (f g : Incidence w → Bool)
    (inv : Function.LeftInverse (value g) (value f))
    (sur : Function.RightInverse (value g) (value f)) (ψ : Ket (Fin w)) :
    run (program f g) (relabel (frame w) (cleanInput (cleanInput ψ))) =
      relabel (frame w) (cleanInput (cleanInput (ψ ∘ value g))) := by
  rw [program,run_append,run_append,write_clean,swap_clean,write_clean]
  congr 1
  apply congrArg (cleanInput (A := Incidence w))
  funext x
  let d := x ∘ Sum.inl
  let a := x ∘ Sum.inr
  let old := fun j => xor (a j) (value g d j)
  let y := writeMove f (Reversible.swapWord (writeMove g x))
  have left : y ∘ Sum.inl = old := rfl
  have right (j : Fin w) : y (.inr j) = xor (d j) (value f old j) := rfl
  have empty : (∀ j, y (.inr j) = false) ↔ ∀ j, a j = false := by
    constructor
    · intro h
      have eq : value f old = d := by
        funext j
        have hh := h j
        rw [right] at hh
        cases hd : d j <;> cases hf : value f old j <;> simp [hd,hf] at hh ⊢
      have e : old = value g d := (inv old).symm.trans (congrArg (value g) eq)
      intro j
      have h := congrFun e j
      change xor (a j) _ = _ at h
      cases ha : a j <;> cases hv : value g d j <;> simp [ha,hv] at h ⊢
    · intro h
      have e : old = value g d := by funext j; simp [old,h]
      intro j
      simp [right,e,sur d]
  change cleanInput ψ y = cleanInput (ψ ∘ value g) x
  unfold cleanInput
  by_cases h : ∀ j, a j = false
  · have e : old = value g d := by funext j; simp [old,h]
    rw [ite_eq_left (empty.mpr h),ite_eq_left (show ∀ j : Fin w, x (.inr j) = false from h)]
    change ψ (y ∘ Sum.inl) = ψ (value g d)
    rw [left,e]
  · rw [ite_eq_right (fun k => h (empty.mp k)),
      ite_eq_right (show ¬ ∀ j : Fin w, x (.inr j) = false from h)]

/-- Incidence for the binary matrix, in input-major order. -/
def coefficients {w : ℕ} (F : LinearNetwork.Map (Fin w)) (i : Incidence w) : Bool :=
  let p := (finProdFinEquiv : Fin w × Fin w ≃ Incidence w).symm i
  decide (F (Pi.single p.1 1) p.2 = 1)

theorem coefficients_value {w : ℕ} (F : LinearNetwork.Map (Fin w)) :
    value (coefficients F) = LinearNetwork.backward F := by
  funext x
  apply LinearNetwork.encode_inj
  rw [LinearNetwork.encode_backward]
  have expand : LinearNetwork.encode x =
      ∑ i : Fin w, (LinearNetwork.encode x i) • Pi.single i (1 : ZMod 2) := by
    rw [← Finset.univ_sum_single (LinearNetwork.encode x)]
    apply Finset.sum_congr rfl
    intro i _
    funext j
    by_cases h : j=i <;> simp [Pi.single_apply,h]
  conv_rhs => rw [expand,map_sum]
  funext j
  rw [Finset.sum_apply]
  let b := fun i : Fin w => coefficients F (finProdFinEquiv (i,j)) && x i
  let N := ∑ i, (b i).toNat
  have eq : (if N.bodd then (1 : ZMod 2) else 0) = (N : ZMod 2) := by
    rw [← ZMod.natCast_mod N 2,Nat.mod_two_of_bodd]
    cases N.bodd <;> rfl
  change (if N.bodd then (1 : ZMod 2) else 0) = _
  rw [eq]
  change ((∑ i, (b i).toNat : ℕ) : ZMod 2) = _
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  change ((b i).toNat : ZMod 2) = LinearNetwork.encode x i * F (Pi.single i 1) j
  have all (r : ZMod 2) : r = 0 ∨ r = 1 := by decide +revert
  rcases all (F (Pi.single i 1) j) with hz|hz <;>
    cases hx : x i <;> simp [b,coefficients,hz,hx,LinearNetwork.encode]

theorem program_linear {w : ℕ} (F : LinearNetwork.Map (Fin w)) (ψ : Ket (Fin w)) :
    run (program (coefficients F.symm) (coefficients F))
      (relabel (frame w) (cleanInput (cleanInput ψ))) =
      relabel (frame w) (cleanInput (cleanInput (ψ ∘ LinearNetwork.backward F))) := by
  have inv : Function.LeftInverse (value (coefficients F)) (value (coefficients F.symm)) := by
    intro x
    rw [coefficients_value,coefficients_value]
    apply LinearNetwork.encode_inj
    simp [LinearNetwork.encode_backward]
  have sur : Function.RightInverse (value (coefficients F)) (value (coefficients F.symm)) := by
    intro x
    rw [coefficients_value,coefficients_value]
    apply LinearNetwork.encode_inj
    simp [LinearNetwork.encode_backward]
  rw [program_clean _ _ inv sur,coefficients_value]

end
end DepthReduction.Uniform.LinearExitCircuit

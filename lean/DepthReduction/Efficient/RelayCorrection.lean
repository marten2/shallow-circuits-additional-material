module

public import DepthReduction.Efficient.RelayLayout
public import DepthReduction.GraphPhase
public import DepthReduction.LinearWriteFast

public import DepthReduction.Spectator
/-! # Native correction clocks for a coherent Clifford relay -/

@[expose] public section
namespace DepthReduction.Efficient.Relay
open Circuit Seed Seed.Native RecordPhase Circuit.CoherentWrite

set_option synthInstance.maxSize 4096

variable {n : ℕ}

abbrev Pairs (n : ℕ) := PairPort (Coord n)
abbrev Singles (n : ℕ) := SinglePort (Coord n)
abbrev PhasePorts (n : ℕ) := (Pairs n ⊕ Pairs n) ⊕ Singles n
abbrev LivePorts (n : ℕ) := Fin n ⊕ MaskPort n
abbrev Core (n : ℕ) := LivePorts n ⊕ (LivePorts n ⊕ PhasePorts n)

private theorem parallel_action {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype B]
    (p : Program A) (q : Program B) (f : Bits A → ℂ) (g : Bits B → ℂ)
    (a : Bits A → Bits A) (b : Bits B → Bits B)
    (hp : ∀ ψ x, run p ψ x = f x * ψ (a x))
    (hq : ∀ ψ y, run q ψ y = g y * ψ (b y))
    (φ : Ket (A ⊕ B)) (x : Bits A) (y : Bits B) :
    run (parallel p q) φ (Sum.elim x y) = (f x * g y) * φ (Sum.elim (a x) (b y)) := by
  classical
  have split : φ = ∑ z : Bits B, tensor (Spectator.slice φ z) (NativeBank.basis z) := by
    funext v
    have recover : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by
      funext i; cases i <;> rfl
    simp [Finset.sum_apply,tensor,NativeBank.basis,Spectator.slice,mul_ite,recover]
  conv_lhs => rw [← linearRun_apply,split,map_sum]
  simp only [Finset.sum_apply,linearRun_apply,parallel_run,tensor,
    hp,hq,NativeBank.basis,Spectator.slice]
  rw [Finset.sum_eq_single (b y)]
  · simp; ring
  · intro z _ hz; simp [Ne.symm hz]
  · simp

noncomputable def writeMask : Program (LivePorts n) :=
  LinearWriteFast.fanin Prod.fst

noncomputable def phaseLive : Program (LivePorts n) :=
  GraphPhase.ports Prod.fst

-- S on the singleton ports shares the first clock of the CZ circuit.
noncomputable def singleLayer : Layer (Singles n) :=
  ⟨Finset.univ.toList.map Gate.S, List.Pairwise.map _ (fun a b (h : a ≠ b) => by
    simpa [Gate.support] using h) (Finset.nodup_toList _)⟩

private theorem single_action (ψ : Ket (Singles n)) (x : Bits (Singles n)) :
    run [singleLayer] ψ x = (∏ j, rotate (x j)) * ψ x := by
  have eval (qs : List (Singles n)) (φ : Ket (Singles n)) :
      sweep (qs.map Gate.S) φ x = (qs.map (rotate ∘ x)).prod * φ x := by
    induction qs generalizing φ with
    | nil => simp
    | cons j qs ih =>
      simp only [List.map_cons,sweep_cons,ih,List.prod_cons,Gate.act,rotate,Function.comp_apply]
      ring
  change sweep (Finset.univ.toList.map Gate.S) ψ x = _
  rw [eval,Finset.prod_map_toList]
  rfl

/-- Apply both diagonal corrections and compute the bit-flip mask in three
clocks. These operations act on disjoint blocks of the supplied ports. -/
noncomputable def correctionClocks : Program (Core n) :=
  parallel phaseLive (parallel writeMask (parallel (GraphPhase.ports id) [singleLayer]))

theorem correctionClocks_depth : depth (correctionClocks (n := n)) = 3 := rfl

noncomputable def liveFactor (x : Bits (LivePorts n)) : ℂ :=
  ∏ j : MaskPort n, Slots.phase (x (.inr j) && x (.inl j.1))

noncomputable def recordFactor (y : Bits (PhasePorts n)) : ℂ :=
  (∏ j : Pairs n, Slots.phase (y (.inl (.inr j)) && y (.inl (.inl j)))) *
  (∏ j : Singles n, rotate (y (.inr j)))

noncomputable def coreFactor (x : Bits (Core n)) : ℂ :=
  liveFactor (x ∘ Sum.inl) * recordFactor (fun j => x (.inr (.inr j)))

noncomputable def maskWord (x : Bits (Core n)) : Bits (Core n) :=
  Sum.elim (x ∘ Sum.inl) (Sum.elim
    (LinearWriteFast.faninWord Prod.fst (fun j => x (.inr (.inl j))))
    (fun j => x (.inr (.inr j))))

theorem maskWord_involutive : Function.Involutive (maskWord (n := n)) := by
  intro x
  have h := LinearWriteFast.faninWord_involutive
    (Prod.fst : MaskPort n → Fin n) (fun j => x (.inr (.inl j)))
  funext j
  rcases j with j|(j|j)
  · rfl
  · exact congrFun h j
  · rfl

theorem correctionClocks_action (ψ : Ket (Core n)) (x : Bits (Core n)) :
    run correctionClocks ψ x = coreFactor x * ψ (maskWord x) := by
  have records (φ : Ket (PhasePorts n)) (y : Bits (PhasePorts n)) :
      run (parallel (GraphPhase.ports id) [singleLayer]) φ y = recordFactor y * φ y := by
    have h := parallel_action (GraphPhase.ports (id : Pairs n → Pairs n)) [singleLayer]
      (fun v => ∏ j : Pairs n, Slots.phase (v (.inr j) && v (.inl j)))
      (fun v => ∏ j : Singles n, rotate (v j)) id id
      (GraphPhase.ports_action _) single_action φ (y ∘ Sum.inl) (y ∘ Sum.inr)
    have hy : Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) = y := by
      funext j; cases j <;> rfl
    simpa only [id_eq,hy,recordFactor,Function.comp_apply] using h
  have tail (φ : Ket (LivePorts n ⊕ PhasePorts n)) (y : Bits (LivePorts n))
      (z : Bits (PhasePorts n)) :
      run (parallel writeMask (parallel (GraphPhase.ports id) [singleLayer])) φ (Sum.elim y z) =
        recordFactor z * φ (Sum.elim (LinearWriteFast.faninWord Prod.fst y) z) := by
    simpa only [one_mul,id_eq] using parallel_action writeMask
      (parallel (GraphPhase.ports id) [singleLayer]) (fun _ => 1) recordFactor
      (LinearWriteFast.faninWord Prod.fst) id
      (fun θ v => by rw [writeMask,LinearWriteFast.fanin_action]; simp) records φ y z
  have tail' (φ : Ket (LivePorts n ⊕ PhasePorts n)) (y : Bits (LivePorts n ⊕ PhasePorts n)) :
      run (parallel writeMask (parallel (GraphPhase.ports id) [singleLayer])) φ y =
        recordFactor (y ∘ Sum.inr) *
          φ (Sum.elim (LinearWriteFast.faninWord Prod.fst (y ∘ Sum.inl)) (y ∘ Sum.inr)) := by
    have hy : Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) = y := by
      funext j; cases j <;> rfl
    have hh := tail φ (y ∘ Sum.inl) (y ∘ Sum.inr)
    rw [hy] at hh
    exact hh
  have h := parallel_action phaseLive
    (parallel writeMask (parallel (GraphPhase.ports id) [singleLayer]))
    liveFactor (fun y => recordFactor (y ∘ Sum.inr)) id
    (fun y => Sum.elim (LinearWriteFast.faninWord Prod.fst (y ∘ Sum.inl)) (y ∘ Sum.inr))
    (GraphPhase.ports_action _) tail' ψ (x ∘ Sum.inl) (x ∘ Sum.inr)
  have hx : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
    funext j; cases j <;> rfl
  rw [hx] at h
  exact h

abbrev RelayRegister (n : ℕ) := Register n ⊕ Core n

theorem relay_width :
    Fintype.card (RelayRegister n) = 12 * n^2 + 10 * n := by
  have axes : Fintype.card Axis = 2 := rfl
  simp only [RelayRegister,Core,Register,LivePorts,MaskPort,PhasePorts,Pairs,Singles,
    PairPort,SinglePort,Coord,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,axes]
  ring

/-- Compile all record copies, including the masks and the S/CZ roles, into one layer. -/
def roleSource (p : Program (Fin n)) : Core n → Option (Coord n)
  | .inl (.inl _) | .inr (.inl (.inl _)) => none
  | .inl (.inr r) => zSource p r
  | .inr (.inl (.inr r)) => xSource p r
  | .inr (.inr (.inl (.inl r))) => pairLeft (correctionPhase p) r
  | .inr (.inr (.inl (.inr r))) => pairRight (correctionPhase p) r
  | .inr (.inr (.inr r)) => singleSource (correctionPhase p) r

noncomputable def copyRoles (p : Program (Fin n)) : Layer (RelayRegister n) :=
  Scatter.layer ((·.map recordWire) ∘ roleSource p)

abbrev FlipPorts (n : ℕ) := Fin n ⊕ (Fin n ⊕ (MaskPort n ⊕ (MaskPort n ⊕ PhasePorts n)))

/-- The mask is the source for the last, one-to-one CNOT layer. -/
def flipLayout : Core n ≃ FlipPorts n where
  toFun
    | .inl (.inl i) => .inr (.inl i)
    | .inl (.inr z) => .inr (.inr (.inl z))
    | .inr (.inl (.inl m)) => .inl m
    | .inr (.inl (.inr x)) => .inr (.inr (.inr (.inl x)))
    | .inr (.inr r) => .inr (.inr (.inr (.inr r)))
  invFun
    | .inl m => .inr (.inl (.inl m))
    | .inr (.inl i) => .inl (.inl i)
    | .inr (.inr (.inl z)) => .inl (.inr z)
    | .inr (.inr (.inr (.inl x))) => .inr (.inl (.inr x))
    | .inr (.inr (.inr (.inr r))) => .inr (.inr r)
  left_inv := by rintro ((i|z)|((m|x)|r)) <;> rfl
  right_inv := by rintro (m|(i|(z|(x|r)))) <;> rfl

def flipSource : Fin n ⊕ (MaskPort n ⊕ (MaskPort n ⊕ PhasePorts n)) → Option (Fin n)
  | .inl i => some i
  | .inr _ => none

noncomputable def flipLayer : Layer (Core n) :=
  (Scatter.layer flipSource).rename flipLayout.symm.toEmbedding

def flipWord (x : Bits (Core n)) : Bits (Core n) :=
  Sum.elim
    (Sum.elim (fun i => xor (x (.inl (.inl i))) (x (.inr (.inl (.inl i)))))
      (fun j => x (.inl (.inr j)))) (x ∘ Sum.inr)

theorem flipWord_involutive : Function.Involutive (flipWord (n := n)) := by
  intro x
  funext j
  rcases j with (i|z)|r <;> simp [flipWord]

theorem flipLayer_action (ψ : Ket (Core n)) (x : Bits (Core n)) :
    sweep flipLayer.gates ψ x = ψ (flipWord x) := by
  have relabel_back : relabel flipLayout.symm (relabel flipLayout ψ) = ψ := by
    funext v
    apply congrArg ψ
    funext j
    simp [Function.comp_def]
  rw [← relabel_back]
  change sweep (List.map (Gate.rename flipLayout.symm.toEmbedding) (Scatter.layer flipSource).gates)
    (relabel flipLayout.symm (relabel flipLayout ψ)) x = _
  rw [rename_sweep]
  change sweep (Scatter.layer flipSource).gates (relabel flipLayout ψ) (x ∘ flipLayout.symm) =
    (relabel flipLayout.symm (relabel flipLayout ψ)) (flipWord x)
  rw [Scatter.layer_act,relabel_back]
  apply congrArg ψ
  funext j
  rcases j with ((i|z)|((m|a)|r)) <;> simp [Scatter.copyWord,flipWord,flipLayout,flipSource]

/-- The five clocks after the two Bell clocks. -/
noncomputable def correctProgram (p : Program (Fin n)) : Program (RelayRegister n) :=
  [copyRoles p] ++ parallel [] (correctionClocks ++ [flipLayer])

theorem correctProgram_depth (p : Program (Fin n)) : depth (correctProgram p) = 5 := rfl

/-- Pointwise action of the native program on arbitrary work inputs. -/
theorem correctProgram_action (p : Program (Fin n)) (ψ : Ket (RelayRegister n))
    (r : Bits (Register n)) (x : Bits (Core n)) :
    run (correctProgram p) ψ (Sum.elim r x) =
      coreFactor (flipWord x) *
        ψ (Scatter.copyWord ((·.map recordWire) ∘ roleSource p)
          (Sum.elim r (maskWord (flipWord x)))) := by
  rw [correctProgram,run_append]
  change Spectator.rightSlice (run (parallel [] _) (run [copyRoles p] ψ)) r x = _
  rw [Spectator.parallel_right_slice,run_append,run_singleton,flipLayer_action,correctionClocks_action]
  simp only [Spectator.rightSlice,run_singleton,copyRoles,Scatter.layer_act]

end DepthReduction.Efficient.Relay

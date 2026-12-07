module

public import DepthReduction.Exact.RadixNode
public import DepthReduction.Uniform.ShorCountPrepRadix

/-! # Deterministic carry and output routing in a radix node

The column circuit is reused at each digit. The wire embeddings, the
public output copy, and the reversal are determined by the node shape. -/

@[expose] public section

namespace DepthReduction.Uniform.ShorRadixNodeProgram

open Circuit NativeBank Exact.RadixNode Exact.RadixColumn Exact.SumCosetPrep

noncomputable section

def columnPorts {b r : ℕ} (i : Fin r) : StateWire b ↪ Core b r :=
  ⟨port i,port_injective i⟩

def digitStep {b r : ℕ} (i : Fin r) : Equiv.Perm (Core b r → Bool) := by
  let move := placedMove (columnPorts (b:=b) i) localMove
  have involutive : Function.Involutive move := by
    intro x
    funext j
    by_cases hit : j ∈ Set.range (columnPorts (b:=b) i)
    · obtain ⟨a,rfl⟩ := hit
      have h : move (move x) ∘ columnPorts i = x ∘ columnPorts i := by
        have applyMove (u : Core b r → Bool) : move u ∘ columnPorts i = localMove (u ∘ columnPorts i) :=
          placedMove_on (columnPorts i) localMove u
        rw [applyMove,applyMove,localMove_involutive]
      exact congrFun h a
    · exact (placedMove_off _ _ _ j hit).trans (placedMove_off _ _ _ j hit)
  exact ⟨move,move,involutive,involutive⟩

theorem digitStep_isStep {b r : ℕ} (i : Fin r) : IsStep i (digitStep (b:=b) i) :=
  ⟨placedMove_on (columnPorts i) localMove,placedMove_off (columnPorts i) localMove⟩

def digitProgram {b r : ℕ} {A : Type} [DecidableEq A] (i : Fin r)
    (p : Program (StateWire b ⊕ A)) : Program (Core b r ⊕ A) :=
  placedProgram (columnPorts i) p

theorem digitProgram_gates {b r : ℕ} {A : Type} [DecidableEq A] (i : Fin r)
    (p : Program (StateWire b ⊕ A)) :
    digitProgram i p = p.map (Layer.rename ((columnPorts i).sumMap (Function.Embedding.refl A))) :=
  placedProgram_eq_rename (columnPorts i) p

theorem digitProgram_exact {b r : ℕ} {A : Type} [DecidableEq A] (i : Fin r)
    (p : Program (StateWire b ⊕ A)) (ρ : Ket A)
    (hp : ∀ ψ, run p (tensor ψ ρ) = tensor (result ψ) ρ) (ψ : Ket (Core b r)) :
    run (digitProgram i p) (tensor ψ ρ) = tensor (ψ ∘ (digitStep i).symm) ρ :=
  placedProgram_exact (columnPorts i) p localMove ρ hp ψ

def compute {b : ℕ} (r : ℕ) {A : Type} [DecidableEq A]
    (p : Program (StateWire b ⊕ A)) : Program (Core b r ⊕ A) :=
  prefixProgram (Core b r ⊕ A) (fun i : Fin r => digitProgram i p) r

def program {b : ℕ} (r : ℕ) {A : Type} [DecidableEq A]
    (p : Program (StateWire b ⊕ A)) : Program ((Digits b r ⊕ Output b r) ⊕ (Scratch b r ⊕ A)) :=
  xorProgram (compute r p) (fun j : Output b r => resultWire j.1 j.2)

theorem program_depth {b : ℕ} (r : ℕ) {A : Type} [DecidableEq A]
    (p : Program (StateWire b ⊕ A)) :
    depth (program r p) ≤ 5*(r*depth p)+1 := by
  have computeBound := prefix_depth (fun i : Fin r => digitProgram i p) (depth p)
    (fun i => (placedProgram_depth (columnPorts i) p).le) r
  exact (xorProgram_depth _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ computeBound) _)

theorem program_exact {b : ℕ} (r : ℕ) {A : Type} [DecidableEq A]
    (p : Program (StateWire b ⊕ A)) (ρ : Ket A)
    (hp : ∀ ψ, run p (tensor ψ ρ) = tensor (result ψ) ρ)
    (ψ : Ket (Digits b r ⊕ Output b r)) :
    run (program r p) (tensor ψ (tensor (basis (fun _ : Scratch b r => false)) ρ)) =
      tensor (ψ ∘ radixMove) (tensor (basis (fun _ : Scratch b r => false)) ρ) := by
  let g := fun i : Fin r => digitStep (b:=b) i
  have readout := xorProgram_exact (compute r p) (prefixPerm g r)
    (fun j : Output b r => resultWire j.1 j.2) ρ
    (prefix_exact (fun i : Fin r => digitProgram i p) g ρ (fun i => digitProgram_exact i p ρ hp) r) ψ
  change run (program r p) _ = _ at readout
  rw [readout,schedule_result g digitStep_isStep]

abbrev digitWidth (b r : ℕ) : ℕ := r*(2^b*b)
abbrev carryWidth (b r : ℕ) : ℕ := (r+1)*b
abbrev outputWidth (b r : ℕ) : ℕ := r*b
abbrev coreWidth (b r : ℕ) : ℕ := digitWidth b r+(carryWidth b r+outputWidth b r)

def digitChart (b r : ℕ) : Digits b r ≃ Fin (digitWidth b r) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

def coreChart (b r : ℕ) : Core b r ≃ Fin (coreWidth b r) :=
  let scratchChart := (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv
  (Equiv.sumCongr (digitChart b r) scratchChart).trans finSumFinEquiv

theorem coreChart_digit {b r : ℕ} (i : Fin r) (row : Fin (2^b)) (j : Fin b) :
    (coreChart b r (.inl (i,row,j))).val = i.val*(2^b*b)+row.val*b+j.val := by
  change j.val+b*row.val+(2^b*b)*i.val = _
  ring

theorem coreChart_carry {b r : ℕ} (i : Fin (r+1)) (j : Fin b) :
    (coreChart b r (carryWire i j)).val = digitWidth b r+i.val*b+j.val := by
  change digitWidth b r+(j.val+b*i.val) = _
  ring

theorem coreChart_result {b r : ℕ} (i : Fin r) (j : Fin b) :
    (coreChart b r (resultWire i j)).val = digitWidth b r+carryWidth b r+i.val*b+j.val := by
  change digitWidth b r+(carryWidth b r+(j.val+b*i.val)) = _
  ring

theorem columnPorts_input {b r : ℕ} (i : Fin r) (row : Fin (2^b+1)) (j : Fin b) :
    (coreChart b r (columnPorts i (.inl (row,j)))).val =
      if row.val = 0 then digitWidth b r+i.val*b+j.val
      else i.val*(2^b*b)+(row.val-1)*b+j.val := by
  refine Fin.cases ?_ (fun a => ?_) row
  · simp [columnPorts,port,inputPort,coreChart_carry]
  · have h : a.succ.val ≠ 0 := by simp
    rw [ite_eq_right h]
    change (coreChart b r (.inl (i,a,j))).val = _
    rw [coreChart_digit]
    simp

end

end DepthReduction.Uniform.ShorRadixNodeProgram

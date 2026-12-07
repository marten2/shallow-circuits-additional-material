module

public import DepthReduction.NativeSlots
public import DepthReduction.Spectator

/-! # Exact independence of the placed copy encoder from slot order

When only the designated head contains data, the encoded output depends
on the parity of all slots. This permits moving the preparation head
along with the encoder to the source-emitted slot order, even when that
head is entangled with the rest of the merge.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit NativeSlots

noncomputable section

private theorem slotParity_mod (k : ℕ) (x : Wire k → Bool) :
    (Slots.parity k (bits k x)).toNat = (∑ i : Wire k, (x i).toNat) % 2 := by
  induction k with
  | zero =>
    change (x ()).toNat = (∑ i : Unit, (x i).toNat) % 2
    cases h : x () <;> simp [h]
  | succ k ih =>
    let head := x (.inl ())
    let sub := x ∘ Sum.inr
    let tail := Slots.parity k (bits k sub)
    have parity : tail.toNat = (∑ i : Wire k, (sub i).toNat) % 2 := ih sub
    change (head ^^ tail).toNat = (∑ i : Unit ⊕ Wire k, (x i).toNat) % 2
    rw [Fintype.sum_sum_type]
    change (head ^^ tail).toNat =
      ((∑ i : Unit, (x (.inl i)).toNat) + ∑ i : Wire k, (sub i).toNat) % 2
    simp only [Fintype.sum_unique]
    change (head ^^ tail).toNat = (head.toNat + ∑ i : Wire k, (sub i).toNat) % 2
    rw [Nat.add_mod,← parity]
    cases head <;> cases tail <;> decide

theorem slotParity_permutation (k : ℕ) (e : Equiv.Perm (Wire k)) (x : Wire k → Bool) :
    Slots.parity k (bits k (x ∘ e)) = Slots.parity k (bits k x) := by
  have inject : Function.Injective Bool.toNat := by intro a b eq; cases a <;> cases b <;> simp_all
  apply inject
  rw [slotParity_mod,slotParity_mod]
  exact congrArg (· % 2) (Equiv.sum_comp e fun i => (x i).toNat)

/-- An arbitrary joint head and spectator state with the added destinations
initialized to zero. -/
def encoderLiveInput {R : Type} (k : ℕ) (f : Bool → (R → Bool) → ℂ) : Ket (Wire k ⊕ R) :=
  fun x => input k (fun b => f b (x ∘ Sum.inr)) (x ∘ Sum.inl)

theorem copyEncoder_entangled (k : ℕ) {R : Type} [Fintype R] [DecidableEq R]
    (f : Bool → (R → Bool) → ℂ) (x : Wire k ⊕ R → Bool) :
    run (parallel (encode k) ([] : Program R)) (encoderLiveInput k f) x =
      Slots.scale ^ k * f (Slots.parity k (bits k (x ∘ Sum.inl))) (x ∘ Sum.inr) := by
  have sliced := congrArg (fun r : Ket (Wire k) => r (x ∘ Sum.inl))
    (Spectator.parallel_slice (encode k) (encoderLiveInput k f) (x ∘ Sum.inr))
  have coords : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
    funext w
    cases w <;> rfl
  change run (parallel (encode k) []) (encoderLiveInput k f) (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr)) =
    run (encode k) (input k fun b => f b (x ∘ Sum.inr)) (x ∘ Sum.inl) at sliced
  rw [coords,encode_exact] at sliced
  rw [sliced]
  exact Slots.encode_apply k _ _

/-- Renaming the prepared head and the encoder together does not change the
full output vector on the clean-destination sector. No assumption is made
about entanglement with the spectator register. -/
theorem copyEncoder_aligned (k : ℕ) {R : Type} [Fintype R] [DecidableEq R]
    (e : Equiv.Perm (Wire k)) (f : Bool → (R → Bool) → ℂ) :
    let route := Equiv.sumCongr e (Equiv.refl R)
    let p := parallel (encode k) ([] : Program R)
    run (p.map (Layer.rename route.toEmbedding)) (relabel route (encoderLiveInput k f)) =
      run p (encoderLiveInput k f) := by
  dsimp only
  rw [rename_run]
  funext x
  change run (parallel (encode k) []) (encoderLiveInput k f)
      (x ∘ Equiv.sumCongr e (Equiv.refl R)) =
    run (parallel (encode k) []) (encoderLiveInput k f) x
  rw [copyEncoder_entangled,copyEncoder_entangled]
  change Slots.scale ^ k * f (Slots.parity k (bits k ((x ∘ Sum.inl) ∘ e))) (x ∘ Sum.inr) =
    Slots.scale ^ k * f (Slots.parity k (bits k (x ∘ Sum.inl))) (x ∘ Sum.inr)
  rw [slotParity_permutation]

end

end DepthReduction.Uniform.TerminalMergeReceiver

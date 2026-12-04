module

public import DepthReduction.SeedTranscriptScalar
public import DepthReduction.SeedRoundState

/-! # Native return of the final live data and record-controlled correction -/

@[expose] public section
namespace DepthReduction.Seed.Native.Spatial.ExitReadout
open Bank Circuit NativeBank Spatial
noncomputable section
variable {n : ℕ} (p : Program (Fin n))
local notation "W" => Physical n p.length

/-- Physical output address of a live logical qubit, including the empty source. -/
def endPort (q : Fin n) : W :=
  if h : p.length = 0 then .inl q else .inr (.inl (⟨p.length-1,by omega⟩,live p[p.length-1] q))

/-- Before the final SWAP the fresh record contains the previous logical
readout. The live port contains the logical output. -/
def backWord (out : Word n) (r : Fresh n p.length → Bool) : W → Bool :=
  let y := Sum.elim out r
  if h : p.length = 0 then y else
    let e := finalPorts p ⟨p.length-1,by omega⟩
    overwrite e y (Reversible.swapWord (y ∘ e))

theorem bringBack_exact (φ : Ket W) (out : Word n) (r : Fresh n p.length → Bool) :
    run (bringBack p) φ (Sum.elim out r) = φ (backWord p out r) := by
  unfold bringBack backWord
  split
  · rfl
  · rw [placed_slice,Reversible.swap_action]

theorem end_value (out : Word n) (r : Fresh n p.length → Bool) :
    finalWord p (backWord p out r) = out := by
  funext q; unfold finalWord backWord
  split
  · rfl
  · rename_i h
    let e := finalPorts p ⟨p.length-1,by omega⟩
    exact overwrite_at e (Sum.elim out r) (Reversible.swapWord ((Sum.elim out r) ∘ e)) (.inr q)

theorem fixed (r : Fresh n p.length → Bool) (x y : Word n) (w : W) (no : ∀ q, endPort p q ≠ w) :
    backWord p x r w = backWord p y r w := by
  unfold backWord
  split
  · rename_i h
    rcases w with b|b
    · exact False.elim (no b (by simp [endPort,h]))
    · rfl
  · rename_i h
    let e := finalPorts p ⟨p.length-1,by omega⟩
    by_cases hit : w ∈ Set.range e
    · obtain ⟨q|q,rfl⟩ := hit
      · change overwrite e _ _ (e (.inl q)) = overwrite e _ _ (e (.inl q))
        rw [overwrite_at,overwrite_at]; rfl
      · exact False.elim (no q (by simp [endPort,h,e,finalPorts]))
    · change overwrite e _ _ w = overwrite e _ _ w
      rw [overwrite_else _ _ _ _ hit,overwrite_else _ _ _ _ hit]
      rcases w with q|q
      · exact False.elim (hit ⟨.inl q,rfl⟩)
      · rfl

private theorem end_producer (q : Fin n) : producer (endPort p q) = some (p.length,q) := by
  unfold endPort; split
  · rename_i h; simp [producer,h]
  · rename_i h
    have last : p.length-1+1 = p.length := by omega
    unfold live; split <;> simp [producer,last]

theorem fixed_mu (r : Fresh n p.length → Bool) (x y : Word n) (i : Link p) :
    μAt p (backWord p x r) i = μAt p (backWord p y r) i := by
  apply fixed
  intro q eq
  have bad := (end_producer p q).symm.trans (congrArg producer eq)
  cases bad

theorem fixed_nu (r : Fresh n p.length → Bool) (x y : Word n) (i : Link p) :
    νAt p (backWord p x r) i = νAt p (backWord p y r) i := by
  apply fixed
  intro q eq
  have same := (end_producer p q).symm.trans ((congrArg producer eq).trans (producer_upstream p i))
  exact Nat.ne_of_lt i.1.isLt (congrArg Prod.fst (Option.some.inj same)).symm

theorem fixed_none (r : Fresh n p.length → Bool) (x y : Word n) (w : W) (stable : producer w = none) :
    backWord p x r w = backWord p y r w := by
  apply fixed; intro q eq
  have h := (end_producer p q).symm.trans ((congrArg producer eq).trans stable)
  contradiction

theorem bySlot (r : Fresh n p.length → Bool) (x y : Word n) (j : Fin p.length) (w : Stage n)
    (no : ∀ q, live (p.get j) q ≠ w) :
    rawSlot p (backWord p x r) j w = rawSlot p (backWord p y r) j w := by
  apply fixed; intro q eq
  unfold endPort at eq
  split at eq
  · cases eq
  · obtain ⟨ej,ew⟩ := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj eq))
    exact no q (ej ▸ ew)

theorem fixed_aux (r : Fresh n p.length → Bool) (x y : Word n) (j : Fin p.length) :
    auxBit p (backWord p x r) j = auxBit p (backWord p y r) j := by
  funext i; unfold auxBit; split
  · apply bySlot; intro q; unfold live; split <;> simp
  · rfl

theorem fixed_label (r : Fresh n p.length → Bool) (x y : Word n) (j : Fin p.length) :
    rawLabel p (backWord p x r) j = rawLabel p (backWord p y r) j := by
  funext i
  simp only [rawLabel,fixed_mu p r x y,fixed_nu p r x y]
  rw [fixed_none p r x y (labelPort p (j,i)) rfl]

theorem fixed_terminal (r : Fresh n p.length → Bool) (x : Word n) :
    terminalBits p (backWord p x r) = r ∘ outputPort p.length := by
  funext i
  unfold terminalBits backWord
  split
  · rfl
  · rename_i h
    apply overwrite_else
    rintro ⟨q|q,eq⟩ <;> cases eq

theorem fixed_idle_dummy (r : Fresh n p.length → Bool) (x y : Word n) (j : Fin p.length) (q : Fin n) :
    rawSlot p (backWord p x r) j (.inr (.inr (.inl q))) =
      rawSlot p (backWord p y r) j (.inr (.inr (.inl q))) := fixed_none p r x y _ rfl

theorem fixed_idle_rails (r : Fresh n p.length → Bool) (x y : Word n) (j : Fin p.length) (q : Fin n)
    (idle : (ofPhysical (p.get j)).rotation q = .identity) (w : Rails) :
    rawSlot p (backWord p x r) j (.inr (.inl (q,w))) =
      rawSlot p (backWord p y r) j (.inr (.inl (q,w))) := by
  apply bySlot
  intro b eq
  unfold live at eq; split at eq
  · cases eq
  · obtain ⟨rfl,_⟩ := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj eq))
    contradiction

def extendWord (a : Fin p.length → Word n) (j : ℕ) : Word n :=
  if h : j < p.length then a ⟨j,h⟩ else fun _ => false

def μWord (y : W → Bool) := extendWord p (fun j q => μAt p y (j,q))
def νWord (y : W → Bool) := extendWord p (fun j q => νAt p y (j,q))
def dWord (y : W → Bool) := extendWord p (auxBit p y)

end
end DepthReduction.Seed.Native.Spatial.ExitReadout

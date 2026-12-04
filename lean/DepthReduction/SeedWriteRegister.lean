module

public import DepthReduction.SeedClockWrites
public import DepthReduction.SeedPlacedKernels

/-! # Splitting the physical seed into Fourier registers and remaining wires -/

@[expose] public section
namespace DepthReduction.Seed.Native.Spatial
open Circuit Bank Circuit.CutKernel Slots

abbrev CoreStage (n : ℕ) := Pair n ⊕ ((Fin n × Rails) ⊕ (Fin n ⊕ Pair n))
abbrev Core (n D : ℕ) := Fin n ⊕ (Fin D × CoreStage n)
noncomputable instance coreEq (n D : ℕ) : DecidableEq (Core n D) := Classical.decEq _

abbrev Writes (n D : ℕ) := Fin D × Coord n

def coreStage : CoreStage n → Stage n
  | .inl a => .inl a
  | .inr (.inl r) => .inr (.inl r)
  | .inr (.inr (.inl q)) => .inr (.inr (.inl q))
  | .inr (.inr (.inr s)) => .inr (.inr (.inr (.inl s)))

def corePort : Core n D → Physical n D
  | .inl q => .inl q
  | .inr (j,r) => .inr (.inl (j,coreStage r))

def writePort (v : Writes n D) : Physical n D := .inr (.inl (v.1,writeAt v.2))

def splitRegister (n D : ℕ) : (Core n D ⊕ (Writes n D ⊕ Coord n)) ≃ Physical n D where
  toFun := Sum.elim corePort (Sum.elim writePort (fun i => .inr (.inr (coordinate i))))
  invFun
    | .inl q => .inl (.inl q)
    | .inr (.inr i) => .inr (.inr (coordinate.symm i))
    | .inr (.inl (j,.inl a)) => .inl (.inr (j,.inl a))
    | .inr (.inl (j,.inr (.inl r))) => .inl (.inr (j,.inr (.inl r)))
    | .inr (.inl (j,.inr (.inr (.inl q)))) => .inl (.inr (j,.inr (.inr (.inl q))))
    | .inr (.inl (j,.inr (.inr (.inr (.inl s))))) => .inl (.inr (j,.inr (.inr (.inr s))))
    | .inr (.inl (j,.inr (.inr (.inr (.inr i))))) => .inr (.inl (j,coordinate.symm i))
  left_inv := by
    rintro ((q|⟨j,a|(r|(q|s))⟩)|(⟨j,i⟩|i)) <;> simp [corePort,coreStage,writePort,writeAt]
  right_inv := by
    rintro (q|(⟨j,a|(r|(q|(s|i)))⟩|i)) <;> simp [corePort,coreStage,writePort,writeAt]

def assemble (c : Core n D → Bool) (t : Fin D → Coord n → Bool) (o : Coord n → Bool) : Bits (Physical n D) :=
  Sum.elim c (Sum.elim (Function.uncurry t) o) ∘ (splitRegister n D).symm

private theorem assemble_at (c t o) (w : Core n D ⊕ (Writes n D ⊕ Coord n)) :
    assemble c t o (splitRegister n D w) = Sum.elim c (Sum.elim (Function.uncurry t) o) w := by
  unfold assemble; simp

@[simp] theorem assemble_core (c t o) (w : Core n D) : assemble c t o (corePort w) = c w :=
  assemble_at c t o (.inl w)

@[simp] theorem assemble_write (c t o) (j : Fin D) (i : Coord n) :
    assemble c t o (writePort (j,i)) = t j i :=
  assemble_at c t o (.inr (.inl (j,i)))

@[simp] theorem assemble_out (c : Core n D → Bool) (t o) (i : Coord n) :
    assemble c t o (.inr (.inr (coordinate i))) = o i :=
  assemble_at c t o (.inr (.inr i))

def wordSplit (n D : ℕ) : ((Core n D → Bool) × (Fin D → Coord n → Bool) × (Coord n → Bool)) ≃
    Bits (Physical n D) where
  toFun := fun z => assemble z.1 z.2.1 z.2.2
  invFun := fun x => (x ∘ corePort,fun j i => x (writePort (j,i)),fun i => x (.inr (.inr (coordinate i))))
  left_inv := by intro a; ext <;> simp
  right_inv := by
    intro x; funext w
    obtain ⟨i,rfl⟩ := (splitRegister n D).surjective w
    rcases i with w|(⟨j,i⟩|i)
    · exact assemble_core ..
    · exact assemble_write ..
    · exact assemble_out ..

theorem sum_register (F : Bits (Physical n D) → ℂ) :
    ∑ x, F x = ∑ c, ∑ t, ∑ o, F (assemble c t o) := by
  rw [← Equiv.sum_comp (wordSplit n D) F]
  simp only [Fintype.sum_prod_type,wordSplit,Equiv.coe_fn_mk]

variable (p : Program (Fin n))

def base (c : Core n p.length → Bool) : Bits (Physical n p.length) :=
  assemble c (fun _ _ => false) (fun _ => false)

theorem assemble_inputs (c t o) : withWrites p (base p c) (extendWrites t) o = assemble c t o := by
  funext w
  obtain ⟨i,rfl⟩ := (splitRegister n p.length).surjective w
  rcases i with w|(⟨j,i⟩|i)
  · change withWrites p _ _ _ (corePort w) = _
    rw [show splitRegister n p.length (.inl w) = corePort w from rfl,assemble_core]
    have stay : withWrites p (base p c) (extendWrites t) o (corePort w) = base p c (corePort w) := by
      rcases w with q|⟨j,a|(⟨q,(a|b)⟩|(q|s))⟩ <;> first | rfl | cases a <;> rfl | cases b <;> rfl
    rw [stay]; exact assemble_core ..
  · change withWrites p _ _ _ (writePort (j,i)) = assemble _ _ _ (writePort (j,i))
    rw [assemble_write]; simp [writePort,writeAt,withWrites,unname,extendWrites]
  · change withWrites p _ _ _ (.inr (.inr (coordinate i))) = assemble _ _ _ (.inr (.inr (coordinate i)))
    simp [withWrites,unname]

noncomputable def element (s : Finset W) [DecidableEq W] (x y : Bits W) (w : W) : ℂ :=
  if w ∈ s then scale * Slots.phase (x w && y w) else if y w = x w then 1 else 0

def written (y : Bits (Physical n p.length)) (j : Fin p.length) (i : Coord n) := y (writePort (j,i))
def terminalBits (y : Bits (Physical n p.length)) (i : Coord n) := y (.inr (.inr (coordinate i)))

noncomputable def coreEntries (c : Core n p.length → Bool) (y : Bits (Physical n p.length)) :=
  ∏ w : Core n p.length, element (crossed (transition p) (p.length+1)) (base p c) y (corePort w)

noncomputable def hWeight (a b : Coord n → Bool) : ℂ := ∏ i, scale * Slots.phase (b i && a i)

theorem entries_split (c t o) (y : Bits (Physical n p.length)) :
    entries (crossed (transition p) (p.length+1)) (assemble c t o) y =
      coreEntries p c y * (∏ j, hWeight (t j) (written p y j)) *
        (if terminalBits p y = o then 1 else 0) := by
  classical
  let S := crossed (transition p) (p.length+1)
  have wr (j : Fin p.length) (i : Coord n) : writePort (j,i) ∈ S := by
    have lt := j.isLt
    simp [S,crossed,transition,writePort,writeAt,unname]
  have final (i : Coord n) : (Sum.inr (.inr (coordinate i)) : Physical n p.length) ∉ S := by
    simp [S,crossed,transition,unname]
  change (∏ w, element S (assemble c t o) y w) = _
  rw [← (splitRegister n p.length).prod_comp (element S (assemble c t o) y)]
  rw [Fintype.prod_sum_type]
  conv_lhs => rhs; rw [Fintype.prod_sum_type]
  have same (w : Core n p.length) : element S (assemble c t o) y (corePort w) =
      element S (base p c) y (corePort w) := by simp [element,base]
  change (∏ w, element S (assemble c t o) y (corePort w)) * ((∏ j : Writes n p.length,
    element S (assemble c t o) y (writePort j)) * ∏ i : Coord n, element S (assemble c t o) y (.inr (.inr (coordinate i)))) = _
  rw [Fintype.prod_prod_type]
  simp only [same]
  simp only [mul_assoc,element,wr,ite_true,final,ite_false,assemble_out,assemble_write,
    Finset.prod_ite_zero,Finset.mem_univ,true_implies,Finset.prod_const_one]
  simp only [coreEntries,element,S,terminalBits,written,hWeight,funext_iff,Bool.and_comm,base,assemble_core]

end DepthReduction.Seed.Native.Spatial

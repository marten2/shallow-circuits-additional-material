module

public import DepthReduction.Uniform.ShorManySumRadixValue

/-! # Physical preparation of the two radix addends -/

@[expose] public section

namespace DepthReduction.Uniform.ShorManySumRadixPrepare

open Circuit NativeBank ShorManySumRadixScatter
open Exact.CatalyticQFT ShorManySumRadixValue
open Exact.SubtractionPreparation (Words)
open ShorResidueSource (residuePlaced_basis residueScatter_basis)
open Exact.VasconcelosWideCircuit (relabel_basis)
open Manuscript.Pair (placeProg placeProg_depth)
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

noncomputable section

abbrev Digits (r n : ℕ) := DigitOutputs (digitCount r n) (digitBits r)
abbrev Packed (r n : ℕ) := Words (PackedWidth (digitCount r n) (digitBits r))
abbrev Occ (r n : ℕ) := Fin (occurrenceWidth r n)
abbrev LocalInput (r : ℕ) := Fin r × (Fin (digitBits r) × Fin (2^digitBits r))
abbrev LocalOutput (r : ℕ) := Bool × Fin (digitBits r)
abbrev Local (r w : ℕ) := (LocalInput r ⊕ LocalOutput r) ⊕ Fin w
abbrev Frame (r n w : ℕ) := (Fin (r*n) ⊕ Occ r n) ⊕ ((Digits r n ⊕ Packed r n) ⊕ (Fin (digitCount r n) × Fin w))

/-- The low and high halves of the exact count, in the order consumed by
`ShorManySumRadixPack.digitChart`. -/
def digitCountBit (r : ℕ) (x : LocalInput r → Bool) (j : LocalOutput r) : Bool :=
  let a := ∑ row : Fin r, ∑ bit : Fin (digitBits r), ∑ q : Fin (2^digitBits r), (x (row,bit,q)).toNat
  (if j.1 then a/2^digitBits r else a%2^digitBits r).testBit j.2.val

/-- Remaining local primitive. The input may be arbitrary and the digit
output may already contain bits. Only the private work starts and ends
at zero; the equality is phase-exact. -/
structure CountSite (r w D : ℕ) where
  program : Program (Local r w)
  depth_le : depth program ≤ D
  basis_exact (x : LocalInput r → Bool) (y : LocalOutput r → Bool) :
    run program (basis (Sum.elim (Sum.elim x y) (fun _ => false))) =
      basis (Sum.elim (Sum.elim x (fun j => xor (y j) (digitCountBit r x j))) (fun _ => false))

/-- The scatter sees row-major input and digit-major occurrences. -/
def scatterPorts (r n w : ℕ) : Fin (r*n+occurrenceWidth r n) ↪ Frame r n w :=
  finSumFinEquiv.symm.toEmbedding.trans Function.Embedding.inl

/-- The packer shares the count output bank and the packed output words. -/
def packPorts (r n w : ℕ) :
    Fin (ShorManySumRadixPack.digitWidth (digitCount r n) (digitBits r)+
      ShorManySumRadixPack.packedWidth (digitCount r n) (digitBits r)) ↪ Frame r n w :=
  (ShorManySumRadixPack.layout (digitCount r n) (digitBits r)).symm.toEmbedding.trans
    (Function.Embedding.inl.trans Function.Embedding.inr)

/-- Each count site uses exactly its own occurrences, digit word, and
private work. -/
def countPorts (r n w : ℕ) : (Σ _ : Fin (digitCount r n), Local r w) ↪ Frame r n w where
  toFun
    | ⟨d,.inl (.inl (row,j,q))⟩ => .inl (.inr (occurrenceIndex d row j q))
    | ⟨d,.inl (.inr out)⟩ => .inr (.inl (.inl (d,out)))
    | ⟨d,.inr tmp⟩ => .inr (.inr (d,tmp))
  inj' := by
    rintro ⟨d,(⟨row,j,q⟩|out)|tmp⟩ ⟨e,(⟨row',j',q'⟩|out')|tmp'⟩ eq
    · have flat := Sum.inr.inj (Sum.inl.inj eq)
      change finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (d,row),j),q) =
        finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (e,row'),j'),q') at flat
      obtain ⟨inner,rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective flat)
      obtain ⟨pair,rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective inner)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective pair)
      rfl
    · cases eq
    · cases eq
    · cases eq
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj eq)))
      rfl
    · cases Sum.inr.inj eq
    · cases eq
    · cases Sum.inr.inj eq
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj eq))
      rfl

/-- All digit sites run in parallel using the exact same count program. -/
@[no_expose] def countBank {r n w D : ℕ} (p : CountSite r w D) : Program (Frame r n w) :=
  FamilyPreparation.program (fun _ : Fin (digitCount r n) => Local r w) (countPorts r n w)
    (List.finRange _) (List.nodup_finRange _) (fun _ => p.program)

def scatterStage (r n w : ℕ) : Program (Frame r n w) :=
  placeProg (scatterPorts r n w) (ShorManySumRadixScatter.program r n)

def packStage (r n w : ℕ) : Program (Frame r n w) :=
  placeProg (packPorts r n w) (ShorManySumRadixPack.program (digitCount r n) (digitBits r))

/-- Load, count, pack, then erase both count and occurrence work. -/
def prepare {r n w D : ℕ} (p : CountSite r w D) : Program (Frame r n w) :=
  scatterStage r n w ++ countBank p ++ packStage r n w ++ countBank p ++ scatterStage r n w

def word {r n w : ℕ} (x : Fin (r*n) → Bool) (occ : Occ r n → Bool)
    (digs : Digits r n → Bool) (out : Packed r n → Bool) : Frame r n w → Bool :=
  Sum.elim (Sum.elim x occ) (Sum.elim (Sum.elim digs out) (fun _ => false))

def weighted {r n : ℕ} (x : Fin (r*n) → Bool) : Occ r n → Bool :=
  fun j => ((origin r n j).map x).getD false

def counts {r n : ℕ} (occ : Occ r n → Bool) : Digits r n → Bool := fun o =>
  digitCountBit r (fun j => occ (occurrenceIndex o.1 j.1 j.2.1 j.2.2)) o.2

theorem counts_weighted {r n : ℕ} (x : Fin (r*n) → Bool) : counts (weighted x) = countedDigits x := rfl

private theorem indexOf {I W : Type} (s : I) (w : W) (is : List I) (h : s ∈ is) :
    ∃ q : FamilyPreparation.Bundle (fun _ : I => W) is,
      FamilyPreparation.index (fun _ : I => W) is q = ⟨s,w⟩ := by
  induction is with
  | nil => simp at h
  | cons i is ih =>
    rcases List.mem_cons.mp h with heq|hmem
    · subst i
      exact ⟨.inl w,rfl⟩
    · obtain ⟨q,hq⟩ := ih hmem
      exact ⟨.inr q,hq⟩

theorem countBank_basis {r n w D : ℕ} (p : CountSite r w D) (x : Fin (r*n) → Bool)
    (occ : Occ r n → Bool) (digs : Digits r n → Bool) (out : Packed r n → Bool) :
    run (countBank p) (basis (word x occ digs out)) =
      basis (word x occ (fun j => xor (digs j) (counts occ j)) out) := by
  unfold countBank
  apply Exact.PlacedReversibleRows.run_basis
  · intro j
    have input (ys : Digits r n → Bool) :
        (fun a => word (w := w) x occ ys out (countPorts r n w ⟨j,a⟩)) =
          Sum.elim (Sum.elim (fun q : LocalInput r => occ (occurrenceIndex j q.1 q.2.1 q.2.2))
            (fun o => ys (j,o))) (fun _ => false) := by
      funext a
      rcases a with (⟨row,bit,copy⟩|o)|z <;> rfl
    rw [input,input]
    exact p.basis_exact _ _
  · intro j
    rcases j with ⟨j|((j|j)|j),off⟩
    · rfl
    · obtain ⟨q,hq⟩ := indexOf j.1 (.inl (.inr j.2) : Local r w) (List.finRange _) (List.mem_finRange _)
      exact (off ⟨q,by
        change countPorts r n w (FamilyPreparation.index _ _ q) = _
        rw [hq]
        rfl⟩).elim
    · rfl
    · rfl

theorem scatterStage_basis {r n w : ℕ} (x : Fin (r*n) → Bool)
    (occ : Occ r n → Bool) (digs : Digits r n → Bool) (out : Packed r n → Bool) :
    run (scatterStage r n w) (basis (word x occ digs out)) =
      basis (word x (fun j => xor (occ j) (weighted x j)) digs out) := by
  unfold scatterStage
  apply residuePlaced_basis
  · let e : Fin (r*n) ⊕ Occ r n ≃ Fin (r*n+occurrenceWidth r n) := finSumFinEquiv
    change run (ShorManySumRadixScatter.program r n) (basis (Sum.elim x occ ∘ e.symm)) =
      basis (Sum.elim x (fun j => xor (occ j) (weighted x j)) ∘ e.symm)
    simpa only [relabel_basis,e,weighted] using ShorManySumRadixScatter.program_basis r n x occ
  · intro u off
    rcases u with u|u
    · obtain ⟨j,rfl⟩ := finSumFinEquiv.symm.surjective u
      exact (off ⟨j,rfl⟩).elim
    · rfl

theorem packStage_basis {r n w : ℕ} (x : Fin (r*n) → Bool)
    (occ : Occ r n → Bool) (digs : Digits r n → Bool) (out : Packed r n → Bool) :
    run (packStage r n w) (basis (word x occ digs out)) =
      basis (word x occ digs (fun j => xor (out j) (radixPacked (digitCount r n) (digitBits r) digs j))) := by
  unfold packStage
  apply residuePlaced_basis
  · let c := digitCount r n
    let b := digitBits r
    let e := ShorManySumRadixPack.layout c b
    let z := Sum.elim digs out
    have phase : run (ShorManySumRadixPack.program c b) (relabel e (basis z)) =
        relabel e (basis (Sum.elim digs (fun j => xor (out j) (radixPacked c b digs j)))) := by
      rw [ShorManySumRadixPack.program_action]
      apply congrArg (relabel e)
      have scatter : run [Scatter.layer (radixPackSource c b)] (basis z) =
          basis z ∘ Scatter.copyWord (radixPackSource c b) := by
        funext q
        rw [run_singleton,Scatter.layer_act]
        rfl
      rw [← scatter,residueScatter_basis]
      rfl
    change run (ShorManySumRadixPack.program c b) (basis (z ∘ e.symm)) =
      basis (Sum.elim digs (fun j => xor (out j) (radixPacked c b digs j)) ∘ e.symm)
    simpa only [relabel_basis] using phase
  · intro u off
    rcases u with u|(u|u)
    · rfl
    · obtain ⟨j,rfl⟩ := (ShorManySumRadixPack.layout (digitCount r n) (digitBits r)).symm.surjective u
      exact (off ⟨j,rfl⟩).elim
    · rfl

/-- The packed registers may start dirty. The qualified local count is
replayed to erase every digit result, and the original scatter erases the
occurrences. Thus the checked pack is the only persistent change. -/
theorem prepare_basis {r n w D : ℕ} (p : CountSite r w D) (x : Fin (r*n) → Bool) (out : Packed r n → Bool) :
    run (prepare p) (basis (word x (fun _ => false) (fun _ => false) out)) =
      basis (word x (fun _ => false) (fun _ => false)
        (fun j => xor (out j) (radixPacked (digitCount r n) (digitBits r) (countedDigits x) j))) := by
  simp only [prepare,run_append,scatterStage_basis,countBank_basis,packStage_basis,Bool.false_xor]
  rw [counts_weighted]
  simp

abbrev Data (r n : ℕ) := Fin (r*n) ⊕ Packed r n
abbrev Private (r n w : ℕ) := Occ r n ⊕ (Digits r n ⊕ (Fin (digitCount r n) × Fin w))

/-- The caller sees the row-major inputs and packed answer bits as data. -/
def layout (r n w : ℕ) : Data r n ⊕ Private r n w ≃ Frame r n w where
  toFun
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr y) => .inr (.inl (.inr y))
    | .inr (.inl v) => .inl (.inr v)
    | .inr (.inr (.inl d)) => .inr (.inl (.inl d))
    | .inr (.inr (.inr t)) => .inr (.inr t)
  invFun
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr v) => .inr (.inl v)
    | .inr (.inl (.inl d)) => .inr (.inr (.inl d))
    | .inr (.inl (.inr y)) => .inl (.inr y)
    | .inr (.inr t) => .inr (.inr (.inr t))
  left_inv := by rintro ((x|y)|(v|(d|t))) <;> rfl
  right_inv := by rintro ((x|v)|((d|y)|t)) <;> rfl

def move {r n : ℕ} (a : Data r n → Bool) : Data r n → Bool :=
  Sum.elim (a ∘ Sum.inl) (fun j => xor (a (.inr j))
    (radixPacked (digitCount r n) (digitBits r) (countedDigits (a ∘ Sum.inl)) j))

theorem move_involutive (r n : ℕ) : Function.Involutive (move (r := r) (n := n)) := by
  intro a
  funext j
  rcases j with j|j
  · rfl
  · let bit := radixPacked (digitCount r n) (digitBits r) (countedDigits (a ∘ Sum.inl)) j
    change xor (xor (a (.inr j)) bit) bit = a (.inr j)
    simp

/-- Exact arbitrary-input action after the explicit layout permutation,
with all occurrences, count outputs and site work returned to zero. -/
theorem prepare_clean {r n w D : ℕ} (p : CountSite r w D) (ψ : Ket (Data r n)) :
    run (prepare p) (relabel (layout r n w) (cleanInput (A := Private r n w) ψ)) =
      relabel (layout r n w) (cleanInput (ψ ∘ move (r := r) (n := n))) := by
  let e := layout r n w
  let back := (prepare (n := n) p).map (Layer.rename e.symm.toEmbedding)
  have restore (φ : Ket (Data r n ⊕ Private r n w)) : relabel e.symm (relabel e φ) = φ := by
    funext y
    simp [relabel,Function.comp_def]
  have renumber (φ : Ket (Frame r n w)) : relabel e (relabel e.symm φ) = φ := by
    funext y
    simp [relabel,Function.comp_def]
  have transport (φ : Ket (Data r n ⊕ Private r n w)) :
      run back φ = relabel e.symm (run (prepare p) (relabel e φ)) := by
    rw [← rename_run,restore]
  have clean : run back (cleanInput (A := Private r n w) ψ) = cleanInput (ψ ∘ move (r := r) (n := n)) := by
    refine Exact.PlacedReversibleRows.of_basis back (move_involutive r n).toPerm (fun a => ?_) ψ
    rw [Exact.PlacedReversibleRows.clean_basis,Exact.PlacedReversibleRows.clean_basis,transport]
    have showWord (z : Data r n → Bool) :
        relabel e (basis (Exact.PlacedReversibleRows.zeroExtend (A := Private r n w) z)) =
          basis (word (z ∘ Sum.inl) (fun _ => false) (fun _ => false) (z ∘ Sum.inr)) := by
      rw [relabel_basis]
      congr 1
      funext j
      rcases j with ((j|j)|((j|j)|j)) <;> rfl
    rw [showWord,prepare_basis]
    change relabel e.symm (basis (word (move a ∘ Sum.inl) (fun _ => false) (fun _ => false) (move a ∘ Sum.inr))) =
      basis (Exact.PlacedReversibleRows.zeroExtend (move a))
    rw [← showWord (move a),restore]
  have exact' := congrArg (relabel e) clean
  rw [transport,renumber] at exact'
  exact exact'

theorem prepare_depth {r n w D : ℕ} (p : CountSite r w D) : depth (prepare (n := n) p) ≤ 2*D+3 := by
  have bank : depth (countBank (n := n) p) ≤ D := by
    unfold countBank
    exact FamilyPreparation.program_depth _ _ _ _ _ _ (fun _ _ => p.depth_le)
  have sc : depth (scatterStage r n w) = 1 := by rw [scatterStage,placeProg_depth]; rfl
  have pk : depth (packStage r n w) = 1 := by rw [packStage,placeProg_depth]; rfl
  have shape : depth (prepare (n := n) p) = depth (scatterStage r n w)+depth (countBank (n := n) p)+
      depth (packStage r n w)+depth (countBank (n := n) p)+depth (scatterStage r n w) := by
    simp only [prepare,depth,List.length_append]
  rw [shape,sc,pk]
  omega

/-- Total wire count, including one private workspace of size `w` per digit. -/
theorem frame_width (r n w : ℕ) :
    Fintype.card (Frame r n w) = r*n+occurrenceWidth r n+
      (digitCount r n*(2*digitBits r)+2*PackedWidth (digitCount r n) (digitBits r)+digitCount r n*w) := by
  simp only [Frame,Digits,Packed,Words,DigitOutputs,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,
    Fintype.card_bool]
  ring

end
end DepthReduction.Uniform.ShorManySumRadixPrepare

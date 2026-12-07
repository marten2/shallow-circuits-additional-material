module

public import DepthReduction.Uniform.ShorCRTEqualityFlags
public import DepthReduction.Uniform.ShorRawCRTArmTape

/-! # Phase-one native selection from one short CRT truth table -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTTruthSelect

open Circuit NativeBank ShorUniform
open ShorCRTEqualityFlags (Address Candidate flag)
open ShorParityEmit
open Exact.PlacedReversibleRows
open Exact.VasconcelosWideCircuit (relabel_basis)
open ShorResidueSource (residuePlaced_basis residueScatter_basis)
open Manuscript.Pair (placeProg placeProg_depth)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

abbrev Cells (n d : ℕ) := Fin (2^n*d)
abbrev Data (n d : ℕ) := Address n ⊕ Fin d
abbrev Work (n d : ℕ) := (Candidate n ⊕ ShorCRTEqualityFlags.Scratch n) ⊕ (Cells n d ⊕ Cells n d)
abbrev Wires (n d : ℕ) := Data n d ⊕ Work n d
abbrev Table (n d : ℕ) := Candidate n × Fin d → Bool

def flagPorts (n d : ℕ) : ShorCRTEqualityFlags.Wires n ↪ Wires n d where
  toFun
    | .inl (.inl j) => .inl (.inl j)
    | .inl (.inr j) => .inr (.inl (.inl j))
    | .inr j => .inr (.inl (.inr j))
  inj' := by
    rintro ((a|a)|a) ((b|b)|b) h
    · exact congrArg (fun z => Sum.inl (Sum.inl z)) (Sum.inl.inj (Sum.inl.inj h))
    · cases h
    · cases h
    · cases h
    · exact congrArg (fun z => Sum.inl (Sum.inr z)) (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj h)))
    · cases Sum.inl.inj (Sum.inr.inj h)
    · cases h
    · cases Sum.inl.inj (Sum.inr.inj h)
    · exact congrArg Sum.inr (Sum.inr.inj (Sum.inl.inj (Sum.inr.inj h)))

def copyPorts (n d : ℕ) : Candidate n ⊕ Cells n d ↪ Wires n d where
  toFun := Sum.elim (fun v => .inr (.inl (.inl v))) (fun c => .inr (.inr (.inl c)))
  inj' := by
    rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj h)))
    · cases Sum.inr.inj h
    · cases Sum.inr.inj h
    · exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h)))

def readPorts (n d : ℕ) : SourceWires (2^n*d) (2^n) d ↪ Wires n d where
  toFun := Sum.elim (fun j => .inr (.inr (.inl j)))
    (Sum.elim (fun j => .inl (.inr j)) (fun j => .inr (.inr (.inr j))))
  inj' := by
    rintro (a|(a|a)) (b|(b|b)) h
    · exact congrArg Sum.inl (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h)))
    · cases h
    · cases Sum.inr.inj (Sum.inr.inj h)
    · cases h
    · exact congrArg (fun z => Sum.inr (Sum.inl z)) (Sum.inr.inj (Sum.inl.inj h))
    · cases h
    · cases Sum.inr.inj (Sum.inr.inj h)
    · cases h
    · exact congrArg (fun z => Sum.inr (Sum.inr z)) (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h)))

def masks {n d : ℕ} (t : Table n d) : Cells n d → Bool := t ∘ finProdFinEquiv.symm

noncomputable def prepare (n d : ℕ) : Program (Wires n d) :=
  placeProg (flagPorts n d) (ShorCRTEqualityFlags.program n)

noncomputable def copy (n d : ℕ) : Program (Wires n d) :=
  placeProg (copyPorts n d) [Scatter.layer (fun i : Cells n d => some (finProdFinEquiv.symm i).1)]

noncomputable def readout {n d : ℕ} (t : Table n d) : Program (Wires n d) :=
  placeProg ((layout (2^n*d) (2^n) d).symm.toEmbedding.trans (readPorts n d))
    ([maskLayer (2^n) d (masks t)] ++ nativeProgram (2^n*d) (2^n) d ++ [maskLayer (2^n) d (masks t)])

noncomputable def program {n d : ℕ} (t : Table n d) : Program (Wires n d) :=
  prepare n d ++ copy n d ++ readout t ++ copy n d ++ prepare n d

def state {n d : ℕ} (x : Address n → Bool) (out : Fin d → Bool) (f : Candidate n → Bool) (cells : Cells n d → Bool) :
    Wires n d → Bool :=
  Sum.elim (Sum.elim x out) (Sum.elim (Sum.elim f (fun _ => false)) (Sum.elim cells (fun _ => false)))

private theorem prepare_basis {n d : ℕ}
    (x : Address n → Bool) (out : Fin d → Bool) (f : Candidate n → Bool) (cells : Cells n d → Bool) :
    run (prepare n d) (basis (state x out f cells)) =
      basis (state x out (fun v => xor (f v) (flag x v)) cells) := by
  unfold prepare
  apply residuePlaced_basis
  · have st (z : Candidate n → Bool) :
        state x out z cells ∘ flagPorts n d = ShorCRTEqualityFlags.state x z (fun _ => false) := by
      funext j
      rcases j with (j|j)|(j|j) <;> rfl
    rw [st,st]
    exact ShorCRTEqualityFlags.program_basis x f
  · intro j off
    rcases j with (j|j)|((j|j)|(j|j))
    · exact (off ⟨.inl (.inl j),rfl⟩).elim
    · rfl
    · exact (off ⟨.inl (.inr j),rfl⟩).elim
    · rfl
    · rfl
    · rfl

private theorem copy_basis {n d : ℕ}
    (x : Address n → Bool) (out : Fin d → Bool) (f : Candidate n → Bool) (cells : Cells n d → Bool) :
    run (copy n d) (basis (state x out f cells)) =
      basis (state x out f (fun i => xor (cells i) (f (finProdFinEquiv.symm i).1))) := by
  unfold copy
  apply residuePlaced_basis
  · rw [residueScatter_basis]
    congr 1
    funext j
    rcases j with j|j <;> rfl
  · intro j off
    rcases j with (j|j)|((j|j)|(j|j))
    · rfl
    · rfl
    · rfl
    · rfl
    · exact (off ⟨.inr j,rfl⟩).elim
    · rfl

noncomputable def index {n : ℕ} (x : Address n → Bool) : Candidate n :=
  ⟨(Exact.DyadicCatalysis.wordValue x).toNat,(Exact.DyadicCatalysis.wordValue x).isLt⟩

private theorem local_read_basis {n d : ℕ} (t : Table n d) (x : Address n → Bool) (out : Fin d → Bool) :
    let cells (i : Cells n d) := flag x (finProdFinEquiv.symm i).1
    let l := layout (2^n*d) (2^n) d
    run ([maskLayer (2^n) d (masks t)] ++ nativeProgram (2^n*d) (2^n) d ++ [maskLayer (2^n) d (masks t)])
      (relabel l (basis (Sum.elim cells (Sum.elim out (fun _ => false))))) =
      relabel l (basis (Sum.elim cells (Sum.elim (fun j => xor (out j) (t (index x,j))) (fun _ => false)))) := by
  dsimp only
  let c (i : Cells n d) := flag x (finProdFinEquiv.symm i).1
  let z := Sum.elim c out
  let result := Sum.elim c (fun j => xor (out j) (t (index x,j)))
  have act := maskedParity_rect_clean (2^n) d (masks t) (basis z)
  have f (i : Candidate n) (j : Fin d) : c (finProdFinEquiv (i,j)) = decide (i = index x) := by
    simp only [c,Equiv.symm_apply_apply]
    exact congrFun (ShorCRTEqualityFlags.flag_oneHot x) i
  have move : maskedMove (masks t) z = result := by
    funext j
    rcases j with j|j
    · rfl
    · rw [maskedMove_column]
      have pick : (∑ i : Candidate n,
          (masks t (finProdFinEquiv (i,j)) && z (.inl (finProdFinEquiv (i,j)))).toNat) =
          (t (index x,j)).toNat := by
        rw [Finset.sum_eq_single (index x)]
        · simp [masks,z,f]
        · intro i _ ne
          simp [z,f,ne]
        · simp
      rw [pick]
      change xor (out j) (Nat.bodd (t (index x,j)).toNat) = xor (out j) (t (index x,j))
      cases t (index x,j) <;> rfl
  have invert : Function.Involutive (maskedMove (masks t)) := by
    intro w
    funext i
    rcases i with i|i
    · rfl
    · let bit := LinearWriteFast.parityAt (target (2^n) d) (fun k => masks t k && w (.inl k)) i
      change xor (xor (w (.inr i)) bit) bit = w (.inr i)
      simp
  have b : (basis z) ∘ maskedMove (masks t) = basis result := by
    funext v
    have e : maskedMove (masks t) v = z ↔ v = maskedMove (masks t) z :=
      ⟨fun h => by rw [← h,invert],fun h => by rw [h,invert]⟩
    simp [basis,Function.comp_apply,e,move]
  have enc (a : Cells n d → Bool) (b : Fin d → Bool) :
      cleanOccurrences (r := 2^n) (c := d) (basis (Sum.elim a b)) =
        basis (Sum.elim a (Sum.elim b (fun _ => false))) := by
    rw [cleanOccurrences_eq,clean_basis,relabel_basis]
    congr 1
    funext j
    rcases j with j|(j|j) <;> rfl
  change _ = _ at act
  rw [b] at act
  change run _ (relabel _ (cleanOccurrences (basis (Sum.elim c out)))) =
    relabel _ (cleanOccurrences (basis (Sum.elim c (fun j => xor (out j) (t (index x,j)))))) at act
  rw [enc,enc] at act
  exact act

/-- The native reader XORs the selected truth row and keeps the loaded row flags. -/
theorem readout_basis {n d : ℕ} (t : Table n d) (x : Address n → Bool) (out : Fin d → Bool) :
    let c (i : Cells n d) := flag x (finProdFinEquiv.symm i).1
    run (readout t) (basis (state x out (flag x) c)) =
      basis (state x (fun j => xor (out j) (t (index x,j))) (flag x) c) := by
  dsimp only
  unfold readout
  apply residuePlaced_basis
  · have act := local_read_basis t x out
    dsimp only at act
    simp only [relabel_basis] at act
    let l := layout (2^n*d) (2^n) d
    let c (i : Cells n d) := flag x (finProdFinEquiv.symm i).1
    have r (y : Fin d → Bool) : state x y (flag x) c ∘
        (l.symm.toEmbedding.trans (readPorts n d)) =
        Sum.elim c (Sum.elim y (fun _ => false)) ∘ l.symm := by
      funext j
      obtain ⟨j,rfl⟩ := l.surjective j
      change state x y (flag x) c (readPorts n d (l.symm (l j))) =
        Sum.elim c (Sum.elim y (fun _ => false)) (l.symm (l j))
      rw [Equiv.symm_apply_apply]
      rcases j with j|(j|j) <;> rfl
    rw [r,r]
    exact act
  · intro j off
    rcases j with (j|j)|((j|j)|(j|j))
    · rfl
    · let u : SourceWires (2^n*d) (2^n) d := .inr (.inl j)
      apply False.elim
      apply off
      refine ⟨layout (2^n*d) (2^n) d u,?_⟩
      change readPorts n d ((layout (2^n*d) (2^n) d).symm ((layout (2^n*d) (2^n) d) u)) = _
      rw [Equiv.symm_apply_apply]
      rfl
    · rfl
    · rfl
    · rfl
    · rfl

/-- An arbitrary dirty output receives exactly the truth row of the address.
Both the one-hot flags and every occurrence copy are uncomputed. -/
theorem program_basis {n d : ℕ} (t : Table n d) (x : Address n → Bool) (out : Fin d → Bool) :
    run (program t) (basis (state x out (fun _ => false) (fun _ => false))) =
      basis (state x (fun j => xor (out j) (t (index x,j))) (fun _ => false) (fun _ => false)) := by
  rw [program,run_append,run_append,run_append,run_append,prepare_basis,copy_basis]
  simp only [Bool.false_xor]
  rw [readout_basis,copy_basis,prepare_basis]
  simp

noncomputable def move {n d : ℕ} (t : Table n d) (x : Data n d → Bool) : Data n d → Bool :=
  Sum.elim (x ∘ Sum.inl) (fun j => xor (x (.inr j)) (t (index (x ∘ Sum.inl),j)))

theorem move_involutive {n d : ℕ} (t : Table n d) : Function.Involutive (move t) := by
  intro x
  funext j
  rcases j with j|j
  · rfl
  · let bit := t (index (x ∘ Sum.inl),j)
    change xor (xor (x (.inr j)) bit) bit = x (.inr j)
    simp

theorem program_clean {n d : ℕ} (t : Table n d) (ψ : Ket (Data n d)) :
    run (program t) (cleanInput (A := Work n d) ψ) = cleanInput (ψ ∘ move t) := by
  refine of_basis (program t) (move_involutive t).toPerm (fun x => ?_) ψ
  rw [clean_basis,clean_basis]
  have z (y : Data n d → Bool) : zeroExtend (A := Work n d) y =
      state (y ∘ Sum.inl) (y ∘ Sum.inr) (fun _ => false) (fun _ => false) := by
    funext j
    rcases j with (j|j)|((j|j)|(j|j)) <;> rfl
  rw [z,z,program_basis]
  rfl

theorem program_depth {n d : ℕ} (t : Table n d) :
    depth (program t) ≤ 40*ShorCountingReadout.height n+65 := by
  have hp : (prepare n d).length ≤ 20*ShorCountingReadout.height n+29 := by
    change depth (prepare n d) ≤ _
    rw [prepare,placeProg_depth]
    exact ShorCRTEqualityFlags.program_depth n
  have hc : (copy n d).length = 1 := by
    change depth (copy n d) = _
    rw [copy,placeProg_depth]
    rfl
  have hr : (readout t).length = 5 := by
    change depth (readout t) = _
    rw [readout,placeProg_depth]
    simp only [depth,List.length_append,List.length_singleton]
    have g := nativeProgram_depth (2^n*d) (2^n) d
    exact congrArg (fun k => 1+k+1) g
  simp only [program,depth,List.length_append,hc,hr]
  omega

theorem program_width (n d : ℕ) :
    Fintype.card (Wires n d) ≤ n+d+2^n*(5*(n+1))+2*(2^n*d) := by
  have all := ShorCRTEqualityFlags.program_width n
  have eq : Fintype.card (Wires n d) = Fintype.card (ShorCRTEqualityFlags.Wires n)+d+2*(2^n*d) := by
    simp only [Wires,Data,Work,Cells,Address,Candidate,ShorCRTEqualityFlags.Wires,ShorCRTEqualityFlags.Data,
      Fintype.card_sum,Fintype.card_fin]
    omega
  rw [eq]
  omega

open ShorRawCRTArm ShorManySum ShorReconstructionSource

/-- Raw table bits come from the supplied-square tape in its exact site
and short-address layout. This is a gate construction from source bits. -/
def sourceTable (wide : Bool) (src : Source) (site : Fin (sourceArms src)) :
    Table (addressWidth src) (digits wide src) :=
  fun p => ((emitTruth wide).output src.tape).read
    ((site.val*2^addressWidth src+p.1.val)*digits wide src+p.2.val)

theorem sourceTable_read (wide : Bool) (src : Source) (site : Fin (sourceArms src))
    (v : Candidate (addressWidth src)) (j : Fin (digits wide src)) :
    sourceTable wide src site (v,j) =
      ((if wide then wideArmBit else roundedArmBit).eval src.tape
        (armPosition src.tape site.val v.val j.val)).testBit 0 :=
  emitTruth_read wide src site v j

/-- The selected source truth value, with exact clean work and no target
initialization requirement. A source serializer for the entire flag and
routing schedule is a separate construction. -/
theorem sourceProgram_clean (wide : Bool) (src : Source) (site : Fin (sourceArms src))
    (ψ : Ket (Data (addressWidth src) (digits wide src))) :
    run (program (sourceTable wide src site)) (cleanInput (A := Work (addressWidth src) (digits wide src)) ψ) =
      cleanInput (ψ ∘ move (sourceTable wide src site)) :=
  program_clean _ _

end DepthReduction.Uniform.ShorCRTTruthSelect

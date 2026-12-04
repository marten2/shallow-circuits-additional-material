module

public import DepthReduction.Exact.FlagDispatch

/-! # Complementary-rail placement for signed SELECT -/

@[expose] public section

namespace DepthReduction.Exact.SmallRegister.OrdinarySelect

open Circuit

noncomputable section

/-- View the true rail as the ordinary address, and the false rail as work. -/
def rails (n : ℕ) : IntervalFlags.Literal n ≃ Fin n ⊕ Fin n where
  toFun i := if i.2 then .inl i.1 else .inr i.1
  invFun := Sum.elim (fun i => (i,true)) (fun i => (i,false))
  left_inv := by rintro ⟨i,b⟩; cases b <;> rfl
  right_inv := by rintro (i|i) <;> rfl

theorem rail_word {n : ℕ} (a : Fin n → Bool) :
    Sum.elim a (fun i => !(a i)) ∘ rails n = IntervalFlags.literalValues a := by
  funext i
  obtain ⟨i,b⟩ := i
  cases b <;> cases a i <;> rfl

/-- A dual-rail graph carrying arbitrary amplitudes on the data and address. -/
def railInput {L : Type} {n : ℕ} (ψ : Ket ((Fin n) ⊕ L)) :
    Ket (IntervalFlags.Literal n ⊕ L) :=
  fun x =>
    let a := fun i => x (.inl (i,true))
    if (fun i => x (.inl (i,false))) = (fun i => !(a i)) then
      ψ (Sum.elim a (x ∘ Sum.inr)) else 0

/-- Pointwise dual-rail dispatch preserves the graph and induces the
ordinary-address action by substituting the complementary address word. -/
theorem signed_write_railInput {L B : Type} [Fintype L] [DecidableEq L] {n : ℕ}
    (ps : B → Bank.Poly (IntervalFlags.Literal n))
    (signs : Bank.Poly ((IntervalFlags.Literal n ⊕ B) ⊕ L))
    (flips : L → Bank.Poly (IntervalFlags.Literal n ⊕ B))
    (ψ : Ket (Fin n ⊕ L)) :
    (fun x =>
      let a := x ∘ Sum.inl
      let af := Sum.elim a (CoherentWrite.values ps a)
      let y := CoherentWrite.move (CoherentWrite.values flips) CoherentWrite.controls
        (Sum.elim af (x ∘ Sum.inr))
      Slots.phase (Bank.eval signs y) * railInput ψ (Sum.elim a (y ∘ Sum.inr))) =
    railInput (fun x =>
      let a := IntervalFlags.literalValues (x ∘ Sum.inl)
      let af := Sum.elim a (CoherentWrite.values ps a)
      let y := CoherentWrite.move (CoherentWrite.values flips) CoherentWrite.controls
        (Sum.elim af (x ∘ Sum.inr))
      Slots.phase (Bank.eval signs y) * ψ (Sum.elim (x ∘ Sum.inl) (y ∘ Sum.inr))) := by
  funext x
  have rd (a : IntervalFlags.Literal n → Bool) (b : L → Bool) :
      Sum.elim a b ∘ Sum.inr = b := rfl
  have ld (a : Fin n → Bool) (b : L → Bool) : Sum.elim a b ∘ Sum.inl = a := rfl
  have od (a : Fin n → Bool) (b : L → Bool) : Sum.elim a b ∘ Sum.inr = b := rfl
  simp only [railInput, Sum.elim_inl, rd,ld,od,Function.comp_apply]
  by_cases h : (fun i => x (Sum.inl (i,false))) = (fun i => !(x (Sum.inl (i,true))))
  · simp only [h,ite_true]
    have ha : x ∘ Sum.inl = IntervalFlags.literalValues (fun i => x (.inl (i,true))) := by
      funext i
      obtain ⟨i,b⟩ := i
      cases b
      · change x (.inl (i,false)) = decide (x (.inl (i,true)) = false)
        rw [congrFun h i]
        cases x (.inl (i,true)) <;> rfl
      · change x (.inl (i,true)) = decide (x (.inl (i,true)) = true)
        cases x (.inl (i,true)) <;> rfl
    rw [← ha]
  · simp [Function.comp_def,h]

def zeroRail {L : Type} {n : ℕ} (ψ : Ket (Fin n ⊕ L)) :
    Ket (IntervalFlags.Literal n ⊕ L) :=
  fun x => if ∀ i, x (.inl (i,false)) = false then
    ψ (Sum.elim (fun i => x (.inl (i,true))) (x ∘ Sum.inr)) else 0

def layout (n : ℕ) (B L V : Type) :
    (((IntervalFlags.Literal n ⊕ B) ⊕ L) ⊕ V) ≃
      (L ⊕ Fin n) ⊕ (Fin n ⊕ (B ⊕ V)) where
  toFun := Sum.elim (Sum.elim (Sum.elim
    (fun i => if i.2 then .inl (.inr i.1) else .inr (.inl i.1))
    (fun b => .inr (.inr (.inl b))))
    (fun l => .inl (.inl l))) (fun v => .inr (.inr (.inr v)))
  invFun := Sum.elim (Sum.elim (fun l => .inl (.inr l))
    (fun i => .inl (.inl (.inl (i,true)))))
    (Sum.elim (fun i => .inl (.inl (.inl (i,false))))
      (Sum.elim (fun b => .inl (.inl (.inr b))) Sum.inr))
  left_inv := by
    rintro (((⟨i,b⟩|j)|l)|v)
    · cases b <;> rfl
    · rfl
    · rfl
    · rfl
  right_inv := by rintro ((l|i)|(i|(b|v))) <;> rfl

theorem pack_zero {n : ℕ} {B L V : Type} [Fintype B] [Fintype V] (ψ : Ket (Fin n ⊕ L)) :
    relabel (layout n B L V) (cleanInput (FlagDispatch.zeroFlags (zeroRail ψ))) =
      cleanInput (relabel (Equiv.sumComm (Fin n) L) ψ) := by
  funext x
  have work : (∀ j : Fin n ⊕ (B ⊕ V), x (.inr j) = false) ↔
      (∀ v : V, x (.inr (.inr (.inr v))) = false) ∧
      (fun b : B => x (.inr (.inr (.inl b)))) = (fun _ => false) ∧
      (∀ i : Fin n, x (.inr (.inl i)) = false) := by
    constructor
    · intro h
      exact ⟨fun v => h _,funext fun b => h _,fun i => h _⟩
    · rintro ⟨v,b,i⟩ (j|(j|j))
      · exact i j
      · exact congrFun b j
      · exact v j
  change (if ∀ v : V, x (.inr (.inr (.inr v))) = false then
      if (fun b : B => x (.inr (.inr (.inl b)))) = (fun _ => false) then
        if ∀ i : Fin n, x (.inr (.inl i)) = false then
          ψ (Sum.elim (fun i => x (.inl (.inr i))) (fun l => x (.inl (.inl l)))) else 0
      else 0 else 0) = _
  simp only [cleanInput,work]
  have config : (x ∘ Sum.inl) ∘ Equiv.sumComm (Fin n) L =
      Sum.elim (fun i => x (.inl (.inr i))) (fun l => x (.inl (.inl l))) := by
    funext j
    cases j <;> rfl
  simp only [relabel,config]
  split <;> (try split) <;> (try split) <;> simp_all

section
variable {L A B : Type} [DecidableEq L] [DecidableEq A] [DecidableEq B]
  [Fintype A] [Fintype B]

omit [DecidableEq L] [DecidableEq A] [DecidableEq B] in
private theorem append_input_local (ψ : Ket L) :
    relabel (Equiv.sumAssoc L A B)
      (tensor (cleanInput (A := A) ψ) (NativeBank.basis (fun _ : B => false))) = cleanInput ψ := by
  classical
  funext v
  have right : (fun j : B => v (.inr (.inr j))) = (fun _ => false) ↔ ∀ j, v (.inr (.inr j)) = false :=
    funext_iff
  simp only [relabel,tensor,NativeBank.basis,cleanInput,Function.comp_def,Equiv.sumAssoc_apply_inl_inl,
    Equiv.sumAssoc_apply_inl_inr,Equiv.sumAssoc_apply_inr]
  by_cases ha : ∀ a : A, v (.inr (.inl a)) = false <;>
    by_cases hb : ∀ b : B, v (.inr (.inr b)) = false <;> simp [right,ha,hb]

omit [DecidableEq L] [DecidableEq A] [DecidableEq B] in
private theorem swap_input_local (ψ : Ket L) :
    relabel (swapWork (L := L) (A := A) (B := B)) (cleanInput ψ) = cleanInput ψ := by
  funext v
  change (if ∀ j : A ⊕ B, v (.inr j.swap) = false then _ else 0) = if ∀ j, v (.inr j) = false then _ else 0
  have h : (∀ j : A ⊕ B, v (.inr j.swap) = false) ↔ ∀ j, v (.inr j) = false :=
    ⟨fun h j => by simpa using h j.swap, fun h j => h j.swap⟩
  simp only [h]; rfl

/-- Two shared-data stages may each be exact on just the ket reaching them. -/
theorem onSharedData_exact_at (p : Program (L ⊕ A)) (q : Program (L ⊕ B))
    (ψ φ χ : Ket L) (hp : run p (cleanInput ψ) = cleanInput φ)
    (hq : run q (cleanInput φ) = cleanInput χ) :
    run (onSharedData p q) (cleanInput ψ) = cleanInput χ := by
  have ep : run (appendWork (B := B) p) (cleanInput ψ) = cleanInput φ := by
    rw [← append_input_local (A := A) (B := B),appendWork,rename_run,parallel_run,hp,run_nil,append_input_local]
  have eq : run (appendWork (B := A) q) (cleanInput φ) = cleanInput χ := by
    rw [← append_input_local (A := B) (B := A),appendWork,rename_run,parallel_run,hq,run_nil,append_input_local]
  rw [onSharedData,run_append,ep,← swap_input_local (A := B) (B := A) φ,rename_run,eq,swap_input_local]

end

/-- Add and erase the complementary rail using the exact native XOR write.
The selector scratch wires and the original dispatch workspace are all
part of the returned clean workspace. -/
theorem wrap_rails :
    ∃ C : ℕ, ∀ {B L : Type} [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L]
      (n : ℕ) (R : Paper.Composition.Register)
      (p : Program (((IntervalFlags.Literal n ⊕ B) ⊕ L) ⊕ R.Wire))
      (U : Ket (Fin n ⊕ L) → Ket (Fin n ⊕ L))
      (_ : ∀ ψ, run p (cleanInput (FlagDispatch.zeroFlags (railInput ψ))) =
        cleanInput (FlagDispatch.zeroFlags (railInput (U ψ)))),
      ∃ (S : Paper.Composition.Register) (q : Program ((L ⊕ Fin n) ⊕ S.Wire)),
        depth q ≤ depth p + 140 * Manuscript.depthBound + 492 ∧
        Fintype.card S.Wire ≤ C*n+Fintype.card B+Fintype.card R.Wire ∧
        ∀ ψ, run q (cleanInput (relabel (Equiv.sumComm (Fin n) L) ψ)) =
          cleanInput (relabel (Equiv.sumComm (Fin n) L) (U ψ)) := by
  obtain ⟨C,H⟩ := IntervalFlags.native_address_rails
  refine ⟨C,?_⟩
  intro B L _ _ _ _ n R p U hp
  obtain ⟨A,r,rd,rw',re⟩ := H n
  let W := (IntervalFlags.Literal n ⊕ B) ⊕ L
  let j : (Fin n ⊕ Fin n) ↪ W :=
    (rails n).symm.toEmbedding.trans (Function.Embedding.inl.trans Function.Embedding.inl)
  let m (x : Fin n ⊕ Fin n → Bool) : Fin n ⊕ Fin n → Bool :=
    Sum.elim (x ∘ Sum.inl) (fun i => xor (x (.inr i)) (!(x (.inl i))))
  obtain ⟨s,G,sd,sg,sk,se⟩ := Manuscript.Classical.place_phased j r m 1 (fun ψ => by rw [re,one_smul]; rfl)
  have gs (x : W → Bool) (i : Fin n) : G x (.inl (.inl (i,true))) =
      x (.inl (.inl (i,true))) := congrFun (sg x) (.inl i)
  have gf (x : W → Bool) (i : Fin n) : G x (.inl (.inl (i,false))) =
      xor (x (.inl (.inl (i,false)))) (!(x (.inl (.inl (i,true))))) := congrFun (sg x) (.inr i)
  have gb (x : W → Bool) (b : B) : G x (.inl (.inr b)) = x (.inl (.inr b)) := by
    apply sk
    rintro ⟨i,h⟩
    cases i <;> cases h
  have gl (x : W → Bool) (l : L) : G x (.inr l) = x (.inr l) := by
    apply sk
    rintro ⟨i,h⟩
    cases i <;> cases h
  have e₁ (ψ : Ket (Fin n ⊕ L)) :
      FlagDispatch.zeroFlags (zeroRail ψ) ∘ G = FlagDispatch.zeroFlags (railInput ψ) := by
    funext x
    have b : (G x ∘ Sum.inl) ∘ Sum.inr = (x ∘ Sum.inl) ∘ Sum.inr := funext (gb x)
    have l : G x ∘ Sum.inr = x ∘ Sum.inr := funext (gl x)
    have off : (∀ i, G x (.inl (.inl (i,false))) = false) ↔
        (fun i => x (.inl (.inl (i,false)))) = (fun i => !(x (.inl (.inl (i,true))))) := by
      simp only [gf,funext_iff]
      apply forall_congr'
      intro i
      cases x (.inl (.inl (i,false))) <;> cases x (.inl (.inl (i,true))) <;> decide
    have rd (a : IntervalFlags.Literal n → Bool) (z : L → Bool) :
        Sum.elim a z ∘ Sum.inr = z := rfl
    simp only [Function.comp_apply,FlagDispatch.zeroFlags,← Function.comp_assoc,b,l,zeroRail,
      railInput,Sum.elim_inl,gs,off,rd]
  have twice (x : W → Bool) : G (G x) = x := by
    funext a
    rcases a with ((⟨i,b⟩|b)|l)
    · cases b
      · rw [gf,gf,gs]
        cases x (.inl (.inl (i,false))) <;> cases x (.inl (.inl (i,true))) <;> rfl
      · rw [gs,gs]
    · rw [gb,gb]
    · rw [gl,gl]
  have e₂ (ψ : Ket (Fin n ⊕ L)) :
      FlagDispatch.zeroFlags (railInput ψ) ∘ G = FlagDispatch.zeroFlags (zeroRail ψ) := by
    rw [← e₁]
    funext x
    exact congrArg (FlagDispatch.zeroFlags (zeroRail ψ)) (twice x)
  let first := onSharedData s p
  let last := onSharedData s ([] : Program (W ⊕ R.Wire))
  let E := layout n B L (A.Wire ⊕ R.Wire)
  let S : Paper.Composition.Register :=
    ⟨Fin n ⊕ (B ⊕ (A.Wire ⊕ R.Wire)),inferInstance,inferInstance⟩
  refine ⟨S,(first ++ last).map (Layer.rename E.toEmbedding),?_,?_,?_⟩
  · rw [show depth ((first ++ last).map (Layer.rename E.toEmbedding)) =
        depth first + depth last by simp [depth],onSharedData_depth,onSharedData_depth,sd]
    change depth r + depth p + (depth r + 0) ≤ _
    omega
  · simp only [Fintype.card_sum,Fintype.card_fin] at rw'
    change Fintype.card (Fin n ⊕ (B ⊕ (A.Wire ⊕ R.Wire))) ≤ _
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  · intro ψ
    have ep : run s (cleanInput (FlagDispatch.zeroFlags (zeroRail ψ))) =
        cleanInput (FlagDispatch.zeroFlags (railInput ψ)) := by
      rw [se,one_smul,e₁]
    have el : ∀ φ, run s (cleanInput φ) = cleanInput (φ ∘ G) := by
      intro φ
      rw [se,one_smul]
    rw [← pack_zero (B := B) (V := A.Wire ⊕ R.Wire),rename_run,
      run_append,onSharedData_exact_at _ _ _ _ _ ep (hp ψ),
      onSharedData_exact _ _ _ id el (fun _ => run_nil _)]
    rw [e₂]
    exact pack_zero (U ψ)

/-- Ordinary-address signed SELECT with explicit comparison and middle-bank
width. It acts on the entire joint data/address ket with phase one. -/
theorem native_interval_select :
    ∃ K C E D F : ℕ, ∀ {B L : Type} [Fintype B] [Fintype L]
      [DecidableEq B] [DecidableEq L] (n : ℕ) (lo hi : B → ℕ),
      let A := IntervalFlags.Literal n
      let ps := fun b => IntervalFlags.intervalPoly n (lo b) (hi b)
      ∀ (signs : Bank.Poly ((A ⊕ B) ⊕ L)) (flips : L → Bank.Poly (A ⊕ B))
        (d : ℕ) (_ : Bank.degreeLE signs d) (_ : ∀ l, Bank.degreeLE (flips l) d),
      ∃ (R : Paper.Composition.Register) (p : Program ((L ⊕ Fin n) ⊕ R.Wire)),
        depth p ≤ 420 * Manuscript.depthBound + 1474 ∧
        Fintype.card R.Wire ≤ K*n + Fintype.card B +
          Fintype.card B*(2*(n+1))*(C*(n+6)^E) +
          (signs.length + (CoherentWrite.polynomial flips CoherentWrite.controls).length) *
            (D*(d+6)^F) ∧
        ∀ ψ, run p (cleanInput ψ) = cleanInput (fun x =>
          let a := IntervalFlags.literalValues (x ∘ Sum.inr)
          let af := Sum.elim a (CoherentWrite.values ps a)
          let y := CoherentWrite.move (CoherentWrite.values flips) CoherentWrite.controls
            (Sum.elim af (x ∘ Sum.inl))
          Slots.phase (Bank.eval signs y) * ψ (Sum.elim (y ∘ Sum.inr) (x ∘ Sum.inr))) := by
  obtain ⟨K,H⟩ := wrap_rails
  obtain ⟨C,E,D,F,J⟩ := FlagDispatch.native_interval_signed_write
  refine ⟨K,C,E,D,F,?_⟩
  intro B L _ _ _ _ n lo hi A ps signs flips d hs hf
  obtain ⟨R,p,pd,pw,pe⟩ := J n lo hi signs flips d hs hf
  let U (ψ : Ket (Fin n ⊕ L)) : Ket (Fin n ⊕ L) := fun x =>
    let a := IntervalFlags.literalValues (x ∘ Sum.inl)
    let af := Sum.elim a (CoherentWrite.values ps a)
    let y := CoherentWrite.move (CoherentWrite.values flips) CoherentWrite.controls
      (Sum.elim af (x ∘ Sum.inr))
    Slots.phase (Bank.eval signs y) * ψ (Sum.elim (x ∘ Sum.inl) (y ∘ Sum.inr))
  obtain ⟨S,q,qd,qw,qe⟩ := H n R p U (fun ψ => by
    rw [pe,signed_write_railInput ps signs flips])
  refine ⟨S,q,by omega,by omega,?_⟩
  intro ψ
  let φ := relabel (Equiv.sumComm L (Fin n)) ψ
  have eq : relabel (Equiv.sumComm (Fin n) L) φ = ψ := by
    funext x
    apply congrArg ψ
    funext j
    cases j <;> rfl
  calc
    run q (cleanInput ψ) = cleanInput (relabel (Equiv.sumComm (Fin n) L) (U φ)) := by
      nth_rw 1 [← eq]
      exact qe φ
    _ = _ := by
      apply congrArg cleanInput
      funext x
      have a : (x ∘ Equiv.sumComm (Fin n) L) ∘ Sum.inl = x ∘ Sum.inr := rfl
      have b : (x ∘ Equiv.sumComm (Fin n) L) ∘ Sum.inr = x ∘ Sum.inl := rfl
      simp only [relabel,U,a,b]
      congr 1
      change ψ (_ ∘ Equiv.sumComm L (Fin n)) = _
      apply congrArg ψ
      funext j
      cases j <;> rfl

/-- Start of a branch's half-open interval in an ordered bank. -/
def start {V : Type} : (bank : List (ℕ × V)) → Fin bank.length → ℕ
  | [], j => Fin.elim0 j
  | (size,_)::rest, j => Fin.cases 0 (fun k => size + start rest k) j

theorem ordered_interval {V : Type} (fallback : V) (bank : List (ℕ × V))
    (a : ℕ) (fits : a < IntervalSelect.length bank) :
    ∃ b : Fin bank.length, IntervalSelect.select fallback bank a = (bank.get b).2 ∧
      ∀ j : Fin bank.length, (start bank j ≤ a ∧ a < start bank j+(bank.get j).1) ↔ j = b := by
  induction bank generalizing a with
  | nil => simp [IntervalSelect.length] at fits
  | cons entry bank ih =>
    obtain ⟨size,v⟩ := entry
    change a < size+IntervalSelect.length bank at fits
    by_cases h : a < size
    · refine ⟨0,by simp [IntervalSelect.select,h],?_⟩
      intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [start,h]
      · change (size + start bank k ≤ a ∧ _) ↔ k.succ = 0
        exact iff_of_false (fun h₁ => (Nat.not_le_of_lt h) ((Nat.le_add_right _ _).trans h₁.1))
          (Fin.succ_ne_zero k)
    · obtain ⟨b,hb,unique⟩ := ih (a-size) (by omega)
      refine ⟨b.succ,by simpa [IntervalSelect.select,h] using hb,?_⟩
      intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [start,h,Ne.symm (Fin.succ_ne_zero b)]
      · change (size + start bank k ≤ a ∧ a < size + start bank k + (bank.get k).1) ↔ _
        rw [Fin.succ_inj,← unique k]
        omega

/-- Real signed Pauli action on a data ket, with the sign evaluated
at the input of the bit flip. -/
def pauliMap {L : Type} [Fintype L] (P : FlagDispatch.RealPauli L) :
    Ket L →ₗ[ℂ] Ket L where
  toFun ψ := fun x =>
    let y := fun l => xor (x l) (P.xMask l)
    Slots.phase (Bank.eval (P.signRow id) y) * ψ y
  map_add' ψ φ := by
    funext x
    exact mul_add _ _ _
  map_smul' c ψ := by
    funext x
    change _ * (c * _) = c * (_ * _)
    ring

private theorem sign_eval_data {L W : Type} [Fintype L] (P : FlagDispatch.RealPauli L)
    (wire : L → W) (x : W → Bool) :
    Bank.eval (P.signRow wire) x = Bank.eval (P.signRow id) (x ∘ wire) := by
  simp only [FlagDispatch.RealPauli.signRow,Bank.eval_add]
  congr 1
  · cases P.negative <;> rfl
  · generalize (Finset.univ.toList.filter P.zMask) = ls
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      change xor (x (wire l) && true) (Bank.eval (ls.map fun l => [wire l]) x) =
        xor (x (wire l) && true) (Bank.eval (ls.map fun l => [id l]) (x ∘ wire))
      rw [ih]

/-- The selected Pauli and the native banks agree on every in-range
ordinary address, even when some intervals have zero length. -/
theorem ordered_pauli_action {L : Type} [Fintype L] [DecidableEq L] (n : ℕ)
    (bank : List (ℕ × FlagDispatch.RealPauli L)) (fallback : FlagDispatch.RealPauli L)
    (total : IntervalSelect.length bank = 2^n) :
    let B := Fin bank.length
    let A := IntervalFlags.Literal n
    let lo := start bank
    let hi := fun b : B => lo b + (bank.get b).1
    let indices := CoherentWrite.controls (B := B)
    let signs := FlagDispatch.maskedBank (fun b => Sum.inl (Sum.inr b))
      (fun b => (bank.get b).2.signRow (W := (A ⊕ B) ⊕ L) Sum.inr) indices
    let flips := fun l => FlagDispatch.maskedBank (Sum.inr : B → A ⊕ B)
      (fun b => if (bank.get b).2.xMask l then [[]] else []) indices
    Bank.degreeLE signs 2 ∧ (∀ l, Bank.degreeLE (flips l) 1) ∧
    signs.length ≤ bank.length*(1+Fintype.card L) ∧
    (∀ l, (flips l).length ≤ bank.length) ∧
    ∀ ψ x,
      (let a := IntervalFlags.literalValues (x ∘ Sum.inr)
       let af := Sum.elim a (CoherentWrite.values (fun b => IntervalFlags.intervalPoly n (lo b) (hi b)) a)
       let y := CoherentWrite.move (CoherentWrite.values flips) CoherentWrite.controls
         (Sum.elim af (x ∘ Sum.inl))
       Slots.phase (Bank.eval signs y) * ψ (Sum.elim (y ∘ Sum.inr) (x ∘ Sum.inr))) =
      IntervalSelect.dispatch
        (fun w => pauliMap (IntervalSelect.select fallback bank (IntervalFlags.addressValue n w))) ψ x := by
  intro B A lo hi indices signs flips
  have nd : indices.Nodup := Finset.nodup_toList _
  obtain ⟨ds,df,ls,lf,action⟩ :=
    FlagDispatch.signed_pauli_banks (A := A) (fun b => (bank.get b).2) indices nd
  have il : indices.length = bank.length := by simp [indices,CoherentWrite.controls,B]
  refine ⟨ds,df,by simpa only [il] using ls,fun l => by simpa only [il] using lf l,?_⟩
  intro ψ x
  let w := x ∘ Sum.inr
  let a := IntervalFlags.literalValues w
  let ps := fun b => IntervalFlags.intervalPoly n (lo b) (hi b)
  let af := Sum.elim a (CoherentWrite.values ps a)
  let y := CoherentWrite.move (CoherentWrite.values flips) CoherentWrite.controls
    (Sum.elim af (x ∘ Sum.inl))
  have fits : IntervalFlags.addressValue n w < IntervalSelect.length bank :=
    by rw [total]; exact IntervalFlags.addressValue_lt n w
  obtain ⟨b,selected,unique⟩ := ordered_interval fallback bank _ fits
  have active (j : B) : af (.inr j) = true ↔ j = b := by
    change CoherentWrite.values ps (IntervalFlags.literalValues w) j = true ↔ _
    rw [show CoherentWrite.values ps (IntervalFlags.literalValues w) j =
          decide (lo j ≤ IntervalFlags.addressValue n w ∧ IntervalFlags.addressValue n w < hi j) from
        IntervalFlags.intervalPoly_eval n (lo j) (hi j) (Nat.le_add_right _ _) w,
      decide_eq_true_eq]
    exact unique j
  obtain ⟨shift,phase⟩ := action af (x ∘ Sum.inl) b (by simp [indices,CoherentWrite.controls])
    (fun j _ => active j)
  change Slots.phase (Bank.eval signs y) * ψ (Sum.elim (y ∘ Sum.inr) w) = _
  rw [phase,sign_eval_data,shift]
  change _ = pauliMap (IntervalSelect.select fallback bank _) (Spectator.slice ψ w) (x ∘ Sum.inl)
  rw [selected]
  rfl

/-- Compile a full ordered real signed Pauli bank on an ordinary address.
The private width depends on the interval count, the data width, and
the address exponent, with no factor exponential in the exponent. -/
theorem native_ordered_pauli_select :
    ∃ K C E M : ℕ, ∀ {L : Type} [Fintype L] [DecidableEq L] (n : ℕ)
      (bank : List (ℕ × FlagDispatch.RealPauli L)) (fallback : FlagDispatch.RealPauli L)
      (_ : IntervalSelect.length bank = 2^n),
      ∃ (R : Paper.Composition.Register) (p : Program ((L ⊕ Fin n) ⊕ R.Wire)),
        depth p ≤ 420 * Manuscript.depthBound + 1474 ∧
        Fintype.card R.Wire ≤ K*n + bank.length +
          bank.length*(2*(n+1))*(C*(n+6)^E) + bank.length*(1+2*Fintype.card L)*M ∧
        ∀ ψ, run p (cleanInput ψ) = cleanInput (IntervalSelect.dispatch
          (fun w => pauliMap (IntervalSelect.select fallback bank (IntervalFlags.addressValue n w))) ψ) := by
  obtain ⟨K,C,E,D,F,H⟩ := native_interval_select
  refine ⟨K,C,E,D*8^F,?_⟩
  intro L _ _ n bank fallback total
  let B := Fin bank.length
  let A := IntervalFlags.Literal n
  let lo := start bank
  let hi := fun b : B => lo b+(bank.get b).1
  let indices := CoherentWrite.controls (B := B)
  let signs := FlagDispatch.maskedBank (fun b => Sum.inl (Sum.inr b))
    (fun b => (bank.get b).2.signRow (W := (A ⊕ B) ⊕ L) Sum.inr) indices
  let flips := fun l => FlagDispatch.maskedBank (Sum.inr : B → A ⊕ B)
    (fun b => if (bank.get b).2.xMask l then [[]] else []) indices
  have act := ordered_pauli_action n bank fallback total
  obtain ⟨ds,df,ls,lf,action⟩ := act
  obtain ⟨R,p,pd,pw,pe⟩ := H n lo hi signs flips 2 ds (fun l => Bank.degree_mono (df l) (by decide))
  have count (ls' : List L) :
      (CoherentWrite.polynomial flips ls').length ≤ bank.length*ls'.length := by
    induction ls' with
    | nil => simp [CoherentWrite.polynomial,Bank.sum]
    | cons l rest ih =>
      change (CoherentWrite.row (flips l) l ++ CoherentWrite.polynomial flips rest).length ≤ _
      simp only [List.length_append,CoherentWrite.row,List.length_map,List.length_cons,Nat.mul_succ]
      rw [add_comm]
      exact Nat.add_le_add ih (lf l)
  have size := count (CoherentWrite.controls (B := L))
  simp only [CoherentWrite.controls,Finset.length_toList,Finset.card_univ] at size
  have terms : signs.length + (CoherentWrite.polynomial flips CoherentWrite.controls).length ≤
      bank.length * (1+2*Fintype.card L) := by
    calc
      _ ≤ bank.length*(1+Fintype.card L)+bank.length*Fintype.card L := Nat.add_le_add ls size
      _ = _ := by ring
  refine ⟨R,p,pd,?_,?_⟩
  · have cardB : Fintype.card B = bank.length := Fintype.card_fin _
    rw [cardB] at pw
    exact pw.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ terms) _)
  · intro ψ
    rw [pe]
    exact congrArg cleanInput (funext (action ψ))

instance {L : Type} : Neg (FlagDispatch.RealPauli L) :=
  ⟨fun p => {p with negative := !p.negative}⟩

theorem pauliMap_neg {L : Type} [Fintype L] (p : FlagDispatch.RealPauli L) :
    pauliMap (-p) = -pauliMap p := by
  apply LinearMap.ext
  intro ψ
  funext x
  let y := fun l => xor (x l) (p.xMask l)
  change Slots.phase (Bank.eval ((-p).signRow id) y) * ψ y =
    -(Slots.phase (Bank.eval (p.signRow id) y) * ψ y)
  have f : Bank.eval ((-p).signRow id) y = !Bank.eval (p.signRow id) y := by
    rcases p with ⟨b,xs,zs⟩
    cases b <;> simp [Neg.neg,FlagDispatch.RealPauli.signRow,Bank.eval]
  rw [f]
  cases Bank.eval (p.signRow id) y <;> simp [Slots.phase]

private theorem select_map {V W : Type} (f : V → W) (fallback : V)
    (bank : List (ℕ × V)) (a : ℕ) :
    IntervalSelect.select (f fallback) (bank.map (Prod.map id f)) a =
      f (IntervalSelect.select fallback bank a) := by
  induction bank generalizing a with
  | nil => rfl
  | cons entry bank ih =>
    obtain ⟨size,v⟩ := entry
    by_cases h : a < size <;> simp [IntervalSelect.select,h,ih]

/-- Physical zero-work projection of a dyadically padded signed Pauli sum. -/
theorem native_padded_pauli_block :
    ∃ K C E M : ℕ, ∀ {L : Type} [Fintype L] [DecidableEq L] (n : ℕ)
      (entries : List (ℤ × FlagDispatch.RealPauli L)) (identity : FlagDispatch.RealPauli L)
      (_ : IntervalSelect.signedMass entries ≤ 2^n),
      ∃ (R : Paper.Composition.Register) (p : Program (L ⊕ (Fin (n+1) ⊕ R.Wire))),
        depth p ≤ 420 * Manuscript.depthBound + 1476 ∧
        Fintype.card R.Wire ≤ K*(n+1) + (entries.length+2) +
          (entries.length+2)*(2*(n+2))*(C*(n+7)^E) +
          (entries.length+2)*(1+2*Fintype.card L)*M ∧
        ∀ ψ, FreshBlocks.block (run p) ψ =
          ((2 : ℂ)^n)⁻¹ • (entries.map (fun entry => entry.1 • pauliMap entry.2)).sum ψ := by
  obtain ⟨K,C,E,M,H⟩ := native_ordered_pauli_select
  refine ⟨K,C,E,M,?_⟩
  intro L _ _ n entries identity fits
  let bank := IntervalSelect.paddedBank entries n identity
  have total : IntervalSelect.length bank = 2^(n+1) := by
    have app (a b : List (ℕ × FlagDispatch.RealPauli L)) :
        IntervalSelect.length (a++b) = IntervalSelect.length a+IntervalSelect.length b := by
      simp [IntervalSelect.length]
    unfold bank IntervalSelect.paddedBank
    rw [app,IntervalSelect.signedBank_length]
    simpa [IntervalSelect.length,add_assoc] using residual_padding (IntervalSelect.signedMass entries) n fits
  have size : bank.length = entries.length+2 := by
    simp [bank,IntervalSelect.paddedBank,IntervalSelect.signedBank]
  obtain ⟨R,p,d,w,exactly⟩ := H (n+1) bank identity total
  let es := entries.map (Prod.map id pauliMap)
  have esMass : IntervalSelect.signedMass es = IntervalSelect.signedMass entries := by
    simp [es,IntervalSelect.signedMass,List.map_map,Function.comp_def]
  have esBank : IntervalSelect.paddedBank es n (pauliMap identity) = bank.map (Prod.map id pauliMap) := by
    simp only [es,bank,IntervalSelect.paddedBank,List.map_append,List.map_cons,List.map_nil,
      esMass,Prod.map_apply,id_eq,pauliMap_neg]
    congr 1
    simp only [IntervalSelect.signedBank,List.map_map,Function.comp_def,Prod.map_apply,id_eq]
    apply List.map_congr_left
    intro e _
    by_cases h : 0 ≤ e.1 <;> simp [h,pauliMap_neg]
  refine ⟨R,IntervalSelect.projectedProgram p,?_,?_,?_⟩
  · rw [IntervalSelect.projectedProgram_depth]
    omega
  · simpa only [size,show n+1+6 = n+7 by omega] using w
  have selected (ψ : Ket (L ⊕ Fin (n+1))) : run p (cleanInput ψ) = cleanInput
      (IntervalSelect.dispatch
        (fun w => IntervalSelect.select (pauliMap identity) (IntervalSelect.paddedBank es n (pauliMap identity))
          (IntervalFlags.addressValue _ w)) ψ) := by
    rw [exactly,esBank]
    simp only [select_map]
  simpa [es,List.map_map,Function.comp_def] using
    IntervalSelect.signed_projected_block n es (pauliMap identity) (esMass.symm ▸ fits) p selected

/-- Two physical branches with disjoint scratch registers compose their
zero blocks, allowing leakage in each branch. -/
theorem native_projected_pair {X A B : Type} [DecidableEq X] [DecidableEq A] [DecidableEq B]
    [Fintype A] [Fintype B] (p : Program (X ⊕ A)) (q : Program (X ⊕ B)) :
    ∃ r : Program (X ⊕ (A ⊕ B)), depth r = depth p + depth q ∧
      ∀ ψ, FreshBlocks.block (run r) ψ =
        FreshBlocks.block (run q) (FreshBlocks.block (run p) ψ) := by
  let e := (Equiv.sumAssoc X B A).trans
    ((Equiv.sumCongr (Equiv.refl X) (Equiv.sumComm B A)).trans (Equiv.sumAssoc X A B).symm)
  let a := parallel p ([] : Program B)
  let b := (parallel q ([] : Program A)).map (Layer.rename e.toEmbedding)
  let E := Equiv.sumAssoc X A B
  refine ⟨(a++b).map (Layer.rename E.toEmbedding),?_,?_⟩
  · have da := parallel_depth p ([] : Program B)
    have db := parallel_depth q ([] : Program A)
    simp only [depth,List.length_map,List.length_append,List.length_nil,Nat.max_zero,a,b] at *
    omega
  · intro ψ
    funext x
    change run ((a++b).map (Layer.rename E.toEmbedding)) (cleanInput ψ)
      (Sum.elim x (fun _ => false)) = _
    rw [← nested_input (A := A) (B := B) ψ,rename_run]
    have coord : Sum.elim x (fun _ => false) ∘ E =
        Sum.elim (Sum.elim x (fun _ => false)) (fun _ => false) := by
      funext j
      rcases j with (j|j)|j <;> rfl
    simp only [relabel, coord, run_append]
    have ea (v : Ket ((X ⊕ A) ⊕ B)) : run a v = FreshBlocks.first (run p) v := by
      funext t
      have h := congrFun (Spectator.parallel_slice p v (t ∘ Sum.inr)) (t ∘ Sum.inl)
      have cfg : Sum.elim (t ∘ Sum.inl) (t ∘ Sum.inr) = t := by
        funext j
        cases j <;> rfl
      rw [Spectator.slice,cfg] at h
      exact h
    have eb (v : Ket ((X ⊕ A) ⊕ B)) : run b v = FreshBlocks.second (run q) v := by
      have pack : relabel e (relabel e.symm v) = v := by
        funext t
        apply congrArg v
        funext j
        exact congrArg t (e.apply_symm_apply j)
      change run ((parallel q []).map (Layer.rename e.toEmbedding)) v = _
      rw [← pack,rename_run,pack]
      funext t
      let u := t ∘ e
      have h := congrFun (Spectator.parallel_slice q (relabel e.symm v) (u ∘ Sum.inr))
        (u ∘ Sum.inl)
      have cfg : Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) = u := by
        funext j
        cases j <;> rfl
      rw [Spectator.slice,cfg] at h
      change run (parallel q []) (relabel e.symm v) u = _
      rw [h]
      congr 1
      · funext y
        apply congrArg v
        funext j
        rcases j with (j|j)|j <;> rfl
      · funext j
        cases j <;> rfl
    rw [ea,eb]
    exact congrFun (FreshBlocks.composed_block (run p) (run q) ψ
      (fun z v => by simpa only [linearRun_apply] using (linearRun p).map_smul z v)) x

/-- Two phase-exact controlled blocks on separate work registers yield
the approximation/residual multiplexer for OAA. Neither arm needs to
be a clean implementation of the contraction it encodes. -/
theorem amplify_projected_arms :
    ∃ C E, ∀ {L A B : Type} [Fintype L] [Fintype A] [Fintype B]
      [DecidableEq L] [DecidableEq A] [DecidableEq B]
      (p : Program ((L ⊕ Fin 1) ⊕ A)) (q : Program ((L ⊕ Fin 1) ⊕ B))
      (U : ObliviousAA.RegisterKet L ≃ₗᵢ[ℂ] ObliviousAA.RegisterKet L)
      (T : Ket L →ₗ[ℂ] Ket L),
      (∀ ψ, FreshBlocks.block (run p) ψ =
        IntervalSelect.dispatch (fun w => if w 0 then LinearMap.id else T) ψ) →
      (∀ ψ, FreshBlocks.block (run q) ψ =
        IntervalSelect.dispatch (fun w => if w 0 then IntervalSelect.unitaryKetMap U - T else LinearMap.id) ψ) →
      ∃ (R : Paper.Composition.Register)
        (out : CProgram (L ⊕ ((Fin 1 ⊕ (A ⊕ B)) ⊕ R.Wire))),
        SeparatedClocks out ∧ CClean out (fun ψ => (U (WithLp.toLp 2 ψ)).ofLp) ∧
        cdepth out ≤ 6*(depth p+depth q+2)+2*(70*Manuscript.depthBound+256) ∧
        Fintype.card R.Wire ≤ C*(Fintype.card A+Fintype.card B+6)^E := by
  obtain ⟨C,E,H⟩ := IntervalSelect.amplify_binary_projected_dispatch
  refine ⟨C,E,?_⟩
  intro L A B _ _ _ _ _ _ p q U T hp hq
  obtain ⟨r,d,action⟩ := native_projected_pair p q
  have block (ψ : Ket (L ⊕ Fin 1)) : FreshBlocks.block (run r) ψ =
      IntervalSelect.dispatch (fun w => if w 0 then IntervalSelect.unitaryKetMap U - T else T) ψ := by
    rw [action,hq,hp]
    funext x
    let w := x ∘ Sum.inr
    have slice : Spectator.slice (IntervalSelect.dispatch
        (fun v => if v 0 then LinearMap.id else T) ψ) w =
        (if w 0 then LinearMap.id else T) (Spectator.slice ψ w) := by
      funext y
      rfl
    change (if w 0 then IntervalSelect.unitaryKetMap U - T else LinearMap.id)
      (Spectator.slice (IntervalSelect.dispatch (fun v => if v 0 then LinearMap.id else T) ψ) w)
      (x ∘ Sum.inl) = _
    rw [slice]
    change _ = (if w 0 then IntervalSelect.unitaryKetMap U - T else T)
      (Spectator.slice ψ w) (x ∘ Sum.inl)
    cases e : w 0 <;> simp [e]
  obtain ⟨R,out,sep,clean,dep,width⟩ := H r U T block
  refine ⟨R,out,sep,clean,by simpa only [d] using dep,?_⟩
  simp only [Fintype.card_sum,Fintype.card_fin] at width
  have k : 1 + (Fintype.card A + Fintype.card B) + 5 = Fintype.card A + Fintype.card B + 6 := by omega
  rw [k] at width
  omega

end
end DepthReduction.Exact.SmallRegister.OrdinarySelect

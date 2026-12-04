module

public import DepthReduction.Exact.DyadicResidual
public import DepthReduction.SlotSupport
public import DepthReduction.Exact.IntervalFlags

/-! # Signed interval selection on a dyadic address space -/

@[expose] public section

namespace DepthReduction.Exact.SmallRegister.IntervalSelect

open scoped BigOperators

variable {V : Type}

/-- An ordered bank of consecutive intervals. The first field of each
entry is its length. Zero-length intervals are skipped. -/
def length (bank : List (ℕ × V)) : ℕ := (bank.map Prod.fst).sum

/-- Dispatch to the interval containing the address. The fallback is
only used for an address outside the bank. -/
def select (fallback : V) : List (ℕ × V) → ℕ → V
  | [], _ => fallback
  | (size,branch)::rest, address =>
    if address < size then branch else select fallback rest (address-size)

/-- The address sum of a SELECT bank counts each branch exactly as
many times as its interval length. -/
theorem sum_select [AddCommMonoid V] (fallback : V) (bank : List (ℕ × V)) :
    (∑ i ∈ Finset.range (length bank), select fallback bank i) =
      (bank.map (fun entry => entry.1 • entry.2)).sum := by
  induction bank with
  | nil => simp [length,select]
  | cons entry bank ih =>
    obtain ⟨size,branch⟩ := entry
    change (∑ i ∈ Finset.range (size+length bank), select fallback ((size,branch)::bank) i) =
      size • branch + (bank.map (fun entry => entry.1 • entry.2)).sum
    rw [Finset.sum_range_add,← ih]
    apply congrArg₂ (·+·)
    · calc
        _ = ∑ _i ∈ Finset.range size, branch := by
          apply Finset.sum_congr rfl
          intro i hi
          simp [select,Finset.mem_range.mp hi]
        _ = _ := by simp
    · apply Finset.sum_congr rfl
      intro i _
      have h : ¬ size+i < size := by omega
      simp [select, h,Nat.add_sub_cancel_left]

/-- Every in-range address lies in exactly one of the consecutive
intervals. The inverse coordinate is its offset within that interval. -/
theorem select_append_left (fallback : V) (a b : List (ℕ × V)) (i : ℕ)
    (hi : i < length a) : select fallback (a++b) i = select fallback a i := by
  induction a generalizing i with
  | nil => simp [length] at hi
  | cons x a ih =>
    rcases x with ⟨size,branch⟩
    change i < size+length a at hi
    simp only [List.cons_append,select]
    split_ifs with h
    · rfl
    · exact ih _ (by omega)

theorem select_append_right (fallback : V) (a b : List (ℕ × V)) (i : ℕ) :
    select fallback (a++b) (length a+i) = select fallback b i := by
  induction a with
  | nil => simp [length]
  | cons x a ih =>
    rcases x with ⟨size,branch⟩
    have h : ¬ size+length a+i < size := by omega
    change select fallback ((size,branch)::(a++b)) (size+length a+i) = _
    rw [select,if_neg h,add_assoc,Nat.add_sub_cancel_left]
    exact ih

theorem select_interval (fallback : V) (before after : List (ℕ × V))
    (size : ℕ) (branch : V) (i : ℕ) (lo : length before ≤ i)
    (hi : i < length before+size) :
    select fallback (before++(size,branch)::after) i = branch := by
  rw [← Nat.add_sub_of_le lo,select_append_right,select]
  rw [if_pos (show i-length before < size by omega)]

/-- Expand signed integer numerators into positive intervals, with
negative branches represented by their negatives. Double the interval
lengths to leave an even number of unused addresses. -/
def signedBank [Neg V] (entries : List (ℤ × V)) : List (ℕ × V) :=
  entries.map fun (c,v) => (2*c.natAbs, if 0 ≤ c then v else -v)

def signedMass (entries : List (ℤ × V)) : ℕ :=
  (entries.map fun e => e.1.natAbs).sum

theorem signedBank_length [Neg V] (entries : List (ℤ × V)) :
    length (signedBank entries) = 2*signedMass entries := by
  induction entries with
  | nil => simp [length,signedBank,signedMass]
  | cons e entries ih =>
    change 2*e.1.natAbs+length (signedBank entries) = 2*(e.1.natAbs+signedMass entries)
    rw [ih,Nat.mul_add]

private theorem signed_smul [AddCommGroup V] (c : ℤ) (v : V) :
    c.natAbs • (if 0 ≤ c then v else -v) = c • v := by
  cases c <;> simp [negSucc_zsmul]

theorem signedBank_sum [AddCommGroup V] (entries : List (ℤ × V)) :
    ((signedBank entries).map (fun e => e.1 • e.2)).sum =
      2 • (entries.map (fun e => e.1 • e.2)).sum := by
  induction entries with
  | nil => simp [signedBank]
  | cons e entries ih =>
    change (2*e.1.natAbs) • (if 0 ≤ e.1 then e.2 else -e.2) +
      ((signedBank entries).map (fun e => e.1 • e.2)).sum =
        2 • (e.1 • e.2 + (entries.map (fun e => e.1 • e.2)).sum)
    rw [ih,mul_smul,signed_smul,smul_add]

/-- The leftover address space is filled with equal opposite branches. -/
def paddedBank [Neg V] (entries : List (ℤ × V)) (L : ℕ) (identity : V) : List (ℕ × V) :=
  signedBank entries ++ [(2^L-signedMass entries,identity),(2^L-signedMass entries,-identity)]

/-- Exact projected LCU weight for a full dyadic address space.
A physical SELECT must implement `select` coherently on the data
register, preserving the address. This theorem specifies its required
averaged action without assuming a circuit for that dispatch. -/
theorem signed_address_average [AddCommGroup V] [Module ℂ V] (entries : List (ℤ × V))
    (L : ℕ) (identity : V) (fits : signedMass entries ≤ 2^L) :
    ((2 : ℂ)^(L+1))⁻¹ •
      (∑ i ∈ Finset.range (2^(L+1)), select identity (paddedBank entries L identity) i) =
      ((2 : ℂ)^L)⁻¹ • (entries.map (fun e => e.1 • e.2)).sum := by
  let bank := paddedBank entries L identity
  have count : length bank = 2^(L+1) := by
    have app (a b : List (ℕ × V)) : length (a++b) = length a+length b := by simp [length]
    unfold bank paddedBank
    rw [app,signedBank_length]
    simpa [length,add_assoc] using residual_padding (signedMass entries) L fits
  have weight : (bank.map (fun e => e.1 • e.2)).sum =
      2 • (entries.map (fun e => e.1 • e.2)).sum := by
    simp only [bank,paddedBank,List.map_append,List.sum_append,signedBank_sum,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,smul_neg,add_neg_cancel]
  change _ • (∑ i ∈ Finset.range (2^(L+1)), select identity bank i) = _
  rw [← count,sum_select,weight]
  let v := (entries.map (fun e => e.1 • e.2)).sum
  change ((2 : ℂ)^(L+1))⁻¹ • ((2 : ℕ) • v) = ((2 : ℂ)^L)⁻¹ • v
  rw [show (2 : ℕ) • v = (2 : ℂ) • v by rw [two_nsmul,two_smul ℂ],smul_smul]
  congr 1
  rw [pow_succ,mul_inv_rev]
  field_simp


open Circuit
open Pairing.Preparation.SlotSupport (transform_sum coefficient)

noncomputable section

/-- The diagonal-in-address dispatch. Using a linear map for each
branch lets this act on arbitrary entangled address and data kets. -/
def dispatch {L : Type} {n : ℕ}
    (branches : ((Fin n → Bool) → (Ket L →ₗ[ℂ] Ket L)))
    (ψ : Ket (L ⊕ Fin n)) : Ket (L ⊕ Fin n) :=
  fun x => branches (x ∘ Sum.inr) (Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl)

/-- Physically add the two address Hadamard clocks around a supplied
exact phase-one dispatch circuit, with its private work restored. -/
def projectedProgram {L R : Type} [DecidableEq L] [DecidableEq R] {n : ℕ}
    (p : Program ((L ⊕ Fin n) ⊕ R)) : Program (L ⊕ (Fin n ⊕ R)) :=
  let h := parallel (parallel ([] : Program L) [SignedCube.uniformLayer (A := Fin n)]) ([] : Program R)
  (h ++ p ++ h).map (Layer.rename (Equiv.sumAssoc L (Fin n) R).toEmbedding)

theorem projectedProgram_depth {L R : Type} [DecidableEq L] [DecidableEq R] {n : ℕ}
    (p : Program ((L ⊕ Fin n) ⊕ R)) : depth (projectedProgram p) = depth p+2 := by
  simp only [projectedProgram,depth,List.length_map,List.length_append]
  change 1+p.length+1 = p.length+2
  omega

/-- The zero block of the physical Hadamard sandwich is the exact
uniform average. The assumed dispatch equality has absolute phase
one. There is no invocation of approximate uncomputation. -/
theorem projectedProgram_zero_block {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] {n : ℕ}
    (p : Program ((L ⊕ Fin n) ⊕ R))
    (branches : (Fin n → Bool) → (Ket L →ₗ[ℂ] Ket L))
    (exactly : ∀ ψ, FreshBlocks.block (run p) ψ = dispatch branches ψ)
    (ψ : Ket L) (x : L → Bool) :
    FreshBlocks.block (run (projectedProgram p)) ψ x =
      ((2 : ℂ)^n)⁻¹ * ∑ w : Fin n → Bool, branches w ψ x := by
  let h : Program (L ⊕ Fin n) := parallel [] [SignedCube.uniformLayer]
  let s := Slots.scale^n
  let start : Ket (L ⊕ Fin n) := run h (cleanInput ψ)
  have init (v : L ⊕ Fin n → Bool) : start v = s*ψ (v ∘ Sum.inl) := by
    change run h (cleanInput ψ) v = _
    rw [clean_tensor]
    simp only [h,parallel_run,run_nil,tensor,SignedCube.uniform_action,Fintype.card_fin,s]
    ring
  have act (w : Fin n → Bool) : dispatch branches start (Sum.elim x w) = s*branches w ψ x := by
    have e : Spectator.slice start w = s • ψ := by
      funext y
      exact init (Sum.elim y w)
    change branches w (Spectator.slice start w) x = _
    rw [e,map_smul]
    rfl
  have exit : run h (dispatch branches start) (Sum.elim x fun _ => false) =
      s*s * ∑ w : Fin n → Bool, branches w ψ x := by
    have hh := congrFun (Spectator.parallel_right_slice [SignedCube.uniformLayer]
      (dispatch branches start) x) (fun _ => false)
    change run h (dispatch branches start) (Sum.elim x fun _ => false) =
      _ at hh
    rw [hh]
    change Pairing.Preparation.SlotSupport.transform (Spectator.rightSlice (dispatch branches start) x)
      (fun _ => false) = _
    rw [transform_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    have coeff : coefficient w (fun _ => false) = s := by
      simp [coefficient,Slots.phase,s]
    change dispatch branches start (Sum.elim x w) * coefficient w (fun _ => false) = _
    rw [act,coeff]
    ring
  let e := Equiv.sumAssoc L (Fin n) R
  change run (projectedProgram p) (cleanInput ψ) (Sum.elim x fun _ => false) = _
  rw [← nested_input (A := Fin n) (B := R) ψ]
  change run ((parallel h [] ++ p ++ parallel h []).map (Layer.rename e.toEmbedding))
    (relabel e (cleanInput (cleanInput ψ))) _ = _
  rw [rename_run]
  have coord : (Sum.elim x (fun _ => false)) ∘ e =
      Sum.elim (Sum.elim x (fun _ => false)) (fun _ => false) := by
    funext j
    rcases j with (l|a)|r <;> rfl
  simp only [relabel,coord]
  change run (parallel h [] ++ p ++ parallel h []) (cleanInput (cleanInput ψ))
    (Sum.elim (Sum.elim x fun _ => false) fun _ => false) = _
  rw [run_append,run_append,logical_action]
  have hsli := congrFun (Spectator.parallel_slice h
    (run p (cleanInput start)) (fun _ : R => false)) (Sum.elim x (fun _ => false))
  change run (parallel h []) (run p (cleanInput start))
      (Sum.elim (Sum.elim x (fun _ => false)) (fun _ => false)) =
    run h (FreshBlocks.block (run p) start) (Sum.elim x (fun _ => false)) at hsli
  rw [hsli,exactly]
  rw [exit]
  have hs : s*s = ((2 : ℂ)^n)⁻¹ := by
    dsimp [s]
    rw [← mul_pow,Slots.scale_sq,one_div,inv_pow]
  rw [hs]

theorem projectedProgram_block {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] {n : ℕ}
    (p : Program ((L ⊕ Fin n) ⊕ R))
    (branches : (Fin n → Bool) → (Ket L →ₗ[ℂ] Ket L))
    (exactly : ∀ ψ, run p (cleanInput ψ) = cleanInput (dispatch branches ψ))
    (ψ : Ket L) (x : L → Bool) :
    FreshBlocks.block (run (projectedProgram p)) ψ x =
      ((2 : ℂ)^n)⁻¹ * ∑ w : Fin n → Bool, branches w ψ x := by
  apply projectedProgram_zero_block p branches
  intro φ
  funext y
  change run p (cleanInput φ) (Sum.elim y (fun _ => false)) = _
  rw [exactly]
  simp [cleanInput]

/-- Realize the signed LCU block from a physical phase-one dispatch
indexed by the same address value as the native comparison bank. -/
theorem signed_projected_block {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (n : ℕ)
    (entries : List (ℤ × (Ket L →ₗ[ℂ] Ket L))) (identity : Ket L →ₗ[ℂ] Ket L)
    (fits : signedMass entries ≤ 2^n)
    (p : Program ((L ⊕ Fin (n+1)) ⊕ R))
    (exactly : ∀ ψ, run p (cleanInput ψ) = cleanInput (dispatch
      (fun w => select identity (paddedBank entries n identity) (IntervalFlags.addressValue _ w)) ψ)) :
    ∀ ψ, FreshBlocks.block (run (projectedProgram p)) ψ =
      ((2 : ℂ)^n)⁻¹ • (entries.map (fun entry => entry.1 • entry.2)).sum ψ := by
  intro ψ
  funext x
  rw [projectedProgram_block _ _ exactly]
  let f (i : ℕ) := select identity (paddedBank entries n identity) i
  have reindex : (∑ w : Fin (n+1) → Bool, f (IntervalFlags.addressValue _ w) ψ x) =
      ∑ i ∈ Finset.range (2^(n+1)), f i ψ x :=
    (Equiv.sum_comp (IntervalFlags.addressEquiv (n+1)) (fun i => f i.val ψ x)).trans
      (Fin.sum_univ_eq_sum_range (fun i => f i ψ x) (2^(n+1)))
  rw [show (∑ w : Fin (n+1) → Bool,
      select identity (paddedBank entries n identity) (IntervalFlags.addressValue _ w) ψ x) =
        ∑ i ∈ Finset.range (2^(n+1)), f i ψ x from reindex]
  have weights := congrArg (fun T : Ket L →ₗ[ℂ] Ket L => T ψ x)
    (signed_address_average entries n identity fits)
  simpa only [LinearMap.smul_apply,LinearMap.sum_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,f] using weights

/-- A one-bit dispatch between an approximation and its exact residual
has the precise half block required by the physical OAA compiler. -/
theorem binary_residual_projected_half_block {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R]
    (p : Program ((L ⊕ Fin 1) ⊕ R))
    (A E : Ket L →ₗ[ℂ] Ket L) (U : Ket L →ₗ[ℂ] Ket L) (residual : E = U-A)
    (exactly : ∀ ψ, FreshBlocks.block (run p) ψ =
      dispatch (fun w => if w 0 then E else A) ψ) :
    ∀ ψ, FreshBlocks.block (run (projectedProgram p)) ψ = (2⁻¹ : ℂ) • U ψ := by
  intro ψ
  funext x
  rw [projectedProgram_zero_block _ _ exactly]
  have reindex :
      (∑ w : Fin 1 → Bool, (if w 0 then E else A) ψ x) = A ψ x+E ψ x := by
    have h := (Equiv.sum_comp (IntervalFlags.addressEquiv 1).symm
      (fun w => (if w 0 then E else A) ψ x)).symm
    rw [h]
    change (∑ i : Fin 2, (if IntervalFlags.addressWord 1 i.val 0 then E else A) ψ x) = _
    rw [Fin.sum_univ_two]
    rfl
  rw [reindex,residual]
  simp only [LinearMap.sub_apply,Pi.sub_apply,pow_one,Pi.smul_apply,smul_eq_mul]
  congr 1
  abel


/-- A one-bit dispatch between an approximation and its exact residual
has the precise half block required by the physical OAA compiler. -/
theorem binary_residual_half_block {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R]
    (p : Program ((L ⊕ Fin 1) ⊕ R))
    (A E : Ket L →ₗ[ℂ] Ket L) (U : Ket L →ₗ[ℂ] Ket L) (residual : E = U-A)
    (exactly : ∀ ψ, run p (cleanInput ψ) =
      cleanInput (dispatch (fun w => if w 0 then E else A) ψ)) :
    ∀ ψ, FreshBlocks.block (run (projectedProgram p)) ψ = (2⁻¹ : ℂ) • U ψ := by
  apply binary_residual_projected_half_block p A E U residual
  intro ψ
  funext x
  change run p (cleanInput ψ) (Sum.elim x (fun _ => false)) = _
  rw [exactly]
  simp [cleanInput]

/-- The ket representation of a logical unitary. -/
def unitaryKetMap {L : Type} [Fintype L] [DecidableEq L] (U : ObliviousAA.RegisterKet L ≃ₗᵢ[ℂ]
    ObliviousAA.RegisterKet L) : Ket L →ₗ[ℂ] Ket L :=
  ((WithLp.linearEquiv 2 ℂ (Ket L)).toLinearMap).comp
    (U.toLinearEquiv.toLinearMap.comp (WithLp.linearEquiv 2 ℂ (Ket L)).symm.toLinearMap)

/-- A phase-exact projected dispatch is enough for the residual half-sum.
Private workspace may leak before OAA, which returns it to zero. -/
theorem amplify_binary_projected_dispatch :
    ∃ C E, ∀ {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
      (p : Program ((L ⊕ Fin 1) ⊕ R))
      (U : ObliviousAA.RegisterKet L ≃ₗᵢ[ℂ] ObliviousAA.RegisterKet L) (A : Ket L →ₗ[ℂ] Ket L),
      (∀ ψ, FreshBlocks.block (run p) ψ =
        dispatch (fun w => if w 0 then unitaryKetMap U - A else A) ψ) →
      ∃ (B : Paper.Composition.Register) (q : CProgram (L ⊕ ((Fin 1 ⊕ R) ⊕ B.Wire))),
        SeparatedClocks q ∧ CClean q (fun ψ => (U (WithLp.toLp 2 ψ)).ofLp) ∧
        cdepth q ≤ 6*(depth p+2)+2*(70*Manuscript.depthBound+256) ∧
        Fintype.card (L ⊕ ((Fin 1 ⊕ R) ⊕ B.Wire)) ≤
          Fintype.card (L ⊕ (Fin 1 ⊕ R))+C*(Fintype.card (Fin 1 ⊕ R)+5)^E := by
  obtain ⟨C,E,H⟩ := amplify_separated
  refine ⟨C,E,fun p U A exactly => ?_⟩
  let r := projectedProgram p
  have block (ψ : ObliviousAA.RegisterKet _) :
      FreshBlocks.block (crun (ofNative r)) ψ.ofLp = (2⁻¹ : ℂ) • (U ψ).ofLp := by
    rw [show crun (ofNative r) = run r from funext (crun_ofNative r)]
    exact binary_residual_projected_half_block p A (unitaryKetMap U-A) (unitaryKetMap U) rfl exactly ψ.ofLp
  obtain ⟨B,q,sep,clean,d,w⟩ := H (ofNative r) (separated_ofNative r) U block
  refine ⟨B,q,sep,clean,?_,w⟩
  simpa only [cdepth_ofNative,projectedProgram_depth,r] using d


/-- Supplying the exact binary dispatch closes the physical residual
half-sum and OAA steps, with no phase adjustment assumed at dispatch.
The two address Hadamards are included in the clock overhead. -/
theorem amplify_binary_dispatch :
    ∃ C E, ∀ {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
      (p : Program ((L ⊕ Fin 1) ⊕ R))
      (U : ObliviousAA.RegisterKet L ≃ₗᵢ[ℂ] ObliviousAA.RegisterKet L) (A : Ket L →ₗ[ℂ] Ket L),
      (∀ ψ, run p (cleanInput ψ) = cleanInput
        (dispatch (fun w => if w 0 then unitaryKetMap U - A else A) ψ)) →
      ∃ (B : Paper.Composition.Register) (q : CProgram (L ⊕ ((Fin 1 ⊕ R) ⊕ B.Wire))),
        SeparatedClocks q ∧ CClean q (fun ψ => (U (WithLp.toLp 2 ψ)).ofLp) ∧
        cdepth q ≤ 6*(depth p+2)+2*(70*Manuscript.depthBound+256) ∧
        Fintype.card (L ⊕ ((Fin 1 ⊕ R) ⊕ B.Wire)) ≤
          Fintype.card (L ⊕ (Fin 1 ⊕ R))+C*(Fintype.card (Fin 1 ⊕ R)+5)^E := by
  obtain ⟨C,E,H⟩ := amplify_binary_projected_dispatch
  refine ⟨C,E,fun p U A exactly => H p U A ?_⟩
  intro ψ
  funext x
  change run p (cleanInput ψ) (Sum.elim x (fun _ => false)) = _
  rw [exactly]
  simp [cleanInput]

/-- Two separately controlled branches give a binary multiplexer when
their phase-one clean actions hold on the same address layout. The
inactive arm is the identity on the complete data slice. -/
theorem binary_dispatch_append {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (p₀ p₁ : Program ((L ⊕ Fin 1) ⊕ R))
    (A E : Ket L →ₗ[ℂ] Ket L)
    (left : ∀ ψ, run p₀ (cleanInput ψ) = cleanInput
      (dispatch (fun w => if w 0 then LinearMap.id else A) ψ))
    (right : ∀ ψ, run p₁ (cleanInput ψ) = cleanInput
      (dispatch (fun w => if w 0 then E else LinearMap.id) ψ)) :
    ∀ ψ, run (p₀++p₁) (cleanInput ψ) =
      cleanInput (dispatch (fun w => if w 0 then E else A) ψ) := by
  intro ψ
  rw [run_append,left,right]
  congr 1
  funext x
  let w := x ∘ Sum.inr
  have slice : Spectator.slice (dispatch (fun w => if w 0 then LinearMap.id else A) ψ) w =
      (if w 0 then LinearMap.id else A) (Spectator.slice ψ w) := by
    funext y
    rfl
  change (if w 0 then E else LinearMap.id)
    (Spectator.slice (dispatch (fun w => if w 0 then LinearMap.id else A) ψ) w) (x ∘ Sum.inl) =
      (if w 0 then E else A) (Spectator.slice ψ w) (x ∘ Sum.inl)
  rw [slice]
  cases h : w 0 <;> simp [h]


end

end DepthReduction.Exact.SmallRegister.IntervalSelect

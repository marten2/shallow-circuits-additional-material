module

public import DepthReduction.Exact.ControlledPauliBlock
public import DepthReduction.Exact.ResidualPauliTrace

/-! # Exact native phase tags for interval SELECT -/

@[expose] public section

namespace DepthReduction.Exact.SmallRegister.PhaseTags

open Circuit IntervalSelect OrdinarySelect

noncomputable section

/-- Two bits encode the four factors 1, i, ζ and iζ. -/
def scalar (tag : Bool → Bool) : ℂ :=
  (if tag false then Complex.I else 1) * (if tag true then eighthRoot else 1)

def tagPauli (tag : Bool → Bool) : FlagDispatch.RealPauli Bool :=
  ⟨false,tag,fun _ => false⟩

theorem tagPauli_apply (tag : Bool → Bool) (ψ : Ket Bool) (x : Bool → Bool) :
    pauliMap (tagPauli tag) ψ x = ψ (fun j => xor (x j) (tag j)) := by
  change Slots.phase (Bank.eval ((tagPauli tag).signRow id) _) * _ = _
  simp [tagPauli,FlagDispatch.RealPauli.signRow,Bank.eval,Slots.phase]

private theorem map_select {V W : Type} (f : V → W) (fallback : V)
    (bank : List (ℕ × V)) (a : ℕ) :
    select (f fallback) (bank.map (Prod.map id f)) a = f (select fallback bank a) := by
  induction bank generalizing a with
  | nil => rfl
  | cons entry bank ih =>
    obtain ⟨size,v⟩ := entry
    by_cases h : a < size <;> simp [select,h,ih]

private def phaseClocks {n : ℕ} : Program (Bool ⊕ Fin n) :=
  [⟨[.S (.inl false)],by simp⟩,⟨[.T (.inl true)],by simp⟩]

private theorem phaseClocks_run {n : ℕ} (ψ : Ket (Bool ⊕ Fin n)) (x : Bool ⊕ Fin n → Bool) :
    run phaseClocks ψ x = scalar (x ∘ Sum.inl) * ψ x := by
  change (if x (.inl true) then eighthRoot else 1) *
    ((if x (.inl false) then Complex.I else 1) * ψ x) = _
  simp only [scalar,Function.comp_apply]
  ring

private def flip {n : ℕ} (tag : (Fin n → Bool) → Bool → Bool) (x : Bool ⊕ Fin n → Bool) :
    Bool ⊕ Fin n → Bool :=
  Sum.elim (fun j => xor (x (.inl j)) (tag (x ∘ Sum.inr) j)) (x ∘ Sum.inr)

private theorem dispatch_tags {n : ℕ} (tag : (Fin n → Bool) → Bool → Bool)
    (ψ : Ket (Bool ⊕ Fin n)) :
    dispatch (fun w => pauliMap (tagPauli (tag w))) ψ = ψ ∘ flip tag := by
  funext x
  exact tagPauli_apply _ _ _

private theorem flip_twice {n : ℕ} (tag : (Fin n → Bool) → Bool → Bool)
    (x : Bool ⊕ Fin n → Bool) : flip tag (flip tag x) = x := by
  funext j
  rcases j with b|i
  · change xor (xor (x (.inl b)) (tag (x ∘ Sum.inr) b)) (tag (x ∘ Sum.inr) b) = x (.inl b)
    cases x (.inl b) <;> cases tag (x ∘ Sum.inr) b <;> rfl
  · rfl

/-- Compute the two selected tag bits, apply exactly S and T, and
erase the tag bits. The address, including any external selector bit
encoded in it, is unchanged. -/
theorem native_tag_phase :
    ∃ K C E M : ℕ, ∀ (n : ℕ) (bank : List (ℕ × (Bool → Bool)))
      (fallback : Bool → Bool) (_ : IntervalSelect.length bank = 2^n),
      ∃ (R : Paper.Composition.Register) (p : Program (Fin n ⊕ R.Wire)),
        depth p ≤ 840 * Manuscript.depthBound + 2950 ∧
        Fintype.card R.Wire ≤ 2 + K*n + bank.length +
          bank.length*(2*(n+1))*(C*(n+6)^E) + bank.length*5*M ∧
        ∀ ψ, run p (cleanInput ψ) = cleanInput (fun x =>
          scalar (select fallback bank (IntervalFlags.addressValue n x)) * ψ x) := by
  obtain ⟨K,C,E,M,H⟩ := native_ordered_pauli_select
  refine ⟨K,C,E,M,?_⟩
  intro n bank fallback len
  let bank' := bank.map (Prod.map id tagPauli)
  have length_eq : IntervalSelect.length bank' = 2^n := by
    simpa [bank',IntervalSelect.length,List.map_map,Function.comp_def] using len
  obtain ⟨R,p,pd,pw,pe⟩ := H n bank' (tagPauli fallback) length_eq
  let phase := parallel (phaseClocks (n := n)) ([] : Program R.Wire)
  let e := (Equiv.sumCongr (Equiv.sumComm Bool (Fin n)) (Equiv.refl R.Wire)).trans
    (Equiv.sumAssoc (Fin n) Bool R.Wire)
  let V : Paper.Composition.Register := ⟨Bool ⊕ R.Wire,inferInstance,inferInstance⟩
  refine ⟨V,(p++phase++p).map (Layer.rename e.toEmbedding),?_,?_,?_⟩
  · have d : depth phase = 2 := rfl
    simp only [depth,List.length_map,List.length_append] at *
    omega
  · change Fintype.card (Bool ⊕ R.Wire) ≤ _
    simp only [Fintype.card_sum,Fintype.card_bool,bank',List.length_map] at pw ⊢
    simpa only [Nat.add_assoc,Nat.reduceAdd] using Nat.add_le_add_left pw 2
  · intro ψ
    let tag := fun x => select fallback bank (IntervalFlags.addressValue n x)
    let input (φ : Ket (Fin n)) := relabel (Equiv.sumComm (Fin n) Bool)
      (cleanInput (A := Bool) φ)
    have pack (φ : Ket (Fin n)) : relabel e (cleanInput (input φ)) = cleanInput φ := by
      rw [← nested_input (A := Bool) (B := R.Wire)]
      funext x
      rfl
    have act (φ : Ket (Bool ⊕ Fin n)) :
        run p (cleanInput φ) = cleanInput (φ ∘ flip tag) := by
      rw [pe]
      simp only [bank',map_select]
      rw [dispatch_tags]
    have mid (φ : Ket (Bool ⊕ Fin n)) : run phase (cleanInput φ) =
        cleanInput (fun x => scalar (x ∘ Sum.inl) * φ x) := by
      rw [logical_action]
      apply congrArg cleanInput
      funext x
      exact phaseClocks_run φ x
    rw [← pack ψ,rename_run,run_append,run_append,act,mid,act,← pack]
    apply congrArg (fun φ => relabel e (cleanInput φ))
    funext x
    have addr : flip tag x ∘ Sum.inr = x ∘ Sum.inr := rfl
    have cfg : x ∘ Equiv.sumComm (Fin n) Bool =
        Sum.elim (x ∘ Sum.inr) (x ∘ Sum.inl) := by
      funext j
      cases j <;> rfl
    change scalar (flip tag x ∘ Sum.inl) * input ψ (flip tag (flip tag x)) =
      input (fun y => scalar (tag y) * ψ y) x
    rw [flip_twice]
    simp only [input,relabel,cfg,cleanInput,Sum.elim_inr,Sum.elim_comp_inl]
    by_cases h : ∀ b : Bool, x (.inl b) = false
    · have eq : flip tag x ∘ Sum.inl = tag (x ∘ Sum.inr) := by
        funext b
        change xor (x (.inl b)) (tag (x ∘ Sum.inr) b) = _
        simp [h]
      simp [h,eq]
    · have h' : ¬ (x (.inl false) = false ∧ x (.inl true) = false) := by
        intro hh
        apply h
        intro b
        cases b
        · exact hh.1
        · exact hh.2
      simp [h']

/-- Pair the real Pauli with its exact two-bit phase tag. -/
abbrev TaggedPauli (L : Type) := FlagDispatch.RealPauli L × (Bool → Bool)

def taggedMap {L : Type} [Fintype L] (p : TaggedPauli L) : Ket L →ₗ[ℂ] Ket L :=
  scalar p.2 • pauliMap p.1

/-- Run the phase tag circuit on an address with an arbitrary data
spectator. The phase multiplies every data amplitude at that address. -/
private theorem place_address_phase {L A : Type} [Fintype L] [Fintype A]
    [DecidableEq L] [DecidableEq A] {n : ℕ} (p : Program (Fin n ⊕ A))
    (f : (Fin n → Bool) → ℂ)
    (hp : ∀ ψ, run p (cleanInput ψ) = cleanInput (fun x => f x * ψ x)) :
    ∃ q : Program ((L ⊕ Fin n) ⊕ A), depth q = depth p ∧
      ∀ ψ, run q (cleanInput ψ) = cleanInput (fun x => f (x ∘ Sum.inr) * ψ x) := by
  let e := (Equiv.sumAssoc L (Fin n) A).symm
  let raw := parallel ([] : Program L) p
  refine ⟨raw.map (Layer.rename e.toEmbedding),?_,?_⟩
  · have d := parallel_depth ([] : Program L) p
    simpa [raw,depth] using d
  intro ψ
  have pack (φ : Ket (L ⊕ Fin n)) : relabel e.symm (cleanInput φ) =
      fun x => if ∀ a : A, x (.inr (.inr a)) = false then
        φ (Sum.elim (x ∘ Sum.inl) (fun j => x (.inr (.inl j)))) else 0 := by
    funext x
    have d : (x ∘ e.symm) ∘ Sum.inl =
        Sum.elim (x ∘ Sum.inl) (fun j => x (.inr (.inl j))) := by
      funext j
      cases j <;> rfl
    simp only [relabel,cleanInput,d]
    rfl
  have cancel (φ : Ket (L ⊕ Fin n)) : relabel e (relabel e.symm (cleanInput φ)) = cleanInput φ := by
    funext x
    apply congrArg (cleanInput φ)
    funext j
    exact congrArg x (e.apply_symm_apply j)
  nth_rw 1 [← cancel ψ]
  rw [rename_run]
  rw [← cancel (fun x => f (x ∘ Sum.inr) * ψ x)]
  apply congrArg (relabel e)
  funext x
  let a := x ∘ Sum.inl
  let b := x ∘ Sum.inr
  have cfg : Sum.elim a b = x := by funext j; cases j <;> rfl
  have h := congrFun (Spectator.parallel_right_slice p (relabel e.symm (cleanInput ψ)) a) b
  rw [Spectator.rightSlice,cfg] at h
  change run raw (relabel e.symm (cleanInput ψ)) x = _
  rw [show run raw _ x = _ from h]
  have inp : Spectator.rightSlice (relabel e.symm (cleanInput ψ)) a =
      cleanInput (fun y => ψ (Sum.elim a y)) := by
    funext y
    simp only [Spectator.rightSlice,pack]
    rfl
  rw [inp,hp,pack]
  rfl

/-- Native SELECT with phase tags and ordinary addresses. Its two
component selectors share only the data and address. -/
theorem native_tagged_select :
    ∃ K C E M D F G H : ℕ, ∀ {L : Type} [Fintype L] [DecidableEq L] (n : ℕ)
      (bank : List (ℕ × TaggedPauli L)) (fallback : TaggedPauli L)
      (_ : IntervalSelect.length bank = 2^n),
      ∃ (R : Paper.Composition.Register) (p : Program ((L ⊕ Fin n) ⊕ R.Wire)),
        depth p ≤ 1260 * Manuscript.depthBound + 4424 ∧
        Fintype.card R.Wire ≤ (K*n + bank.length +
          bank.length*(2*(n+1))*(C*(n+6)^E) + bank.length*(1+2*Fintype.card L)*M) +
          (2 + D*n + bank.length +
          bank.length*(2*(n+1))*(F*(n+6)^G) + bank.length*5*H) ∧
        ∀ ψ, run p (cleanInput ψ) = cleanInput (dispatch
          (fun w => taggedMap (select fallback bank (IntervalFlags.addressValue n w))) ψ) := by
  obtain ⟨K,C,E,M,HP⟩ := native_ordered_pauli_select
  obtain ⟨D,F,G,H,HT⟩ := native_tag_phase
  refine ⟨K,C,E,M,D,F,G,H,?_⟩
  intro L _ _ n bank fallback len
  let real := bank.map (Prod.map id Prod.fst)
  let tags := bank.map (Prod.map id Prod.snd)
  have lr : IntervalSelect.length real = 2^n := by
    simpa [real,IntervalSelect.length,List.map_map,Function.comp_def] using len
  have lt : IntervalSelect.length tags = 2^n := by
    simpa [tags,IntervalSelect.length,List.map_map,Function.comp_def] using len
  obtain ⟨R,p,pd,pw,pe⟩ := HP n real fallback.1 lr
  obtain ⟨S,q,qd,qw,qe⟩ := HT n tags fallback.2 lt
  obtain ⟨q',dd,ee⟩ := place_address_phase (L := L) q _ qe
  let V : Paper.Composition.Register := ⟨R.Wire ⊕ S.Wire,inferInstance,inferInstance⟩
  refine ⟨V,onSharedData p q',?_,?_,?_⟩
  · rw [onSharedData_depth,dd]
    omega
  · change Fintype.card (R.Wire ⊕ S.Wire) ≤ _
    rw [Fintype.card_sum]
    simp only [real,tags,List.length_map] at pw qw
    exact Nat.add_le_add pw qw
  · intro ψ
    rw [onSharedData_exact _ _ _ _ pe ee]
    apply congrArg cleanInput
    funext x
    simp only [dispatch,real,tags,map_select,taggedMap,LinearMap.smul_apply,Pi.smul_apply,
      smul_eq_mul]

def identityTagged (L : Type) : TaggedPauli L :=
  (ControlledPauliBlock.identityPauli L,fun _ => false)

theorem identityTagged_map {L : Type} [Fintype L] :
    taggedMap (identityTagged L) = LinearMap.id := by
  simp [taggedMap,identityTagged,scalar,ControlledPauliBlock.identityPauli_map]

local instance {L : Type} : Neg (TaggedPauli L) := ⟨fun p => (-p.1,p.2)⟩

theorem taggedMap_neg {L : Type} [Fintype L] (p : TaggedPauli L) :
    taggedMap (-p) = -taggedMap p := by
  change scalar p.2 • pauliMap (-p.1) = -(scalar p.2 • pauliMap p.1)
  rw [pauliMap_neg,smul_neg]

/-- Controlled phase-tagged Pauli SELECT projects only its low address
bits. On the high-bit zero branch every low address has the identity
Pauli and zero phase tags. -/
theorem native_controlled_tagged_block :
    ∃ K C E M D F G H : ℕ, ∀ {L : Type} [Fintype L] [DecidableEq L] (n : ℕ)
      (bank : List (ℕ × TaggedPauli L)) (_ : IntervalSelect.length bank = 2^n),
      ∃ (R : Paper.Composition.Register)
        (p : Program ((L ⊕ Fin 1) ⊕ (Fin n ⊕ R.Wire))),
        depth p ≤ 1260 * Manuscript.depthBound + 4426 ∧
        Fintype.card R.Wire ≤ (K*(n+1) + (bank.length+1) +
          (bank.length+1)*(2*(n+2))*(C*(n+7)^E) + (bank.length+1)*(1+2*Fintype.card L)*M) +
          (2 + D*(n+1) + (bank.length+1) +
          (bank.length+1)*(2*(n+2))*(F*(n+7)^G) + (bank.length+1)*5*H) ∧
        ∀ ψ x, FreshBlocks.block (run p) ψ x =
          if x (.inr 0) then
            ((2 : ℂ)^n)⁻¹ * ∑ w : Fin n → Bool,
              taggedMap (select (identityTagged L) bank (IntervalFlags.addressValue n w))
                (Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl)
          else ψ x := by
  obtain ⟨K,C,E,M,D,F,G,H,compile⟩ := native_tagged_select
  refine ⟨K,C,E,M,D,F,G,H,?_⟩
  intro L _ _ n bank total
  let I := identityTagged L
  let full := (2^n,I)::bank
  have len : IntervalSelect.length full = 2^(n+1) := by
    change 2^n+IntervalSelect.length bank = _
    rw [total,pow_succ]
    omega
  obtain ⟨R,p,pd,pw,pe⟩ := compile (n+1) full I len
  let f := fun w => taggedMap (select I full (IntervalFlags.addressValue (n+1) w))
  let g := fun w => taggedMap (select I bank (IntervalFlags.addressValue n w))
  have hi (w : Fin n → Bool) (c : Bool) : f (Fin.snoc w c) = if c then g w else LinearMap.id := by
    have bound := IntervalFlags.addressValue_lt n w
    dsimp only [f,g]
    rw [ControlledPauliBlock.address_snoc]
    cases c
    · simp [full,select,bound,I,identityTagged_map]
    · have no : ¬ IntervalFlags.addressValue n w + 2^n < 2^n := by omega
      simp [full,select,no]
  obtain ⟨q,dep,act⟩ := ControlledPauliBlock.project_high_control n p f g pe hi
  exact ⟨R,q,by omega,by simpa only [full,List.length_cons,show n+1+6 = n+7 by omega] using pw,act⟩

/-- Controlled dyadic phase-tagged Pauli sum. Control zero is exactly the
identity, and control one is the weighted sum on the zero-work block. -/
theorem native_controlled_tagged_padded_block :
    ∃ K C E M D F G H : ℕ, ∀ {L : Type} [Fintype L] [DecidableEq L] (n : ℕ)
      (entries : List (ℤ × TaggedPauli L)) (_ : signedMass entries ≤ 2^n),
      ∃ (R : Paper.Composition.Register)
        (p : Program ((L ⊕ Fin 1) ⊕ (Fin (n+1) ⊕ R.Wire))),
        depth p ≤ 1260 * Manuscript.depthBound + 4426 ∧
        Fintype.card R.Wire ≤ (K*(n+2) + (entries.length+3) +
          (entries.length+3)*(2*(n+3))*(C*(n+8)^E) + (entries.length+3)*(1+2*Fintype.card L)*M) +
          (2 + D*(n+2) + (entries.length+3) +
          (entries.length+3)*(2*(n+3))*(F*(n+8)^G) + (entries.length+3)*5*H) ∧
        ∀ ψ, FreshBlocks.block (run p) ψ =
          ControlledPauliBlock.controlledMap (((2 : ℂ)^n)⁻¹ • (entries.map (fun e => e.1 • taggedMap e.2)).sum) ψ := by
  obtain ⟨K,C,E,M,D,F,G,H,compile⟩ := native_controlled_tagged_block
  refine ⟨K,C,E,M,D,F,G,H,?_⟩
  intro L _ _ n entries fits
  let I := identityTagged L
  let bank := paddedBank entries n I
  have total : IntervalSelect.length bank = 2^(n+1) := by
    have app (a b : List (ℕ × TaggedPauli L)) :
        IntervalSelect.length (a++b) = IntervalSelect.length a+IntervalSelect.length b := by
      simp [IntervalSelect.length]
    unfold bank paddedBank
    rw [app,signedBank_length]
    simpa [IntervalSelect.length,add_assoc] using residual_padding (signedMass entries) n fits
  have size : bank.length = entries.length+2 := by simp [bank,paddedBank,signedBank]
  obtain ⟨R,p,d,w,act⟩ := compile (n+1) bank total
  refine ⟨R,p,d,by simpa only [size,show n+1+7 = n+8 by omega] using w,?_⟩
  intro ψ
  funext x
  rw [act]
  let es := entries.map (Prod.map id taggedMap)
  have mass : signedMass es = signedMass entries := by
    simp [es,signedMass,List.map_map,Function.comp_def]
  have banks : paddedBank es n (taggedMap I) =
      bank.map (Prod.map id taggedMap) := by
    simp only [es,bank,paddedBank,List.map_append,List.map_cons,List.map_nil,
      mass,Prod.map_apply,id_eq,taggedMap_neg]
    congr 1
    simp only [signedBank,List.map_map,Function.comp_def,Prod.map_apply,id_eq]
    apply List.map_congr_left
    intro e _
    by_cases he : 0 ≤ e.1 <;> simp [he,taggedMap_neg]
  by_cases h : x (.inr 0)
  · let f := fun T : Ket L →ₗ[ℂ] Ket L => T (Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl)
    have avg := congrArg f (signed_address_average es n (taggedMap I) (mass.symm ▸ fits))
    simp only [banks,map_select] at avg
    have reindex : (∑ w : Fin (n+1) → Bool, f (taggedMap
        (select I bank (IntervalFlags.addressValue _ w)))) =
        ∑ i ∈ Finset.range (2^(n+1)), f (taggedMap (select I bank i)) :=
      (Equiv.sum_comp (IntervalFlags.addressEquiv (n+1)) (fun i => f
        (taggedMap (select I bank i.val)))).trans
        (Fin.sum_univ_eq_sum_range (fun i => f (taggedMap (select I bank i))) (2^(n+1)))
    simp only [f,LinearMap.smul_apply,LinearMap.sum_apply,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul] at avg
    simp only [h,ite_true,ControlledPauliBlock.controlledMap,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,
      Pi.smul_apply,smul_eq_mul]
    rw [show (∑ w : Fin (n+1) → Bool, _ ) = _ from reindex]
    simpa [f,es,List.map_map,Function.comp_def] using avg
  · simp [ControlledPauliBlock.controlledMap,h]
/-- OAA with a physical dyadic phase-tagged Pauli residual. The approximation
arm is supplied separately and can have leakage on its active branch. -/
theorem amplify_with_tagged_residual :
    ∃ K C E M D F G H Q J : ℕ, ∀ {L A : Type} [Fintype L] [Fintype A]
      [DecidableEq L] [DecidableEq A] (n : ℕ)
      (entries : List (ℤ × TaggedPauli L)) (_ : signedMass entries ≤ 2^n)
      (p : Program ((L ⊕ Fin 1) ⊕ A))
      (U : ObliviousAA.RegisterKet L ≃ₗᵢ[ℂ] ObliviousAA.RegisterKet L)
      (T : Ket L →ₗ[ℂ] Ket L),
      (((2 : ℂ)^n)⁻¹ • (entries.map (fun e => e.1 • taggedMap e.2)).sum =
        unitaryKetMap U - T) →
      (∀ ψ, FreshBlocks.block (run p) ψ =
        dispatch (fun w => if w 0 then LinearMap.id else T) ψ) →
      ∃ (R S : Paper.Composition.Register)
        (out : CProgram (L ⊕ ((Fin 1 ⊕ (A ⊕ (Fin (n+1) ⊕ R.Wire))) ⊕ S.Wire))),
        SeparatedClocks out ∧ CClean out (fun ψ => (U (WithLp.toLp 2 ψ)).ofLp) ∧
        cdepth out ≤ 6*(depth p+(1260 * Manuscript.depthBound + 4426)+2)+
          2*(70*Manuscript.depthBound+256) ∧
        Fintype.card R.Wire ≤ (K*(n+2) + (entries.length+3) +
          (entries.length+3)*(2*(n+3))*(C*(n+8)^E) + (entries.length+3)*(1+2*Fintype.card L)*M) +
          (2 + D*(n+2) + (entries.length+3) +
          (entries.length+3)*(2*(n+3))*(F*(n+8)^G) + (entries.length+3)*5*H) ∧
        Fintype.card S.Wire ≤ Q*(Fintype.card A+(n+1)+Fintype.card R.Wire+6)^J := by
  obtain ⟨K,C,E,M,D,F,G,H,compile⟩ := native_controlled_tagged_padded_block
  obtain ⟨Q,J,amplify⟩ := OrdinarySelect.amplify_projected_arms
  refine ⟨K,C,E,M,D,F,G,H,Q,J,?_⟩
  intro L A _ _ _ _ n entries fits p U T residual hp
  obtain ⟨R,q,qd,qw,qe⟩ := compile n entries fits
  have act (ψ : Ket (L ⊕ Fin 1)) : FreshBlocks.block (run q) ψ =
      dispatch (fun w => if w 0 then unitaryKetMap U - T else LinearMap.id) ψ := by
    rw [qe,residual]
    funext x
    have coord : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
      funext j
      cases j <;> rfl
    by_cases h : x (.inr 0)
    · simp [ControlledPauliBlock.controlledMap,dispatch,h,Function.comp_def]
    · simpa [ControlledPauliBlock.controlledMap,dispatch,h,Function.comp_def,Spectator.slice] using congrArg ψ coord.symm
  obtain ⟨S,out,sep,clean,d,w⟩ := amplify p q U T hp act
  refine ⟨R,S,out,sep,clean,?_,qw,?_⟩
  · exact d.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left 6 (Nat.add_le_add_right (Nat.add_le_add_left qd _) 2)) _)
  · simpa only [Fintype.card_sum,Fintype.card_fin,Nat.add_assoc] using w

/-- Expand one cyclotomic coefficient using exactly the four physical
tags and one common dyadic scaling. -/
theorem four_tag_coefficient {L : Type} [Fintype L] (P : FlagDispatch.RealPauli L)
    (x : K8) (n : ℕ) (i j k l : ℤ)
    (hi : (2 : ℝ)^n * (complexEmbedding ((x+sigma x)/2)).re = i)
    (hj : (2 : ℝ)^n * (complexEmbedding ((x+sigma x)/2)).im = j)
    (hk : (2 : ℝ)^n * (complexEmbedding (ζ⁻¹*((x-sigma x)/2))).re = k)
    (hl : (2 : ℝ)^n * (complexEmbedding (ζ⁻¹*((x-sigma x)/2))).im = l) :
    ((2 : ℂ)^n)⁻¹ • (i • taggedMap (P,fun _ => false) + j • taggedMap (P,fun b => !b) +
        k • taggedMap (P,id) + l • taggedMap (P,fun _ => true)) =
      complexEmbedding x • pauliMap P := by
  obtain ⟨eq,_⟩ := ResidualPauli.coefficient_embeddings x
  have ci : (2 : ℂ)^n * ((complexEmbedding ((x+sigma x)/2)).re : ℂ) = i := by exact_mod_cast hi
  have cj : (2 : ℂ)^n * ((complexEmbedding ((x+sigma x)/2)).im : ℂ) = j := by exact_mod_cast hj
  have ck : (2 : ℂ)^n * ((complexEmbedding (ζ⁻¹*((x-sigma x)/2))).re : ℂ) = k := by exact_mod_cast hk
  have cl : (2 : ℂ)^n * ((complexEmbedding (ζ⁻¹*((x-sigma x)/2))).im : ℂ) = l := by exact_mod_cast hl
  have coeff : ((2 : ℂ)^n)⁻¹ * ((i : ℂ)+j*Complex.I+k*eighthRoot+l*(Complex.I*eighthRoot)) =
      complexEmbedding x := by
    rw [eq,← ci,← cj,← ck,← cl]
    field_simp
    ring
  apply LinearMap.ext
  intro ψ
  funext y
  simp only [← Int.cast_smul_eq_zsmul ℂ]
  simp only [taggedMap,scalar,Bool.false_eq_true,ite_false,ite_true,Bool.not_false,Bool.not_true,
    id_eq,one_mul,mul_one,LinearMap.smul_apply,LinearMap.add_apply,Pi.smul_apply,Pi.add_apply,
    smul_eq_mul]
  rw [← coeff]
  ring

end
end DepthReduction.Exact.SmallRegister.PhaseTags

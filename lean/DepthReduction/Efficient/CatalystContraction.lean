module

public import DepthReduction.RightSiteReadout
public import DepthReduction.SignWordSupport

/-! # Bell contraction for a signed-shift catalyst

The sign and the outgoing Pauli character depend on the eigenvalue under
physical subset shifts. A different resource preparation changes the
transcript overlap through its coefficient function.
-/

@[expose] public section

namespace DepthReduction.Efficient.Factory
open Circuit Catalyst SiteCompiler Encoding Seed.Native SignResource
open Slots (scale phase)
noncomputable section

/-- Here `k+1` is the arity, as in the physical sign-resource compiler. -/
abbrev SiteTuple (k : ℕ) := Rows k → Position k
abbrev SiteAmplitude (k : ℕ) := SiteTuple k → ℂ

/-- The physical first reflection at each nonempty subset. -/
def siteReflect (x : Word (k+1)) (q : SiteTuple k) : SiteTuple k :=
  fun m => reflection k x m (q m)

theorem siteReflect_involutive (x : Word (k+1)) : Function.Involutive (siteReflect x) :=
  fun q => funext fun m => reflect_twice k x m (q m)

/-- Translate each word using the controlled first and second reflections. -/
def siteShift (x : Word (k+1)) (q : SiteTuple k) : SiteTuple k :=
  fun m => if (controlWord (k+1) x false false m.val).2 then
    Catalyst.B (siteReflect x q m) else q m

/-- The tuple coefficient can vanish. The branch proof uses the equality
on every tuple, including unsupported ones. -/
def ShiftEigen (κ : SiteAmplitude k) : Prop :=
  ∀ (b : Bool) (bs : List Bool) (arity : k = bs.length) (q : SiteTuple bs.length),
    (arity ▸ κ) (siteShift (b::bs).get q) =
      phase ((b::bs).all id) * (arity ▸ κ) q

def overlap (κ : SiteAmplitude k) (bell : Rows k → Position k → ℂ) : ℂ :=
  ∑ q, (∏ m, bell m (q m)) * κ q

def reflectedOverlap (κ : SiteAmplitude k) (x : Word (k+1))
    (bell : Rows k → Position k → ℂ) : ℂ :=
  ∑ q, (∏ m, bell m (siteReflect x q m)) * κ q

theorem siteShift_registerStep (b : Bool) (bs : List Bool) (q : SiteTuple bs.length) :
    siteShift (b::bs).get q =
      fun m => registerStep (b::bs) m.val (q m) := by
  funext m
  have eq : controlWord (bs.length+1) (b::bs).get false false m.val =
      controls (b::bs) false false m.val := control_eq (b::bs) false false m.val
  simp only [siteShift, siteReflect, reflection, eq, registerStep]
  rcases controls (b::bs) false false m.val with ⟨pos, fire⟩
  cases fire <;> rfl

/-- Contract a prepared catalyst against the actual one-hot Bell bras.
The eigenproperty is sufficient even on zero-overlap transcripts. -/
theorem contract (b : Bool) (bs : List Bool) (κ : SiteAmplitude bs.length) (hκ : ShiftEigen κ)
    (bell : Rows bs.length → Position bs.length → ℂ) (s : Rows bs.length → Bool)
    (eigen : ∀ m q, bell m (Catalyst.B q) = phase (s m) * bell m q) :
    reflectedOverlap κ (b::bs).get bell =
      phase ((b::bs).all id) * liveReadSign (b::bs) s * overlap κ bell := by
  let bits := b::bs
  let perm := Equiv.addRight (fun m : Rows bs.length =>
    (weight bits false m.val : Position bs.length))
  have step (q : SiteTuple bs.length) : perm q = siteShift bits.get q := by
    rw [siteShift_registerStep b bs]
    funext m
    exact (registerStep_eq bits m.val (q m)).symm
  have shift (q : SiteTuple bs.length) :
      κ (perm q) = phase (bits.all id) * κ q := by
    exact (congrArg κ (step q)).trans (hκ b bs rfl q)
  have read (q : SiteTuple bs.length) :
      (∏ m, bell m (perm q m)) = liveReadSign bits s *
        ∏ m, bell m (siteReflect bits.get q m) := by
    unfold liveReadSign
    erw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro m _
    rw [step]
    have eq : controlWord (bs.length+1) bits.get false false m.val =
        controls bits false false m.val := control_eq (b::bs) false false m.val
    simp only [siteShift, siteReflect, reflection, eq]
    rcases controls bits false false m.val with ⟨pos, fire⟩
    cases fire <;> simp [eigen]
  have square (z : Bool) : phase z * phase z = 1 := by cases z <;> simp [phase]
  have sign_sq : liveReadSign bits s * liveReadSign bits s = 1 := by
    unfold liveReadSign
    erw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro m _
    split <;> simp [square]
  unfold reflectedOverlap overlap
  rw [← Equiv.sum_comp perm (fun q => (∏ m, bell m (q m)) * κ q),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [read,shift]
  calc
    _ = (phase (bits.all id) * phase (bits.all id)) *
        (liveReadSign bits s * liveReadSign bits s) *
        ((∏ m, bell m (siteReflect bits.get q m)) * κ q) := by simp [sign_sq,square,bits]
    _ = _ := by ring

/-- The physical coefficient places a reflected catalyst on the two equal
Choi halves. The choice of catalyst normalization belongs in `κ`. -/
def siteState (κ : SiteAmplitude k) : Ket (Physical k) := fun y =>
  let a := fun i => y (.inl (.inl i))
  let b := fun i => y (.inl (.inr i))
  if a = b then scale^(k+1) * ∑ q : SiteTuple k,
    if oneHot k q = y ∘ Sum.inr then κ (siteReflect a q) else 0
  else 0

theorem siteState_off_diagonal (κ : SiteAmplitude k) (a b : Word (k+1)) (ne : a ≠ b)
    (hot : Hot k → Bool) :
    siteState κ (Sum.elim (Sum.elim a b) hot) = 0 := by
  classical
  change (if a = b then _ else (0 : ℂ)) = 0
  rw [ite_eq_right ne]

theorem siteState_one_hot (κ : SiteAmplitude k) (x : Word (k+1)) (q : SiteTuple k) :
    siteState κ (physicalWord k x q) = scale^(k+1) * κ (siteReflect x q) := by
  classical
  have same (r : SiteTuple k) : oneHot k r = oneHot k q ↔ r = q :=
    (oneHot_injective k).eq_iff
  simp only [siteState,physicalWord,Sum.elim_inl,ite_true,
    Function.comp_def,Sum.elim_inr,same,Finset.sum_ite_eq',Finset.mem_univ]

theorem siteState_off_support (κ : SiteAmplitude k) (a b : Word (k+1)) (hot : Hot k → Bool)
    (off : ∀ q : SiteTuple k, oneHot k q ≠ hot) :
    siteState κ (Sum.elim (Sum.elim a b) hot) = 0 := by
  classical
  simp only [siteState,Sum.elim_inl,Function.comp_def,Sum.elim_inr,off,ite_false,
    Finset.sum_const_zero,mul_zero,ite_self]

/-- The same word-shift transport used by the original resource. -/
theorem siteState_flip (κ : SiteAmplitude k) (x a : Word (k+1)) (q : SiteTuple k) :
    siteState κ (physicalWord k (flipWord x a) q) =
      siteState κ (physicalWord k x (siteReflect a q)) := by
  rw [siteState_one_hot,siteState_one_hot]
  apply congrArg (fun r => scale^(k+1) * κ r)
  funext m
  change reflection k (flipWord x a) m (q m) = reflection k x m (reflection k a m (q m))
  rw [show flipWord x a = flipWord a x by funext j; exact Bool.xor_comm ..]
  exact reflection_sum a x m (q m)

/-- Bell-connection input for the alternate site's amplitude. -/
def connectionInput (κ : SiteAmplitude k) (e : Word (k+1)) : Ket (Connected k) := fun y =>
  NativeBank.basis e (fun i => y (.inl (.inl i))) * siteState κ (Sum.elim
    (Sum.elim (fun i => y (.inl (.inr i))) (fun i => y (.inr (.inl i))))
    (fun i => y (.inr (.inr i))))

private theorem input_sum (κ : SiteAmplitude k) (e : Word (k+1)) :
    connectionInput κ e = ∑ z : Word (k+1),
      tensor (tensor (NativeBank.basis e) (NativeBank.basis z))
        (tensor (NativeBank.basis z) (fun h => siteState κ (Sum.elim (Sum.elim z z) h))) := by
  classical
  funext y
  let a := fun i => y (.inl (.inr i))
  let b := fun i => y (.inr (.inl i))
  let h := fun i => y (.inr (.inr i))
  let p := NativeBank.basis e (fun i => y (.inl (.inl i)))
  change p * siteState κ (Sum.elim (Sum.elim a b) h) = _
  simp only [Finset.sum_apply,tensor,Function.comp_def]
  change _ = ∑ z : Word (k+1), (p * NativeBank.basis z a) *
    (NativeBank.basis z b * siteState κ (Sum.elim (Sum.elim z z) h))
  rw [Finset.sum_eq_single a]
  · by_cases eq : a = b
    · simp [eq,NativeBank.basis]
    · simp [NativeBank.basis,Ne.symm eq,siteState_off_diagonal κ a b eq h]
  · intro z _ ne; simp [NativeBank.basis,Ne.symm ne]
  · simp

/-- The actual Bell connection is uniform in the replacement catalyst. -/
theorem connect_basis (κ : SiteAmplitude k) (e ν μ d : Word (k+1)) (h : Hot k → Bool) :
    run (connect k) (connectionInput κ e) (observe ν μ d h) =
      scale^(2*(k+1)) * character e ν * character (flipWord e μ) d *
        siteState κ (Sum.elim (Sum.elim (flipWord e μ) (flipWord e μ)) h) := by
  rw [input_sum,← linearRun_apply,map_sum]
  simp only [Finset.sum_apply,linearRun_apply,connect,parallel_run,bell_basis,run_nil,run_singleton,
    tensor,observe,Function.comp_def,Sum.elim_inl,Sum.elim_inr,hadamard_basis,id_eq]
  have sel (z : Word (k+1)) : μ = (fun i => xor (e i) (z i)) ↔ flipWord e μ = z := by
    constructor <;> intro eq <;> funext i <;> have he := congrFun eq i <;>
      cases bit : e i <;> simpa [flipWord,bit] using he
  simp only [NativeBank.basis,sel,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]
  rw [two_mul,pow_add]; ring

/-- Moving a Bell X offset into the physical measurements uses only the
reflection relation, independently of the choice of tuple coefficients. -/
theorem shifted_contract (κ : SiteAmplitude k) (x offset μ ν d : Word (k+1))
    (bell : Rows k → Position k → ℂ) :
    let z := flipWord x offset
    let e := flipWord z μ
    (∑ q : SiteTuple k, (∏ m, bell m (q m)) *
        run (connect k) (connectionInput κ e) (observe ν μ d (oneHot k q))) =
      (scale^(2*(k+1)) * character e ν * character z d * scale^(k+1)) *
        reflectedOverlap κ x (fun m p => bell m (reflection k offset m p)) := by
  intro z e
  have undo : flipWord e μ = z := by
    funext i; cases h : μ i <;> simp [e,flipWord,h]
  let rx := (siteReflect_involutive x).toPerm (siteReflect x)
  let ro := (siteReflect_involutive offset).toPerm (siteReflect offset)
  rw [← Equiv.sum_comp (rx.trans ro) (fun q : SiteTuple k => (∏ m, bell m (q m)) *
    run (connect k) (connectionInput κ e) (observe ν μ d (oneHot k q)))]
  unfold reflectedOverlap
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  change (∏ m, bell m (siteReflect offset (siteReflect x q) m)) * _ = _
  rw [connect_basis,undo]
  change (∏ m, bell m (siteReflect offset (siteReflect x q) m)) *
    (_ * siteState κ (physicalWord k z (siteReflect offset (siteReflect x q)))) = _
  rw [show z = flipWord x offset from rfl,siteState_flip,
    siteReflect_involutive,siteState_one_hot,siteReflect_involutive]
  unfold siteReflect
  ring

private theorem characters (x a μ z d : Word n) :
    character (flipWord (flipWord x a) μ) z * character (flipWord x a) d =
    (character (flipWord a μ) z * character a d) * character x (flipWord z d) := by
  simp only [character,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro i _
  simp only [flipWord]
  cases x i <;> cases a i <;> cases μ i <;> cases z i <;> cases d i <;> norm_num [phase]

/-- A physical site branch with an arbitrary resource coefficient. The two
premises on the readout express its selected matching and Pauli frame. -/
theorem measured_branch (b : Bool) (bs : List Bool) (κ : SiteAmplitude bs.length) (hκ : ShiftEigen κ)
    (off μ z d ideal : Word (bs.length+1))
    (raw bra : Rows bs.length → Position bs.length → ℂ) (s : Rows bs.length → Bool)
    (actual : (fun m p => raw m (reflection bs.length off m p)) = bra)
    (eigen : ∀ m q, bra m (Catalyst.B q) = phase (s m) * bra m q)
    (frame : character (b::bs).get ideal =
      character (b::bs).get (flipWord z d) * liveReadSign (b::bs) s) :
    let bits := b :: bs
    let e := flipWord (flipWord bits.get off) μ
    let norm := scale^(2*(bs.length+1)) * scale^(bs.length+1)
    (∑ q : SiteTuple bs.length, (∏ m, raw m (q m)) *
        run (connect bs.length) (connectionInput κ e) (observe z μ d (oneHot bs.length q))) =
      (norm * (character (flipWord off μ) z * character off d) * overlap κ bra) *
        (phase (bits.all id) * character bits.get ideal) := by
  intro bits e norm
  rw [shifted_contract,actual,contract b bs κ hκ bra s eigen]
  change (scale^(2*(bs.length+1)) * character e z * character (flipWord bits.get off) d * scale^(bs.length+1)) *
      (phase (bits.all id) * liveReadSign bits s * overlap κ bra) =
    (norm * (character (flipWord off μ) z * character off d) * overlap κ bra) *
      (phase (bits.all id) * character bits.get ideal)
  rw [frame,mul_assoc (scale^(2*(bs.length+1))),characters bits.get off μ z d]
  dsimp only [norm]
  ring

private theorem word_controls (x : Word n) (m : BitMask n) (odd b : Bool) :
    controlWord n x odd b m = (xor odd (((maskPositions n m).length % 2) == 1),
      xor b (Junction.parity ((maskPositions n m).map x))) := by
  induction n generalizing odd b with
  | zero => simp [controlWord,maskPositions,Junction.parity]
  | succ n ih =>
    obtain ⟨pick,m⟩ := m
    have par (a : Bool) (s : List Bool) : Junction.parity (a::s) = xor a (Junction.parity s) := rfl
    cases pick <;> simp only [controlWord,maskPositions,Bool.false_eq_true,ite_false,ite_true,List.map_cons,
      List.length_cons,List.length_map,List.map_map,par,ih]
    let k := (maskPositions n m).length
    have h : ((k+1)%2 == 1) = !(k%2 == 1) := by
      rcases Nat.mod_two_eq_zero_or_one k with z|z <;> simp [Nat.add_mod,z]
    rw [h]; congr 1 <;> simp [k]

/-- Alternate catalyst version of the full left-site sign and frame
contraction. The logical sign and frame are independent of `κ`. -/
theorem left_branch (b : Bool) (bs : List Bool) (κ : SiteAmplitude bs.length) (hκ : ShiftEigen κ)
    (l : Left α (bs.length+1)) (v : α → Bool) (μ : Word (bs.length+1)) :
    let bits := b :: bs
    let off := v ∘ l.flip
    let z := v ∘ l.z
    let d := v ∘ l.exit
    let e := flipWord (flipWord bits.get off) μ
    let norm := scale^(2*(bs.length+1)) * scale^(bs.length+1)
    let bra := fun m : Rows bs.length => l.oneHotBra (maskPositions _ m.val) v
    (∑ q : SiteTuple bs.length, (∏ m, rawLeft l v m (q m)) *
        run (connect bs.length) (connectionInput κ e) (observe z μ d (oneHot bs.length q))) =
      (norm * (character (flipWord off μ) z * character off d) * overlap κ bra) *
      (phase (bits.all id) * character bits.get (fun i => Bank.eval (l.corrected i) v)) := by
  intro bits off z d e norm bra
  let s := fun m : Rows bs.length => Bank.eval (l.singlet (maskPositions _ m.val)) v
  apply measured_branch b bs κ hκ off μ z d _ _ bra s
  · funext m p
    simp [rawLeft,reflection,word_controls,bra,Left.oneHotBra,Left.subsetFlip,Junction.eval_sum,
      Bank.eval_lit,List.map_map,off,Function.comp_def]
  · intro m p
    exact l.oneHotBra_eigen (maskPositions _ m.val) v p
  · exact Left.frame_sign bits l v

/-- Alternate catalyst version of the corrected right-site sign and frame
contraction. Each routed probe's record factor multiplies this result. -/
theorem right_branch (b : Bool) (bs : List Bool) (κ : SiteAmplitude bs.length) (hκ : ShiftEigen κ)
    (r : Right α (bs.length+1)) (v : α → Bool) (μ : Word (bs.length+1)) :
    let bits := b :: bs
    let off := fun i => Bank.eval (r.predicates i) v
    let z := v ∘ r.z
    let d := v ∘ r.exit
    let e := flipWord (flipWord bits.get off) μ
    let norm := scale^(2*(bs.length+1)) * scale^(bs.length+1)
    let bra := fun m : Rows bs.length => r.oneHotBra (maskPositions _ m.val) v
    let raw := fun (m : Rows bs.length) p =>
      let sub := maskPositions _ m.val
      bra m (if Bank.eval (r.terms sub) v then Catalyst.A (sub.length % 2 == 1) p else p)
    (∑ q : SiteTuple bs.length, (∏ m, raw m (q m)) *
        run (connect bs.length) (connectionInput κ e) (observe z μ d (oneHot bs.length q))) =
      (norm * (character (flipWord off μ) z * character off d) * overlap κ bra) *
        (phase (bits.all id) * character bits.get (fun i => Bank.eval (r.corrected i) v)) := by
  intro bits off z d e norm bra raw
  let s := fun m : Rows bs.length => Bank.eval (r.singlet (maskPositions _ m.val)) v
  apply measured_branch b bs κ hκ off μ z d _ raw bra s
  · funext m p
    have map (q : Position bs.length) : raw m q = bra m (reflection bs.length off m q) := by
      let sub := maskPositions _ m.val
      have bit : Bank.eval (r.terms sub) v = Junction.parity (sub.map off) := by
        change Bank.eval (Bank.sum (sub.map r.predicates)) v = _
        simp [Junction.eval_sum,off,List.map_map,Function.comp_def]
      change bra m (if Bank.eval (r.terms sub) v then Catalyst.A (sub.length % 2 == 1) q else q) = _
      rw [bit]
      simp [reflection,word_controls,sub]
    rw [map,reflect_twice]
  · intro m p
    exact r.oneHotBra_eigen (maskPositions _ m.val) v p
  · exact Right.frame_sign bits r v

/-- The actual routed right-site contractions add their record factors. -/
theorem right_physical_branch (b : Bool) (bs : List Bool) (κ : SiteAmplitude bs.length)
    (hκ : ShiftEigen κ) (r : Right α (bs.length+1)) (v : α → Bool) (μ : Word (bs.length+1)) :
    let bits := b :: bs
    let off := fun i => Bank.eval (r.predicates i) v
    let z := v ∘ r.z
    let d := v ∘ r.exit
    let e := flipWord (flipWord bits.get off) μ
    let norm := scale^(2*(bs.length+1)) * scale^(bs.length+1)
    let bra := fun m : Rows bs.length => r.oneHotBra (maskPositions _ m.val) v
    let records := ∏ m : Rows bs.length, RightReadout.totalGain r (maskPositions _ m.val) v *
      RightReadout.phaseRecord r (maskPositions _ m.val) v
    (∑ q : SiteTuple bs.length, (∏ m, RightReadout.branch r (maskPositions _ m.val) v (q m)) *
        run (connect bs.length) (connectionInput κ e) (observe z μ d (oneHot bs.length q))) =
      records * ((norm * (character (flipWord off μ) z * character off d) * overlap κ bra) *
        (phase (bits.all id) * character bits.get (fun i => Bank.eval (r.corrected i) v))) := by
  intro bits off z d e norm bra records
  let raw := fun (m : Rows bs.length) p => bra m (RightReadout.image r (maskPositions _ m.val) v p)
  have h : (∑ q : SiteTuple bs.length, (∏ m, raw m (q m)) *
      run (connect bs.length) (connectionInput κ e) (observe z μ d (oneHot bs.length q))) =
      (norm * (character (flipWord off μ) z * character off d) * overlap κ bra) *
      (phase (bits.all id) * character bits.get (fun i => Bank.eval (r.corrected i) v)) :=
    right_branch b bs κ hκ r v μ
  rw [←h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  simp only [RightReadout.branch_exact,Finset.prod_mul_distrib,records,raw,bra,mul_assoc]

theorem siteState_supported (κ : SiteAmplitude k) (y : Physical k → Bool)
    (nz : siteState κ y ≠ 0) : y ∈ Set.range (physicalEmbedding k) := by
  classical
  let a := fun (i : Fin (k+1)) => y (.inl (.inl i))
  let b := fun (i : Fin (k+1)) => y (.inl (.inr i))
  let hot := fun j => y (.inr j)
  have split : y = Sum.elim (Sum.elim a b) hot := by
    funext j; rcases j with (i|i)|i <;> rfl
  have eq : a = b := by
    by_contra ne
    apply nz
    rw [split]
    exact siteState_off_diagonal κ a b ne hot
  by_contra outside
  have off (q : SiteTuple k) : oneHot k q ≠ hot := by
    intro h
    apply outside
    refine ⟨(a,q),?_⟩
    change physicalWord k a q = y
    rw [split,← eq,← h]
    rfl
  apply nz
  rw [split,siteState_off_support κ a b hot off]

/-- Expand the resource over exactly the occupied one-hot words on the two
equal Choi halves. This is the form produced by a seed encoder. -/
theorem siteState_basis_image (κ : SiteAmplitude k) :
    siteState κ = ∑ t : DataPosition k,
      (scale^(k+1) * κ (siteReflect t.1 t.2)) • NativeBank.basis (physicalWord k t.1 t.2) := by
  classical
  funext y
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change siteState κ y = ∑ t : DataPosition k,
    (scale^(k+1) * κ (siteReflect t.1 t.2)) * NativeBank.basis (physicalEmbedding k t) y
  by_cases h : y ∈ Set.range (physicalEmbedding k)
  · obtain ⟨t,rfl⟩ := h
    rw [Finset.sum_eq_single t]
    · simp only [NativeBank.basis,ite_true,mul_one]
      exact siteState_one_hot κ t.1 t.2
    · intro u _ ne
      have wrong : physicalEmbedding k t ≠ physicalEmbedding k u :=
        fun e => ne ((physicalEmbedding k).injective e).symm
      simp [NativeBank.basis,wrong]
    · simp
  · have zero : siteState κ y = 0 := by
      by_contra nz
      exact h (siteState_supported κ y nz)
    rw [zero]
    symm
    apply Finset.sum_eq_zero
    intro t _
    have wrong : y ≠ physicalEmbedding k t := fun e => h ⟨t,e.symm⟩
    simp [NativeBank.basis,wrong]

/-- Coefficients of the paper's catalyst on the same physical tuples. -/
def paperAmplitude (k : ℕ) : SiteAmplitude k := fun q =>
  scale^Fintype.card (Encoding.Input (pivotMask k) k) *
    (Catalyst.amplitude (Encoding.half k) (∑ m, q m) : ℂ)

theorem paper_siteState (k : ℕ) : siteState (paperAmplitude k) = SignResource.state k := by
  classical
  funext y
  by_cases support : y ∈ Set.range (physicalEmbedding k)
  · obtain ⟨⟨x,t⟩,rfl⟩ := support
    change siteState (paperAmplitude k) (physicalWord k x t) = SignResource.state k (physicalWord k x t)
    let q := siteReflect x t
    have back : siteReflect x q = t := siteReflect_involutive x t
    have old := SignResource.coefficient k x q
    change SignResource.state k (physicalWord k x (siteReflect x q)) =
      scale^(k+1) * imageState (pivotMask k) k (oneHot k q) at old
    rw [back,imageState_oneHot] at old
    rw [siteState_one_hot,old]
    rfl
  · have h₁ : siteState (paperAmplitude k) y = 0 := by
      by_contra nz
      exact support (siteState_supported _ y nz)
    have h₂ : SignResource.state k y = 0 := by
      by_contra nz
      exact support (SignResource.state_supported k y nz)
    rw [h₁,h₂]


theorem paperAmplitude_shift (k : ℕ) : ShiftEigen (paperAmplitude k) := by
  intro b bs arity q
  subst k
  change paperAmplitude bs.length (siteShift (b::bs).get q) =
    phase ((b::bs).all id) * paperAmplitude bs.length q
  rw [siteShift_registerStep b bs q]
  unfold paperAmplitude Encoding.half
  rw [liveMask_shift b bs q]
  cases (b::bs).all id <;> simp [phase]

end
end DepthReduction.Efficient.Factory

module

public import DepthReduction.SignResource
public import DepthReduction.NativeChoi

/-! # Bell connection to the actual signed one-hot resource

The Bell X readout chooses the Choi label. The Bell Z readout and the
Hadamards on the other half contribute two independent Pauli characters.
The amplitudes below retain the normalization of the full preparation.
-/

@[expose] public section
namespace DepthReduction.Catalyst.SignResource
open Circuit NativeBank Seed.Native Encoding SiteCompiler
open Slots (scale)

abbrev Hot (k : ℕ) := Output (Rows k) k
abbrev Connected (k : ℕ) := Register (k+1) ⊕ (Fin (k+1) ⊕ Hot k)

noncomputable def connect (k : ℕ) : Program (Connected k) :=
  parallel (bellProgram id) (parallel [allH (k+1)] [])

def observe (ν μ d : Word (k+1)) (h : Hot k → Bool) : Connected k → Bool :=
  Sum.elim (Sum.elim ν μ) (Sum.elim d h)

noncomputable def input (e : Word (k+1)) : Ket (Connected k) := fun y =>
  basis e (fun i => y (.inl (.inl i))) * state k (Sum.elim
    (Sum.elim (fun i => y (.inl (.inr i))) (fun i => y (.inr (.inl i))))
    (fun i => y (.inr (.inr i))))

private theorem off_diagonal (a b : Word (k+1)) (ne : a ≠ b) (h : Hot k → Bool) :
    state k (Sum.elim (Sum.elim a b) h) = 0 := by
  unfold state
  apply Finset.sum_eq_zero
  intro s _
  apply ite_eq_right
  intro eq
  apply ne
  funext i
  exact (congrFun eq (.inl (.inl i))).symm.trans (congrFun eq (.inl (.inr i)))

private theorem input_sum (e : Word (k+1)) :
    input e = ∑ z : Word (k+1),
      tensor (tensor (basis e) (basis z)) (tensor (basis z) (fun h => state k (Sum.elim (Sum.elim z z) h))) := by
  classical
  funext y
  let a := fun i => y (.inl (.inr i))
  let b := fun i => y (.inr (.inl i))
  let h := fun i => y (.inr (.inr i))
  let p := basis e (fun i => y (.inl (.inl i)))
  change p * state k (Sum.elim (Sum.elim a b) h) = _
  simp only [Finset.sum_apply,tensor,Function.comp_def]
  change _ = ∑ z : Word (k+1), (p * basis z a) * (basis z b * state k (Sum.elim (Sum.elim z z) h))
  rw [Finset.sum_eq_single a]
  · by_cases eq : a = b
    · simp [eq,basis]
    · simp [basis,Ne.symm eq,off_diagonal a b eq h]
  · intro z _ ne; simp [basis,Ne.symm ne]
  · simp

def flipWord (a b : Word n) : Word n := fun i => xor (a i) (b i)

/-- Includes arbitrary values of every physical one-hot wire, including
off-code words. No Bell-outcome or equal-Choi-half premise is required. -/
theorem connect_basis (e ν μ d : Word (k+1)) (h : Hot k → Bool) :
    run (connect k) (input e) (observe ν μ d h) =
      scale^(2*(k+1)) * character e ν * character (flipWord e μ) d *
        state k (Sum.elim (Sum.elim (flipWord e μ) (flipWord e μ)) h) := by
  rw [input_sum,← linearRun_apply,map_sum]
  simp only [Finset.sum_apply,linearRun_apply,connect,parallel_run,bell_basis,run_nil,run_singleton,tensor,
    observe,Function.comp_def,Sum.elim_inl,Sum.elim_inr,hadamard_basis,id_eq]
  have sel (z : Word (k+1)) : μ = (fun i => xor (e i) (z i)) ↔ flipWord e μ = z := by
    constructor <;> intro eq <;> funext i <;> have he := congrFun eq i <;>
      cases bit : e i <;> simpa [flipWord,bit] using he
  simp only [basis,sel,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [two_mul,pow_add]; ring

/-- The actual circuit followed by one-hot readouts has exactly the
contracted-site amplitude at the Bell-shifted word. -/
theorem connection_contract (b : Bool) (bs : List Bool) (μ ν d : Word (bs.length+1))
    (bell : Rows bs.length → Position bs.length → ℂ) :
    let bits := b :: bs
    let e := flipWord bits.get μ
    (∑ q : Rows bs.length → Position bs.length, (∏ m, bell m (q m)) *
      run (connect bs.length) (input e) (observe ν μ d (oneHot bs.length q))) =
      (scale^(2*(bs.length+1)) * character e ν * character bits.get d) *
      ((scale^(bs.length+1)*scale^Fintype.card (Encoding.Input (pivotMask bs.length) bs.length)) *
        contractedSite bits bs.length bell) := by
  intro bits e
  have undo : flipWord e μ = bits.get := by funext i; cases h : μ i <;> simp [e,flipWord,h]
  simp only [connect_basis,undo]
  rw [← contract b bs bell]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro q _
  change _ * (_ * state _ _) = _ * (_ * state _ _)
  rw [mul_left_comm]
  rfl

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

private theorem parity_sum (s : List (Fin n)) (a b : Word n) :
    Junction.parity (s.map (flipWord a b)) =
      xor (Junction.parity (s.map a)) (Junction.parity (s.map b)) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    change xor (xor (a i) (b i)) (Junction.parity (s.map (flipWord a b))) =
      xor (xor (a i) (Junction.parity (s.map a))) (xor (b i) (Junction.parity (s.map b)))
    rw [ih]; simp only [Bool.xor_assoc,Bool.xor_left_comm]

theorem reflection_sum (x a : Word (k+1)) (m : Rows k) (p : Position k) :
    reflection k (flipWord x a) m p = reflection k a m (reflection k x m p) := by
  simp only [reflection,word_controls,parity_sum,Bool.false_xor]
  generalize Junction.parity ((maskPositions _ m.val).map x) = u,
    Junction.parity ((maskPositions _ m.val).map a) = v
  cases u <;> cases v <;> simp
  exact (A_involution _ _).symm

private theorem state_flip (x a : Word (k+1)) (p : Rows k → Position k) :
    state k (physicalWord k (flipWord x a) p) =
      state k (physicalWord k x (fun m => reflection k a m (p m))) := by
  let q := fun m => reflection k (flipWord x a) m (p m)
  have same : (fun m => reflection k (flipWord x a) m (q m)) = p :=
    funext fun m => reflect_twice _ _ _ _
  have right : (fun m => reflection k x m (q m)) = (fun m => reflection k a m (p m)) := by
    funext m
    unfold q
    rw [show flipWord x a = flipWord a x by funext i; exact Bool.xor_comm ..,reflection_sum,reflect_twice]
  have eq := (coefficient k (flipWord x a) q).trans (coefficient k x q).symm
  rw [same,right] at eq; exact eq

/-- Move the Bell X record and the earlier frame through the physical
resource. The resulting first reflection acts on its measured one-hot position. -/
theorem shifted_contract (b : Bool) (bs : List Bool) (offset μ ν d : Word (bs.length+1))
    (bell : Rows bs.length → Position bs.length → ℂ) :
    let bits := b :: bs
    let z := flipWord bits.get offset
    let e := flipWord z μ
    (∑ q : Rows bs.length → Position bs.length, (∏ m, bell m (q m)) *
      run (connect bs.length) (input e) (observe ν μ d (oneHot bs.length q))) =
      (scale^(2*(bs.length+1)) * character e ν * character z d) *
      ((scale^(bs.length+1)*scale^Fintype.card (Encoding.Input (pivotMask bs.length) bs.length)) *
        contractedSite bits bs.length (fun m p => bell m (reflection bs.length offset m p))) := by
  intro bits z e
  have undo : flipWord e μ = z := by funext i; cases h : μ i <;> simp [e,flipWord,h]
  let tr := fun (q : Rows bs.length → Position bs.length) m => reflection bs.length offset m (q m)
  have inv : Function.Involutive tr := fun q => funext fun m => reflect_twice _ _ _ _
  rw [← Equiv.sum_comp (inv.toPerm tr) (fun q => (∏ m, bell m (q m)) *
    run (connect bs.length) (input e) (observe ν μ d (oneHot bs.length q)))]
  have c := contract b bs (fun m p => bell m (reflection bs.length offset m p))
  change (∑ q, _ * state _ _) = _ * contractedSite bits bs.length _ at c
  refine Eq.trans ?_ (congrArg (fun a => (scale^(2*(bs.length+1)) * character e ν * character z d) * a) c)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro q _
  change (∏ m, bell m (tr q m)) * _ = _
  rw [connect_basis,undo]
  change (∏ m, bell m (tr q m)) * (_ * state bs.length (physicalWord bs.length z (tr q))) = _
  rw [state_flip bits.get offset (tr q),show (fun m => reflection bs.length offset m (tr q m)) = q from inv q]
  change _ * (_ * state _ (physicalWord _ bits.get q)) = _ * (_ * state _ (physicalWord _ bits.get q))
  rw [mul_left_comm]

private theorem characters (x a μ z d : Word n) :
    character (flipWord (flipWord x a) μ) z * character (flipWord x a) d =
    (character (flipWord a μ) z * character a d) * character x (flipWord z d) := by
  simp only [character,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro i _
  simp only [flipWord]
  cases x i <;> cases a i <;> cases μ i <;> cases z i <;> cases d i <;> norm_num [Slots.phase]

/-- The actually selected B or ABA graph bra before pulling its reflection
through the resource, including both Bell measurement outcomes. -/
noncomputable def rawLeft (l : Left α n) (v : α → Bool) (m : LiveMask n) (p : ZMod (2^n)) :=
  let sub := maskPositions n m.val
  matchingBra (matching (2^n) (sub.length%2 == 1) (l.subsetFlip sub v))
    (fun edge => v (l.bell sub edge.2)) (fun edge => v (l.bell sub edge.1)) p

private theorem corrected_site (b : Bool) (bs : List Bool) (off μ z d ideal : Word (bs.length+1))
    (raw bra : Rows bs.length → Position bs.length → ℂ)
    (actual : (fun m p => raw m (reflection bs.length off m p)) = bra)
    (branch : character (b::bs).get (flipWord z d) * contractedSite (b::bs) bs.length bra =
      Slots.phase ((b::bs).all id) * character (b::bs).get ideal *
      transcriptOverlap (bs.length+1) bs.length bra) :
    let bits := b :: bs
    let e := flipWord (flipWord bits.get off) μ
    let norm := scale^(2*(bs.length+1)) * (scale^(bs.length+1) *
      scale^Fintype.card (Encoding.Input (pivotMask bs.length) bs.length))
    (∑ q : Rows bs.length → Position bs.length, (∏ m, raw m (q m)) *
        run (connect bs.length) (input e) (observe z μ d (oneHot bs.length q))) =
      (norm * (character (flipWord off μ) z * character off d) *
        transcriptOverlap bits.length bs.length bra) *
      (Slots.phase (bits.all id) * character bits.get ideal) := by
  intro bits e norm
  let k := scale^(bs.length+1)*scale^Fintype.card (Encoding.Input (pivotMask bs.length) bs.length)
  let pref := scale^(2*(bs.length+1))
  let corr := character (flipWord off μ) z * character off d
  have con := shifted_contract b bs off μ z d raw
  have eq := congrArg (fun bell => (pref * character e z * character (flipWord bits.get off) d) *
    (k * contractedSite bits bs.length bell)) actual
  have sum := con.trans eq
  refine sum.trans ?_
  change (pref * character e z * character (flipWord bits.get off) d) * (k * contractedSite bits bs.length bra) =
    (pref * k * corr * transcriptOverlap bits.length bs.length bra) * (Slots.phase (bits.all id) * character bits.get ideal)
  rw [mul_assoc pref,show character e z * character (flipWord bits.get off) d =
    corr * character bits.get (flipWord z d) from characters bits.get off μ z d]
  calc
    _ = (pref*k*corr) * (character bits.get (flipWord z d) * contractedSite bits bs.length bra) := by ring
    _ = _ := by rw [show character bits.get (flipWord z d) * contractedSite bits bs.length bra = _ from branch]; dsimp only [bits,List.length_cons]; ring

/-- Native Bell connection, exit Hadamards, and the selected left matching
recover the old monomial sign and its emitted frame bit on every old word.
All factors outside those two signs depend only on the records and arity. -/
theorem left_branch (b : Bool) (bs : List Bool) (l : Left α (bs.length+1)) (v : α → Bool)
    (μ : Word (bs.length+1)) :
    let bits := b :: bs
    let off := v ∘ l.flip
    let z := v ∘ l.z
    let d := v ∘ l.exit
    let e := flipWord (flipWord bits.get off) μ
    let norm := scale^(2*(bs.length+1)) * (scale^(bs.length+1) *
      scale^Fintype.card (Encoding.Input (pivotMask bs.length) bs.length))
    let bra := fun m : Rows bs.length => l.oneHotBra (maskPositions _ m.val) v
    (∑ q : Rows bs.length → Position bs.length, (∏ m, rawLeft l v m (q m)) *
        run (connect bs.length) (input e) (observe z μ d (oneHot bs.length q))) =
      (norm * (character (flipWord off μ) z * character off d) *
        transcriptOverlap bits.length bs.length bra) *
      (Slots.phase (bits.all id) * character bits.get (fun i => Bank.eval (l.corrected i) v)) := by
  intro bits off z d e norm bra
  have actual : (fun m p => rawLeft l v m (reflection bs.length off m p)) = bra := by
    funext m p
    simp [rawLeft,reflection,word_controls,bra,Left.oneHotBra,Left.subsetFlip,Junction.eval_sum,
      Bank.eval_lit,List.map_map,off,Function.comp_def]
  exact corrected_site b bs off μ z d _ _ bra actual (l.site_branch b bs v)

/-- After the routed SWAPs, use the actual emitted right predicate to select
the reflection, and read the corrected right matching. The per-probe
normalizations and dummy-output phases multiply this site coefficient. -/
theorem right_branch (b : Bool) (bs : List Bool) (r : Right α (bs.length+1)) (v : α → Bool)
    (μ : Word (bs.length+1)) :
    let bits := b :: bs
    let off := fun i => Bank.eval (r.predicates i) v
    let z := v ∘ r.z
    let d := v ∘ r.exit
    let e := flipWord (flipWord bits.get off) μ
    let norm := scale^(2*(bs.length+1)) * (scale^(bs.length+1) *
      scale^Fintype.card (Encoding.Input (pivotMask bs.length) bs.length))
    let bra := fun m : Rows bs.length => r.oneHotBra (maskPositions _ m.val) v
    let raw := fun (m : Rows bs.length) p =>
      let sub := maskPositions _ m.val
      bra m (if Bank.eval (r.terms sub) v then A (sub.length % 2 == 1) p else p)
    (∑ q : Rows bs.length → Position bs.length, (∏ m, raw m (q m)) *
        run (connect bs.length) (input e) (observe z μ d (oneHot bs.length q))) =
      (norm * (character (flipWord off μ) z * character off d) *
        transcriptOverlap bits.length bs.length bra) *
      (Slots.phase (bits.all id) * character bits.get (fun i => Bank.eval (r.corrected i) v)) := by
  intro bits off z d e norm bra raw
  apply corrected_site b bs off μ z d _ raw bra _ (r.site_branch b bs v)
  funext m p
  have map (q : Position bs.length) : raw m q = bra m (reflection bs.length off m q) := by
    let sub := maskPositions _ m.val
    have bit : Bank.eval (r.terms sub) v = Junction.parity (sub.map off) := by
      change Bank.eval (Bank.sum (sub.map r.predicates)) v = _
      simp [Junction.eval_sum,off,List.map_map,Function.comp_def]
    change bra m (if Bank.eval (r.terms sub) v then A (sub.length % 2 == 1) q else q) = _
    rw [bit]
    simp [reflection,word_controls,sub]
  rw [map,reflect_twice]

end DepthReduction.Catalyst.SignResource

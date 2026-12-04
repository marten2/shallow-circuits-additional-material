module

public import DepthReduction.Efficient.ProbeSixBell
public import DepthReduction.Efficient.PairingRows
public import DepthReduction.RightKeepSectors

/-! # Contraction of a receiving site with six-qubit probes -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix

open Bank Circuit Catalyst Catalyst.SignResource Pairing SiteCompiler Slots
open Pairing.Preparation.SiteReadout
open Pairing.Preparation.SlotSupport (coefficient)
open Factory (SiteAmplitude SiteTuple ShiftEigen overlap)
open Encoding (Position)
open Seed.Native (character)
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- All the numbered masks of one receiving site. Each physical mask has a
record-only factor, a corrected Bell bra, and the predicate-controlled
reflection. -/
structure ReceivingSite (n : ℕ) where
  spec : SiteCompiler.Right Wire n
  branch : Left.Locations n → ℂ
  bra : LiveMask n → ZMod (2^n) → ℂ
  records : ℂ
  singlet : List (Fin n) → Bool
  v : Wire → Bool
  exact_branch : ∀ q, branch q =
    records * ∏ m : LiveMask n, bra m
      (RightReadout.reflect ((maskPositions n m.val).length % 2 == 1)
        (eval (spec.terms (maskPositions n m.val)) v) (q m))
  eigen : ∀ m q, bra m (Catalyst.B q) =
    phase (singlet (maskPositions n m.val)) * bra m q

namespace ReceivingSite

def off (r : ReceivingSite n) : Left.Data n := fun i => eval (r.spec.predicates i) r.v

def z (r : ReceivingSite n) : Left.Data n := r.v ∘ r.spec.z

def exit (r : ReceivingSite n) : Left.Data n := r.v ∘ r.spec.exit

def corrected (r : ReceivingSite n) : Left.Data n := fun i =>
  xor (xor (r.z i) (r.exit i))
    (Junction.parity (((subsets n).filter (·.contains i)).map r.singlet))

def matrix (r : ReceivingSite n) : Left.Matrix n :=
  fun a q => coefficient a r.exit * r.branch q

private theorem frame_sign (b : Bool) (bs : List Bool) (r : ReceivingSite (bs.length+1)) :
    character (b::bs).get r.corrected =
      character (b::bs).get (flipWord r.z r.exit) *
        liveReadSign (b::bs) (fun m => r.singlet (maskPositions _ m.val)) := by
  have byAxis :
      liveReadSign (b::bs) (fun m : LiveMask (bs.length+1) => r.singlet (maskPositions _ m.val)) =
        ∏ i : Fin (bs.length+1), phase ((b::bs).get i && Junction.parity
          (((subsets (bs.length+1)).filter (·.contains i)).map r.singlet)) :=
    readSign_by_axis (b::bs) r.singlet
  refine Eq.trans ?_ (congrArg (character (b::bs).get (flipWord r.z r.exit) * ·) byAxis.symm)
  simp only [character]
  let lhs : Fin (bs.length+1) → ℂ := fun i => phase ((b::bs).get i && r.corrected i)
  let zexit : Fin (bs.length+1) → ℂ := fun i =>
    phase ((b::bs).get i && flipWord r.z r.exit i)
  let masks : Fin (bs.length+1) → ℂ := fun i =>
    phase ((b::bs).get i && Junction.parity (((subsets (bs.length+1)).filter (·.contains i)).map r.singlet))
  change (∏ i, lhs i) = (∏ i, zexit i) * ∏ i, masks i
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change phase ((b::bs).get i && xor (xor (r.z i) (r.exit i)) _) =
    phase ((b::bs).get i && xor (r.z i) (r.exit i)) *
      phase ((b::bs).get i && Junction.parity (((subsets (bs.length+1)).filter (·.contains i)).map r.singlet))
  cases (b::bs).get i <;> cases xor (r.z i) (r.exit i) <;>
    cases Junction.parity (((subsets (bs.length+1)).filter (·.contains i)).map r.singlet) <;>
    simp [phase]

/-- The physical parity of a listed subset matches the corresponding bit-mask
control, with the same reflection orientation. -/
private theorem controls_of_positions (x : Seed.Native.Word n) (m : BitMask n) (odd b : Bool) :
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

private theorem reflect_offset (r : ReceivingSite (k+1)) (m : Rows k) (q : Position k) :
    RightReadout.reflect ((maskPositions (k+1) m.val).length % 2 == 1)
      (eval (r.spec.terms (maskPositions (k+1) m.val)) r.v) q =
    reflection k r.off m q := by
  let sub := maskPositions (k+1) m.val
  have parity : eval (r.spec.terms sub) r.v = Junction.parity (sub.map r.off) := by
    change eval (Bank.sum (sub.map r.spec.predicates)) r.v = _
    simp only [Junction.eval_sum,List.map_map,Function.comp_def]
    rfl
  rw [RightReadout.reflect,reflection,controls_of_positions]
  change (if eval (r.spec.terms sub) r.v then A (sub.length % 2 == 1) q else q) = _
  rw [parity]
  simp [sub]

def scalar (r : ReceivingSite (k+1)) (κ : SiteAmplitude k) (μ : Seed.Native.Word (k+1)) : ℂ :=
  let norm := scale^(2*(k+1)) * scale^(k+1)
  r.records * (norm * (character (flipWord r.off μ) r.z * character r.off r.exit) * overlap κ r.bra)

/-- The actual measured masks contract against any shift eigenstate with
the optimized outgoing frame and an input-independent record scalar. -/
theorem measured_branch (b : Bool) (bs : List Bool) (r : ReceivingSite (bs.length+1))
    (κ : SiteAmplitude bs.length) (hκ : ShiftEigen κ) (μ : Seed.Native.Word (bs.length+1)) :
    let bits := b :: bs
    let e := flipWord (flipWord bits.get r.off) μ
    (∑ q : SiteTuple bs.length, r.branch q *
      run (connect bs.length) (Factory.connectionInput κ e)
        (observe r.z μ r.exit (Encoding.oneHot bs.length q))) =
    r.scalar κ μ * (phase (bits.all id) * character bits.get r.corrected) := by
  intro bits e
  let raw : Rows bs.length → Position bs.length → ℂ :=
    fun m p => r.bra m (reflection bs.length r.off m p)
  have actual : (fun m p => raw m (reflection bs.length r.off m p)) = r.bra := by
    funext m p
    exact congrArg (r.bra m) (reflect_twice bs.length r.off m p)
  have branch (q : SiteTuple bs.length) : r.branch q = r.records * ∏ m, raw m (q m) := by
    rw [r.exact_branch q]
    congr 1
    apply Finset.prod_congr rfl
    intro m _
    rw [reflect_offset]
  have sample := Factory.measured_branch b bs κ hκ r.off μ r.z r.exit r.corrected raw r.bra
    (fun m => r.singlet (maskPositions _ m.val)) actual r.eigen (frame_sign b bs r)
  dsimp only at sample
  simp only [branch,mul_assoc,← Finset.mul_sum,scalar]
  rw [sample]
  ring

/-- The six-qubit readout matrix can be used directly in the factorized
pairing kernel: the weight is shared by every old logical basis word. -/
theorem resource_row (r : ReceivingSite (k+1)) (κ : Amplitudes) (hκ : ShiftEigen (κ k))
    (μ d : Left.Data (k+1)) (off : ∀ i, r.off i = xor (μ i) (d i)) :
    ResourceRow κ μ r.z d r.corrected r.matrix := by
  refine ⟨r.scalar (κ k) μ, fun e => ?_⟩
  let x : Left.Data (k+1) := fun i => xor (e i) (d i)
  rcases eq : List.ofFn x with _|⟨b,bs⟩
  · have size := congrArg List.length eq
    simp at size
  · have size : k = bs.length := Nat.succ.inj
      (by simpa only [List.length_ofFn,List.length_cons] using congrArg List.length eq)
    subst k
    have get : (b::bs).get = x := by
      funext i
      change (b::bs)[i.val] = _
      rw [getElem_congr_coll eq.symm,List.getElem_ofFn]
      rfl
    have align : flipWord (flipWord (b::bs).get r.off) μ = e := by
      rw [get]
      funext i
      change xor (xor (xor (e i) (d i)) (r.off i)) (μ i) = e i
      rw [off]
      cases e i <;> cases d i <;> cases μ i <;> rfl
    have all : (b::bs).all id = Paper.Composition.RoundState.coordAll x := by
      rw [←eq,List.ofFn_eq_map,List.all_map]
      rfl
    have sample := r.measured_branch b bs (κ bs.length) hκ μ
    dsimp only at sample
    rw [align, all, get] at sample
    change _ = r.scalar (κ bs.length) μ *
      (phase (Paper.Composition.RoundState.coordAll x) * character x r.corrected)
    rw [← sample]
    apply Finset.sum_congr rfl
    intro q _
    have c (a d : Left.Data (bs.length+1)) : coefficient a d = scale^(bs.length+1) * character a d := by
      simp [Pairing.Preparation.SlotSupport.coefficient, character, Finset.prod_mul_distrib]
    have shift : Paper.Composition.RoundState.xorShift μ e = flipWord e μ := rfl
    rw [shift, matrix, c, Factory.connect_basis]
    simp only [OrderedData.walsh, Seed.Native.Spatial.walsh, resourceEntry]
    change _ = r.branch q * (_ * Factory.siteState _
      (physicalWord bs.length (flipWord e μ) q))
    rw [two_mul (bs.length+1), pow_add]
    ring

theorem resource_row_of_positive (r : ReceivingSite n) (κ : Amplitudes)
    (hκ : ∀ k, ShiftEigen (κ k)) (positive : 0 < n)
    (μ d : Left.Data n) (off : ∀ i, r.off i = xor (μ i) (d i)) :
    ResourceRow κ μ r.z d r.corrected r.matrix := by
  cases n with
  | zero => omega
  | succ k => exact r.resource_row κ (hκ k) μ d off

end ReceivingSite

variable {T : Type} [DecidableEq T] (cut : T → Bool) (ls rs : List (OldSite T))
    (i : Fin rs.length)

/-- Assemble the physical mask branches, indexed by the nonempty subsets of
the receiving site. -/
def receivingSite (v : Wire → Bool) : ReceivingSite (rs.get i).axes.length where
  spec := right cut ls (rs.get i)
  branch q := ∏ m, maskBranch cut ls rs i (Right.maskId (rs.get i) m) v (q m)
  bra m := maskBra cut ls rs i (Right.maskId (rs.get i) m) v
  records := ∏ m : LiveMask (rs.get i).axes.length,
    let s := Right.maskId (rs.get i) m
    maskGain cut ls rs i s v * readoutPhase cut ls rs i s v
  singlet sub := eval (Efficient.singlet (rs.get i) (right cut ls (rs.get i)) sub) v
  v := v
  exact_branch q := by
    simp only [mask_branch_exact, Finset.prod_mul_distrib]
    rfl
  eigen m q := mask_bra_eigen cut ls rs i (Right.maskId (rs.get i) m) v q

/-- The mask product is indexed exactly as in the numbered physical readout. -/
theorem receiving_matrix_numbered (v : Wire → Bool)
    (a : Left.Data (rs.get i).axes.length) (q : Left.Locations (rs.get i).axes.length) :
    (receivingSite cut ls rs i v).matrix a q =
      coefficient a (v ∘ (right cut ls (rs.get i)).exit) *
        ∏ m : ProbeProgram.Links.Masks (rs.get i),
          maskBranch cut ls rs i m v (q (Right.bitsMask rs i m)) := by
  let numbered : LiveMask (rs.get i).axes.length ≃ ProbeProgram.Links.Masks (rs.get i) :=
    ⟨Right.maskId (rs.get i), Right.bitsMask rs i, Right.bitsMask_id rs i, Right.maskId_bits rs i⟩
  change coefficient a (v ∘ (right cut ls (rs.get i)).exit) *
    (∏ m : LiveMask (rs.get i).axes.length,
      maskBranch cut ls rs i (Right.maskId (rs.get i) m) v (q m)) = _
  congr 1
  rw [← Equiv.prod_comp numbered]
  apply Finset.prod_congr rfl
  intro m _
  change _ = maskBranch cut ls rs i (Right.maskId (rs.get i) m) v
    (q (Right.bitsMask rs i (Right.maskId (rs.get i) m)))
  rw [Right.bitsMask_id]

theorem receiving_site_corrected (v : Wire → Bool) (j : Fin (rs.get i).axes.length) :
    (receivingSite cut ls rs i v).corrected j =
      eval (Efficient.corrected (rs.get i) (right cut ls (rs.get i)) j) v := by
  simp only [ReceivingSite.corrected, ReceivingSite.z, ReceivingSite.exit, receivingSite,
    Efficient.corrected, eval_add, eval_lit, Junction.eval_sum, List.map_map, Function.comp_def]

/-- Insert the physically generated receiving matrix into the existing
factorized row interface, using the optimized corrected polynomial. -/
theorem receiving_site_resource_row (κ : Amplitudes) (hκ : ∀ k, ShiftEigen (κ k))
    (positive : 0 < (rs.get i).axes.length)
    (v : Wire → Bool) (μ d : Left.Data (rs.get i).axes.length)
    (off : ∀ j, eval ((right cut ls (rs.get i)).predicates j) v = xor (μ j) (d j)) :
    ResourceRow κ μ (v ∘ (right cut ls (rs.get i)).z) d
      (fun j => eval (Efficient.corrected (rs.get i) (right cut ls (rs.get i)) j) v)
      (receivingSite cut ls rs i v).matrix := by
  rw [← funext (receiving_site_corrected cut ls rs i v)]
  exact (receivingSite cut ls rs i v).resource_row_of_positive κ hκ positive μ d off

end
end DepthReduction.Efficient.ProbeSix

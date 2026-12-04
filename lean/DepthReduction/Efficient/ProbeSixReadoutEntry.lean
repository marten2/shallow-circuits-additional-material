module

public import DepthReduction.Efficient.ProbeSixBlockAgreement
public import DepthReduction.Efficient.ProbeSixReadoutCoordinates

/-! # Fourier entries on the canonical physical readout components -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix

open Bank Circuit Paper.Composition Pairing Pairing.RoundLayout OccurrenceGraph
open Pairing.Preparation Pairing.Preparation.SlotSupport PreparationGraph
open CubicPreparation SiteReadout SiteCompiler ProbeProgram.Links
open Pairing.Preparation.SiteBellReadout (atNat)
open scoped Classical

noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false

variable {A : Type} [DecidableEq A] (c : A → Bool) (ls rs : List (OldSite A))
variable (unique : ((ls ++ rs).map OldSite.id).Nodup)

/-- Restrict a raw physical word to the canonical coordinates of one component. -/
def componentWord (x : SixRaw c ls rs → Bool) (k : RawReadoutOwner ls rs) :
    ComponentPorts c ls rs unique k → Bool := x ∘ Subtype.val ∘ componentLayout c ls rs unique k

@[simp] theorem component_word_left (x : SixRaw c ls rs → Bool) (i : Fin ls.length) :
    componentWord c ls rs unique x (.inl i) = x ∘ sixLeftRaw c ls rs unique i := rfl

theorem component_word_exit (x : SixRaw c ls rs → Bool) (p : RightExitCoordinates rs) :
    componentWord c ls rs unique x (.inr (.inl none)) p =
      sixPhysicalWord c ls rs x ((right c ls (rs.get p.1)).exit p.2) := by
  unfold componentWord
  simp only [Function.comp_apply, component_layout_exit]
  rw [← congrFun (six_physical_named c ls rs x)
    (rightFourierPorts c ls rs (right_unique ls rs unique) (.inl ⟨p.1,.inl p.2⟩))]
  simp only [Function.comp_apply, right_fourier_port_name, Sum.elim_inl]
  rfl

theorem component_word_bell (x : SixRaw c ls rs → Bool) (m : ReceivingMask rs)
    (p : Fin (2^(rs.get m.1).axes.length)) :
    componentWord c ls rs unique x (.inr (.inl (some m))) (.inl p) =
      sixPhysicalWord c ls rs x ((right c ls (rs.get m.1)).bell m.2.val p) := by
  obtain ⟨i,m⟩ := m
  let port : RightFourier c ls rs := .inl ⟨i,.inr ⟨Right.bitsMask rs i m,p⟩⟩
  change x (rightFourierPorts c ls rs (right_unique ls rs unique) port) = _
  rw [← congrFun (six_physical_named c ls rs x) (rightFourierPorts c ls rs (right_unique ls rs unique) port)]
  simp only [Function.comp_apply, right_fourier_port_name, port, Sum.elim_inl, rightPortName, signWire]
  have mask := congrArg Subtype.val (Right.maskId_bits rs i m)
  change maskPositions _ (Right.bitsMask rs i m).val = m.val at mask
  rw [mask]
  rfl

theorem component_word_job (x : SixRaw c ls rs → Bool) (m : ReceivingMask rs)
    (e : RightReadout.Swap m.2.val) (p : GroupIndex c ls rs m.1 m.2) (w : Ports) :
    componentWord c ls rs unique x (.inr (.inl (some m))) (.inr ((e,p),w)) =
      jobWord c ls rs (groupJob c ls rs m.1 m.2 (groupIndex rs m.1 m.2 e) p)
        (sixPhysicalWord c ls rs x) w := by
  let j := groupJob c ls rs m.1 m.2 (groupIndex rs m.1 m.2 e) p
  let q := rightFourierPorts c ls rs (right_unique ls rs unique) (.inr (j,w))
  change x q = _
  rw [← congrFun (six_physical_named c ls rs x) q]
  simp only [Function.comp_apply, q, right_fourier_port_name, Sum.elim_inr]
  rfl

/-- The readout on each raw component uses its own normalized Fourier
entry and graph phase for the chosen global record. -/
def componentReadout (record : Wire → Bool) :
    (k : RawReadoutOwner ls rs) → Ket (ComponentPorts c ls rs unique k)
  | .inl i, x => row c ls rs record record (.inl i) x
  | .inr (.inl none), x => coefficient x (fun p => record ((right c ls (rs.get p.1)).exit p.2))
  | .inr (.inl (some ⟨i,m⟩)), x =>
      let y : Fin (2^(rs.get i).axes.length) → Bool := fun p => x (.inl p)
      (Slots.phase (bit (matching (2^(rs.get i).axes.length) (m.val.length%2 == 1) false) (atNat y)) *
        coefficient y (fun p => record ((right c ls (rs.get i)).bell m.val p))) *
        ∏ e : RightReadout.Swap m.val, ∏ p : GroupIndex c ls rs i m,
          jobFourierEntry c ls rs (groupJob c ls rs i m (groupIndex rs i m e) p) record
            (fun w => x (.inr ((e,p),w)))
  | .inr (.inr ()), x => coefficient x (fun p => record (sixName c ls rs p.val))

private theorem bell_at_nat (n : ℕ) (positive : 0 < n) (odd : Bool) (w : ℕ → Bool) :
    bit (matching n odd false) w =
      bit (matching n odd false) (atNat (fun i : Fin n => w i)) := by
  unfold bit
  apply congrArg Junction.parity
  apply List.map_congr_left
  intro e he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  have lo : 2*i < n := by have := List.mem_range.mp hi; omega
  have hi : SiteCompiler.B n (2*i) < n := Nat.mod_lt _ positive
  simp [atNat, lo, hi]

/-- Regroup the underlying right site, Bell and job coordinates into the
same fibers used by the physical forward route. -/
theorem right_component_readout (record : Wire → Bool) (x : SixRaw c ls rs → Bool) :
    let z := sixPhysicalWord c ls rs x
    let sites := ∏ i : Fin rs.length, let w := rs.get i
      coefficient (z ∘ (right c ls w).exit) (record ∘ (right c ls w).exit) *
        ∏ m : Masks w,
          Slots.phase (bit (matching (2^w.axes.length) (m.val.length%2 == 1) false)
            (z ∘ (right c ls w).bell m.val)) *
          coefficient
            (fun j : Fin (2^w.axes.length) => z ((right c ls w).bell m.val j))
            (fun j : Fin (2^w.axes.length) => record ((right c ls w).bell m.val j))
    let jobs := ∏ j : Jobs c ls rs, jobFourierEntry c ls rs j record (jobWord c ls rs j z)
    sites * jobs =
      ∏ k : Option (ReceivingMask rs), componentReadout c ls rs unique record (.inr (.inl k))
        (componentWord c ls rs unique x (.inr (.inl k))) := by
  intro z sites jobs
  have exits : componentReadout c ls rs unique record (.inr (.inl none))
      (componentWord c ls rs unique x (.inr (.inl none))) =
      ∏ i : Fin rs.length, coefficient (z ∘ (right c ls (rs.get i)).exit)
        (record ∘ (right c ls (rs.get i)).exit) := by
    let f (p : RightExitCoordinates rs) := Slots.scale *
      Slots.phase (z ((right c ls (rs.get p.1)).exit p.2) && record ((right c ls (rs.get p.1)).exit p.2))
    have entries : coefficient (componentWord c ls rs unique x (.inr (.inl none)))
        (fun p => record ((right c ls (rs.get p.1)).exit p.2)) = ∏ p : RightExitCoordinates rs, f p := by
      unfold coefficient
      apply Finset.prod_congr rfl
      intro p _
      rw [component_word_exit]
    change coefficient (componentWord c ls rs unique x (.inr (.inl none))) _ = _
    rw [entries]
    exact Fintype.prod_sigma f
  have masks (i : Fin rs.length) (m : Masks (rs.get i)) :
      componentReadout c ls rs unique record (.inr (.inl (some ⟨i,m⟩)))
        (componentWord c ls rs unique x (.inr (.inl (some ⟨i,m⟩)))) =
      (Slots.phase (bit (matching (2^(rs.get i).axes.length) (m.val.length%2 == 1) false)
        (z ∘ (right c ls (rs.get i)).bell m.val)) *
        coefficient
          (fun j : Fin (2^(rs.get i).axes.length) => z ((right c ls (rs.get i)).bell m.val j))
          (fun j : Fin (2^(rs.get i).axes.length) => record ((right c ls (rs.get i)).bell m.val j))) *
        ∏ e : RightReadout.Swap m.val, ∏ p : GroupIndex c ls rs i m,
          jobFourierEntry c ls rs (groupJob c ls rs i m (groupIndex rs i m e) p) record
            (jobWord c ls rs (groupJob c ls rs i m (groupIndex rs i m e) p) z) := by
    let v := componentWord c ls rs unique x (.inr (.inl (some (⟨i,m⟩ : ReceivingMask rs))))
    let B := (right c ls (rs.get i)).bell m.val
    have b : (fun p : Fin (2^(rs.get i).axes.length) => v (.inl p)) = (fun p : Fin (2^(rs.get i).axes.length) => z (B p)) :=
      funext (component_word_bell c ls rs unique x ⟨i,m⟩)
    change (Slots.phase (bit _ (atNat (fun p : Fin (2^(rs.get i).axes.length) => v (.inl p)))) *
        coefficient (fun p : Fin (2^(rs.get i).axes.length) => v (.inl p)) (fun p => record (B p))) *
        (∏ e : RightReadout.Swap m.val, ∏ p : GroupIndex c ls rs i m,
          jobFourierEntry c ls rs (groupJob c ls rs i m (groupIndex rs i m e) p) record
            (fun w => v (.inr ((e,p),w)))) = _
    rw [b, bell_at_nat _ (by positivity) _ (z ∘ B)]
    let a := Slots.phase (bit (matching (2^(rs.get i).axes.length) (m.val.length%2 == 1) false)
        (atNat (fun p : Fin (2^(rs.get i).axes.length) => z (B p)))) *
      coefficient (fun p : Fin (2^(rs.get i).axes.length) => z (B p)) (fun p => record (B p))
    change a * _ = a * _
    apply congrArg (a * ·)
    apply Finset.prod_congr rfl
    intro e _
    apply Finset.prod_congr rfl
    intro p _
    exact congrArg (jobFourierEntry c ls rs _ record)
      (funext (component_word_job c ls rs unique x ⟨i,m⟩ e p))
  rw [Fintype.prod_option, exits, Fintype.prod_sigma]
  simp_rw [masks]
  unfold sites jobs
  rw [job_product_by_mask]
  simp only [Finset.prod_mul_distrib]
  ring

private theorem adaptive_self (r : Wire → Bool) : Adaptive.record r r = r := by
  funext w
  cases w <;> rfl

open BlockAgreement ConcreteOffsets in
/-- The recorded block is the sum of the forward raw ket times the
product of readout entries on the declared raw owner fibers. -/
theorem recorded_components_product (s : RoundState) (r : (ResourceRegister s (physicalExtra s)).Wire → Bool)
    (good : SupportedRecord s r) (b : PairIndex s.chain.banks)
    (ψ : Ket (SixRoundRaw s.chain.banks s.chain.cut b)) :
    let c := innerCut s.chain.banks s.chain.cut b
    let ls := leftSites s.chain.banks b
    let rs := rightSites s.chain.banks b
    let unique : ((ls ++ rs).map OldSite.id).Nodup :=
      TerminalWrites.numbered_ids (bankAt s.chain.banks (2*b.val)) (bankAt s.chain.banks (2*b.val+1)) (2*b.val)
    let record := PhysicalMatrix.raw s (output s r)
    recordedBlock s r b ψ = ∑ x : SixRaw c ls rs → Bool, ψ x *
      ∏ k : RawReadoutOwner ls rs, componentReadout c ls rs unique record k
        (componentWord c ls rs unique x k) := by
  intro c ls rs unique record
  rw [recorded_block_components s r good b ψ]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only
  simp only [adaptive_self]
  have h := right_component_readout c ls rs unique record x
  dsimp only at h
  simp only [jobFourierEntry] at h
  rw [h]
  let v (k : RawReadoutOwner ls rs) := componentReadout c ls rs unique record k
    (componentWord c ls rs unique x k)
  have split : (∏ k : RawReadoutOwner ls rs, v k) =
      (∏ i : Fin ls.length, v (.inl i)) *
        ((∏ k : Option (ReceivingMask rs), v (.inr (.inl k))) * v (.inr (.inr ()))) := by
    rw [Fintype.prod_sum_type v]
    apply congrArg (_ * ·)
    rw [Fintype.prod_sum_type (fun k : Option (ReceivingMask rs) ⊕ Unit => v (.inr k))]
    exact congrArg (_ * ·) (Fintype.prod_unique (fun u : Unit => v (.inr (.inr u))))
  have spare : v (.inr (.inr ())) = ∏ p : SixFourierOther c ls rs unique, Slots.scale *
      Slots.phase (x p.val && record (sixName c ls rs p.val)) := by
    change coefficient (componentWord c ls rs unique x (.inr (.inr ()))) _ = _
    unfold coefficient
    apply Finset.prod_congr rfl
    intro p _
    rw [componentWord, Function.comp_apply, Function.comp_apply, component_layout_spare]
  change _ = ψ x * ∏ k, v k
  rw [split, spare]
  change (∏ i : Fin ls.length, v (.inl i)) * _ * _ * ψ x = _
  ring


end
end DepthReduction.Efficient.ProbeSix

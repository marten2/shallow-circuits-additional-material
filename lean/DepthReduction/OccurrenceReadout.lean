module

public import DepthReduction.PairSignedRows
public import DepthReduction.ChoiRoles
public import DepthReduction.RightRowPartition

/-! # Reindexing the emitted left and right Choi matrices by old occurrences -/

@[expose] public section
namespace DepthReduction.Pairing.BlockResidual
open Bank Circuit Slots OccurrenceGraph Paper.Composition RoundLayout Preparation SiteReadout SlotSupport
noncomputable section
variable (s : RoundState) (r : s.fresh.Wire → Bool)
local notation "P" => s.chain.banks
local notation "R" => record s r

open scoped Classical in
def spectator (b : Pair s) (i : Fin (rights s b).length) : ℂ :=
  scale^Fintype.card (Right.Remainder (crossing s b) (lefts s b) (rights s b) i
    (number_unique (2*b.val+1) (bankAt P (2*b.val+1))))

def recordColumn : (q : BlockSite P) → Left.Matrix (atSite P q).axes.length
  | ⟨b,.inl i⟩ => Left.measuredColumn (crossing s b) (lefts s b) (rights s b) (sites_distinct s b) i R R
  | ⟨b,.inr i⟩ => fun a p => Right.measuredColumn (crossing s b) (lefts s b) (rights s b) i R a p * spectator s b i

def transportedColumn {A : Type} {fromSite toSite : OldSite A} (eq : fromSite = toSite) (M : Left.Matrix toSite.axes.length) :
    Left.Matrix fromSite.axes.length := eq.symm ▸ M

def atOccurrence (q : BlockSite P) : Left.Matrix (term P (occurrenceOf P q)).length :=
  transportedColumn (occurrence_old P q) (recordColumn s r q)

def occurrenceColumn (v : Site P) : Left.Matrix (term P v).length :=
  Equiv.piCongrLeft (fun z : Site P => Left.Matrix (term P z).length) (blockOccurrence P) (atOccurrence s r) v

theorem occurrenceColumn_forward (q : BlockSite P) : occurrenceColumn s r (occurrenceOf P q) = atOccurrence s r q :=
  Equiv.piCongrLeft_apply_apply (fun z : Site P => Left.Matrix (term P z).length) (blockOccurrence P) (atOccurrence s r) q

private theorem left_transport {A : Type} {x y : OldSite A} (eq : x = y) (r : Wire → Bool) (M : Left.Matrix y.axes.length)
    (h : Left.SignedBranch (left y none) r M) : Left.SignedBranch (left x none) r (transportedColumn eq M) := by
  subst y
  exact h

private theorem right_transport {A : Type} [DecidableEq A] (cut : A → Bool) (ls : List (OldSite A))
    {x y : OldSite A} (eq : x = y) (r : Wire → Bool) (M : Right.Matrix y.axes.length)
    (h : Right.SignedBranch (right cut ls y) r M) : Right.SignedBranch (right cut ls x) r (transportedColumn eq M) := by
  subst y
  exact h

private theorem scale_row {n : ℕ} {μ z d m : Left.Data n} {M : Left.Matrix n} (w : ℂ)
    (h : signedRow μ z d m M) : signedRow μ z d m (fun a p => M a p * w) := by
  obtain ⟨c,h⟩ := h
  refine ⟨c*w,fun e => ?_⟩
  calc _ = (∑ q, M (RoundState.xorShift μ e) q * (OrderedData.walsh e z * physicalSignEntry _ (RoundState.xorShift μ e) q)) * w := by
         rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
       _ = _ := by rw [h]; ring

theorem occurrence_signed (positive : ∀ v : Site P, 0 < (term P v).length)
    (good : FixedTranscript.supported s r) (locality : CutLocal P s.chain.cut)
    (agree : ∀ b : Pair s, SlotSupport.agrees (fun p : Port (crossing s b) (lefts s b) (rights s b) => p.1) (observed s r b))
    (v : Site P) :
    signedRow (sourceOutcome s r v) (probeOutcome s r v) (s.rowOffset r v) (s.rowControl r v) (occurrenceColumn s r v) := by
  obtain ⟨⟨b,i|i⟩,rfl⟩ := occurrence_surjective P v
  · rw [occurrenceColumn_forward]
    exact left_signedRow s r b _ rfl (positive _) good locality _ (left_transport (bankOccurrence_old P i) R _
      (Left.signed_site (crossing s b) (lefts s b) (rights s b) (sites_distinct s b) i R R))
  · rw [occurrenceColumn_forward]
    let M := Right.measuredColumn (crossing s b) (lefts s b) (rights s b) i R
    let eq := bankOccurrence_old P i
    have col := right_transport (crossing s b) (lefts s b) eq R M (Right.signed_site _ _ _ _ _)
    have native := right_signedRow s r b _ rfl (positive _) good locality (agree b) _ col
    have transport {x y : OldSite s.chain.Name} (h : x=y) (A : Right.Matrix y.axes.length) (w : ℂ) :
        transportedColumn h (fun a p => A a p * w) = (fun a p => transportedColumn h A a p * w) := by subst y; rfl
    change signedRow _ _ _ _ (transportedColumn eq (fun a p => M a p * spectator s b i))
    rw [transport]
    exact scale_row _ native

end
end DepthReduction.Pairing.BlockResidual

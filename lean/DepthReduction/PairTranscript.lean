module

public import DepthReduction.PairDataRows
public import DepthReduction.BlockResidualSites
public import DepthReduction.ReceiverSupport

/-! # The emitted terminal bits and incoming write predicates of each pairing block -/

@[expose] public section
namespace DepthReduction.Pairing.BlockResidual
open Bank Junction OccurrenceGraph Circuit Paper.Composition RoundLayout RoundWriteKernel
open FixedTranscript NamedWriteMatrix Preparation SlotSupport JointWrites
noncomputable section
variable (s : RoundState) (out : s.fresh.Wire → Bool) (b : Pair s)
local notation "v" => record s out
local notation "P" => s.chain.banks
local notation "K" => s.chain.cut

/-- Every block publishes its terminal labels at the following physical
clock, including the standalone terminal-write stage of the last block. -/
theorem terminal_values (good : FixedTranscript.supported s out) :
    (∀ z ∈ lefts s b, ∀ i : Fin z.axes.length,
      v (.terminal z.id i) = eval ((left z none).corrected i) v) ∧
    (∀ z ∈ rights s b, ∀ i : Fin z.axes.length,
      v (.terminal z.id i) = eval ((right (crossing s b) (lefts s b) z).corrected i) v) := by
  let cur := makeBlock (K (2*b.val)) (crossing s b) (lefts s b) (rights s b) []
  have next : ∃ i : Clock (NamedWriteMatrix.banks s), ((NamedWriteMatrix.banks s).get i).outputs = cur.outputs := by
    by_cases more : b.val+1 < (s.chain.banks.length+1)/2
    · let n : Pair s := ⟨b.val+1,more⟩
      refine ⟨blockClock P K n,?_⟩
      rw [show ((NamedWriteMatrix.banks s).get (blockClock P K n)).outputs = (previous P K n).outputs from
        congrArg JunctionBank.outputs (stage_at P K n)]
      simp only [previous,n,priorAt,Nat.zero_add]; rfl
    · have last : (s.chain.banks.length+1)/2 = b.val+1 := by have := b.isLt; omega
      refine ⟨lastClock P K,?_⟩
      rw [show ((NamedWriteMatrix.banks s).get (lastClock P K)).outputs =
        (priorAt K P 0 ⟨[],[],[]⟩ ((s.chain.banks.length+1)/2)).outputs from congrArg JunctionBank.outputs (final_stage P K),
        last,priorAt,Nat.zero_add]
      rfl
  obtain ⟨i,hi⟩ := next
  apply (TerminalWrites.supported_block (K (2*b.val)) (crossing s b) (lefts s b) (rights s b) [] v v).mp
  apply (TerminalWrites.supported_iff _ _ _).mpr
  exact fun z hz => (good i).2 z (hi ▸ hz)

theorem write_left (good : FixedTranscript.supported s out) (z : OldSite s.chain.Name) (hz : z ∈ lefts s b)
    (i : Fin z.axes.length) (dst : Option SiteId) (hd : dst ∈ destinations (crossing s b) z (rights s b)) :
    v (.write z.id i dst) = xor (v (.source z.id i)) (parity ((incoming (K (2*b.val)) (previous P K b).outgoing z.axes[i]).map
      (fun f => eval f.expand v))) :=
  Fourier.left_destination _ _ _ _ _ (sites_distinct s b) _ _ _ hz i dst hd (writes_checked s b out good)

theorem write_right (good : FixedTranscript.supported s out) (z : OldSite s.chain.Name) (hz : z ∈ rights s b)
    (i : Fin z.axes.length) : v (.write z.id i none) = v (.source z.id i) :=
  Fourier.right_write _ _ _ _ _ (sites_distinct s b) _ _ _ hz i (writes_checked s b out good)

theorem record_terminal (a : RoundLayout.Axis P) :
    v (.terminal (siteId P a.1) a.2) = s.rowControl out a.1 a.2 := by
  let w := axis P K a (w := .terminal (siteId P a.1) a.2) (by simp [axisNames])
  have mem : Wire.terminal (siteId P a.1) a.2 ∈ RoundLayout.names P K := w.property
  simp only [record,raw,mem,dite_true,into]
  rfl

theorem right_inherited (good : FixedTranscript.supported s out)
    (agree : agrees (fun p : Port (crossing s b) (lefts s b) (rights s b) => p.1) (observed s out b))
    (z : OldSite s.chain.Name) (hz : z ∈ rights s b) (i : Fin z.axes.length) :
    eval (inherited (crossing s b) (lefts s b) z i) v = xor (v (.source z.id i))
      ((crossing s b) z.axes[i] && Branch.collected (Branch.leftRows (lefts s b) v) z.axes[i]) := by
  apply receiver_predicate_of_copies _ _ _ _ _ (sites_distinct s b) _ _ _ hz i (writes_checked s b out good)
  intro q
  exact (read_raw s out b (.inr q)).trans ((agree q).trans (read_raw s out b (.inl q.1)).symm)

def precedingSites (ps : List (Poly A)) (j : ℕ) := match j with
  | 0 => []
  | k+1 => sitesAt ps k

def incomingRecord (ps : List (Poly A)) [DecidableEq A] (cut : ℕ → A → Bool) (r : Wire → Bool)
    (j : ℕ) (w : A) :=
  parity ((predecessors (cut j) (precedingSites ps j) w).map fun e => r (.terminal e.1.id e.2))

private theorem incoming_terminal (good : FixedTranscript.supported s out) (w : s.chain.Name) :
    parity ((incoming (K (2*b.val)) (previous P K b).outgoing w).map fun f => eval f.expand v) =
      incomingRecord P K v (2*b.val) w := by
  rcases b with ⟨_|k,h⟩
  · rfl
  · let a : Pair s := ⟨k,by omega⟩
    have terms := (terminal_values s out a good).2
    have prev : (previous P K ⟨k+1,h⟩).outgoing =
        (rights s a).map (fun z => ⟨z,(right (crossing s a) (lefts s a) z).frame⟩) := by
      simp only [previous,priorAt,Nat.zero_add]; rfl
    rw [prev]
    have old : precedingSites P (2*(k+1)) = rights s a := by rw [show 2*(k+1)=(2*k+1)+1 by omega]; rfl
    simp only [incomingRecord,old,incoming,predecessors,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]
    apply congrArg parity
    apply List.flatMap_congr; intro z hz
    apply List.map_congr_left; intro i _
    exact (terms z hz i).symm

theorem left_incoming_record (good : FixedTranscript.supported s out) (z : OldSite s.chain.Name) (hz : z ∈ lefts s b)
    (i : Fin z.axes.length) (dst : Option SiteId) (hd : dst ∈ destinations (crossing s b) z (rights s b)) :
    v (.write z.id i dst) = xor (v (.source z.id i)) (incomingRecord P K v (2*b.val) z.axes[i]) := by
  rw [write_left s out b good z hz i dst hd,incoming_terminal s out b good]

theorem right_incoming_record (good : FixedTranscript.supported s out)
    (agree : agrees (fun p : Port (crossing s b) (lefts s b) (rights s b) => p.1) (observed s out b))
    (z : OldSite s.chain.Name) (hz : z ∈ rights s b) (i : Fin z.axes.length) :
    eval (inherited (crossing s b) (lefts s b) z i) v = xor (v (.source z.id i))
      (incomingRecord P K v (2*b.val+1) z.axes[i]) := by
  rw [right_inherited s out b good agree z hz i,Branch.left_predecessors]
  apply congrArg (xor _)
  apply congrArg parity
  apply List.map_congr_left
  rintro ⟨t,j⟩ h
  obtain ⟨w,hw,l⟩ := List.mem_flatMap.mp h
  obtain ⟨i,_,eq⟩ := List.mem_map.mp l
  have same : w=t := congrArg Sigma.fst eq
  subst t
  exact ((terminal_values s out b good).1 w hw j).symm

end
end DepthReduction.Pairing.BlockResidual

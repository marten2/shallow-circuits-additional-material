module

public import DepthReduction.Efficient.ProbeSixWriteKernel
public import DepthReduction.Efficient.ProbeSixJunctionRecords
public import DepthReduction.PairTranscript
public import DepthReduction.LeftMeasurementLayout

/-! # Terminal frames and incoming offsets of the six-qubit write schedule -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix.WriteKernel

open Bank Junction Pairing RoundLayout RoundWriteKernel JointWrites TerminalWrites
open Preparation.SlotSupport
open Pairing.BlockResidual (incomingRecord precedingSites)

noncomputable section

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [DecidableEq A]

private def pairBlock (cut : ℕ → A → Bool) (j : ℕ) (l r : Poly A) (prev : Frames A) : Block A :=
  Efficient.block (cut (2*j)) (cut (2*j+1)) (number (2*j) l) (number (2*j+1) r) prev

private def priorAt (cut : ℕ → A → Bool) (ps : List (Poly A)) (j : ℕ) (p : Block A) : ℕ → Block A
  | 0 => p
  | k+1 => pairBlock cut (j+k) (bankAt ps (2*k)) (bankAt ps (2*k+1)) []

private def generated (cut : ℕ → A → Bool) (ps : List (Poly A)) (j : ℕ) (p : Block A) (i : ℕ) : JunctionBank :=
  let t := priorAt cut ps j p i
  ⟨if i < (ps.length+1)/2 then (pairBlock cut (j+i) (bankAt ps (2*i)) (bankAt ps (2*i+1))
    t.outgoing).rows else [],t.outputs⟩

private theorem generated_at (cut : ℕ → A → Bool) (ps : List (Poly A)) (j : ℕ) (p : Block A)
    (i : ℕ) (le : i ≤ (ps.length+1)/2) :
    (layout cut (2*j) p ps)[i]? = some (generated cut ps j p i) := by
  induction ps using List.twoStepInduction generalizing j p i with
  | nil =>
    obtain rfl : i = 0 := by simpa using le
    simp [layout,generated,priorAt]
  | singleton l =>
    cases i with
    | zero => simp [layout,generated,priorAt,bankAt,pairBlock,number]
    | succ i =>
      obtain rfl : i = 0 := by simpa using le
      simp [layout,generated,priorAt,bankAt,pairBlock,number]; rfl
  | cons_cons l r ps ih =>
    cases i with
    | zero =>
      have pos : 0 < ((l::r::ps).length+1)/2 := by simp only [List.length_cons]; omega
      simp only [layout,generated,pos,ite_true,priorAt,List.getElem?_cons_zero,Nat.add_zero]; rfl
    | succ i =>
      let cur := pairBlock cut j l r p.outgoing
      have size : ((l::r::ps).length+1)/2 = (ps.length+1)/2+1 := by simp only [List.length_cons]; omega
      have recurse := ih (j+1) cur i (by omega)
      have a (k : ℕ) : bankAt (l::r::ps) (2*(k+1)) = bankAt ps (2*k) := by simp [bankAt,Nat.mul_add]
      have b (k : ℕ) : bankAt (l::r::ps) (2*(k+1)+1) = bankAt ps (2*k+1) := by simp [bankAt,Nat.mul_add]
      have slots : (layout cut (2*j) p (l::r::ps))[i+1]? = (layout cut (2*(j+1)) cur ps)[i]? := by
        simp [layout,cur,pairBlock,Nat.mul_add]
      rw [slots,recurse]
      have idx (k : ℕ) : j+(k+1) = j+1+k := by omega
      have controls : (priorAt cut (l::r::ps) j p (i+1)).outgoing = (priorAt cut ps (j+1) cur i).outgoing ∧
          (priorAt cut (l::r::ps) j p (i+1)).outputs = (priorAt cut ps (j+1) cur i).outputs := by
        cases i with
        | zero => exact ⟨rfl,rfl⟩
        | succ k => simp only [priorAt,a k,b k,idx k]; constructor <;> trivial
      simp only [generated,size,Nat.add_lt_add_iff_right,a i,b i,idx i,controls.1,controls.2]

variable (ps : List (Poly A)) (cut : ℕ → A → Bool)

theorem clock_length : (stages cut ps).length = (ps.length+1)/2+1 := by
  have eq := congrArg List.length (stage_banks cut ps)
  simpa only [List.length_map, (Efficient.rewrite_bounds cut ps).1, pairCount] using eq

def blockClock (b : PairIndex ps) : Clock (stages cut ps) := Fin.cast (clock_length ps cut).symm b.castSucc

def nextClock (b : PairIndex ps) : Clock (stages cut ps) := Fin.cast (clock_length ps cut).symm b.succ

/-- The optimized outgoing frame of the preceding pair. -/
def previous (b : PairIndex ps) : Block A :=
  match b.val with
  | 0 => ⟨[],[],[]⟩
  | k+1 => Efficient.block (cut (2*k)) (cut (2*k+1)) (sitesAt ps (2*k)) (sitesAt ps (2*k+1)) []

private theorem previous_eq (b : PairIndex ps) : previous ps cut b = priorAt cut ps 0 ⟨[],[],[]⟩ b.val := by
  rcases b with ⟨_|_,_⟩ <;> simp [previous, priorAt, pairBlock, sitesAt]

private theorem get_generated (i : Clock (stages cut ps)) :
    (stages cut ps).get i = generated cut ps 0 ⟨[],[],[]⟩ i.val := by
  have bound := Nat.le_of_lt_succ (i.isLt.trans_eq (clock_length ps cut))
  have h := generated_at cut ps 0 ⟨[],[],[]⟩ i.val bound
  exact Option.some.inj ((List.getElem?_eq_getElem i.isLt).symm.trans h)

/-- Each chronological stage writes the current private labels and the
previous pair's terminal frames. -/
theorem stage_at (b : PairIndex ps) : (stages cut ps).get (blockClock ps cut b) =
    ⟨(Efficient.block (cut (2*b.val)) (innerCut ps cut b) (leftSites ps b) (rightSites ps b)
      (previous ps cut b).outgoing).rows,(previous ps cut b).outputs⟩ := by
  rw [get_generated, previous_eq]
  change generated cut ps 0 ⟨[],[],[]⟩ b.val = _
  simp only [generated,b.isLt,ite_true,Nat.zero_add]
  rfl

/-- A pair's terminal frames are written at the next clock, including the
terminal-only clock after the last source pair. -/
theorem following_outputs (b : PairIndex ps) : ((stages cut ps).get (nextClock ps cut b)).outputs =
    (Efficient.block (cut (2*b.val)) (innerCut ps cut b) (leftSites ps b) (rightSites ps b) []).outputs := by
  rw [get_generated]
  change (priorAt cut ps 0 ⟨[],[],[]⟩ (b.val+1)).outputs = _
  simp only [priorAt, Nat.zero_add]
  rfl

omit [DecidableEq A] in
private theorem sites_unique (b : PairIndex ps) : ((leftSites ps b ++ rightSites ps b).map OldSite.id).Nodup :=
  TerminalWrites.numbered_ids (bankAt ps (2*b.val)) (bankAt ps (2*b.val+1)) (2*b.val)

variable (out : Wire → Bool) (b : PairIndex ps)

/-- All source axes have the terminal value of their actual optimized frame. -/
theorem terminal_values (good : ∀ i : Clock (stages cut ps), Supported ((stages cut ps).get i) out out) :
    (∀ z ∈ leftSites ps b, ∀ i : Fin z.axes.length,
      out (.terminal z.id i) = eval ((left z none).corrected i) out) ∧
    (∀ z ∈ rightSites ps b, ∀ i : Fin z.axes.length,
      out (.terminal z.id i) = eval (Efficient.corrected z (right (innerCut ps cut b) (leftSites ps b) z) i) out) := by
  have frames := (good (nextClock ps cut b)).2
  rw [following_outputs ps cut b, optimized_outputs] at frames
  constructor <;> intro z hz i
  · exact frames _ (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨z,hz,List.mem_map.mpr ⟨i,by simp,rfl⟩⟩))
  · exact frames _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨z,hz,List.mem_map.mpr ⟨i,by simp,rfl⟩⟩))

/-- The actual optimized rows determine every private Fourier write. -/
theorem writes_checked (good : ∀ i : Clock (stages cut ps), Supported ((stages cut ps).get i) out out) :
    let rs := (Efficient.block (cut (2*b.val)) (innerCut ps cut b) (leftSites ps b) (rightSites ps b)
      (previous ps cut b).outgoing).rows
    out ∘ Subtype.val = Junction.Fourier.labels (Function.Embedding.subtype
      (· ∈ Pairing.Fourier.targetNames rs)) rs out := by
  intro rows
  have same : ((stages cut ps).get (blockClock ps cut b)).rows = rows :=
    congrArg JunctionBank.rows (stage_at ps cut b)
  have h := (good (blockClock ps cut b)).1
  have unique := (stage_certified cut ps (blockClock ps cut b)).targetsUnique
  rw [same] at h unique
  funext w
  obtain ⟨r,hr,hw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp w.property)
  exact (h r hr w.val hw).trans (Pairing.Fourier.value_of_owned rows out r hr w hw unique).symm

private theorem old_writes_checked
    (good : ∀ i : Clock (stages cut ps), Supported ((stages cut ps).get i) out out) :
    let rs := (makeBlock (cut (2*b.val)) (innerCut ps cut b) (leftSites ps b) (rightSites ps b)
      (previous ps cut b).outgoing).rows
    out ∘ Subtype.val = Junction.Fourier.labels (Function.Embedding.subtype
      (· ∈ Pairing.Fourier.targetNames rs)) rs out := by
  intro rows
  let optimized := (Efficient.block (cut (2*b.val)) (innerCut ps cut b) (leftSites ps b) (rightSites ps b)
    (previous ps cut b).outgoing).rows
  have targets : Pairing.Fourier.targetNames optimized = Pairing.Fourier.targetNames rows :=
    six_target_names ..
  have labels : Junction.Fourier.labels id optimized out = Junction.Fourier.labels id rows out :=
    six_fourier_labels id ..
  funext w
  have member : w.val ∈ Pairing.Fourier.targetNames optimized := targets.symm ▸ w.property
  have write : out w.val = Junction.Fourier.labels id optimized out w.val :=
    congrFun (writes_checked ps cut out b good) (⟨w.val,member⟩ : Pairing.Fourier.Target optimized)
  exact write.trans (congrFun labels w.val)

private theorem incoming_terminal
    (good : ∀ i : Clock (stages cut ps), Supported ((stages cut ps).get i) out out) (w : A) :
    parity ((incoming (cut (2*b.val)) (previous ps cut b).outgoing w).map fun f => eval f.expand out) =
      incomingRecord ps cut out (2*b.val) w := by
  rcases b with ⟨_|k,h⟩
  · rfl
  · let a : PairIndex ps := ⟨k,by omega⟩
    have terms := (terminal_values ps cut out a good).2
    have prev : (previous ps cut ⟨k+1,h⟩).outgoing =
        (rightSites ps a).map (fun z => ⟨z,Efficient.frame z (right (innerCut ps cut a) (leftSites ps a) z)⟩) := rfl
    rw [prev]
    have old : precedingSites ps (2*(k+1)) = rightSites ps a := by
      rw [show 2*(k+1)=(2*k+1)+1 by omega]; rfl
    simp only [incomingRecord,old,incoming,predecessors,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]
    apply congrArg parity
    apply List.flatMap_congr; intro z hz
    apply List.map_congr_left; intro i _
    exact (terms z hz i).symm

/-- Each local or destination-specific left write is the native source bit
with the incoming anticommutation offset. -/
theorem left_incoming_record (good : ∀ i : Clock (stages cut ps), Supported ((stages cut ps).get i) out out)
    (z : OldSite A) (hz : z ∈ leftSites ps b) (i : Fin z.axes.length)
    (dst : Option SiteId) (hd : dst ∈ destinations (innerCut ps cut b) z (rightSites ps b)) :
    out (.write z.id i dst) = xor (out (.source z.id i)) (incomingRecord ps cut out (2*b.val) z.axes[i]) := by
  have h := Pairing.Fourier.left_destination _ _ _ _ _ (sites_unique ps b) out out z hz i dst hd
    (old_writes_checked ps cut out b good)
  rw [incoming_terminal ps cut out b good] at h
  exact h

/-- The right site's private local write publishes its native source bit. -/
theorem write_right (good : ∀ i : Clock (stages cut ps), Supported ((stages cut ps).get i) out out)
    (z : OldSite A) (hz : z ∈ rightSites ps b) (i : Fin z.axes.length) :
    out (.write z.id i none) = out (.source z.id i) :=
  Pairing.Fourier.right_write _ _ _ _ _ (sites_unique ps b) out out z hz i
    (old_writes_checked ps cut out b good)

/-- The right probe's inherited predicate is the native source bit with the
incoming anticommutation offset when its named receiving copies agree. -/
theorem right_incoming_record (good : ∀ i : Clock (stages cut ps), Supported ((stages cut ps).get i) out out)
    (copies : ∀ p : Preparation.Port (innerCut ps cut b) (leftSites ps b) (rightSites ps b),
      out (Preparation.portName (innerCut ps cut b) (leftSites ps b) (rightSites ps b) p) =
        out (Preparation.paperName (innerCut ps cut b) (leftSites ps b) (rightSites ps b) p.1))
    (z : OldSite A) (hz : z ∈ rightSites ps b) (i : Fin z.axes.length) :
    eval (inherited (innerCut ps cut b) (leftSites ps b) z i) out =
      xor (out (.source z.id i)) (incomingRecord ps cut out (2*b.val+1) z.axes[i]) := by
  rw [receiver_predicate_of_copies _ _ _ _ _ (sites_unique ps b) out out z hz i
    (old_writes_checked ps cut out b good) copies, Branch.left_predecessors]
  apply congrArg (xor _)
  apply congrArg parity
  apply List.map_congr_left
  rintro ⟨t,j⟩ h
  obtain ⟨w,hw,l⟩ := List.mem_flatMap.mp h
  obtain ⟨i,_,eq⟩ := List.mem_map.mp l
  have same : w=t := congrArg Sigma.fst eq
  subst t
  exact ((terminal_values ps cut out b good).1 w hw j).symm

private theorem receiving_sender (inner : A → Bool) (ls rs : List (OldSite A)) (w : Wire)
    (copied : Preparation.recipients inner ls rs w ≠ []) : ∃ s ∈ ls, owner w = s.id := by
  have sender (id : SiteId) (nonempty : ((ls.filter fun s => s.id == id).flatMap
      (fun s => Preparation.slotReceivers inner s rs)) ≠ []) : ∃ s ∈ ls, id = s.id := by
    obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨s,hs,_⟩ := List.mem_flatMap.mp hd
    exact ⟨s,(List.mem_filter.mp hs).1,(beq_iff_eq.mp (List.mem_filter.mp hs).2).symm⟩
  cases w with
  | early id sub j dst =>
    cases dst with
    | none => exact sender id copied
    | some d => exact (copied rfl).elim
  | dataExit id j dst =>
    cases dst with
    | none => exact sender id copied
    | some d => exact (copied rfl).elim
  | _ => exact (copied rfl).elim

private theorem local_sign_readout (inner : A → Bool) (ls rs : List (OldSite A)) (i : Fin ls.length)
    (q : Preparation.SiteReadout.SignPorts (ls.get i).axes.length) :
    Preparation.SiteReadout.signWire (ls.get i) true q ∈ Preparation.readouts inner ls rs := by
  apply List.mem_toFinset.mpr
  apply List.mem_append_left
  apply List.mem_append_left
  refine List.mem_flatMap.mpr ⟨ls.get i,ls.get_mem i,?_⟩
  rcases q with d | ⟨m,j⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨d,by simp,rfl⟩)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨SiteCompiler.maskPositions _ m.val, SiteCompiler.mask_emitted _ m.property,
        List.mem_map.mpr ⟨j.val,List.mem_range.mpr j.isLt,rfl⟩⟩)

private theorem old_slot_source (p : Preparation.Port (innerCut ps cut b) (leftSites ps b) (rightSites ps b)) :
    Preparation.paperName (innerCut ps cut b) (leftSites ps b) (rightSites ps b) p.1 ∈
      Preparation.readouts (innerCut ps cut b) (leftSites ps b) (rightSites ps b) := by
  let inner := innerCut ps cut b
  let ls := leftSites ps b
  let rs := rightSites ps b
  let w := Preparation.paperName inner ls rs p.1
  rcases Preparation.SiteReadout.known_raw inner ls rs p.1 with ⟨i,q,h⟩ | ⟨s,hs,h⟩
  · rw [← h]
    exact local_sign_readout inner ls rs i q
  · have used : Preparation.recipients inner ls rs w ≠ [] :=
      List.ne_nil_of_mem (List.get_mem _ p.2)
    obtain ⟨t,ht,hit⟩ := receiving_sender inner ls rs w used
    have leftBank := site_bank ps (show t ∈ leftSites ps b from ht)
    have rightBank := site_bank ps (show s ∈ rightSites ps b from hs)
    have same := congrArg SiteId.bank (hit.symm.trans h)
    omega

private theorem six_readout_address (inner : A → Bool) (ls rs : List (OldSite A)) {w : Wire}
    (hw : w ∈ Preparation.readouts inner ls rs) :
    ∃ q : CubicPreparation.SixRaw inner ls rs, CubicPreparation.sixName inner ls rs q = w := by
  let ss := CubicPreparation.sixSwitches inner ls rs
  let es := Efficient.defaultEdges inner ls rs
  let ambient := CubicPreparation.sixReadouts inner ls rs
  have live : w ∈ ambient := Finset.mem_union_left _ hw
  by_cases early : w ∈ Shear.earlyNames ss
  · exact ⟨.inr ⟨w,early⟩,rfl⟩
  by_cases late : w ∈ Shear.lateNames ss
  · exact ⟨.inl (.inl ⟨w,late⟩),rfl⟩
  exact ⟨.inl (.inr ⟨w,Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ live,
    fun h => (Finset.mem_union.mp h).elim early late⟩⟩),rfl⟩

/-- Every receiving copy needed by the left frame is present in the six-qubit
slot layout, with the original canonical source address. -/
theorem receiver_copy_agreement
    (copies : ∀ p : CubicPreparation.SixPort (innerCut ps cut b) (leftSites ps b) (rightSites ps b),
      out (CubicPreparation.sixPortName (innerCut ps cut b) (leftSites ps b) (rightSites ps b) p) =
        out (CubicPreparation.sixName (innerCut ps cut b) (leftSites ps b) (rightSites ps b) p.1)) :
    ∀ p : Preparation.Port (innerCut ps cut b) (leftSites ps b) (rightSites ps b),
      out (Preparation.portName (innerCut ps cut b) (leftSites ps b) (rightSites ps b) p) =
        out (Preparation.paperName (innerCut ps cut b) (leftSites ps b) (rightSites ps b) p.1) := by
  intro p
  let inner := innerCut ps cut b
  let ls := leftSites ps b
  let rs := rightSites ps b
  obtain ⟨q,name⟩ := six_readout_address inner ls rs (old_slot_source ps cut b p)
  let j : Fin (Preparation.recipients inner ls rs (CubicPreparation.sixName inner ls rs q)).length :=
    ⟨p.2.val,by rw [name]; exact p.2.isLt⟩
  let z : CubicPreparation.SixPort inner ls rs := ⟨q,j⟩
  have same : CubicPreparation.sixPortName inner ls rs z = Preparation.portName inner ls rs p := by
    apply congrArg₂ Preparation.toDestination name
    simp only [List.get_eq_getElem]
    exact getElem_congr_coll (congrArg (Preparation.recipients inner ls rs) name)
  exact (congrArg out same.symm).trans ((copies z).trans (congrArg out name))

/-- The incoming predicate identity on the actual optimized slot support. -/
theorem right_incoming_numbered (good : ∀ i : Clock (stages cut ps), Supported ((stages cut ps).get i) out out)
    (copies : ∀ p : CubicPreparation.SixPort (innerCut ps cut b) (leftSites ps b) (rightSites ps b),
      out (CubicPreparation.sixPortName (innerCut ps cut b) (leftSites ps b) (rightSites ps b) p) =
        out (CubicPreparation.sixName (innerCut ps cut b) (leftSites ps b) (rightSites ps b) p.1))
    (z : OldSite A) (hz : z ∈ rightSites ps b) (i : Fin z.axes.length) :
    eval (inherited (innerCut ps cut b) (leftSites ps b) z i) out =
      xor (out (.source z.id i)) (incomingRecord ps cut out (2*b.val+1) z.axes[i]) :=
  right_incoming_record ps cut out b good (receiver_copy_agreement ps cut out b copies) z hz i

end
end DepthReduction.Efficient.ProbeSix.WriteKernel

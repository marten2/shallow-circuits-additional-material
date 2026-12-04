module

public import DepthReduction.FixedTranscript

/-! # The physical clock and incoming frame of every old bank pair -/

@[expose] public section
namespace DepthReduction.Pairing.BlockResidual
open Bank JointWrites RoundWriteKernel RoundLayout
noncomputable section
variable {A : Type} [DecidableEq A]

def priorAt (cut : ℕ → A → Bool) (ps : List (Poly A)) (j : ℕ) (p : Block A) : ℕ → Block A
  | 0 => p
  | k+1 => adjacent (j+k) (cut (2*(j+k))) (cut (2*(j+k)+1)) (bankAt ps (2*k)) (bankAt ps (2*k+1)) []

def generated (cut : ℕ → A → Bool) (ps : List (Poly A)) (j : ℕ) (p : Block A) (i : ℕ) : JunctionBank :=
  let t := priorAt cut ps j p i
  ⟨if i < (ps.length+1)/2 then (adjacent (j+i) (cut (2*(j+i))) (cut (2*(j+i)+1))
    (bankAt ps (2*i)) (bankAt ps (2*i+1)) t.outgoing).rows else [],t.outputs⟩

private theorem generated_at (cut : ℕ → A → Bool) (ps : List (Poly A)) (j : ℕ) (p : Block A)
    (i : ℕ) (le : i ≤ (ps.length+1)/2) : (layout cut (2*j) p ps)[i]? = some (generated cut ps j p i) := by
  induction ps using List.twoStepInduction generalizing j p i with
  | nil =>
    obtain rfl : i = 0 := by simpa using le
    simp [layout,generated,priorAt]
  | singleton l =>
    cases i with
    | zero => simp [layout,generated,priorAt,bankAt,adjacent,number]
    | succ i =>
      obtain rfl : i = 0 := by simpa using le
      simp [layout,generated,priorAt,bankAt,adjacent,number]; rfl
  | cons_cons l r ps ih =>
    cases i with
    | zero =>
      have h : 0 < ((l::r::ps).length+1)/2 := by simp only [List.length_cons]; omega
      simp only [layout,generated,h,ite_true,priorAt,List.getElem?_cons_zero,Nat.add_zero]; rfl
    | succ i =>
      let cur := adjacent j (cut (2*j)) (cut (2*j+1)) l r p.outgoing
      have size : ((l::r::ps).length+1)/2 = (ps.length+1)/2+1 := by simp only [List.length_cons]; omega
      have recurse := ih (j+1) cur i (by omega)
      have a (k : ℕ) : bankAt (l::r::ps) (2*(k+1)) = bankAt ps (2*k) := by simp [bankAt,Nat.mul_add]
      have b (k : ℕ) : bankAt (l::r::ps) (2*(k+1)+1) = bankAt ps (2*k+1) := by simp [bankAt,Nat.mul_add]
      have slots : (layout cut (2*j) p (l::r::ps))[i+1]? = (layout cut (2*(j+1)) cur ps)[i]? := by
        simp [layout,cur,adjacent,Nat.mul_add]
      rw [slots,recurse]
      have idx (k : ℕ) : j+(k+1) = j+1+k := by omega
      have controls : (priorAt cut (l::r::ps) j p (i+1)).outgoing = (priorAt cut ps (j+1) cur i).outgoing ∧
          (priorAt cut (l::r::ps) j p (i+1)).outputs = (priorAt cut ps (j+1) cur i).outputs := by
        cases i with
        | zero => exact ⟨rfl,rfl⟩
        | succ k => simp only [priorAt,a k,b k,idx k]; constructor <;> trivial
      simp only [generated,size,Nat.add_lt_add_iff_right,a i,b i,idx i,controls.1,controls.2]

theorem clock_length (ps : List (Poly A)) (cut : ℕ → A → Bool) : (stages cut ps).length = (ps.length+1)/2+1 := by
  have eq := congrArg List.length (rewrite_writes cut ps).1
  exact (List.length_map ..).symm.trans (eq.trans (emit_length ..))

variable (ps : List (Poly A)) (cut : ℕ → A → Bool)

def blockClock (b : PairIndex ps) : Clock (stages cut ps) := Fin.cast (clock_length ps cut).symm b.castSucc
def lastClock : Clock (stages cut ps) := Fin.cast (clock_length ps cut).symm (Fin.last _)

def previous (b : PairIndex ps) : Block A := priorAt cut ps 0 ⟨[],[],[]⟩ b.val

theorem previous_valid (b : PairIndex ps) : Valid b.val (previous ps cut b) := by
  rcases b with ⟨_|k,h⟩
  · exact empty_valid
  · change Valid (k+1) (adjacent (0+k) _ _ _ _ [])
    simpa only [Nat.zero_add] using adjacent_valid k (cut (2*(0+k))) (cut (2*(0+k)+1)) (bankAt ps (2*k)) (bankAt ps (2*k+1)) []

theorem stage_at (b : PairIndex ps) : (stages cut ps).get (blockClock ps cut b) =
    ⟨(makeBlock (cut (2*b.val)) (innerCut ps cut b) (leftSites ps b) (rightSites ps b)
      (previous ps cut b).outgoing).rows,(previous ps cut b).outputs⟩ := by
  have eq := generated_at cut ps 0 ⟨[],[],[]⟩ b.val b.isLt.le
  have f := Option.some.inj ((List.getElem?_eq_getElem (blockClock ps cut b).isLt).symm.trans eq)
  exact f.trans (by simp only [generated,b.isLt,ite_true,Nat.zero_add]; rfl)

theorem outputs_at (b : PairIndex ps) : ((stages cut ps).get (blockClock ps cut b)).outputs =
    (previous ps cut b).outputs := congrArg JunctionBank.outputs (stage_at ps cut b)

theorem next_outgoing (k : ℕ) : (priorAt cut ps 0 ⟨[],[],[]⟩ (k+1)).outgoing =
    ((sitesAt ps (2*k+1)).map fun r => (⟨r,(right (cut (2*k+1)) (sitesAt ps (2*k)) r).frame⟩ :
      (q : OldSite A) × (Fin q.axes.length → Junction.FrameTerm Wire))) := by
  simp only [priorAt,Nat.zero_add]; rfl

theorem rows_at (b : PairIndex ps) : ((stages cut ps).get (blockClock ps cut b)).rows =
    (makeBlock (cut (2*b.val)) (innerCut ps cut b) (leftSites ps b) (rightSites ps b) (previous ps cut b).outgoing).rows :=
  congrArg JunctionBank.rows (stage_at ps cut b)

theorem final_stage : (stages cut ps).get (lastClock ps cut) =
    ⟨[],(priorAt cut ps 0 ⟨[],[],[]⟩ ((ps.length+1)/2)).outputs⟩ := by
  have eq := generated_at cut ps 0 ⟨[],[],[]⟩ ((ps.length+1)/2) le_rfl
  have f := Option.some.inj ((List.getElem?_eq_getElem (lastClock ps cut).isLt).symm.trans eq)
  exact f.trans (by simp [generated])

theorem final_rows : ((stages cut ps).get (lastClock ps cut)).rows = [] :=
  congrArg JunctionBank.rows (final_stage ps cut)

omit [DecidableEq A] in
theorem local_owners (b : PairIndex ps) : ∀ s ∈ leftSites ps b ++ rightSites ps b, s.id.bank/2 = b.val := by
  rintro s hs
  rcases List.mem_append.mp hs with h|h <;> rw [site_bank ps h] <;> omega

theorem phase_product (v z : Basis) :
    (∏ i : Clock (stages cut ps), Slots.phase (FixedTranscript.graph ((stages cut ps).get i) v z)) =
      ∏ b : PairIndex ps, Slots.phase (FixedTranscript.graph ((stages cut ps).get (blockClock ps cut b)) v z) := by
  let f (i : Clock (stages cut ps)) := Slots.phase (FixedTranscript.graph ((stages cut ps).get i) v z)
  have last : f (lastClock ps cut) = 1 := by
    unfold f FixedTranscript.graph; rw [final_rows]; rfl
  change (∏ i, f i) = _
  rw [← (finCongr (clock_length ps cut).symm).prod_comp f,Fin.prod_univ_castSucc]
  change _ * f (lastClock ps cut) = _
  rw [last,mul_one]; rfl

end
end DepthReduction.Pairing.BlockResidual

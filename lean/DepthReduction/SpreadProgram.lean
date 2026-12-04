module

public import DepthReduction.SpreadFlagStages


/-! # Lowering arbitrary bounded-spread Clifford blocks interleaved with T layers

A source with d T layers has exactly d+1 arbitrary Clifford programs. The
sparsity assumption is on their total binary actions, after cancellation.
All flag scratch and Choi records belong to the physical output program.
-/

@[expose] public section
namespace DepthReduction.Seed.Native.Spread
open Circuit NativeBank
noncomputable section

abbrev OnlyT (l : Circuit.Layer (Fin n)) := ∀ g ∈ l.gates, ∃ i, g = .T i

inductive Source (n b : ℕ) where
  | finish (p : Program (Fin n)) (cl : GeneralClifford.IsClifford p) (sp : Sparse p b)
  | step (p : Program (Fin n)) (cl : GeneralClifford.IsClifford p) (sp : Sparse p b)
      (t : Circuit.Layer (Fin n)) (rotations : OnlyT t) (rest : Source n b)

namespace Source
def flatten : Source n b → Program (Fin n)
  | .finish p _ _ => p
  | .step p _ _ t _ r => p ++ t :: r.flatten

def tDepth : Source n b → ℕ
  | .finish .. => 0
  | .step _ _ _ _ _ r => r.tDepth+1

private theorem flag_append (p q : Program (Fin n)) (φ : Ket (OrdinaryFlag.Data n)) :
    FlagEncoding.action OrdinaryFlag.label (p++q) φ =
      FlagEncoding.action OrdinaryFlag.label q (FlagEncoding.action OrdinaryFlag.label p φ) := by
  induction p generalizing φ with
  | nil => rfl
  | cons l p ih => exact ih _

def stage : (s : Source n b) → Stage (OrdinaryFlag.Data n) (FlagEncoding.action OrdinaryFlag.label s.flatten)
  | .finish p cl _ => flaggedClifford p cl
  | .step p cl _ t _ r =>
    let a := ((flaggedClifford p cl).thenDo (flaggedT t)).thenDo (stage r)
    {a with exact_action := fun φ => by rw [flatten,flag_append]; exact a.exact_action φ}

def widthPerClifford (n b : ℕ) := 69*(2*n)+86*(2*n)^2+2*n*b

private theorem cliff_cost (p : Program (Fin n)) (cl : GeneralClifford.IsClifford p) (hs : Sparse p b) :
    depth (flaggedClifford p cl).prepare ≤ GeneralClifford.depthBound ∧ depth (flaggedClifford p cl).program = 14 ∧
    Fintype.card (flaggedClifford p cl).ancillary.Wire ≤ widthPerClifford n b ∧ Bound (b+2) (flaggedClifford p cl).program := by
  obtain ⟨a,d,w,h⟩ := cliffordStage_cost p cl b hs
  refine ⟨a,(parallel_depth ..).trans ?_,w,?_⟩
  · rw [d]; rfl
  · intro l hl g hg
    exact (h.pad l hl g hg).trans (by omega)

private theorem rotation_cost (l : Circuit.Layer (Fin n)) (hl : OnlyT l) :
    depth (flaggedT l).program ≤ 76 ∧ Bound (b+2) (flaggedT l).program := by
  have orig : ∀ r ∈ [l], ∀ g ∈ r.gates, ordinary g := by
    intro r hr g hg; obtain rfl := List.mem_singleton.mp hr; obtain ⟨q,rfl⟩ := hl g hg; trivial
  refine ⟨?_,?_⟩
  · change depth (OrdinaryFlag.clock l) ≤ 76
    simpa [OrdinaryFlag.compile,depth] using OrdinaryFlag.compile_depth [l]
  · change Bound (b+2) (OrdinaryFlag.clock l)
    intro r hr g hg
    let e : OrdinaryFlag.Ambient n ↪ _ := (OrdinaryFlag.number n).toEmbedding
    have hr' : r.rename e ∈ OrdinaryFlag.program [l] := List.mem_map.mpr ⟨r,by simpa [OrdinaryFlag.compile] using hr,rfl⟩
    have hg' : g.rename e ∈ (r.rename e).gates := List.mem_map.mpr ⟨g,hg,rfl⟩
    have gt := OrdinaryFlag.program_ordinary [l] orig _ hr' _ hg'
    cases g with
    | H q | S q | T q => simp [Gate.support]
    | cnot c t ne => simp [Gate.support,ne]
    | fanout c qs ne => exact gt.elim

theorem resources (s : Source n b) :
    depth s.stage.prepare ≤ GeneralClifford.depthBound ∧ depth s.stage.program ≤ 14*(s.tDepth+1)+76*s.tDepth ∧
    Fintype.card s.stage.ancillary.Wire ≤ (s.tDepth+1)*widthPerClifford n b + s.tDepth*n ∧
    Bound (b+2) s.stage.program := by
  induction s with
  | finish p cl sp =>
    obtain ⟨h,d,w,small⟩ := cliff_cost p cl sp
    refine ⟨h,?_,?_,small⟩
    · change depth (flaggedClifford p cl).program ≤ 14; exact d.le
    · change Fintype.card (flaggedClifford p cl).ancillary.Wire ≤ 1*widthPerClifford n b+0*n
      simpa only [one_mul,zero_mul,Nat.add_zero] using w
  | step p cl sp t ht r ih =>
    let a := flaggedClifford p cl
    let c := flaggedT t
    let z := (a.thenDo c).thenDo r.stage
    obtain ⟨pa,da,wa,sa⟩ := cliff_cost p cl sp
    obtain ⟨dc,sc⟩ := rotation_cost (b := b) t ht
    obtain ⟨pr,dr,wr,sr⟩ := ih
    obtain ⟨p1,d1,w1⟩ := a.resources c
    obtain ⟨p2,d2,w2⟩ := (a.thenDo c).resources r.stage
    change depth z.prepare ≤ _ ∧ depth z.program ≤ _ ∧ Fintype.card z.ancillary.Wire ≤ _ ∧ Bound (b+2) z.program
    refine ⟨?_,?_,?_,(a.thenDo c).preserves _ (a.preserves c sa sc) sr⟩
    · change depth ((a.thenDo c).thenDo r.stage).prepare ≤ _
      rw [p2,p1]
      exact max_le (max_le pa (Nat.zero_le _)) pr
    · change depth ((a.thenDo c).thenDo r.stage).program ≤ 14*((r.tDepth+1)+1)+76*(r.tDepth+1)
      rw [d2,d1]
      change depth (flaggedClifford p cl).program + depth (flaggedT t).program + _ ≤ _
      omega
    · change Fintype.card ((a.thenDo c).thenDo r.stage).ancillary.Wire ≤ ((r.tDepth+1)+1)*widthPerClifford n b+(r.tDepth+1)*n
      rw [w2,w1]
      change Fintype.card (flaggedClifford p cl).ancillary.Wire + Fintype.card (Fin n) + _ ≤ _
      simp only [Fintype.card_fin,Nat.add_mul,one_mul] at wr ⊢
      omega

end Source
end
end DepthReduction.Seed.Native.Spread

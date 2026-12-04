module

public import DepthReduction.Manuscript.PartitionedConsequences

/-! # Exact compression of individual synthesis modules and Clifford schedules -/

@[expose] public section

namespace DepthReduction.Manuscript

open Circuit Assembly Exact FanoutExpansion
open ObliviousAA (RegisterKet cleanEmbedding)
open Paper.Composition (Register)

noncomputable section

/-- Compress one bounded synthesis module before placing it in the
larger circuit. Its depth is universal and its width depends only on
the precision of this gate. -/
theorem VasconcelosBounded.compile_single (vas : VasconcelosBounded)
    (U : LocalUnitary 1) (δ : ℝ) (hp : 0 < δ) (hs : δ < 1) :
    ∃ (R B : Register) (q : Program (Fin (1+Fintype.card R.Wire) ⊕ B.Wire))
      (e : Fin 1 ⊕ R.Wire ≃ Fin (1+Fintype.card R.Wire)),
      ApproxOn ((cleanEmbedding _ B.Wire).comp ((wireIsometry e).comp (cleanEmbedding (Fin 1) R.Wire)))
        q U.toLinearIsometry.toContinuousLinearMap δ ∧
      depth q ≤ depthBound ∧
      Fintype.card R.Wire ≤ vas.ancillaryConstant*(synthesisPrecision δ+1) ∧
      Fintype.card (Fin (1+Fintype.card R.Wire) ⊕ B.Wire) ≤
        ordinaryPolynomial (1+vas.ancillaryConstant*(synthesisPrecision δ+1))
          (vas.depthConstant*(Nat.clog 2 (synthesisPrecision δ+2)+1)) *
        2^(ordinaryExponent*(vas.depthConstant*(Nat.clog 2 (synthesisPrecision δ+2)+1)+1)^2) := by
  obtain ⟨R,p,h,op,wr,dp,_⟩ := vas.synthesize U δ hp hs
  have card : Fintype.card (Fin 1 ⊕ R.Wire) = 1+Fintype.card R.Wire := by simp
  let e := (Fintype.equivFin (Fin 1 ⊕ R.Wire)).trans (finCongr card)
  let r := p.map (Layer.rename e.toEmbedding)
  have hr := ((cleanApprox_iff_approxOn _ _ _).mp h).rename e
  have or : ∀ l ∈ r, ∀ g ∈ l.gates, Seed.ordinary g := by
    intro l hl g hg
    have hg' := ordinary_rename e.toEmbedding op l hl g hg
    cases g <;> exact hg'
  obtain ⟨B,q,hq,dq,wq⟩ := main.1 _ r or
  refine ⟨R,B,q,e,hr.after_exact hq,dq,wr, wq.trans ?_⟩
  have dw : r.length ≤ vas.depthConstant*(Nat.clog 2 (synthesisPrecision δ+2)+1) := by
    simpa only [r,List.length_map,depth] using dp
  apply Nat.mul_le_mul
  · unfold ordinaryPolynomial mainPolynomial
    gcongr
  · exact Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right dw 1) _))

/-- Total width bound for one independently compressed synthesis module. -/
def VasconcelosBounded.moduleWidth (vas : VasconcelosBounded) (δ : ℝ) : ℕ :=
  ordinaryPolynomial (1+vas.ancillaryConstant*(synthesisPrecision δ+1))
    (vas.depthConstant*(Nat.clog 2 (synthesisPrecision δ+2)+1)) *
  2^(ordinaryExponent*(vas.depthConstant*(Nat.clog 2 (synthesisPrecision δ+2)+1)+1)^2)

/-- The compiled module with a single zero-initialized work register. -/
theorem VasconcelosBounded.compile_single_clean (vas : VasconcelosBounded)
    (U : LocalUnitary 1) (δ : ℝ) (hp : 0 < δ) (hs : δ < 1) :
    ∃ (R : Register) (p : Program (Fin 1 ⊕ R.Wire)),
      CleanApprox p U.toLinearIsometry.toContinuousLinearMap δ ∧
      depth p ≤ depthBound ∧ Fintype.card R.Wire ≤ vas.moduleWidth δ := by
  obtain ⟨A,B,q,e,h,d,_,w⟩ := vas.compile_single U δ hp hs
  let f := (Equiv.sumCongr e.symm (Equiv.refl B.Wire)).trans (Equiv.sumAssoc (Fin 1) A.Wire B.Wire)
  refine ⟨A.sum B,q.map (Layer.rename f.toEmbedding),h.unindex_work e,?_,?_⟩
  · have eq : depth (q.map (Layer.rename f.toEmbedding)) = depth q := List.length_map _
    exact eq.le.trans d
  · change Fintype.card (A.Wire ⊕ B.Wire) ≤ vas.moduleWidth δ
    simp only [Fintype.card_sum,Fintype.card_fin] at w ⊢
    unfold VasconcelosBounded.moduleWidth
    omega

variable {L : Type} [Fintype L] [DecidableEq L]

/-- Independently compress every local gate of a clock, then run all
compiled modules in parallel with the untouched native gates. -/
theorem PartitionedLayer.compile_clock (vas : VasconcelosBounded) (b : PartitionedLayer L)
    (δ : ℝ) (hp : 0 < δ) (hs : δ < 1) :
    ∃ c : FreshBlock L, c.ideal = b.ideal ∧ c.error = b.singles*δ ∧
      depth c.program ≤ depthBound ∧ Fintype.card c.work.Wire ≤ b.singles*vas.moduleWidth δ := by
  have modules (i : Fin b.singles) : ∃ (R : Register) (p : Program (Fin 1 ⊕ R.Wire)),
      CleanApprox p (b.unitary i).toLinearIsometry.toContinuousLinearMap δ ∧
      (False → OrdinaryProgram p) ∧ Fintype.card R.Wire ≤ vas.moduleWidth δ ∧ depth p ≤ depthBound := by
    obtain ⟨R,p,e,d,w⟩ := vas.compile_single_clean (b.unitary i) δ hp hs
    exact ⟨R,p,e,False.elim,w,d⟩
  obtain ⟨R,p,h,_,w,d⟩ := assemble_partitioned_layer b.native b.singles b.unitary δ _ _ False modules
  let e := (Equiv.sumCongr b.layout (Equiv.refl R.Wire)).toEmbedding
  refine ⟨⟨R,p.map (Layer.rename e),b.ideal,b.singles*δ,h.rename_logical b.layout⟩,rfl,rfl,?_,?_⟩
  · have eq : depth (p.map (Layer.rename e)) = depth p := List.length_map _
    exact eq.le.trans (d.trans (max_le le_rfl (b.nativeDepth.trans (by decide))))
  · change Fintype.card R.Wire ≤ _
    rw [Fintype.card_sum,Fintype.card_sum,localWires_card,Nat.mul_add,Nat.mul_one] at w
    omega

private theorem realize_compressed (vas : VasconcelosBounded)
    (bs : List (PartitionedLayer L)) (δ : ℝ) (hp : 0 < δ) (hs : δ < 1) :
    ∃ cs : List (FreshBlock L),
      FreshBlock.idealRun cs = PartitionedLayer.idealRun bs ∧
      (cs.map FreshBlock.error).sum = PartitionedLayer.gateCount bs*δ ∧
      (cs.map (fun b => depth b.program)).sum ≤ bs.length*depthBound ∧
      (cs.map (fun b => Fintype.card b.work.Wire)).sum ≤ PartitionedLayer.gateCount bs*vas.moduleWidth δ := by
  induction bs with
  | nil => exact ⟨[],rfl,by simp [PartitionedLayer.gateCount],by simp,by simp [PartitionedLayer.gateCount]⟩
  | cons b bs ih =>
    obtain ⟨c,ic,ec,dc,wc⟩ := b.compile_clock vas δ hp hs
    obtain ⟨cs,ics,ecs,dcs,wcs⟩ := ih
    refine ⟨c::cs,?_,?_,?_,?_⟩
    · simp [FreshBlock.idealRun,PartitionedLayer.idealRun,ic,ics]
    · have h : PartitionedLayer.gateCount (b::bs) = b.singles+PartitionedLayer.gateCount bs := rfl
      simp only [List.map_cons,List.sum_cons,ec,ecs,h,Nat.cast_add,add_mul]
    · simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      simpa only [Nat.add_comm] using Nat.add_le_add dc dcs
    · have h : PartitionedLayer.gateCount (b::bs) = b.singles+PartitionedLayer.gateCount bs := rfl
      simp only [List.map_cons,List.sum_cons,h,Nat.add_mul]
      exact Nat.add_le_add wc wcs

/-- Compress local modules before placing the full schedule. Native
fanout is preserved, and synthesis clocks contribute only a universal
factor to the resulting native depth. -/
theorem VasconcelosBounded.compile_partitioned_modules (vas : VasconcelosBounded)
    (bs : List (PartitionedLayer L)) (δ : ℝ) (hp : 0 < δ) (hs : δ < 1) :
    ∃ (R : Register) (p : Program (L ⊕ R.Wire)),
      CleanApprox p (PartitionedLayer.idealRun bs).toContinuousLinearMap (PartitionedLayer.gateCount bs*δ) ∧
      depth p ≤ bs.length*depthBound ∧ Fintype.card R.Wire ≤ PartitionedLayer.gateCount bs*vas.moduleWidth δ := by
  obtain ⟨cs,i,e,d,w⟩ := realize_compressed vas bs δ hp hs
  obtain ⟨R,p,h,dp,wp,_⟩ := FreshBlock.schedule cs
  rw [i,e] at h
  exact ⟨R,p,h,dp.le.trans d,wp.le.trans w⟩

/-- Fixed-depth compression for a partitioned circuit of arbitrary
single-qubit gates and native gates. The precision dependence comes
from compressing each synthesis module before the final reduction. -/
theorem VasconcelosBounded.collapse_partitioned (vas : VasconcelosBounded)
    (bs : List (PartitionedLayer L)) (δ : ℝ) (hp : 0 < δ) (hs : δ < 1) :
    ∃ (R a : Register) (q : Program (Fin (Fintype.card (L ⊕ R.Wire)) ⊕ a.Wire)),
      let n := Fintype.card (L ⊕ R.Wire)
      let N := Fintype.card L + PartitionedLayer.gateCount bs*vas.moduleWidth δ
      let d := bs.length*depthBound
      ApproxOn ((cleanEmbedding (Fin n) a.Wire).comp
        ((wireIsometry (Fintype.equivFin (L ⊕ R.Wire))).comp (cleanEmbedding L R.Wire)))
        q (PartitionedLayer.idealRun bs).toContinuousLinearMap (PartitionedLayer.gateCount bs*δ) ∧
      depth q ≤ depthBound ∧
      Fintype.card (Fin n ⊕ a.Wire) ≤ mainPolynomial N d * (2*N+2)^(mainExponent*(d+1)^2) := by
  obtain ⟨R,p,h,dp,w⟩ := vas.compile_partitioned_modules bs δ hp hs
  let n := Fintype.card (L ⊕ R.Wire)
  let e := Fintype.equivFin (L ⊕ R.Wire)
  let r := p.map (Layer.rename e.toEmbedding)
  let s := ofOrdinary r
  let J := (wireIsometry e).comp (cleanEmbedding L R.Wire)
  have size : n ≤ Fintype.card L + PartitionedLayer.gateCount bs*vas.moduleWidth δ := by
    change Fintype.card (L ⊕ R.Wire) ≤ _
    rw [Fintype.card_sum]
    exact Nat.add_le_add_left w _
  have ht : s.tDepth ≤ bs.length*depthBound := by
    simpa only [s,ofOrdinary_tDepth,r,List.length_map,depth] using dp
  have heq : nativeIsometry s.program = nativeIsometry r := by
    ext x v
    rw [nativeIsometry_apply,nativeIsometry_apply,Source.program_run,ofOrdinary_run]
  have hr := ((cleanApprox_iff_approxOn _ _ _).mp h).rename e
  have hs' : ApproxOn J s.program (PartitionedLayer.idealRun bs).toContinuousLinearMap
      (PartitionedLayer.gateCount bs*δ) := by
    unfold ApproxOn
    rw [heq]
    exact hr
  obtain ⟨a,q,hq,dq,wq⟩ := approx_const_t_after_synthesis J s _ _ hs' ht
  refine ⟨R,a,q,hq,dq,wq.trans ?_⟩
  unfold mainPolynomial
  gcongr

namespace Source

variable {n : ℕ}

theorem cliff_append (p q : Program (Fin n)) (hp : GeneralClifford.IsClifford p)
    (hq : GeneralClifford.IsClifford q) : GeneralClifford.IsClifford (p ++ q) := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact hp l h
  · exact hq l h

/-- Prepending a Clifford circuit costs no T layer. -/
def prependClifford (p : Program (Fin n)) (hp : GeneralClifford.IsClifford p)
    (s : Source n) : Source n :=
  match s.stages with
  | [] => ⟨[],p ++ s.last,cliff_append _ _ hp s.lastClifford⟩
  | b::bs =>
    ⟨⟨p ++ b.clifford,cliff_append _ _ hp b.isClifford,b.rot⟩ :: bs,s.last,s.lastClifford⟩

@[simp] theorem prependClifford_tDepth (p : Program (Fin n)) (hp : GeneralClifford.IsClifford p)
    (s : Source n) : (prependClifford p hp s).tDepth = s.tDepth := by
  cases s with
  | mk ss tail h => cases ss <;> rfl

theorem prependClifford_run (p : Program (Fin n)) (hp : GeneralClifford.IsClifford p)
    (s : Source n) (ψ : Ket (Fin n)) :
    (prependClifford p hp s).run ψ = s.run (Circuit.run p ψ) := by
  cases s with
  | mk ss tail h =>
    cases ss <;> simp [prependClifford,Source.run,run_append]

/-- Native program clocks with their large Clifford prefixes. -/
structure MagicBlock (n : ℕ) where
  before : Program (Fin n)
  clifford : GeneralClifford.IsClifford before
  localProgram : Program (Fin n)

def MagicBlock.join : List (MagicBlock n) → Program (Fin n) → Program (Fin n)
  | [], last => last
  | b::bs, last => b.before ++ b.localProgram ++ join bs last

/-- A schedule of shallow native modules interspersed with arbitrary
Clifford circuits. The T-depth counts module clocks only. -/
def magicSchedule : List (MagicBlock n) → (last : Program (Fin n)) →
    GeneralClifford.IsClifford last → Source n
  | [], last, ok => ⟨[],last,ok⟩
  | b::bs, last, ok =>
    let s := magicSchedule bs last ok
    let m := ofOrdinary b.localProgram
    let t := prependClifford m.last m.lastClifford s
    prependClifford b.before b.clifford ⟨m.stages ++ t.stages,t.last,t.lastClifford⟩

theorem magicSchedule_tDepth (bs : List (MagicBlock n)) (last : Program (Fin n))
    (ok : GeneralClifford.IsClifford last) :
    (magicSchedule bs last ok).tDepth = (bs.map (fun b => depth b.localProgram)).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [magicSchedule,prependClifford_tDepth]
    simp only [tDepth,List.length_append]
    change (ofOrdinary b.localProgram).stages.length +
      (prependClifford (ofOrdinary b.localProgram).last
        (ofOrdinary b.localProgram).lastClifford (magicSchedule bs last ok)).tDepth = _
    rw [prependClifford_tDepth,ih]
    simp [ofOrdinary,depth]

theorem magicSchedule_run (bs : List (MagicBlock n)) (last : Program (Fin n))
    (ok : GeneralClifford.IsClifford last) (ψ : Ket (Fin n)) :
    (magicSchedule bs last ok).run ψ = Circuit.run (MagicBlock.join bs last) ψ := by
  induction bs generalizing ψ with
  | nil => rfl
  | cons b bs ih =>
    rw [magicSchedule,prependClifford_run]
    let m := ofOrdinary b.localProgram
    let s := magicSchedule bs last ok
    let t := prependClifford m.last m.lastClifford s
    change (Source.mk (m.stages ++ t.stages) t.last t.lastClifford).run _ = _
    simp only [Source.run,List.foldl_append]
    change t.run _ = _
    rw [prependClifford_run]
    change s.run (m.run _) = _
    rw [show (m.run (Circuit.run b.before ψ)) = Circuit.run b.localProgram (Circuit.run b.before ψ)
      from ofOrdinary_run _ _,ih]
    simp [MagicBlock.join,run_append]

/-- After local modules have been placed on the common physical
register, exact constant-T-depth compression preserves their error. -/
theorem approximate_magic_schedule {L : Type} [Fintype L] [DecidableEq L]
    (J : RegisterKet L →ₗᵢ[ℂ] RegisterKet (Fin n)) (bs : List (MagicBlock n))
    (last : Program (Fin n)) (ok : GeneralClifford.IsClifford last)
    (U : RegisterKet L →L[ℂ] RegisterKet L) (ε : ℝ)
    (approx : ApproxOn J (MagicBlock.join bs last) U ε)
    {d : ℕ} (bound : (bs.map (fun b => depth b.localProgram)).sum ≤ d) :
    ∃ (a : Register) (q : Program (Fin n ⊕ a.Wire)),
      ApproxOn ((cleanEmbedding (Fin n) a.Wire).comp J) q U ε ∧
      depth q ≤ depthBound ∧
      Fintype.card (Fin n ⊕ a.Wire) ≤ mainPolynomial n d * (2*n+2)^(mainExponent*(d+1)^2) := by
  let s := magicSchedule bs last ok
  have eq : nativeIsometry s.program = nativeIsometry (MagicBlock.join bs last) := by
    ext x v
    rw [nativeIsometry_apply,nativeIsometry_apply,program_run,magicSchedule_run]
  have h : ApproxOn J s.program U ε := by
    unfold ApproxOn at *
    rw [eq]
    exact approx
  apply approx_const_t_after_synthesis J s U ε h
  rw [magicSchedule_tDepth]
  exact bound

end Source

end
end DepthReduction.Manuscript

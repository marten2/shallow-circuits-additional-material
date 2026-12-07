module

public import DepthReduction.Exact.VasconcelosBoundedDiagonal
public import DepthReduction.Exact.VasconcelosEuler
public import DepthReduction.Manuscript.FreshSynthesis
public import DepthReduction.Exact.CatalyticQFTSector

/-! # Bounded one-qubit synthesis with linear resources -/

@[expose] public section

namespace DepthReduction.Manuscript

theorem synthesisPrecision_div_five (ε : ℝ) (hε : 0 < ε) :
    synthesisPrecision (ε/5) ≤ synthesisPrecision ε+3 := by
  have initial : ε⁻¹ ≤ (2 : ℝ)^synthesisPrecision ε := by
    rw [← Real.rpow_natCast]
    apply (Real.logb_le_iff_le_rpow (by norm_num) (inv_pos.mpr hε)).mp
    exact Nat.le_ceil _
  change ⌈Real.logb 2 (ε/5)⁻¹⌉₊ ≤ _
  apply Nat.ceil_le.mpr
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
  calc
    (ε/5)⁻¹ = 5*ε⁻¹ := by rw [inv_div, div_eq_mul_inv]
    _ ≤ 8*(2 : ℝ)^synthesisPrecision ε := by
      gcongr
      norm_num
    _ = (2 : ℝ)^(synthesisPrecision ε+3) := by rw [pow_add]; ring

end DepthReduction.Manuscript

namespace DepthReduction.Exact.Vasconcelos

open Circuit FanoutExpansion Manuscript
open ObliviousAA (RegisterKet cleanEmbedding)
open Paper.Composition (Register)

noncomputable section

private def ancillas (ε : ℝ) := 660*(synthesisPrecision ε+1)
private def clocks (ε : ℝ) := 101184*(Nat.clog 2 (synthesisPrecision ε+2)+1)
private def gates (ε : ℝ) := 1178736*(synthesisPrecision ε+1)

private def fits (ε : ℝ) (b : FreshBlock (Fin 1)) : Prop :=
  OrdinaryProgram b.program ∧ b.error = ε ∧
    Fintype.card b.work.Wire ≤ ancillas ε ∧ depth b.program ≤ clocks ε ∧
    gateCount b.program ≤ gates ε

private theorem native_site (g : Gate (Fin 1)) (ε : ℝ) (ε0 : 0 < ε) :
    ∃ b : FreshBlock (Fin 1), fits ε b ∧
      ∀ ψ, (b.ideal ψ).ofLp = g.act ψ.ofLp := by
  have small : g.support.card ≤ 1 := by
    simpa using Finset.card_le_univ g.support
  obtain ⟨p, dp, ports, _, act⟩ := replacement g 1 small
  have dep : depth p ≤ 1 := by simpa using dp
  have count : gateCount p ≤ 1 := by
    have h := CatalyticQFT.native_gate_count_le_depth_width p
    change gateCount p ≤ _ at h
    exact h.trans (by simpa using dep)
  let W : Register := ⟨Empty, inferInstance, inferInstance⟩
  let q := parallel p ([] : Program Empty)
  let U := nativeIsometry p
  have clean : Clean q (run p) := ⟨1, by simp, fun ψ => by rw [one_smul]; exact logical_action p ψ⟩
  have h : CleanApprox q U.toContinuousLinearMap 0 := by
    apply (cleanApprox_zero_iff q _).mpr
    have same (ψ : Ket (Fin 1)) : (U (WithLp.toLp 2 ψ)).ofLp = run p ψ := by
      funext x
      simpa only [U, WithLp.ofLp_toLp] using nativeIsometry_apply p (WithLp.toLp 2 ψ) x
    have eq : (fun ψ : Ket (Fin 1) => (U.toContinuousLinearMap (WithLp.toLp 2 ψ)).ofLp) = run p :=
      funext same
    rw [eq]
    exact clean
  let B : FreshBlock (Fin 1) := ⟨W,q,U,ε,h.mono ε0.le⟩
  refine ⟨B, ⟨ordinary_parallel _ _ (fun l hl f hf => (ports l hl f hf).1) (by simp [OrdinaryProgram]),
    rfl, ?_, ?_, ?_⟩, ?_⟩
  · change Fintype.card Empty ≤ _
    simp
  · have qd : depth q = depth p := (parallel_depth _ _).trans (max_zero _)
    change depth q ≤ clocks ε
    rw [qd]
    unfold clocks
    omega
  · change gateCount q ≤ gates ε
    rw [show q = _ from rfl, gateCount_parallel, gateCount_nil, add_zero]
    unfold gates
    omega
  · intro ψ
    change (U ψ).ofLp = g.act ψ.ofLp
    exact (funext (nativeIsometry_apply p ψ)).trans (act ψ.ofLp)

private theorem site (g : CGate (Fin 1)) (ok : g.NativePhase) (ε : ℝ) (ε0 : 0 < ε) (ε1 : ε < 1) :
    ∃ b : FreshBlock (Fin 1), fits ε b ∧
      ∀ ψ, (b.ideal ψ).ofLp = g.act ψ.ofLp := by
  cases g with
  | native g => exact native_site g ε ε0
  | phase j θ =>
    have j0 : j = 0 := Fin.eq_zero j
    subst j
    obtain ⟨A,p,acc,op,w,d,c⟩ := bounded_phase_synthesis θ ε ε0 ε1
    let V := continuousUnitary (LocalSynthesis.pclock θ) (LocalSynthesis.pclock_supported θ)
    have vact (ψ : RegisterKet (Fin 1)) : (V ψ).ofLp = (CGate.phase 0 θ).act ψ.ofLp := by
      change (continuousUnitary (LocalSynthesis.pclock θ) (LocalSynthesis.pclock_supported θ) ψ).ofLp = _
      rw [continuousUnitary_apply]
      rfl
    exact ⟨⟨A,p,V.toLinearIsometry,ε,acc⟩,⟨op,rfl,w,d,c⟩,vact⟩
  | «local» | mcx | cnz => exact False.elim ok

private theorem blocks (gs : List (CGate (Fin 1))) (ok : ∀ g ∈ gs, g.NativePhase)
    (ε : ℝ) (ε0 : 0 < ε) (ε1 : ε < 1) :
    ∃ bs : List (FreshBlock (Fin 1)), bs.length = gs.length ∧ (∀ b ∈ bs, fits ε b) ∧
      ∀ ψ : RegisterKet (Fin 1), (FreshBlock.idealRun bs ψ).ofLp = csweep gs ψ.ofLp := by
  induction gs with
  | nil => exact ⟨[],rfl, by simp, fun _ => rfl⟩
  | cons g gs ih =>
    obtain ⟨b, h, act⟩ := site g (ok g List.mem_cons_self) ε ε0 ε1
    obtain ⟨bs, len, rhs, tail⟩ := ih (fun a ha => ok a (List.mem_cons_of_mem _ ha))
    refine ⟨b::bs, by simp [len], ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h
      · exact rhs _ hc
    · intro ψ
      change (FreshBlock.idealRun bs (b.ideal ψ)).ofLp = csweep gs (g.act ψ.ofLp)
      rw [tail, act]

private theorem precision_clog (δ ε : ℝ)
    (h : synthesisPrecision δ ≤ synthesisPrecision ε+3) :
    Nat.clog 2 (synthesisPrecision δ+2) ≤ Nat.clog 2 (synthesisPrecision ε+2)+2 := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [pow_add, show 2^2 = 4 by decide]
  have hp := Nat.le_pow_clog (by decide : 1 < 2) (synthesisPrecision ε+2)
  omega

private theorem phase_transfer {A : Type} [Fintype A] [DecidableEq A]
    (p : Program (Fin 1 ⊕ A)) (V : RegisterKet (Fin 1) →ₗᵢ[ℂ] RegisterKet (Fin 1))
    (U : LocalUnitary 1) (z : ℂ) (hz : ‖z‖ = 1)
    (action : ∀ ψ, (V ψ).ofLp = z • (U ψ).ofLp) (ε : ℝ)
    (h : CleanApprox p V.toContinuousLinearMap ε) :
    CleanApprox p U.toLinearIsometry.toContinuousLinearMap ε := by
  obtain ⟨w,hw,h⟩ := h
  let J := (cleanEmbedding (Fin 1) A).toContinuousLinearMap
  have eq : J.comp V.toContinuousLinearMap =
      z • J.comp U.toLinearIsometry.toContinuousLinearMap := by
    ext ψ : 1
    change J (V ψ) = z • J (U ψ)
    have hv : V ψ = z • U ψ := WithLp.ofLp_injective 2 (action ψ)
    rw [hv,map_smul]
  change ‖(nativeIsometry p).toContinuousLinearMap.comp J - w • J.comp V.toContinuousLinearMap‖ ≤ ε at h
  rw [eq, smul_smul] at h
  exact ⟨w*z, by rw [norm_mul,hw,hz,mul_one], h⟩

/-- The bounded synthesis interface of the arXiv v1 consequences.
Only the zero-initialized circuit workspace is needed. -/
def bounded : VasconcelosBounded where
  ancillaryConstant := 13200
  depthConstant := 1517760
  gateConstant := 23574720
  synthesize := by
    intro U ε ε0 ε1
    let δ := ε/5
    have δ0 : 0 < δ := by dsimp [δ]; positivity
    have δ1 : δ < 1 := by dsimp [δ]; linarith
    obtain ⟨gs,z,ok,hz,lg,sem⟩ := VasconcelosEuler.one_qubit_flat U
    obtain ⟨bs,len,each,acts⟩ := blocks gs ok δ δ0 δ1
    have hlen := len.trans_le lg
    obtain ⟨A,q,hq,dq,wq,gq,ord⟩ := FreshBlock.schedule_cost bs
    have exactPhase (ψ : RegisterKet (Fin 1)) :
        (FreshBlock.idealRun bs ψ).ofLp = z • (U ψ).ofLp := by
      rw [acts, sem, WithLp.toLp_ofLp]
    have budget : (bs.map FreshBlock.error).sum ≤ ε := by
      have sum : (bs.map FreshBlock.error).sum ≤ (bs.length : ℝ)*δ := by
        simpa using List.sum_le_length_nsmul (bs.map FreshBlock.error) δ
          (by simpa using fun b hb => (each b hb).2.1.le)
      calc
        _ ≤ _ := sum
        _ ≤ (5:ℝ)*δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) δ0.le
        _ = _ := by dsimp [δ]; ring
    have width : Fintype.card A.Wire ≤ 5*ancillas δ := by
      rw [wq]
      have sum : (bs.map (fun b => Fintype.card b.work.Wire)).sum ≤ bs.length*ancillas δ := by
        simpa using List.sum_le_length_nsmul (bs.map (fun b => Fintype.card b.work.Wire)) _
          (by simpa using fun b hb => (each b hb).2.2.1)
      exact sum.trans (Nat.mul_le_mul_right _ hlen)
    have dep : depth q ≤ 5*clocks δ := by
      rw [dq]
      have sum : (bs.map (fun b => depth b.program)).sum ≤ bs.length*clocks δ := by
        simpa using List.sum_le_length_nsmul (bs.map (fun b => depth b.program)) _
          (by simpa using fun b hb => (each b hb).2.2.2.1)
      exact sum.trans (Nat.mul_le_mul_right _ hlen)
    have gc : gateCount q ≤ 5*gates δ := by
      rw [gq]
      have sum : (bs.map (fun b => gateCount b.program)).sum ≤ bs.length*gates δ := by
        simpa using List.sum_le_length_nsmul (bs.map (fun b => gateCount b.program)) _
          (by simpa using fun b hb => (each b hb).2.2.2.2)
      exact sum.trans (Nat.mul_le_mul_right _ hlen)
    have hp := synthesisPrecision_div_five ε ε0
    have prec : synthesisPrecision δ+1 ≤ 4*(synthesisPrecision ε+1) := by
      change synthesisPrecision δ ≤ synthesisPrecision ε+3 at hp
      omega
    have hc := precision_clog δ ε hp
    have logBound : Nat.clog 2 (synthesisPrecision δ+2)+1 ≤
        3*(Nat.clog 2 (synthesisPrecision ε+2)+1) := by omega
    refine ⟨A,q,(phase_transfer q _ U z hz exactPhase _ hq).mono budget,
      ord (fun b hb => (each b hb).1),?_,?_,?_⟩
    · calc
        _ ≤ 5*ancillas δ := width
        _ ≤ 5*(660*(4*(synthesisPrecision ε+1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ prec)
        _ = _ := by ring
    · calc
        _ ≤ 5*clocks δ := dep
        _ ≤ 5*(101184*(3*(Nat.clog 2 (synthesisPrecision ε+2)+1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ logBound)
        _ = _ := by ring
    · change gateCount q ≤ _
      calc
        _ ≤ 5*gates δ := gc
        _ ≤ 5*(1178736*(4*(synthesisPrecision ε+1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ prec)
        _ = _ := by ring

end
end DepthReduction.Exact.Vasconcelos

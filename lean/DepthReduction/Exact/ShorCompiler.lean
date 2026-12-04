module

public import DepthReduction.Exact.ShorReconstruction
public import DepthReduction.Exact.CompilerWidth

/-! # Modular exponentiation at the shared compiler depth cap -/

@[expose] public section

namespace DepthReduction.Exact.ShorModExp

open Circuit ThresholdLayer Manuscript
open Paper.Composition (Register)

theorem native_mod_exp_at_compiler_depth (compiler : DepthCompiler) :
    ∃ C E : ℕ, ∀ r n N a : ℕ, 0 < N → N ≤ 2^n →
      ∃ (R : Register) (p : Program ((Fin r ⊕ Fin n) ⊕ R.Wire)),
        Clean p (· ∘ writeMove (modExpBits n N a)) ∧ depth p ≤ compiler.hStar ∧
        Fintype.card ((Fin r ⊕ Fin n) ⊕ R.Wire) ≤ C*(r+n+4)^E := by
  obtain ⟨D,B,F,source⟩ := native_mod_exp_unconditional
  let width (s : ℕ) := B*(s+4)^F
  have poly : AbsoluteCollapse.PolynomialWidth width := ⟨B,F,fun _ => le_rfl⟩
  obtain ⟨C,E,bound⟩ := (native_spread_width_polynomial compiler D).comp poly
  refine ⟨C,E,fun r n N a pos upper => ?_⟩
  obtain ⟨R,p,act,dep,wp⟩ := source r n N a pos upper
  obtain ⟨S,q,eq,d,w⟩ := CompilerCompression.native_clean compiler R p _ (width (r+n)) D wp dep act
  exact ⟨S,q,eq,d,w.trans (bound (r+n))⟩

/-- Both realizations have the same uniform polynomial bound. Expanding
fanout retains the clean action and counts at most 144 T-containing clocks. -/
theorem exact_mod_exp_144 :
    ∃ K C E : ℕ, ∀ r n N a : ℕ, 0 < N → N ≤ 2^n →
      ∃ (R : Register) (p q : Program ((Fin r ⊕ Fin n) ⊕ R.Wire)),
        Clean p (· ∘ writeMove (modExpBits n N a)) ∧ depth p ≤ 144 ∧
        FanoutExpansion.OrdinaryProgram q ∧ Clean q (· ∘ writeMove (modExpBits n N a)) ∧
        FanoutExpansion.tClocks q ≤ 144 ∧ depth q ≤ K*Nat.clog 2 (r+n+4) ∧
        Fintype.card ((Fin r ⊕ Fin n) ⊕ R.Wire) ≤ C*(r+n+4)^E := by
  obtain ⟨C,E,h⟩ := native_mod_exp_at_compiler_depth DepthCompiler.direct144
  refine ⟨144*(2*(Nat.clog 2 C+E)+1),C,E,?_⟩
  intro r n N a pos upper
  obtain ⟨R,p,⟨z,hz,act⟩,dp,wp⟩ := h r n N a pos upper
  obtain ⟨q,ord,t,d,eq⟩ := logarithmic_expansion p 144 C E (r+n) dp wp
  exact ⟨R,p,q,⟨z,hz,act⟩,dp,ord,⟨z,hz,fun ψ => (eq _).trans (act ψ)⟩,t,d,wp⟩

end DepthReduction.Exact.ShorModExp

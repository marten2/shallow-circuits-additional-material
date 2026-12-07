module

public import DepthReduction.Uniform.ShorCRTTruthSiteEmit
public import DepthReduction.Uniform.ShorCRTTruthBank

/-! # Wire ordinals of the local truth-selector layout -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTTruthSitePorts

open ShorCRTTruthSiteEmit ShorCRTTruthSelect
open ShorCRTEqualityLeavesEmit (localWidth treeWidth)
set_option backward.isDefEq.respectTransparency false

theorem siteAddress_input (n d : ℕ) (j : Fin n) : (chart n d (.inl (.inl j))).val = j.val := rfl

theorem siteAddress_output (n d : ℕ) (j : Fin d) :
    (chart n d (.inl (.inr j))).val = localWidth n+(2^n*d+2^n*d)+j.val := by
  have e := congrArg Fin.val (chart_parity n d (.inr (.inl j)))
  change _ = localWidth n+(ShorParityEmit.layout (2^n*d) (2^n) d (.inr (.inl j))).val at e
  rw [ShorParityEmit.layout_target] at e
  exact e.trans (by omega)

theorem siteAddress_work (n d : ℕ) (w : Work n d) :
    (chart n d (.inr w)).val = n+(ShorCRTTruthBank.workChart n d w).val := by
  rcases w with ((v|w)|(c|h))
  · rfl
  · rcases w with w|w
    · change n+(2^n+(finProdFinEquiv w).val) =
        n+(2^n+(finProdFinEquiv w).val)
      rfl
    · change n+(2^n+(2^n*(n+1)+(finProdFinEquiv w).val)) =
        n+(2^n+(2^n*(n+1)+(finProdFinEquiv w).val))
      rfl
  · change localWidth n+c.val = n+((2^n+(2^n*(n+1)+treeWidth n))+c.val)
    change n+2^n+2^n*(n+1)+treeWidth n+c.val = _
    omega
  · change localWidth n+(2^n*d+h.val) = n+((2^n+(2^n*(n+1)+treeWidth n))+(2^n*d+h.val))
    change n+2^n+2^n*(n+1)+treeWidth n+(2^n*d+h.val) = _
    omega

theorem privateWidth (n d : ℕ) :
    n+ShorCRTTruthBank.workWidth n d = localWidth n+(2^n*d+2^n*d) := by
  unfold ShorCRTTruthBank.workWidth
  change n+(2^n+(2^n*(n+1)+treeWidth n)+(2^n*d+2^n*d)) = _
  change _ = n+2^n+2^n*(n+1)+treeWidth n+(2^n*d+2^n*d)
  omega

end DepthReduction.Uniform.ShorCRTTruthSitePorts

module

public import DepthReduction.RightMaskContraction
public import DepthReduction.RightFamilyPlacement

/-! # Factor the sum over all actual paths into the native swap columns -/

@[expose] public section
namespace DepthReduction.Pairing.Preparation.SiteReadout.Right
open Circuit NativeBank ProbeProgram SiteCompiler RightReadout
noncomputable section
variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A)) (i : Fin rs.length)

abbrev PathWord (j : Job cut ls rs i) := Links.Space (route cut ls rs i j).program.length → Bool
abbrev GroupWords (g : Group rs i) := (t : Occurrences cut ls rs i g.1) → PathWord cut ls rs i ⟨g.1,g.2,t⟩

def pathGroups : ((j : Job cut ls rs i) → PathWord cut ls rs i j) ≃ ((g : Group rs i) → GroupWords cut ls rs i g) where
  toFun z g t := z ⟨g.1,g.2,t⟩
  invFun w j := w ⟨j.1,j.2.1⟩ j.2.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem grouped_paths (F : (g : Group rs i) → GroupWords cut ls rs i g → ℂ) :
    (∑ z : (j : Job cut ls rs i) → PathWord cut ls rs i j,
      ∏ g : Group rs i, F g (fun t => z ⟨g.1,g.2,t⟩)) = ∏ g : Group rs i, ∑ z, F g z := by
  rw [Fintype.prod_sum]
  exact (pathGroups cut ls rs i).sum_comp (fun w => ∏ g : Group rs i, F g (w g))

theorem grouped_product (f : Job cut ls rs i → ℂ) :
    (∏ j : Job cut ls rs i, f j) = ∏ g : Group rs i, ∏ t : Occurrences cut ls rs i g.1, f ⟨g.1,g.2,t⟩ := by
  simp only [Fintype.prod_sigma,Fintype.prod_prod_type]

def swapEquiv (m : Links.Masks (rs.get i)) : Swap m.val ≃ Links.Swaps (rs.get i) m := Equiv.ofBijective (headOf rs i m) ⟨by
  intro e f h
  apply Subtype.ext; apply Prod.ext
  · exact congrArg Subtype.val h
  · exact (edge_spec e).2.2.1.trans ((congrArg (SiteCompiler.A _ _) (congrArg Subtype.val h)).trans (edge_spec f).2.2.1.symm),by
  intro sw
  obtain ⟨p,h,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp sw.property)
  exact ⟨⟨p,List.mem_toFinset.mpr h⟩,Subtype.ext eq⟩⟩

omit [DecidableEq A] in
private theorem position_head (m : Links.Masks (rs.get i)) (e : Swap m.val) (b : Bool) :
    Load.position (rs.get i) m (headOf rs i m e) b = (endpoint e b).val := by
  cases b
  · rfl
  · exact (edge_spec e).2.2.1.symm

def groupAmplitude (g : Group rs i) (input output : SignPorts (rs.get i).axes.length → Bool) (w : GroupWords cut ls rs i g) : ℂ :=
  run (Load.localProgram cut ls rs ⟨i,g⟩)
    (basis (Sum.elim (fun b => input (signEndpoint rs i g.1 g.2 b)) (fun _ => false)))
    (Sum.elim (fun b => output (signEndpoint rs i g.1 g.2 b)) (fun p => w p.1 (.inl p.2)))

private theorem boolColumn (a b : Bool) : (basis (Load.bits a b)) =
    fun w => delta a (w false) * delta b (w true) := by
  classical
  funext w
  have eq : w = Load.bits a b ↔ w false = a ∧ w true = b := by
    constructor
    · rintro rfl; exact ⟨rfl,rfl⟩
    · rintro ⟨h,k⟩; funext j; cases j <;> assumption
  by_cases h : w false = a <;> by_cases k : w true = b <;> simp [delta,basis,eq,h,k]

theorem groupSum (m : Links.Masks (rs.get i)) (e : Swap m.val)
    (v : Wire → Bool) (input output : SignPorts (rs.get i).axes.length → Bool) :
    let g : Group rs i := ⟨m,headOf rs i m e⟩
    (∑ w : GroupWords cut ls rs i g, groupAmplitude cut ls rs i g input output w *
      ∏ t, RoutePath.linkWord (w t) * routeRow cut ls rs i ⟨g.1,g.2,t⟩ v (w t)) =
      nativePair cut ls rs i m e v
        (fun a b => delta (input (.inr (bitsMask rs i m,endpoint e false))) a *
          delta (input (.inr (bitsMask rs i m,endpoint e true))) b)
        (output (.inr (bitsMask rs i m,endpoint e false))) (output (.inr (bitsMask rs i m,endpoint e true))) := by
  intro g
  have atEnd (b : Bool) : signEndpoint rs i m (headOf rs i m e) b = .inr (bitsMask rs i m,endpoint e b) :=
    congrArg Sum.inr (congrArg (fun p => (bitsMask rs i m,p)) (Fin.ext (position_head rs i m e b)))
  have reads (x : SignPorts (rs.get i).axes.length → Bool) : (fun b => x (signEndpoint rs i m (headOf rs i m e) b)) =
      Load.bits (x (.inr (bitsMask rs i m,endpoint e false))) (x (.inr (bitsMask rs i m,endpoint e true))) := by
    funext b; cases b <;> exact congrArg x (atEnd _)
  apply Finset.sum_congr rfl; intro w _
  apply congrArg (· * _)
  simp only [groupAmplitude,g,reads,tensor_basis,boolColumn]
  rfl

end
end DepthReduction.Pairing.Preparation.SiteReadout.Right

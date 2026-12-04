module

public import DepthReduction.JunctionSize

/-! # Counting every monomial emitted by one concrete block -/

@[expose] public section

namespace DepthReduction.Pairing
open Bank Junction SiteCompiler

private def axesMap (ss : List (OldSite α)) (f : (s : OldSite α) → Fin s.axes.length → β) :=
  ss.flatMap fun s => (List.finRange s.axes.length).map (f s)

private theorem axes_bound (ss : List (OldSite α)) (f : (s : OldSite α) → Fin s.axes.length → β)
    (cost : β → Poly Wire) (d b : ℕ) (arity : ∀ s ∈ ss, s.axes.length ≤ d)
    (h : ∀ s ∈ ss, ∀ i, (cost (f s i)).length ≤ b) :
    (sum ((axesMap ss f).map cost)).length ≤ ss.length*(d*b) := by
  apply (sum_map_bound _ cost b ?_).trans
  · rw [← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    apply flatten_bound
    intro s hs
    simpa using arity s hs
  · intro t ht
    obtain ⟨s,hs,hi⟩ := List.mem_flatMap.mp ht
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hi
    exact h s hs i

def blockConstant (d : ℕ) := d*(2*rowConstant d + leftBudget d + frameConstant d)

variable [DecidableEq α] {inner outer : α → Bool} {ls rs : List (OldSite α)}
  {prev : Frames α} {d a : ℕ}

/-- The emitted frames retain exactly the right sites, in their original order. -/
theorem outgoing_sites :
    ((makeBlock outer inner ls rs prev).outgoing.map Sigma.fst) = rs := by
  simp [makeBlock,assembleBlock,List.map_map,Function.comp_def]

theorem outgoing_fit (I : Interface inner ls rs d a) :
    FramesFit (makeBlock outer inner ls rs prev).outgoing d a := by
  intro z hz i
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
  exact I.frame_size r hr i

/-- Includes every junction row and each final frame write, with multiplicity. -/
theorem assembled_sites (I : Interface inner ls rs d a)
    (P : Interface outer (prev.map Sigma.fst) ls d a) (fit : FramesFit prev d a)
    (sw : List Switch) (taps : ∀ test, (selected sw test).length ≤ (selected (blockSwitches inner ls rs) test).length)
    (f : (s : OldSite α) → Fin s.axes.length → FrameTerm Wire)
    (hf : ∀ s ∈ rs, ∀ i, ((f s i).expand).length ≤ frameConstant d*(a+1)^2) :
    let b := assembleBlock outer inner ls rs prev sw f
    (Junction.compile b.rows).length + (writes b.outputs).length ≤
      (ls.length+rs.length)*(blockConstant d*(a+1)^5) := by
  let L (s : OldSite α) (i : Fin s.axes.length) :=
    leftRow s (destinations inner s rs) sw i (incoming outer prev s.axes[i])
  let R (s : OldSite α) (i : Fin s.axes.length) := rightRow s sw i
  let N (s : OldSite α) (i : Fin s.axes.length) := nativeRow s sw i
  let LW (s : OldSite α) (i : Fin s.axes.length) := ((left s none).frame i,Wire.terminal s.id i)
  let RW (s : OldSite α) (i : Fin s.axes.length) := (f s i,Wire.terminal s.id i)
  let W (e : FrameTerm Wire × Wire) := mul e.1.expand (lit e.2)
  have rows : (assembleBlock outer inner ls rs prev sw f).rows = axesMap ls L ++ axesMap rs R ++ axesMap ls N := rfl
  have outs : (assembleBlock outer inner ls rs prev sw f).outputs = axesMap ls LW ++ axesMap rs RW := by
    simp [assembleBlock,axesMap,LW,RW,List.flatMap_map]
  let B := rowConstant d*(a+1)^5
  have hl := axes_bound ls L Row.compile d B I.leftArity (fun s hs i => I.left_row_of_taps P fit s hs i sw taps)
  have hr := axes_bound rs R Row.compile d B I.rightArity (fun s hs i => I.right_row_of_taps s hs i sw taps)
  have hn := axes_bound ls N Row.compile d B I.leftArity (fun s hs i => I.native_row_of_taps s hs i sw taps)
  have hwl := axes_bound ls LW W d (leftBudget d) I.leftArity (by
    intro s hs i
    simp only [W,LW,length_mul,lit,List.length_cons,List.length_nil,Nat.zero_add,Nat.mul_one]
    apply (left_frame_size (left s none) i).trans
    have hs' := I.leftArity s hs
    unfold leftBudget; gcongr)
  have hwr := axes_bound rs RW W d (frameConstant d*(a+1)^2) I.rightArity (by
    intro s hs i
    simpa only [W,RW,length_mul,lit,List.length_cons,List.length_nil,Nat.zero_add,Nat.mul_one] using hf s hs i)
  dsimp only
  rw [rows,outs]
  change (sum (((axesMap ls L ++ axesMap rs R) ++ axesMap ls N).map Row.compile)).length +
    (sum ((axesMap ls LW ++ axesMap rs RW).map W)).length ≤ _
  simp only [List.map_append,sum,List.flatten_append,List.length_append] at hl hr hn hwl hwr ⊢
  apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hl hr) hn) (Nat.add_le_add hwl hwr)).trans
  have p : 0 < (a+1)^5 := by positivity
  have q : (a+1)^2 ≤ (a+1)^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have lw : ls.length*(d*leftBudget d) ≤ ls.length*(d*leftBudget d)*(a+1)^5 :=
    Nat.le_mul_of_pos_right _ p
  have rw' := Nat.mul_le_mul_left (rs.length*(d*frameConstant d)) q
  dsimp only [B,blockConstant]
  nlinarith only [lw,rw',Nat.zero_le (rs.length*d*rowConstant d*(a+1)^5),
    Nat.zero_le (rs.length*d*leftBudget d*(a+1)^5),Nat.zero_le (ls.length*d*frameConstant d*(a+1)^5)]

theorem block_sites (I : Interface inner ls rs d a)
    (P : Interface outer (prev.map Sigma.fst) ls d a) (fit : FramesFit prev d a) :
    let b := makeBlock outer inner ls rs prev
    (Junction.compile b.rows).length + (writes b.outputs).length ≤
      (ls.length+rs.length)*(blockConstant d*(a+1)^5) :=
  assembled_sites I P fit _ (fun _ => le_rfl) _ I.frame_size

end DepthReduction.Pairing

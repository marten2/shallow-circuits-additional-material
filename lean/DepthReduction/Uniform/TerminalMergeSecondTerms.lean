module

public import DepthReduction.Uniform.TerminalMergeBanksRetire

/-! # Occurrence expansion of the full second-stage frame

The lists retain every factor occurrence. Inner terms use the
receiver of the factor's literals; outer coordinates use the
destination of the second-stage frame. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeBanks

open Bank Manuscript Merge Pair PairData SwitchedReadout

noncomputable section

private theorem mul_congr_perm {α : Type} {p p' q q' : Poly α}
    (hp : p.Perm p') (hq : q.Perm q') : (mul p q).Perm (mul p' q') := by
  unfold mul
  exact hp.flatMap (fun a _ => hq.map (a ++ ·))

/-- The inner singlet has an indexed base edge and one switched edge per
selected factor literal. Record and label slots keep their actual wires. -/
def innerTerms (P : PairData) (x : P.InnerIdx)
    (S : CatalystSplitting.Subsets (P.tOf x+2)) : Poly (PairWire P) :=
  let z := P.kinCoord x S
  ((bEdges (Kernels.inner_hk _) S).map fun e => [z e.1,z e.2]) ++
    (((P.litPos x S).map fun p => ((P.litOf x).slots p).wire).flatMap fun w =>
      (switchCoords (Kernels.inner_hk _) S).map fun e => [w,z e.1,z e.2])

theorem innerTerms_perm (P : PairData) (x : P.InnerIdx)
    (S : CatalystSplitting.Subsets (P.tOf x+2)) :
    (innerTerms P x S).Perm (P.mIn x S) := by
  rw [innerTerms,PairData.mIn]
  apply List.Perm.append
  · simpa only [q0R,edgePoly,quadPoly,List.map_map,Function.comp_def,Prod.map_fst,
      Prod.map_snd] using (bEdges_perm (Kernels.inner_hk _) S).map
        (fun e => [P.kinCoord x S e.1,P.kinCoord x S e.2])
  · simp only [dqR,dqEdges_catReg,mul,parityPoly,List.flatMap_map]
    apply (List.Perm.refl ((P.litPos x S).map fun p => ((P.litOf x).slots p).wire)).flatMap
    intro w _
    simpa only [edgePoly,quadPoly,List.map_map,Function.comp_def,Prod.map_fst,Prod.map_snd,
      List.cons_append,List.nil_append] using (switchCoords_perm (Kernels.inner_hk _) S).map
      (fun e => [w,P.kinCoord x S e.1,P.kinCoord x S e.2])

def innerShiftTerms (c : ActiveChain) (J : Fin (nPairs c))
    (x : (pairData c J).InnerIdx) (p : Fin ((pairData c J).tOf x + 2)) :
    Poly (Merge.Sym c) :=
  ((Finset.univ : Finset (CatalystSplitting.Subsets ((pairData c J).tOf x + 2))).filter
    fun S => p ∈ S.val).toList.flatMap fun S =>
      rename (recvOr c J (inRecv c J x)) (innerTerms (pairData c J) x S)

theorem innerShiftTerms_perm (c : ActiveChain) (J : Fin (nPairs c))
    (x : (pairData c J).InnerIdx) (p : Fin ((pairData c J).tOf x + 2)) :
    (innerShiftTerms c J x p).Perm (posShiftR c J x p) := by
  let subs := ((Finset.univ : Finset (CatalystSplitting.Subsets ((pairData c J).tOf x + 2))).filter
    fun S => p ∈ S.val).toList
  let f := recvOr c J (inRecv c J x)
  have right : posShiftR c J x p = subs.flatMap (mInR c J x) := by
    simp only [posShiftR,sum,← List.flatMap_def,subs]
    congr 1
    apply congrArg Finset.toList
    ext w
    simp
  rw [right,innerShiftTerms]
  exact List.Perm.flatMap (l₁ := subs) (l₂ := subs)
    (f := fun S => rename f (innerTerms (pairData c J) x S)) (g := mInR c J x)
    (List.Perm.refl subs) (fun S _ => (innerTerms_perm (pairData c J) x S).map (List.map f))

def innerDeltaTerms (z : Bool) (c : ActiveChain) (J : Fin (nPairs c))
    (x : (pairData c J).TauIdx) : Poly (Merge.Sym c) :=
  (Finset.univ : Finset (Fin ((pairData c J).hPrime x.1 x.2.1).length)).toList.flatMap fun r =>
    innerShiftTerms c J ⟨x.1,x.2.1,x.2.2,r⟩ (if z then 1 else 0)

theorem innerDeltaTerms_perm (z : Bool) (c : ActiveChain) (J : Fin (nPairs c))
    (x : (pairData c J).TauIdx) :
    (innerDeltaTerms z c J x).Perm (if z then δbR c J x else δaR c J x) := by
  cases z <;> simp only [innerDeltaTerms,δaR,δbR,ite_true,Bool.false_eq_true,ite_false,
    sum,← List.flatMap_def] <;>
    exact (List.Perm.refl _).flatMap (fun _ _ => innerShiftTerms_perm _ _ _ _)

def outerShiftTerms (z : Bool) (c : ActiveChain) (J : Fin (nPairs c))
    (i : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 i))
    (j : ZMod (2 ^ (pairData c J).k2 i)) : Poly (Merge.Sym c) :=
  ((Finset.univ : Finset ((pairData c J).Tau i S)).filter
    fun τ => τ.val = j ∨ CatalystSplitting.A_S S.val τ.val = j).toList.flatMap
    fun τ => innerDeltaTerms z c J ⟨i,S,τ⟩

theorem outerShiftTerms_perm (z : Bool) (c : ActiveChain) (J : Fin (nPairs c))
    (i : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 i))
    (j : ZMod (2 ^ (pairData c J).k2 i)) :
    (outerShiftTerms z c J i S j).Perm (if z then zshR c J i S j else xshR c J i S j) := by
  cases z <;> simp only [outerShiftTerms,zshR,xshR,ite_true,Bool.false_eq_true,ite_false,
    sum,← List.flatMap_def] <;>
    exact (List.Perm.refl _).flatMap (fun τ _ => innerDeltaTerms_perm _ c J ⟨i,S,τ⟩)

private theorem evenCoords_perm {k : ℕ} (hk : 1 ≤ k) :
    (evenCoords (2^k)).Perm (PairData.evens hk) := by
  apply (List.perm_ext_iff_of_nodup evenCoords_nodup (Finset.nodup_toList _)).2
  intro u
  simp only [evenCoords_mem hk,Finset.mem_toList,Finset.mem_filter,
    Finset.mem_univ,true_and]

/-- The per-piece product includes the base term, the mixed outer/inner
terms and the products of two inner shift terms. No occurrence is
deduplicated. -/
def secondPieceTerms (c : ActiveChain) (J : Fin (nPairs c)) (d : Receiver c)
    (i : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 i)) :
    Poly (Merge.Sym c) :=
  let P := pairData c J
  (evenCoords (2^P.k2 i)).flatMap fun u =>
    let v := (P.catK2 i S).B u
    let wire := fun w => lit (recvOr c J d (P.k2coord i S w))
    mul (wire u ++ outerShiftTerms true c J i S u ++ outerShiftTerms true c J i S v)
      (wire v ++ outerShiftTerms false c J i S v ++ outerShiftTerms false c J i S u)

theorem secondPieceTerms_perm (c : ActiveChain) (J : Fin (nPairs c)) (d : Receiver c)
    (i : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 i)) :
    (secondPieceTerms c J d i S).Perm (m2R c J d i S) := by
  simp only [secondPieceTerms,m2R,sum,← List.flatMap_def]
  refine (evenCoords_perm ((pairData c J).k2_pos i)).flatMap (fun u _ => ?_)
  apply mul_congr_perm <;>
    apply List.Perm.append <;>
    first
    | apply List.Perm.append
      · exact List.Perm.refl _
      · exact outerShiftTerms_perm _ c J i S _
    | exact outerShiftTerms_perm _ c J i S _

end

end DepthReduction.Uniform.TerminalMergeBanks

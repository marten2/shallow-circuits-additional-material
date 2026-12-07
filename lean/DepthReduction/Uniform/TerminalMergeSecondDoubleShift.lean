module

public import DepthReduction.Uniform.TerminalMergeSecondInnerBase
public import DepthReduction.Uniform.TerminalMergeBanksNames

/-! # Emit a selected double-shift retirement product -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeBanks

open Bank Manuscript Merge Pair PairData TerminalSeedSerialize TerminalMergeReceiver
  TerminalNameFlatten ShorProductExtensionPacking

/-- There are three slots for each selected inner term and one slot for
the retirement target. The arity on the tape remains the actual sum. -/
def doubleShiftRead (left right : BoundedTermQuery 3) (target : Query) : BoundedTermQuery 7 :=
  (left.product right).product (BoundedTermQuery.single target)

theorem doubleShiftTerm_mem_retWriter (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) (a : ActiveY c J)
    (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (p : Fin ((pairData c J).k2 m)) (u : ZMod (2^((pairData c J).k2 m)))
    (left right : List (Sym c)) (active : retActive c J r a = true)
    (second : r = .w1Z ∨ r = .w2X) (selected : p ∈ S.val) (target : (pairData c J).wire2 m p = a)
    (even : Popout.oddBit ((pairData c J).k2_pos m) u = false)
    (hLeft : left ∈ outerShiftTerms true c J m S u)
    (hRight : right ∈ outerShiftTerms false c J m S u) :
    (left ++ right) ++ [.ret ⟨J,⟨(r,a),active⟩⟩] ∈ retWriter c J := by
  let P := pairData c J
  let d : Receiver c := .ret r J a.val
  have zmem : left ∈ zshR c J m S u := (outerShiftTerms_perm true c J m S u).mem_iff.mp hLeft
  have xmem : right ∈ xshR c J m S u := (outerShiftTerms_perm false c J m S u).mem_iff.mp hRight
  have product : left ++ right ∈ m2R c J d m S := by
    rw [m2R,sum]
    apply List.mem_flatten.mpr
    have mem : u ∈ PairData.evens (P.k2_pos m) := by
      simpa only [PairData.evens,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and] using even
    refine ⟨_,List.mem_map.mpr ⟨u,mem,rfl⟩,?_⟩
    apply List.mem_flatMap.mpr
    exact ⟨left,List.mem_append_left _ (List.mem_append_right _ zmem),
      List.mem_map.mpr ⟨right,List.mem_append_right _ xmem,rfl⟩⟩
  have frameMem : left ++ right ∈ m2AtR c J (fun _ => d) a := by
    rw [m2AtR,sum]
    apply List.mem_flatten.mpr
    refine ⟨m2R c J d m S,List.mem_map.mpr ⟨⟨m,S,p⟩,?_,rfl⟩,product⟩
    simp only [Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨selected,target⟩
  let x : {x : Ret × ActiveY c J // retActive c J x.1 x.2 = true} := ⟨(r,a),active⟩
  have frame : retFrame c J x = m2AtR c J (fun _ => d) a := by
    rcases second with h|h <;> subst r <;> rfl
  rw [retWriter,sum]
  apply List.mem_flatten.mpr
  refine ⟨_,List.mem_map.mpr ⟨x,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩,?_⟩
  rw [frame]
  apply List.mem_flatMap.mpr
  exact ⟨left ++ right,frameMem,List.mem_map.mpr ⟨[.ret ⟨J,x⟩],by simp [lit],rfl⟩⟩

/-- Exact bytes and occurrence membership for the selected double-shift
candidate. Each arm supplies its own query and correctness witness on
the same input and request. -/
theorem doubleShiftRead_output (degree : ℕ) (c : ActiveChain) (old : c.Register → ℕ)
    (J : Fin (nPairs c)) (r : Ret) (a : ActiveY c J)
    (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (p : Fin ((pairData c J).k2 m)) (u : ZMod (2^((pairData c J).k2 m)))
    (left right : List (Sym c)) (lq rq : BoundedTermQuery 3) (targetName : Query)
    (t : Input) (idx : ℕ) (room : idx < (t.length+2)^degree) (active : retActive c J r a = true)
    (second : r = .w1Z ∨ r = .w2X) (selected : p ∈ S.val) (target : (pairData c J).wire2 m p = a)
    (even : Popout.oddBit ((pairData c J).k2_pos m) u = false)
    (hLeft : left ∈ outerShiftTerms true c J m S u)
    (hRight : right ∈ outerShiftTerms false c J m S u)
    (fieldsLeft : lq.Matches t idx (factorSymbolicName old) (some left))
    (fieldsRight : rq.Matches t idx (factorSymbolicName old) (some right))
    (targetField : targetName.eval t idx = factorSymbolicName old (.ret ⟨J,⟨(r,a),active⟩⟩)) :
    let term := (left ++ right) ++ [.ret ⟨J,⟨(r,a),active⟩⟩]
    indexedOutput degree ((doubleShiftRead lq rq targetName).serialize degree) t idx =
      Input.ofList (putTerm (term.map (factorSymbolicName old))) ∧ term ∈ retWriter c J := by
  have leftRight := BoundedTermQuery.product_matches t idx (factorSymbolicName old) lq rq
    (some left) (some right) fieldsLeft fieldsRight
  have singleton := BoundedTermQuery.single_matches t idx (factorSymbolicName old) targetName _ targetField
  have fields := BoundedTermQuery.product_matches t idx (factorSymbolicName old) (lq.product rq)
    (BoundedTermQuery.single targetName) (some (left++right)) (some [.ret ⟨J,⟨(r,a),active⟩⟩])
    leftRight singleton
  exact ⟨BoundedTermQuery.serialize_output _ _ _ _ room _ _ fields,
    doubleShiftTerm_mem_retWriter c J r a m S p u left right active second selected target even hLeft hRight⟩

end DepthReduction.Uniform.TerminalMergeBanks

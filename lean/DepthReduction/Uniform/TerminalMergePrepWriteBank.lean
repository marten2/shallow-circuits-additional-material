module

public import DepthReduction.Uniform.TerminalMergePhiPair
public import DepthReduction.Uniform.TerminalMergeCombinedEdgePiece
public import DepthReduction.Uniform.TerminalMergePortPrepPre

/-! # Source-emitted cubic terms of the pair preparation write -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream Relation

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Name the local write's logical wires on the factor chart. Its targets
are preparation heads, even when the child pass later reads a copy parity. -/
def prepWriteName (c : ActiveChain) (J : Fin (nPairs c)) (old : c.Register → ℕ)
    (w : (pairData c J).KinW ⊕ (pairData c J).RecT) : ℕ :=
  factorPositionCode old (headPos ⟨J,(pairData c J).uFEa w⟩)

theorem prepWriteName_injective (c : ActiveChain) (J : Fin (nPairs c)) (old : c.Register → ℕ)
    (inj : Function.Injective old) : Function.Injective (prepWriteName c J old) := by
  intro a b eq
  have same := (factorPositionCode_injective old inj) eq
  have hs : (⟨J,(pairData c J).uFEa a⟩ : PairRes c) = ⟨J,(pairData c J).uFEa b⟩ :=
    Sum.inl.inj (Sum.inr.inj same)
  exact (pairData c J).uFEa.injective (eq_of_heq (Sigma.mk.inj_iff.mp hs).2)

theorem prepWriteName_control (c : ActiveChain) (J : Fin (nPairs c))
    (old : c.Register → ℕ) (q : (pairData c J).KinW) :
    factorSymbolicName old (ownSym c J ((pairData c J).kinW q)) = prepWriteName c J old (.inl q) := by
  rcases q with ⟨⟨i,S,τ,f⟩,s,v⟩
  rfl

/-- One complete supplied-source row of the cubic polynomial for the
coherent write. The target query reads the pair-resource name. -/
@[no_expose] def prepWriteRowEmitter (degree bound : ℕ) (pair target : Query) : Transducer :=
  indexedBankProduct degree (phiPairEmitter degree bound pair target)
    (labelSingletonBank degree (pairQuery (smallQuery 1) target))

set_option maxHeartbeats 550000 in
theorem prepWriteRowEmitter_output (degree bound : ℕ) (pair target : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (b : (pairData c J).RecT)
    (t : Input) (r : ℕ) (raw : t = mergeTape cuts (encodedBanks c name)) (room : r < (t.length+2)^degree)
    (left : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (right : ∀ a : (pairData c J).T2, (pairData c J).k2 a ≤ bound)
    (jVal : pair.eval t r = J.val)
    (bVal : target.eval t r = factorPairName (fun a : c.Register => name a.val)
      ⟨J,(pairData c J).uFEa (.inr b)⟩) :
    let P := pairData c J
    let old := fun a : c.Register => name a.val
    ∃ cubic : Poly (P.KinW ⊕ P.RecT), cubic.Perm (CoherentWrite.row (P.uFRows b) b) ∧
      indexedOutput degree (prepWriteRowEmitter degree bound pair target) t r =
        Input.ofList (putBank (cubic.map (List.map (prepWriteName c J old)))) := by
  let P := pairData c J
  let old : c.Register → ℕ := fun a => name a.val
  let src : P.KinW → Sym c := ownSym c J ∘ P.kinW
  let addTarget := fun xs : List P.KinW => xs.map (Sum.inl (β := P.RecT)) ++ [.inr b]
  let head := prepWriteName c J old (.inr b)
  have rawTarget : (P.uFEa (.inr b)).val = P.recTWire b := by cases b <;> rfl
  obtain ⟨rows,perm,emit⟩ := phiPairEmitter_phi degree bound pair target c name inj cuts table hd hro J
    (P.uFEa (.inr b)) t r raw room left right jVal bVal
  have exactRow : rename (ownSym c J) (P.Φ (P.uFEa (.inr b)).val) = (P.uFRows b).map (List.map src) := by
    rw [rawTarget,← P.rename_ΦIn]
    simp only [uFRows,rename, List.map_map,Function.comp_def,src]
  rw [exactRow] at perm
  obtain ⟨read,readEq,readPerm⟩ : ∃ q : Poly P.KinW, rows = q.map (List.map src) ∧ q.Perm (P.uFRows b) := by
    change Relation.Comp (fun xs ys => xs = List.map (List.map src) ys) List.Perm rows (P.uFRows b)
    rw [List.eq_map_comp_perm]
    exact perm
  have targetCode : (pairQuery (smallQuery 1) target).eval t r = head := by
    rw [pairQuery_eval,smallQuery_eval,bVal]
    rfl
  have endOut : indexedOutput degree (labelSingletonBank degree (pairQuery (smallQuery 1) target)) t r =
      Input.ofList (putBank [[head]]) := by
    rw [labelSingletonBank_output _ _ _ _ room,targetCode]
  refine ⟨read.map addTarget,readPerm.map addTarget,?_⟩
  rw [prepWriteRowEmitter,indexedBankProduct_output _ _ _ _ _ room _ _ emit endOut,readEq]
  apply congrArg (Input.ofList ∘ putBank)
  simp only [Bank.mul,List.flatMap_map,List.map_map,List.map_append,Function.comp_def,
    List.map_cons,List.map_nil,head,addTarget]
  rw [← List.map_eq_flatMap]
  apply List.map_congr_left
  intro xs _
  congr 1

end

end DepthReduction.Uniform.TerminalMergeReceiver

module

public import DepthReduction.Uniform.TerminalMergePhiPair
public import DepthReduction.Uniform.TerminalMergeCombinedEdgePiece

/-! # Source emission of the substituted κ₁ kernel -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeBanks TerminalMergeReceiver TerminalMergeRecords
  TerminalSeedSerialize TerminalNameFlatten TerminalSerializedChain TerminalOrdinaryElimination
  ShorProductCoefficientStream ShorProductExtensionPacking ShorWideStream

noncomputable section

open scoped Classical

def kernelResourceQuery (pair mono mask point : Query) : Query :=
  pairQuery pair (pairQuery (smallQuery 5) (pairQuery mono (pairQuery mask point)))

def kernelResource (c : ActiveChain) (J : Fin (nPairs c)) (m : (pairData c J).T1)
    (S : CatalystSplitting.Subsets ((pairData c J).k1 m)) (u : ZMod (2^((pairData c J).k1 m))) :
    (pairData c J).Res := ⟨(pairData c J).k1coord m S u,rfl⟩

theorem kernelResourceQuery_eval (c : ActiveChain) (old : c.Register → ℕ) (J : Fin (nPairs c))
    (m : (pairData c J).T1) (S : CatalystSplitting.Subsets ((pairData c J).k1 m))
    (u : ZMod (2^((pairData c J).k1 m))) (pair mono mask point : Query) (t : Input) (r : ℕ)
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = m.val.val)
    (sVal : mask.eval t r = subsetName S) (uVal : point.eval t r = u.val) :
    (kernelResourceQuery pair mono mask point).eval t r = factorPairName old ⟨J,kernelResource c J m S u⟩ := by
  simp only [kernelResourceQuery,pairQuery_eval,smallQuery_eval,jVal,mVal,sVal,uVal]
  rfl

def kernelWireEmitter (degree bound : ℕ) (pair mono mask point : Query) : Transducer :=
  let key := kernelResourceQuery pair mono mask point
  indexedTermAppend degree (labelSingletonBank degree (pairQuery (smallQuery 2) key))
    (phiPairEmitter degree bound pair key)

def kernelWireRows (c : ActiveChain) (J : Fin (nPairs c)) (m : (pairData c J).T1)
    (S : CatalystSplitting.Subsets ((pairData c J).k1 m)) (u : ZMod (2^((pairData c J).k1 m))) :
    Poly (Sym c) :=
  let P := pairData c J
  rename (ownSym c J) (lit (P.k1coord m S u) ++ P.Φ (P.k1coord m S u))

theorem kernelWireEmitter_output (degree bound : ℕ) (pair mono mask point : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T1) (S : CatalystSplitting.Subsets ((pairData c J).k1 m))
    (u : ZMod (2^((pairData c J).k1 m))) (t : Input) (r : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (room : r < (t.length+2)^degree)
    (left : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (right : ∀ a : (pairData c J).T2, (pairData c J).k2 a ≤ bound)
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = m.val.val)
    (sVal : mask.eval t r = subsetName S) (uVal : point.eval t r = u.val) :
    ∃ rows : Poly (Sym c), rows.Perm (kernelWireRows c J m S u) ∧
      indexedOutput degree (kernelWireEmitter degree bound pair mono mask point) t r =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a => name a.val))))) := by
  let key := kernelResourceQuery pair mono mask point
  let w := kernelResource c J m S u
  let sym := ownSym c J w.val
  let names := factorSymbolicName (fun a : c.Register => name a.val)
  have wVal := kernelResourceQuery_eval c (fun a => name a.val) J m S u pair mono mask point t r jVal mVal sVal uVal
  obtain ⟨ys,perm,out⟩ := phiPairEmitter_phi degree bound pair key c name inj cuts table hd hro J w t r
    raw room left right jVal wVal
  have atom : (pairQuery (smallQuery 2) key).eval t r = names sym := by
    rw [pairQuery_eval,smallQuery_eval,show key.eval t r = _ from wVal]
    rfl
  have emit := labelSingletonBank_output degree (pairQuery (smallQuery 2) key) t r room
  rw [atom] at emit
  refine ⟨[sym]::ys,?_ ,?_⟩
  · exact perm.cons [sym]
  · exact indexedBankAppend_output degree _ _ t r room _ _ emit out

theorem rename_kernel_mul {α β : Type} (f : α → β) (x y : Poly α) :
    rename f (Bank.mul x y) = Bank.mul (rename f x) (rename f y) := by
  simp only [rename,Bank.mul,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,List.map_append]

theorem kernelProduct_perm {α : Type} {x x' y y' : Poly α}
    (hx : x.Perm x') (hy : y.Perm y') : (Bank.mul x y).Perm (Bank.mul x' y') := by
  exact hx.flatMap (fun xs _ => hy.map (xs++·))

def kernelEdgeRows (c : ActiveChain) (J : Fin (nPairs c)) (m : (pairData c J).T1)
    (S : CatalystSplitting.Subsets ((pairData c J).k1 m))
    (e : ZMod (2^((pairData c J).k1 m)) × ZMod (2^((pairData c J).k1 m))) :
    Poly (Sym c) :=
  Bank.mul (kernelWireRows c J m S e.1) (kernelWireRows c J m S e.2)

theorem kernelEdgeRows_eq (c : ActiveChain) (J : Fin (nPairs c)) (m : (pairData c J).T1)
    (S : CatalystSplitting.Subsets ((pairData c J).k1 m)) :
    ((Popout.switchEdges ((pairData c J).k1_pos m) S).toList.flatMap (kernelEdgeRows c J m S)) =
      rename (ownSym c J) ((pairData c J).G m S) := by
  let P := pairData c J
  let sub := fun j => lit (P.k1coord m S j) ++ P.Φ (P.k1coord m S j)
  have one (p : Poly (PairWire P)) : Bank.mul p [[]] = p := by simp [Bank.mul]
  change _ = rename (ownSym c J) (subst sub (edgePoly (dqEdges (P.catK1 m S)) id))
  simp only [subst,edgePoly,quadPoly,Bank.sum,List.flatten_eq_flatMap,rename,List.map_flatMap,
    List.flatMap_map,List.map_map,Function.comp_def,Prod.map_fst,Prod.map_snd,id_eq,List.map_cons,
    List.map_nil,prodPoly,one]
  change ((Popout.switchEdges (P.k1_pos m) S).toList.flatMap (kernelEdgeRows c J m S)) =
    ((Popout.switchEdges (P.k1_pos m) S).toList.flatMap
      (fun e => rename (ownSym c J) (Bank.mul (sub e.1) (sub e.2))))
  exact List.flatMap_congr (fun e _ => (rename_kernel_mul (ownSym c J) (sub e.1) (sub e.2)).symm)

end

end DepthReduction.Uniform.TerminalMergeSchedule

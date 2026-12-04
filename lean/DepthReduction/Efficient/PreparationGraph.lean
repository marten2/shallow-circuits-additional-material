module

public import DepthReduction.PreparationGraph
public import DepthReduction.Efficient.Pairing

/-! # Fixed edges of the six-qubit resource

An absent selector is the constant one. All fixed edges are prepared in
parallel, while the emitted switch rows account for each present selector.
-/

@[expose] public section

namespace DepthReduction.Efficient
open Circuit PreparationGraph Pairing Junction

def switchedBit (ss : List Switch) (v : Wire → Bool) :=
  parity (ss.map fun s => v s.control && bit s.difference v)

theorem partition_edges (es : List (Option Wire × (Wire × Wire))) (v : Wire → Bool) :
    xor (bit (fixedEdges es) v) (switchedBit (switchedEdges es) v) =
      parity (es.map fun (c,u,w) => ((c.map v).getD true) && v u && v w) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨_|c,u,w⟩
    · change xor (xor _ (bit (fixedEdges es) v)) (switchedBit (switchedEdges es) v) = xor _ _
      rw [Bool.xor_assoc,ih]
      rfl
    · change xor (bit (fixedEdges es) v) (xor (v c && xor (v u && v w) false) (switchedBit (switchedEdges es) v)) = xor _ _
      rw [Bool.xor_left_comm,ih]
      simp [Bool.and_assoc,parity]

def defaultEdges [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α)) : Edges Wire :=
  (ls.flatMap fun s => bellEdges s.axes.length (left s none).bell) ++
    (rs.flatMap fun s =>
      let r := right cut ls s
      bellEdges s.axes.length r.bell ++ fixedEdges (probeEdges s r))

theorem default_native [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α)) :
    let es := defaultEdges cut ls rs
    Clean (PreparationGraph.compile es) (fun ψ v => Slots.phase (exponent es v)*ψ v) ∧
      depth (PreparationGraph.compile es) = 5 ∧ Fintype.card (Register es ⊕ Fin es.length) ≤ 3*es.length :=
  native _

end DepthReduction.Efficient

module

public import DepthReduction.Uniform.CircuitUniform
public import DepthReduction.Uniform.SerializedParallel

/-! # Composing independent circuit streams -/

@[expose] public section

namespace DepthReduction.Uniform.SerializedScan

open Circuit CircuitCode

/-- The two embedded generators share a read-only input. The serial
compiler sees their outputs as a virtual paired tape. -/
theorem serial_from_generators (left right : Transducer) (input : List Bool)
    (p q : CircuitCode) (wl : p.width = q.width)
    (pl : left.compute input = p.bits) (qr : right.compute input = q.bits) :
    (serialTransducer.comp (left.append right)).compute input =
      (⟨p.width,p.clocks ++ q.clocks⟩ : CircuitCode).bits := by
  rw [Transducer.comp_compute,Transducer.append_compute,pl,qr,serialTransducer_compute p q wl]

/-- Compose exact pair generation and parallel placement without
retaining either generated output tape. -/
theorem parallel_from_generators (left right : Transducer) (input : List Bool)
    (p q : CircuitCode) (pl : left.compute input = p.bits) (qr : right.compute input = q.bits) :
    (parallelTransducer.comp (left.append right)).compute input = (parallelCode p q).bits := by
  rw [Transducer.comp_compute,Transducer.append_compute,pl,qr,parallelTransducer_compute]

theorem serial_uniform_of_streams {width : ℕ → ℕ}
    (p q : (n : ℕ) → Program (Fin (width n))) (left right : Transducer)
    (pl : ∀ n, left.compute (List.replicate n true) = (encode (p n)).bits)
    (qr : ∀ n, right.compute (List.replicate n true) = (encode (q n)).bits) :
    LogspaceUniform width (fun n => p n ++ q n) := by
  refine ⟨serialTransducer.comp (left.append right),fun n => ?_⟩
  rw [Transducer.comp_compute,Transducer.append_compute,pl n,qr n]
  exact (serialTransducer_encode (p n) (q n)).2

/-- The generated numbering uses the arithmetic sum of the source
widths and the exact physical parallel placement. -/
theorem parallel_uniform_of_streams {leftWidth rightWidth : ℕ → ℕ}
    (p : (n : ℕ) → Program (Fin (leftWidth n))) (q : (n : ℕ) → Program (Fin (rightWidth n)))
    (left right : Transducer)
    (pl : ∀ n, left.compute (List.replicate n true) = (encode (p n)).bits)
    (qr : ∀ n, right.compute (List.replicate n true) = (encode (q n)).bits) :
    LogspaceUniform (fun n => leftWidth n + rightWidth n) (fun n =>
      (Circuit.parallel (p n) (q n)).map (Layer.rename finSumFinEquiv.toEmbedding)) := by
  refine ⟨parallelTransducer.comp (left.append right),fun n => ?_⟩
  rw [Transducer.comp_compute,Transducer.append_compute,pl n,qr n,parallelTransducer_encode]

end DepthReduction.Uniform.SerializedScan

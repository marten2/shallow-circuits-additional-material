module

public import DepthReduction.Efficient.RelayPair
public import DepthReduction.Efficient.PivotNumbered

/-! # A clean relay compiler for positive numbers of T stages -/

@[expose] public section
namespace DepthReduction.Efficient.Pivots.NamedClocks

open Circuit GeneralClifford Relay
noncomputable section
set_option synthInstance.maxSize 4096

variable {A : Type} [DecidableEq A] [Fintype A] {q : ℕ} (c : NamedClocks A (q+1))

abbrev Live := A ⊕ c.Workspace

abbrev liveCount : ℕ := Fintype.card c.Live

def exterior : Relay.Exterior c.liveCount where
  first := numbered c.firstPivot
  first_clifford := numbered_clifford c.firstPivot_clifford
  last := numbered c.lastPivot
  last_clifford := numbered_clifford c.lastPivot_clifford

abbrev RelayWork := c.Workspace ⊕ c.exterior.Scratch

instance : DecidableEq c.RelayWork := inferInstanceAs (DecidableEq (c.Workspace ⊕ c.exterior.Scratch))

def relayNames : c.exterior.Physical ≃ (A ⊕ c.RelayWork) :=
  (Equiv.sumCongr (Fintype.equivFin c.Live).symm (Equiv.refl c.exterior.Scratch)).trans
    (Equiv.sumAssoc A c.Workspace c.exterior.Scratch)

/-- Prepare both Choi states in parallel, run the two relays around the
pivot middle, and return the data to its original wires. -/
def compileRelay : Program (A ⊕ c.RelayWork) :=
  (c.exterior.compile (numbered c.middlePivot)).map (Layer.rename c.relayNames.toEmbedding)

theorem compileRelay_depth_for_clocks : depth c.compileRelay = 55 + max (q+1+5*q) 5 := by
  have native : depth (numbered c.middlePivot) = q+1+5*q := by
    simpa only [numbered,depth,List.length_map] using c.middlePivot_depth
  change ((c.exterior.compile (numbered c.middlePivot)).map _).length = _
  rw [List.length_map,← depth,c.exterior.compile_depth,native]

theorem compileRelay_depth (c : NamedClocks A 12) : depth c.compileRelay = 122 :=
  c.compileRelay_depth_for_clocks

private theorem relabel_clean_source (φ : Ket c.Live) :
    relabel (Equiv.sumCongr (Fintype.equivFin c.Live).symm (Equiv.refl c.exterior.Scratch))
      (cleanInput (relabel (Fintype.equivFin c.Live) φ)) = cleanInput φ := by
  funext y
  have h : ((y ∘ Equiv.sumCongr (Fintype.equivFin c.Live).symm (Equiv.refl c.exterior.Scratch)) ∘ Sum.inl) ∘
      Fintype.equivFin c.Live = y ∘ Sum.inl := by
    funext j
    simp [Function.comp_def]
  simp only [relabel,cleanInput,h]
  rfl

private theorem relabel_clean_data (ψ : Ket A) :
    relabel c.relayNames (cleanInput (relabel (Fintype.equivFin c.Live) (cleanInput ψ))) = cleanInput ψ := by
  change relabel (Equiv.sumAssoc A c.Workspace c.exterior.Scratch)
    (relabel (Equiv.sumCongr (Fintype.equivFin c.Live).symm (Equiv.refl c.exterior.Scratch))
      (cleanInput (relabel (Fintype.equivFin c.Live) (cleanInput ψ)))) = _
  rw [relabel_clean_source,nested_input]

/-- The input, output and all clean workspace refer to the original data labels. -/
theorem compileRelay_exact : Clean c.compileRelay (run c.program) := by
  obtain ⟨γ,hγ,h⟩ := c.exterior.compile_exact (numbered c.middlePivot)
  refine ⟨γ,hγ,fun ψ => ?_⟩
  let e := Fintype.equivFin c.Live
  have renameMiddle : c.exterior.first ++ numbered c.middlePivot ++ c.exterior.last =
      (c.firstPivot ++ c.middlePivot ++ c.lastPivot).map (Layer.rename e.toEmbedding) := by
    simp only [exterior,numbered,List.map_append,e]
  conv_lhs => rw [← relabel_clean_data c ψ]
  rw [compileRelay,rename_run,h,renameMiddle,rename_run,c.pivot_exact ψ]
  change γ • relabel c.relayNames (cleanInput (relabel e (cleanInput (run c.program ψ)))) = _
  rw [relabel_clean_data]

theorem liveCount_le_for_clocks :
    c.liveCount ≤ Fintype.card A + ((q+1)*Fintype.card A) + ((q+1)*Fintype.card A)^2 := by
  have h := Fintype.card_congr (Equiv.sumCongr (Fintype.equivFin A) (Equiv.refl c.Workspace))
  change c.liveCount = Fintype.card (Fin (Fintype.card A) ⊕ c.number.normalize.Workspace) at h
  rw [← Fintype.card_congr c.number.normalize.layout] at h
  rw [h]
  exact c.number.normalize.register_width

theorem liveCount_le (c : NamedClocks A 12) :
    c.liveCount ≤ Fintype.card A + (12*Fintype.card A) + (12*Fintype.card A)^2 :=
  c.liveCount_le_for_clocks

theorem compileRelay_width : Fintype.card (A ⊕ c.RelayWork) ≤ 200*c.liveCount^2+47*c.liveCount :=
  (Fintype.card_congr c.relayNames).symm.le.trans c.exterior.total_width

end
end DepthReduction.Efficient.Pivots.NamedClocks

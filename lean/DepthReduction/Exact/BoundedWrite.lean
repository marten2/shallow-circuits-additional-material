module

public import DepthReduction.CoherentWrite
public import DepthReduction.Exact.FanoutExpansion
public import DepthReduction.Exact.TreeGateSupport

/-! # Bounded-arity expansion of a coherent polynomial write -/

@[expose] public section

namespace DepthReduction.Exact.BoundedWrite

open Circuit FanoutExpansion TreeGateSupport

variable {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]

abbrev Wires (ps : B → Bank.Poly A) :=
  (A ⊕ B) ⊕ NativeBank.Work (CoherentWrite.polynomial ps CoherentWrite.controls)

omit [Fintype A] [Fintype B] in
private theorem ordinary_boundary {S : Type} [DecidableEq S] (bs : List B) (nd : bs.Nodup) :
    ∀ l ∈ parallel [CoherentWrite.boundary (A := A) bs nd] ([] : Program S),
      ∀ g ∈ l.gates, IsOrdinary g := by
  intro l hl g hg
  obtain rfl := List.mem_singleton.mp hl
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (show g ∈ (CoherentWrite.boundary bs nd).gates.map
      (Gate.rename (Function.Embedding.inl : (A ⊕ B) ↪ (A ⊕ B) ⊕ S)) from
    by simpa only [parallelLayer, Layer.rename, idle, List.map_nil, List.append_nil] using hg)
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
  trivial

/-- Only the two scatter layers require expansion on the full width. Every
gate in the intervening AND trees costs at most five ordinary clocks. -/
theorem expand (ps : B → Bank.Poly A) (d : ℕ) (hd : ∀ j, Bank.degreeLE (ps j) d) :
    ∃ q : Program (Wires ps),
      depth q ≤ 100 * Nat.clog 2 (d + 1) + 4 * Nat.clog 2 (Fintype.card (Wires ps)) + 69 ∧
      (∀ l ∈ q, ∀ g ∈ l.gates, IsOrdinary g) ∧
      ∀ ψ, run q ψ = run (CoherentWrite.compile ps) ψ := by
  let bs := CoherentWrite.controls (B := B)
  have nd : bs.Nodup := Finset.nodup_toList _
  let p := CoherentWrite.polynomial ps bs
  let load := Scatter.layer (NativeBank.origin p)
  let trees := parallel ([] : Program (A ⊕ B)) (NativeBank.privateProgram p)
  let left := parallel [CoherentWrite.boundary (A := A) bs nd] ([] : Program (NativeBank.Work p))
  let right := parallel [CoherentWrite.boundary (A := A) bs.reverse (List.nodup_reverse.mpr nd)]
    ([] : Program (NativeBank.Work p))
  obtain ⟨s, ds, gs, _, es⟩ := expand_layer load (Fintype.card (Wires ps))
    (fun g _ => Finset.card_le_univ g.support)
  obtain ⟨t, dt, _, gt, et⟩ := expand_program trees 3
    (bounded_parallel _ _ (by simp [BoundedThree]) (bounded_private p))
  have treeDepth := NativeBank.private_depth_tree p (d + 1) (CoherentWrite.write_degree ps d hd bs)
  have short : depth trees ≤ 20 * Nat.clog 2 (d + 1) + 13 := by
    dsimp only [trees]
    rw [parallel_depth]
    change max 0 (depth (NativeBank.privateProgram p)) ≤ _
    rw [zero_max]
    apply treeDepth.trans
    have := Nat.sub_le (Nat.clog 2 (d + 1)) 1
    omega
  have five : 2 * Nat.clog 2 3 + 1 = 5 := by decide
  rw [five] at dt
  refine ⟨left ++ (s ++ t ++ s) ++ right, ?_, ?_, ?_⟩
  · have dl : depth left = 1 := rfl
    have dr : depth right = 1 := rfl
    simp only [depth, List.length_append] at dl dr ds dt short ⊢
    omega
  · intro l hl
    have h := List.mem_append.mp hl
    rcases h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact ordinary_boundary bs nd l h
      · rcases List.mem_append.mp h with h | h
        · rcases List.mem_append.mp h with h | h
          · exact gs l h
          · exact gt l h
        · exact gs l h
    · exact ordinary_boundary bs.reverse (List.nodup_reverse.mpr nd) l h
  · intro ψ
    change run (left ++ (s ++ t ++ s) ++ right) ψ =
      run (left ++ ([load] ++ trees ++ [load]) ++ right) ψ
    simp only [run_append, es, et]

end DepthReduction.Exact.BoundedWrite

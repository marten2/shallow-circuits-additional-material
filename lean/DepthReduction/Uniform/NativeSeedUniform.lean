module

public import DepthReduction.Uniform.NativeSeedUniformBeforeAfterEmit
public import DepthReduction.Uniform.NativeSeedUniformMiddle

/-! # Strict-logspace fixed-round native-fanout relay-plus-merge compiler

Compiles any native quantum circuit `q : Program (Fin m)` (`0 < m`), including
circuits with arbitrary unbounded fanout (`Gate.fanout`) and zero `Seed.ordinary`
restriction, into an equivalent constant-depth-per-round native circuit of depth
at most `nativeRelayDepth j = 260 + (90 + Manuscript.Pair.catDepth 12) * j`
whenever `pairCount^[j] (q.length + 1) ≤ 4`.
-/

@[expose] public section

namespace DepthReduction.Uniform.NativeSeedUniform

open Bank Circuit CircuitCode Manuscript Manuscript.Merge Manuscript.Pair
  Paper.Composition Seed TerminalMergeReceiver TerminalMergeSchedule
  ShorParityEmit SerializedCircuitSerial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Concrete depth budget of the uniform native relay-plus-merge compiler at round bound `j`:
`35 (prep) + 2 (bell) + 5 (rows) + (211 + (90 + catDepth 12) * j) (elim + merge) + 7 (after)`. -/
def nativeRelayDepth (j : ℕ) : ℕ :=
  260 + (90 + Manuscript.Pair.catDepth 12) * j

/-- Strict-logspace transducer compiling any native circuit `q` at fixed merge-round budget `j`. -/
def nativeRelayCompile (j : ℕ) : Transducer :=
  let mid := nativeSeedMiddleEmit j
  let total := declaredCircuitWidth mid
  serialGen (prefixCircuitEmitter nativeSeedPrepEmit total)
    (serialGen (prefixCircuitEmitter nativeSeedBellEmit total)
      (serialGen (prefixCircuitEmitter nativeSeedRowsEmit total)
        (serialGen mid (prefixCircuitEmitter nativeSeedAfterEmit total))))

private theorem run_prefix_withTranscript {W k r : ℕ} (p : Program (Fin W))
    (φ : Ket (Fin W)) (α : Ket (Fin r)) :
    let hWk : W ≤ W + k := Nat.le_add_right W k
    let hTot : W ≤ (W + k) + r := hWk.trans (Nat.le_add_right (W + k) r)
    run (p.map (Layer.rename (Fin.castLEEmb hTot)))
      (withTranscript (cleanPrefix hWk φ) α) =
    withTranscript (cleanPrefix hWk (run p φ)) α := by
  intro hWk hTot
  have hcast : p.map (Layer.rename (Fin.castLEEmb hTot)) =
      (p.map (Layer.rename (Fin.castLEEmb hWk))).map
        (Layer.rename (Fin.castLEEmb (Nat.le_add_right (W + k) r))) := by
    rw [Manuscript.Pair.map_rename_rename]
    rfl
  rw [hcast, run_withTranscript, prefixCircuit_logical]

private theorem program_rename_finCongr_refl {N : ℕ} (P : Program (Fin N)) :
    P.map (Layer.rename (finCongr rfl).toEmbedding) = P := by
  have hgate (g : Gate (Fin N)) : g.rename (finCongr rfl).toEmbedding = g := by
    cases g with
    | H q | S q | T q => rfl
    | cnot c t _ => rfl
    | fanout c ts _ =>
      simp only [Gate.rename]
      congr 1
      ext x
      simp
  have hlayer (l : Layer (Fin N)) : l.rename (finCongr rfl).toEmbedding = l := by
    rcases l with ⟨gs, hdisj⟩
    simp only [Layer.rename]
    congr 1
    exact (List.map_congr_left fun g _ => hgate g).trans (List.map_id gs)
  exact (List.map_congr_left fun l _ => hlayer l).trans (List.map_id P)

private theorem read_cast_width {bs : List Bool} {N₁ N₂ : ℕ} (P : Program (Fin N₁))
    (hread : CircuitCode.read bs = some ⟨N₁, P⟩) (heq : N₁ = N₂) :
    CircuitCode.read bs = some ⟨N₂, P.map (Layer.rename (finCongr heq).toEmbedding)⟩ := by
  subst heq
  rwa [program_rename_finCongr_refl]

private theorem grid_repack_ket {m W k r_mid : ℕ} (hW : m ≤ W)
    (heq : (W + k) + r_mid = m + ((W - m) + k + r_mid))
    (φ : Ket (Fin m)) (η_grid : Ket (Fin (W - m))) (η_mid : Ket (Fin r_mid)) :
    let r := (W - m) + k + r_mid
    let eRest : (Fin (W - m) ⊕ Fin k) ⊕ Fin r_mid ≃ Fin r :=
      (finSumFinEquiv.sumCongr (Equiv.refl (Fin r_mid))).trans finSumFinEquiv
    let η : Ket (Fin r) := relabel eRest
      (tensor (tensor η_grid (NativeBank.basis fun _ : Fin k => false)) η_mid)
    relabel (finCongr heq)
      (withTranscript
        (cleanPrefix (Nat.le_add_right W k) (relabel (writePrefixLayout m W hW) (tensor φ η_grid)))
        η_mid) =
    withTranscript φ η := by
  intro r eRest η
  funext x
  let hWk : W ≤ W + k := Nat.le_add_right W k
  have hCleanL : (∀ j : Fin (W + k - W),
      x (finCongr heq (finSumFinEquiv (.inl (writePrefixLayout W (W + k) hWk (.inr j))))) = false) ↔
      (∀ j : Fin k, x ⟨W + j.val, by have := j.isLt; omega⟩ = false) := by
    constructor
    · intro h j
      have hj : j.val < W + k - W := by have := j.isLt; omega
      have h' := h ⟨j.val, hj⟩
      convert h' using 2
      apply Fin.ext
      simp [writePrefixLayout, finSumFinEquiv]
    · intro h j
      have hj : j.val < k := by have := j.isLt; omega
      have h' := h ⟨j.val, hj⟩
      convert h' using 2
      apply Fin.ext
      simp [writePrefixLayout, finSumFinEquiv]
  have hCleanR_idx (j : Fin k) :
      finSumFinEquiv (.inr (eRest (.inl (.inr j)))) = (⟨W + j.val, by have := j.isLt; omega⟩ : Fin (m + r)) := by
    apply Fin.ext
    dsimp only [r, eRest]
    simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd]
    omega
  have hCleanR : ((fun j : Fin k =>
      x (finSumFinEquiv (.inr (eRest (.inl (.inr j)))))) = fun _ => false) ↔
      (∀ j : Fin k, x ⟨W + j.val, by have := j.isLt; omega⟩ = false) := by
    rw [funext_iff]
    refine forall_congr' fun j => ?_
    rw [hCleanR_idx j]
  have hData : (fun i : Fin m =>
      x (finCongr heq (finSumFinEquiv (.inl (writePrefixLayout W (W + k) hWk (.inl (writePrefixLayout m W hW (.inl i)))))))) =
      (fun i : Fin m => x (finSumFinEquiv (.inl i))) := rfl
  have hGrid : (fun i : Fin (W - m) =>
      x (finCongr heq (finSumFinEquiv (.inl (writePrefixLayout W (W + k) hWk (.inl (writePrefixLayout m W hW (.inr i)))))))) =
      (fun i : Fin (W - m) => x (finSumFinEquiv (.inr (eRest (.inl (.inl i)))))) := rfl
  have hMid : (fun i : Fin r_mid =>
      x (finCongr heq (finSumFinEquiv (.inr i)))) =
      (fun i : Fin r_mid => x (finSumFinEquiv (.inr (eRest (.inr i))))) := by
    funext i
    congr 1
    apply Fin.ext
    dsimp only [r, eRest]
    simp only [finCongr_apply, Fin.val_cast, Equiv.trans_apply, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.refl_apply, finSumFinEquiv_apply_right, Fin.val_natAdd]
    omega
  simp only [relabel, withTranscript, cleanPrefix, cleanInput, tensor, η, NativeBank.basis,
    Function.comp_def, hCleanL, hData, hGrid, hMid]
  by_cases hk : ∀ j : Fin k, x ⟨W + j.val, by have := j.isLt; omega⟩ = false
  · rw [ite_eq_left hk, ite_eq_left (hCleanR.mpr hk)]; ring
  · rw [ite_eq_right hk, ite_eq_right (mt hCleanR.mp hk)]; ring

private theorem basis_zero_repack {W m k r_mid : ℕ} :
    let r := (W - m) + k + r_mid
    let eRest : (Fin (W - m) ⊕ Fin k) ⊕ Fin r_mid ≃ Fin r :=
      (finSumFinEquiv.sumCongr (Equiv.refl (Fin r_mid))).trans finSumFinEquiv
    relabel eRest
      (tensor (tensor (NativeBank.basis fun _ : Fin (W - m) => false)
        (NativeBank.basis fun _ : Fin k => false))
        (NativeBank.basis fun _ : Fin r_mid => false)) =
    NativeBank.basis (fun _ : Fin r => false) := by
  intro r eRest
  funext y
  simp only [relabel, tensor, NativeBank.basis, Function.comp_def]
  have hiff : ((fun a : Fin (W - m) => y (eRest (.inl (.inl a)))) = (fun _ => false) ∧
      (fun b : Fin k => y (eRest (.inl (.inr b)))) = (fun _ => false) ∧
      (fun c : Fin r_mid => y (eRest (.inr c))) = (fun _ => false)) ↔
      y = (fun _ => false) := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      funext i
      obtain ⟨(a | b) | c, rfl⟩ := eRest.surjective i
      · exact congrFun h1 a
      · exact congrFun h2 b
      · exact congrFun h3 c
    · intro hy
      subst hy
      exact ⟨rfl, rfl, rfl⟩
  by_cases hy : y = fun _ => false
  · simp [hy]
  · rw [ite_eq_right hy]
    by_cases h1 : (fun a : Fin (W - m) => y (eRest (.inl (.inl a)))) = fun _ => false
    · by_cases h2 : (fun b : Fin k => y (eRest (.inl (.inr b)))) = fun _ => false
      · have h3 : (fun c : Fin r_mid => y (eRest (.inr c))) ≠ fun _ => false :=
          fun h3 => hy (hiff.mp ⟨h1, h2, h3⟩)
        simp [h1, h2, h3]
      · simp [h1, h2]
    · simp [h1]

/-- Exact correctness and depth bound of `nativeRelayCompile j` on ANY native program
`q : Program (Fin m)` with `0 < m` (including unbounded fanout `Gate.fanout`). -/
theorem nativeRelayCompile_exact (j : ℕ) {m : ℕ} (q : Program (Fin m)) (hm : 0 < m)
    (hterm : pairCount^[j] (q.length + 1) ≤ 4) :
    ∃ (r : ℕ) (V : Program (Fin (m + r))) (η : Ket (Fin r)),
      CircuitCode.read ((nativeRelayCompile j).output (Input.ofList (CircuitCode.encode q).bits)).toList =
        some ⟨m + r, V⟩ ∧
      depth V ≤ nativeRelayDepth j ∧
      ∀ ψ : Ket (Fin m),
        run V (TerminalMergeReceiver.withTranscript ψ (NativeBank.basis fun _ => false)) =
          TerminalMergeReceiver.withTranscript (run q ψ) η := by
  let t := Input.ofList (CircuitCode.encode q).bits
  let W := gridWidth m q.length
  let k := Fintype.card (Elim.roCopies (orderedNativeRelayChain q))
  have hW : m ≤ W := data_le_gridWidth m q.length
  have hWk : W ≤ W + k := Nat.le_add_right W k
  -- Obtain the 5 emitted stage programs
  obtain ⟨P_prep, hread_prep, hdep_prep, hact_prep⟩ := nativeSeedPrepEmit_read q hm
  obtain ⟨P_bell, hread_bell, hdep_bell, hact_bell⟩ := nativeSeedBellEmit_read q hm
  have hread_rows : CircuitCode.read (nativeSeedRowsEmit.output t).toList = some ⟨W, gridRowsProg q hm⟩ :=
    nativeSeedRowsEmit_read q hm
  obtain ⟨r_mid, P_mid, η_mid, hread_mid, hdep_mid, hact_mid⟩ := nativeSeedMiddleEmit_exact j q hm hterm
  obtain ⟨P_after, hread_after, hdep_after, hact_after⟩ := nativeSeedAfterEmit_read q
  -- Lift the 4 exterior stages from `Fin W` to `Fin ((W + k) + r_mid)`
  have hTot : W ≤ (W + k) + r_mid := hWk.trans (Nat.le_add_right (W + k) r_mid)
  let lift := Fin.castLEEmb hTot
  have hwide := declaredCircuitWidth_eval (nativeSeedMiddleEmit j) t P_mid hread_mid 0
  have hR_prep := prefixCircuitEmitter_read nativeSeedPrepEmit (declaredCircuitWidth (nativeSeedMiddleEmit j))
    t P_prep hTot hread_prep hwide
  have hR_bell := prefixCircuitEmitter_read nativeSeedBellEmit (declaredCircuitWidth (nativeSeedMiddleEmit j))
    t P_bell hTot hread_bell hwide
  have hR_rows := prefixCircuitEmitter_read nativeSeedRowsEmit (declaredCircuitWidth (nativeSeedMiddleEmit j))
    t (gridRowsProg q hm) hTot hread_rows hwide
  have hR_after := prefixCircuitEmitter_read nativeSeedAfterEmit (declaredCircuitWidth (nativeSeedMiddleEmit j))
    t P_after hTot hread_after hwide
  let V_raw : Program (Fin ((W + k) + r_mid)) :=
    P_prep.map (Layer.rename lift) ++
    (P_bell.map (Layer.rename lift) ++
      (gridRowsProg q hm |>.map (Layer.rename lift) |>.append
        (P_mid ++ P_after.map (Layer.rename lift))))
  have hread_raw : CircuitCode.read ((nativeRelayCompile j).output t).toList =
      some ⟨(W + k) + r_mid, V_raw⟩ := by
    exact serialGen_read _ _ t ((W + k) + r_mid) _ _ hR_prep
      (serialGen_read _ _ t ((W + k) + r_mid) _ _ hR_bell
        (serialGen_read _ _ t ((W + k) + r_mid) _ _ hR_rows
          (serialGen_read _ _ t ((W + k) + r_mid) _ _ hread_mid hR_after)))
  -- Repack `(W + k) + r_mid = m + ((W - m) + k + r_mid)`
  let r := (W - m) + k + r_mid
  have heq : (W + k) + r_mid = m + r := by dsimp only [r]; omega
  let V : Program (Fin (m + r)) := V_raw.map (Layer.rename (finCongr heq).toEmbedding)
  obtain ⟨η_grid, hgrid_exact⟩ := gridRelay_exact q hm
  let eRest : (Fin (W - m) ⊕ Fin k) ⊕ Fin r_mid ≃ Fin r :=
    (finSumFinEquiv.sumCongr (Equiv.refl (Fin r_mid))).trans finSumFinEquiv
  let η : Ket (Fin r) := relabel eRest
    (tensor (tensor η_grid (NativeBank.basis fun _ : Fin k => false)) η_mid)
  refine ⟨r, V, η, read_cast_width V_raw hread_raw heq, ?_, ?_⟩
  · -- Depth bound: `35 + 2 + 5 + (211 + (90 + catDepth 12) * j) + 7 = 260 + (90 + catDepth 12) * j`
    change V.length ≤ nativeRelayDepth j
    have hrows_len : (gridRowsProg q hm).length = 5 := gridRowsProg_depth q hm
    have hprep_len : P_prep.length = 35 := hdep_prep
    have hbell_len : P_bell.length = 2 := hdep_bell
    have hmid_len : P_mid.length ≤ 211 + (90 + Manuscript.Pair.catDepth 12) * j := hdep_mid
    have hafter_len : P_after.length = 7 := hdep_after
    simp only [V, V_raw, List.length_map, List.length_append, List.append_eq, nativeRelayDepth]
    omega
  · -- Exact quantum action
    intro ψ
    have hin : withTranscript ψ (NativeBank.basis fun _ : Fin r => false) =
        relabel (finCongr heq)
          (withTranscript
            (cleanPrefix hWk (relabel (writePrefixLayout m W hW)
              (tensor ψ (NativeBank.basis fun _ : Fin (W - m) => false))))
            (NativeBank.basis fun _ : Fin r_mid => false)) := by
      rw [grid_repack_ket hW heq ψ (NativeBank.basis fun _ : Fin (W - m) => false)
        (NativeBank.basis fun _ : Fin r_mid => false), basis_zero_repack]
    rw [hin, rename_run (finCongr heq) V_raw]
    have hraw_act : run V_raw
        (withTranscript
          (cleanPrefix hWk (relabel (writePrefixLayout m W hW)
            (tensor ψ (NativeBank.basis fun _ : Fin (W - m) => false))))
          (NativeBank.basis fun _ : Fin r_mid => false)) =
        withTranscript
          (cleanPrefix hWk (relabel (writePrefixLayout m W hW) (tensor (run q ψ) η_grid)))
          η_mid := by
      dsimp only [V_raw]
      simp only [List.append_eq, run_append]
      rw [run_prefix_withTranscript, hact_prep]
      rw [run_prefix_withTranscript, hact_bell]
      rw [run_prefix_withTranscript]
      rw [show relabel (writePrefixLayout m W hW) (tensor ψ (NativeBank.basis fun _ : Fin (W - m) => false)) =
            cleanPrefix hW ψ by rw [cleanPrefix, clean_tensor]]
      let φ₂ := run (gridRowsProg q hm) (run (gridBellProg q) (run (gridPrepProg q) (cleanPrefix hW ψ)))
      have hφ₂ : φ₂ = relabel (gridEquiv q) (relabel (gridEquiv q).symm φ₂) :=
        (Kernels.relabel_relabel_symm (gridEquiv q) φ₂).symm
      rw [show run (gridRowsProg q hm) _ = relabel (gridEquiv q) (relabel (gridEquiv q).symm φ₂) from hφ₂]
      rw [hact_mid]
      rw [run_prefix_withTranscript, hact_after]
      dsimp only [φ₂]
      rw [hgrid_exact ψ]
    rw [hraw_act, grid_repack_ket hW heq (run q ψ) η_grid η_mid]

/-- Strict logarithmic workspace bound for `nativeRelayCompile j`. -/
theorem nativeRelayCompile_workspace (j : ℕ) :
    ∃ C, ∀ n, (nativeRelayCompile j).workspaceBits n ≤ C * Nat.clog 2 (n + 2) :=
  ⟨_, (nativeRelayCompile j).workspaceBits_le⟩

/-- Polynomial width bound for any circuit emitted by `nativeRelayCompile j`. -/
theorem nativeRelayCompile_width (j : ℕ) {t : Input} {N : ℕ} (V : Program (Fin N))
    (h : CircuitCode.read ((nativeRelayCompile j).output t).toList = some ⟨N, V⟩) :
    N < (t.length + 2) ^ (nativeRelayCompile j).lengthQuery.outputDegree := by
  have hwidth : N ≤ ((nativeRelayCompile j).output t).length := by
    simpa only [Input.toList, List.length_ofFn] using readWidth_le_length _ V h
  exact hwidth.trans_lt ((nativeRelayCompile j).output_length_lt t)

end

end DepthReduction.Uniform.NativeSeedUniform

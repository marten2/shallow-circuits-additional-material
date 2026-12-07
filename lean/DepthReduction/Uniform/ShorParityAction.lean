module

public import DepthReduction.Uniform.ShorParityEmit
public import DepthReduction.Uniform.TerminalSource
public import DepthReduction.LinearWriteFast
public import DepthReduction.ExtractionOrdering

/-! # Native action of the generated column parity gather -/

@[expose] public section

namespace DepthReduction.Uniform.ShorParityEmit

open Circuit CircuitCode

abbrev Targets (c : ℕ) := Fin c
abbrev Occurrences (r c : ℕ) := Fin (r*c)
abbrev SourceWires (a r c : ℕ) := Fin a ⊕ (Targets c ⊕ Occurrences r c)

/-- The middle fanout sends each target to all entries of its column. -/
def target (r c : ℕ) (e : Occurrences r c) : Targets c :=
  ((finProdFinEquiv : Fin r × Fin c ≃ Fin (r*c)).symm e).2

/-- Retain the spectator and occurrence slots of the preceding copy
clock. The target bank is at the end. -/
def layout (a r c : ℕ) : SourceWires a r c ≃ Fin (a+r*c+c) :=
  (Equiv.sumCongr (Equiv.refl (Fin a)) (Equiv.sumComm (Targets c) (Occurrences r c))).trans
    ((Equiv.sumAssoc (Fin a) (Occurrences r c) (Targets c)).symm.trans
      ((Equiv.sumCongr
        (finSumFinEquiv : Fin a ⊕ Fin (r*c) ≃ Fin (a+r*c)) (Equiv.refl (Fin c))).trans
        finSumFinEquiv))

@[simp] theorem layout_spectator (a r c : ℕ) (i : Fin a) :
    (layout a r c (.inl i)).val = i.val := rfl

@[simp] theorem layout_occurrence (a r c : ℕ) (i : Occurrences r c) :
    (layout a r c (.inr (.inr i))).val = a+i.val := rfl

@[simp] theorem layout_target (a r c : ℕ) (j : Targets c) :
    (layout a r c (.inr (.inl j))).val = a+r*c+j.val := rfl

private def hadWires (r c : ℕ) : List (Targets c ⊕ Occurrences r c) :=
  ((List.finRange (r*c)).map Sum.inr) ++ ((List.finRange c).map Sum.inl)

private theorem hadWires_nodup (r c : ℕ) : (hadWires r c).Nodup := by
  rw [hadWires,List.nodup_append']
  exact ⟨(List.nodup_finRange _).map Sum.inr_injective,
    (List.nodup_finRange _).map Sum.inl_injective,by simp [List.disjoint_left]⟩

private def boundary (r c : ℕ) : Layer (Targets c ⊕ Occurrences r c) :=
  ⟨(hadWires r c).map Gate.H, List.Pairwise.map _ (fun a b (ne : a ≠ b) => by
    simpa [Gate.support] using ne) (hadWires_nodup r c)⟩

private noncomputable def stars (r c : ℕ) : Layer (Targets c ⊕ Occurrences r c) :=
  TerminalSource.generatedLayer (some ∘ target r c)

private noncomputable def localProgram (r c : ℕ) : Program (Targets c ⊕ Occurrences r c) :=
  [boundary r c,stars r c,boundary r c]

@[no_expose] noncomputable def nativeProgram (a r c : ℕ) : Program (Fin (a+r*c+c)) :=
  (parallel ([] : Program (Fin a)) (localProgram r c)).map (Layer.rename (layout a r c).toEmbedding)

private theorem had_sweep_perm {W : Type} [DecidableEq W] {xs ys : List W}
    (h : xs.Perm ys) (ψ : Ket W) : sweep (xs.map Gate.H) ψ = sweep (ys.map Gate.H) ψ := by
  induction h generalizing ψ with
  | nil => rfl
  | cons x _ ih => simpa only [List.map_cons,sweep_cons] using ih ((Gate.H x).act ψ)
  | swap x y zs =>
    simp only [List.map_cons,sweep_cons]
    by_cases eq : x = y
    · subst y; rfl
    · rw [ExtractionOrdering.gate_commute (.H x) (.H y) (by simp [Gate.support,eq])]
  | trans _ _ ih ih' => exact (ih ψ).trans (ih' ψ)

private noncomputable def baseWires (r c : ℕ) : List (Targets c ⊕ Occurrences r c) :=
  ((Finset.univ : Finset (Targets c)).toList.map Sum.inl) ++
    (((Finset.univ : Finset (Occurrences r c)).toList.reverse).map Sum.inr)

private theorem baseWires_nodup (r c : ℕ) : (baseWires r c).Nodup := by
  rw [baseWires,List.nodup_append']
  exact ⟨(Finset.nodup_toList _).map Sum.inl_injective,
    (List.nodup_reverse.mpr (Finset.nodup_toList _)).map Sum.inr_injective,by simp [List.disjoint_left]⟩

private theorem boundary_shape (r c : ℕ) :
    (LinearWriteFast.faninBoundary (Targets c) (Occurrences r c)).gates =
      (baseWires r c).map Gate.H := by
  simp [LinearWriteFast.faninBoundary,parallelLayer,SignedCube.uniformLayer,Inverse.reversed,
    Layer.rename,Gate.rename,baseWires,List.map_map,List.map_reverse,Function.comp_def]

private theorem boundary_perm (r c : ℕ) : (hadWires r c).Perm (baseWires r c) := by
  apply (List.perm_ext_iff_of_nodup (hadWires_nodup r c) (baseWires_nodup r c)).mpr
  intro x
  cases x <;> simp [hadWires,baseWires]

private theorem local_action (r c : ℕ) (ψ : Ket (Targets c ⊕ Occurrences r c)) :
    run (localProgram r c) ψ = fun x => ψ (LinearWriteFast.faninWord (target r c) x) := by
  have left (φ : Ket (Targets c ⊕ Occurrences r c)) :
      sweep (boundary r c).gates φ =
        sweep (LinearWriteFast.faninBoundary (Targets c) (Occurrences r c)).gates φ := by
    rw [boundary_shape]
    exact had_sweep_perm (boundary_perm r c) φ
  have right (φ : Ket (Targets c ⊕ Occurrences r c)) :
      sweep (boundary r c).gates φ =
        sweep (Inverse.reversed (LinearWriteFast.faninBoundary (Targets c) (Occurrences r c))).gates φ := by
    change sweep _ φ = sweep (LinearWriteFast.faninBoundary (Targets c) (Occurrences r c)).gates.reverse φ
    rw [boundary_shape,← List.map_reverse]
    exact had_sweep_perm ((boundary_perm r c).trans (List.reverse_perm _).symm) φ
  have mid (φ : Ket (Targets c ⊕ Occurrences r c)) :
      sweep (stars r c).gates φ = sweep (Scatter.layer (some ∘ target r c)).gates φ :=
    TerminalSource.generatedLayer_action _ φ
  calc
    _ = run (LinearWriteFast.fanin (target r c)) ψ := by
      simp only [localProgram,LinearWriteFast.fanin,run_cons,run_nil]
      rw [← right,← mid,← left]
    _ = _ := LinearWriteFast.fanin_action _ _

/-- Exact action on arbitrary spectator, target and occurrence kets.
The occurrence columns are XORed into the targets. -/
theorem nativeProgram_action (a r c : ℕ) (ψ : Ket (SourceWires a r c)) :
    run (nativeProgram a r c) (relabel (layout a r c) ψ) =
      relabel (layout a r c)
        (fun x => ψ (Sum.elim (x ∘ Sum.inl) (LinearWriteFast.faninWord (target r c) (x ∘ Sum.inr)))) := by
  rw [nativeProgram,rename_run]
  congr 1
  funext x
  let y := x ∘ Sum.inr
  have splice : Sum.elim (x ∘ Sum.inl) y = x := by
    funext v
    cases v <;> rfl
  have h := congrFun (Spectator.parallel_right_slice (localProgram r c) ψ (x ∘ Sum.inl)) y
  rw [local_action] at h
  change run (parallel ([] : Program (Fin a)) (localProgram r c)) ψ (Sum.elim (x ∘ Sum.inl) y) = _ at h
  rw [splice] at h
  exact h

theorem nativeProgram_depth (a r c : ℕ) : depth (nativeProgram a r c) = 3 := by
  simp [nativeProgram,parallel,localProgram,depth]

private def embed (a r c : ℕ) : (Targets c ⊕ Occurrences r c) ↪ Fin (a+r*c+c) :=
  Function.Embedding.inr.trans (layout a r c).toEmbedding

private theorem rename_twice {X Y Z : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (e : X ↪ Y) (f : Y ↪ Z) (g : Gate X) :
    (g.rename e).rename f = g.rename (e.trans f) := by
  cases g <;> simp [Gate.rename,Finset.map_map]

private def liftLayer (a r c : ℕ) (l : Layer (Targets c ⊕ Occurrences r c)) :
    Layer (Fin (a+r*c+c)) :=
  (parallelLayer (idle : Layer (Fin a)) l).rename (layout a r c).toEmbedding

private theorem lift_gates (a r c : ℕ) (l : Layer (Targets c ⊕ Occurrences r c)) :
    (liftLayer a r c l).gates = l.gates.map (Gate.rename (embed a r c)) := by
  simp [liftLayer,parallelLayer,idle,Layer.rename,List.map_map,Function.comp_def,rename_twice,embed]

private theorem map_val_finRange (n : ℕ) :
    (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem (by simp)
  intro i _ _
  simp [List.getElem_range]

private theorem decode_hads (a r c : ℕ) :
    ((List.range (r*c+c)).map (fun i => GateCode.H (a+i))).mapM
      (GateCode.decode (a+r*c+c)) = some ((boundary r c).gates.map (Gate.rename (embed a r c))) := by
  have ein (i : Occurrences r c) : (embed a r c (.inr i)).val = a+i.val := rfl
  have et (j : Targets c) : (embed a r c (.inl j)).val = a+r*c+j.val := rfl
  have form :
      (List.range (r*c+c)).map (fun i => GateCode.H (a+i)) =
        (hadWires r c).map (fun i => GateCode.H (embed a r c i).val) := by
    rw [List.range_add,hadWires,List.map_append,List.map_append]
    congr 1
    · rw [← map_val_finRange (r*c),List.map_map,List.map_map]
      exact List.map_congr_left fun i _ => congrArg GateCode.H (ein i).symm
    · rw [← map_val_finRange c,List.map_map,List.map_map,List.map_map]
      exact List.map_congr_left fun i _ => congrArg GateCode.H (by change a+(r*c+i.val) = (embed a r c (.inl i)).val; rw [et]; omega)
  rw [form]
  change ((hadWires r c).map _).mapM _ = some (((hadWires r c).map Gate.H).map _)
  rw [List.map_map]
  induction hadWires r c with
  | nil => rfl
  | cons q qs ih =>
    simp [GateCode.decode,Gate.rename,ih]

private def occurrence (r c : ℕ) (i : Fin r) (j : Fin c) : Occurrences r c :=
  finProdFinEquiv (i,j)

private theorem occurrence_val (r c : ℕ) (i : Fin r) (j : Fin c) :
    (occurrence r c i j).val = c*i.val+j.val := by
  change j.val+c*i.val = _
  omega

private theorem occurrence_target (r c : ℕ) (i : Fin r) (j : Fin c) :
    target r c (occurrence r c i j) = j := by
  simp [target,occurrence]

private theorem star_targets (a r c : ℕ) (j : Fin c) :
    ((List.finRange r).map (fun i => embed a r c (.inr (occurrence r c i j)))).toFinset =
      (Scatter.targets (some ∘ target r c) j).map (embed a r c) := by
  ext q
  simp only [List.mem_toFinset,List.mem_map,List.mem_finRange,true_and,Finset.mem_map]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨.inr (occurrence r c i j),by simp [Scatter.targets,occurrence_target],rfl⟩
  · rintro ⟨q,h,rfl⟩
    cases q with
    | inl q => simp [Scatter.targets] at h
    | inr e =>
      have ej : target r c e = j := by simpa [Scatter.targets] using h
      let v := (finProdFinEquiv : Fin r × Fin c ≃ Fin (r*c)).symm e
      have vj : v.2 = j := ej
      refine ⟨v.1,congrArg (fun q => embed a r c (.inr q)) ?_⟩
      rw [← vj,occurrence]
      exact (finProdFinEquiv : Fin r × Fin c ≃ Fin (r*c)).apply_symm_apply e

private theorem star_decode (a r c : ℕ) (j : Fin c) :
    GateCode.decode (a+r*c+c)
      (.fanout (a+r*c+j.val) ((List.range r).map (fun i => a+c*i+j.val))) =
      some ((Scatter.gate (some ∘ target r c) j).rename (embed a r c)) := by
  let e := embed a r c
  let control := e (.inl j)
  let targets := (List.finRange r).map (fun i => e (.inr (occurrence r c i j)))
  have wires : (List.range r).map (fun i => a+c*i+j.val) = targets.map Fin.val := by
    rw [← map_val_finRange r,List.map_map,List.map_map]
    exact List.map_congr_left fun i _ => by
      change a+c*i.val+j.val = a+(occurrence r c i j).val
      rw [occurrence_val]
      omega
  have dec : ((targets.map Fin.val).mapM (GateCode.decodeWire (a+r*c+c))) = some targets := by
    induction targets with
    | nil => rfl
    | cons q qs ih => simp [ih]
  have legal : control ∉ (Scatter.targets (some ∘ target r c) j).map e := by
    simp [control,Scatter.targets]
  have keep : targets.toFinset = (Scatter.targets (some ∘ target r c) j).map e :=
    star_targets a r c j
  rw [wires]
  change (do
    let v ← GateCode.decodeWire (a+r*c+c) control.val
    let ts ← (targets.map Fin.val).mapM (GateCode.decodeWire (a+r*c+c))
    if h : v ∉ ts.toFinset then some (Gate.fanout v ts.toFinset h) else none) = _
  rw [GateCode.decodeWire_val,dec]
  change (if h : control ∉ targets.toFinset then some (Gate.fanout control targets.toFinset h)
    else none) = _
  have h : control ∉ targets.toFinset := by rw [keep]; exact legal
  rw [dite_eq_left h]
  simp only [Scatter.gate,Gate.rename]
  exact congrArg some (by congr 1)

private theorem decode_stars (a r c : ℕ) :
    ((List.range c).map (fun j => GateCode.fanout (a+r*c+j)
      ((List.range r).map (fun i => a+c*i+j)))).mapM (GateCode.decode (a+r*c+c)) =
      some ((stars r c).gates.map (Gate.rename (embed a r c))) := by
  have same (j : Fin c) : TerminalSource.generatedGate (some ∘ target r c) j =
      Scatter.gate (some ∘ target r c) j := TerminalSource.generatedGate_eq _ _
  change _ = some (((List.finRange c).map (TerminalSource.generatedGate (some ∘ target r c))).map _)
  rw [← map_val_finRange c,List.map_map,List.map_map]
  induction List.finRange c with
  | nil => rfl
  | cons j js ih => simp [star_decode a r c j,same,ih]

private theorem decodeClock_of_gates {n : ℕ} (codes : List GateCode) (l : Layer (Fin n))
    (h : codes.mapM (GateCode.decode n) = some l.gates) :
    decodeClock n codes = some l := by
  unfold decodeClock
  rw [h]
  change (if h : l.gates.Pairwise (fun g k => Disjoint g.support k.support)
    then some (⟨l.gates,h⟩ : Layer (Fin n)) else none) = some l
  rw [dite_eq_left l.disjoint]

theorem schedule_decode (a r c : ℕ) :
    (schedule a r c).decode = some (nativeProgram a r c) := by
  let H := liftLayer a r c (boundary r c)
  let F := liftLayer a r c (stars r c)
  let hd := (List.range (r*c+c)).map (fun i => GateCode.H (a+i))
  let st := (List.range c).map (fun j => GateCode.fanout (a+r*c+j)
    ((List.range r).map (fun i => a+c*i+j)))
  have dh : decodeClock (a+r*c+c) hd = some H := by
    apply decodeClock_of_gates
    rw [show H.gates = _ from lift_gates a r c (boundary r c)]
    exact decode_hads a r c
  have df : decodeClock (a+r*c+c) st = some F := by
    apply decodeClock_of_gates
    rw [show F.gates = _ from lift_gates a r c (stars r c)]
    exact decode_stars a r c
  change [hd,st,hd].mapM (decodeClock _) = some [H,F,H]
  simp [dh,df]

/-- The stream parses to the specified three native clocks, and acts
with phase exactly one on arbitrary joint amplitudes. -/
theorem emit_roundtrip (a r c : ℕ) :
    parse ((emit.output (dimensions a r c)).toList) = some (schedule a r c) ∧
      (schedule a r c).decode = some (nativeProgram a r c) ∧
      depth (nativeProgram a r c) = 3 ∧
      ∀ ψ : Ket (SourceWires a r c),
        run (nativeProgram a r c) (relabel (layout a r c) ψ) =
          relabel (layout a r c) (fun x => ψ
            (Sum.elim (x ∘ Sum.inl) (LinearWriteFast.faninWord (target r c) (x ∘ Sum.inr)))) := by
  refine ⟨?_, schedule_decode a r c,nativeProgram_depth a r c,nativeProgram_action a r c⟩
  rw [emit_output,Input.toList_ofList,parse_bits]

end DepthReduction.Uniform.ShorParityEmit

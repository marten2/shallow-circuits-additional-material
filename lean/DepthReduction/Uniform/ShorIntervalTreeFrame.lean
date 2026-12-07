module

public import DepthReduction.Uniform.ShorIntervalTreeClock
public import DepthReduction.Uniform.ShorIntervalRootCopyEmit

/-! # Row-major placement of the native interval tree clocks -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalTreeClock

open Circuit ShorCountingReadout ShorIntervalSource
open Manuscript.Pair (gate_rename_rename)

set_option backward.isDefEq.respectTransparency false

def portEmbedding {I B : Type} {W : I → Type}
    (e : ((i : I) × W i) ↪ B) (i : I) : W i ↪ B :=
  ⟨fun a => e ⟨i,a⟩, fun _ _ h => sigma_mk_injective (e.injective h)⟩

private theorem bundle_gates {I B : Type} {W : I → Type} [∀ i, DecidableEq (W i)]
    [DecidableEq B] (e : ((i : I) × W i) ↪ B) (p : (i : I) → Program (W i))
    (is : List I) (nd : is.Nodup) (k : ℕ) :
    gates ((FamilyPreparation.runTogether W p is).map
      (Layer.rename (FamilyPreparation.embedding W e is nd))) k =
      is.flatMap (fun i => (gates (p i) k).map (Gate.rename (portEmbedding e i))) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change gates ((parallel (p i) (FamilyPreparation.runTogether W p is)).map
      (Layer.rename (FamilyPreparation.embedding W e (i::is) nd))) k = _
    let f := FamilyPreparation.embedding W e (i::is) nd
    let g := FamilyPreparation.embedding W e is nd.of_cons
    have l : Function.Embedding.inl.trans f = portEmbedding e i := by
      ext a
      rfl
    have r : Function.Embedding.inr.trans f = g := by
      ext a
      rfl
    change gates ((parallel (p i) (FamilyPreparation.runTogether W p is)).map
      (Layer.rename f)) k = _
    rw [rename_gates,gates_parallel,List.map_append,List.map_map,List.map_map]
    simp only [Function.comp_def,gate_rename_rename,l,r,List.flatMap_cons]
    rw [show (List.map (fun x => x.rename g) (gates (FamilyPreparation.runTogether W p is) k)) =
        gates ((FamilyPreparation.runTogether W p is).map (Layer.rename g)) k from
      (rename_gates g _ _).symm, ih nd.of_cons]

theorem family_gates {I B : Type} {W : I → Type} [∀ i, DecidableEq (W i)]
    [DecidableEq B] (e : ((i : I) × W i) ↪ B) (p : (i : I) → Program (W i))
    (is : List I) (nd : is.Nodup) (k : ℕ) :
    gates (FamilyPreparation.program W e is nd p) k =
      is.flatMap (fun i => (gates (p i) k).map (Gate.rename (portEmbedding e i))) := by
  classical
  unfold FamilyPreparation.program
  let f := FamilyPreparation.layout W e is nd
  let q := FamilyPreparation.runTogether W p is
  let g := FamilyPreparation.embedding W e is nd
  change gates ((parallel q ([] : Program (FamilyPreparation.Unused W e is nd))).map
    (Layer.rename f.toEmbedding)) k = _
  have left : Function.Embedding.inl.trans f.toEmbedding = g := by
    ext a
    change (FamilyPreparation.layout W e is nd) (.inl a) = g a
    simp [FamilyPreparation.layout,g]
  rw [rename_gates,gates_parallel]
  have empty : gates ([] : Program (FamilyPreparation.Unused W e is nd)) k = [] := by
    cases k <;> rfl
  simp only [empty,List.map_nil,List.append_nil,List.map_map,Function.comp_def,
    gate_rename_rename,left]
  exact (rename_gates g q k).symm.trans (bundle_gates e p is nd k)

abbrev shapedTree (w h : ℕ) := full (paddedLabel w) h 0

/-- The chosen subtree wire is mapped to the same scratch slot used by
the interval frame's literals, root copy and final gather. -/
def frameTreeEmbedding (w h : ℕ) (widthEq : nodes h = rowNodes w) :
    ((_r : Fin (clauseRows w)) × (shapedTree w h).Wires) ↪ Fin (frameWidth w) where
  toFun j := finSumFinEquiv (.inr (finProdFinEquiv
    (j.1, Fin.cast widthEq (numbered (paddedLabel w) h 0 j.2))))
  inj' := by
    rintro ⟨r,a⟩ ⟨s,b⟩ eq
    have same := Sum.inr.inj (finSumFinEquiv.injective eq)
    obtain ⟨rfl,good⟩ := Prod.mk.inj (finProdFinEquiv.injective same)
    have q : a = b := (numbered (paddedLabel w) h 0).injective ((finCongr widthEq).injective good)
    cases q
    rfl

theorem frameTreeEmbedding_index (w h : ℕ) (widthEq : nodes h = rowNodes w)
    (r : Fin (clauseRows w)) (a : (shapedTree w h).Wires) :
    (frameTreeEmbedding w h widthEq ⟨r,a⟩).val =
      scatterWidth w + flagWidth w +
        ((numbered (paddedLabel w) h 0 a).val + rowNodes w*r.val) := rfl

def pass {α : Type} (up : Bool) (t : AndTree α) : Program t.Wires :=
  if up then t.up else t.down

@[no_expose] noncomputable def frameTreeProgram (up : Bool) (w h : ℕ)
    (widthEq : nodes h = rowNodes w) : Program (Fin (frameWidth w)) :=
  FamilyPreparation.program (fun _ => (shapedTree w h).Wires)
    (frameTreeEmbedding w h widthEq) (List.finRange (clauseRows w)) (List.nodup_finRange _)
    (fun _ => pass up (shapedTree w h))

theorem frameTreeProgram_eq (up : Bool) (w h : ℕ) (widthEq : nodes h = rowNodes w) :
    frameTreeProgram up w h widthEq =
      FamilyPreparation.program (fun _ => (shapedTree w h).Wires)
        (frameTreeEmbedding w h widthEq) (List.finRange (clauseRows w)) (List.nodup_finRange _)
        (fun _ => pass up (shapedTree w h)) := by rw [frameTreeProgram]

/-- Up clocks enumerate from the bottom, down clocks from the top.
The Toffoli inside each occupied triple always runs in the forward order. -/
def clockNumber (up : Bool) (d p k : ℕ) : ℕ :=
  toffoliDepth * (if up then d else p) + k

def frameSite (w d p : ℕ) (fit : nodes (d+1+p) = rowNodes w)
    (r : Fin (clauseRows w)) (j : ℕ) : Program (Fin (frameWidth w)) :=
  (site (paddedLabel w) d p 0 j).map
    (Layer.rename (portEmbedding (frameTreeEmbedding w (d+1+p) fit) r))

def framePort (w d p : ℕ) (fit : nodes (d+1+p) = rowNodes w)
    (r : Fin (clauseRows w)) (j : ℕ) (k : Fin 3) : Fin (frameWidth w) :=
  frameTreeEmbedding w (d+1+p) fit ⟨r,ports (paddedLabel w) d p 0 j k⟩

def portAddress (w d p row j : ℕ) (k : Fin 3) : ℕ :=
  scatterWidth w + flagWidth w + rowNodes w*row + subtreeOffset d p j + localPort d k

theorem framePort_address (w d p : ℕ) (fit : nodes (d+1+p) = rowNodes w)
    (r : Fin (clauseRows w)) (j : ℕ) (k : Fin 3) :
    (framePort w d p fit r j k).val = portAddress w d p r.val j k := by
  change scatterWidth w+flagWidth w+
    ((numbered (paddedLabel w) (d+1+p) 0 (ports (paddedLabel w) d p 0 j k)).val+rowNodes w*r.val) =
      portAddress w d p r.val j k
  rw [ports_numbered,portAddress]
  omega

theorem framePort_injective (w d p : ℕ) (fit : nodes (d+1+p) = rowNodes w)
    (r : Fin (clauseRows w)) (j : ℕ) :
    Function.Injective (framePort w d p fit r j) := by
  intro k l eq
  have h := congrArg Fin.val eq
  rw [framePort_address,framePort_address,portAddress,portAddress] at h
  exact localPort_injective _ (Nat.add_left_cancel h)

theorem framePort_order (w d p : ℕ) (fit : nodes (d+1+p) = rowNodes w)
    (r : Fin (clauseRows w)) (j : ℕ) :
    framePort w d p fit r j 0 < framePort w d p fit r j 2 := by
  change (framePort w d p fit r j 0).val < (framePort w d p fit r j 2).val
  rw [framePort_address,framePort_address,portAddress,portAddress]
  change _ + (nodes d-1) < _ + (nodes d+nodes d)
  have pos : 0 < nodes d := by cases d <;> simp [nodes]
  omega

theorem frameSite_eq (w d p : ℕ) (fit : nodes (d+1+p) = rowNodes w)
    (r : Fin (clauseRows w)) (j : ℕ) :
    frameSite w d p fit r j =
      toffoliLayers (framePort w d p fit r j 0) (framePort w d p fit r j 1)
        (framePort w d p fit r j 2) ((framePort_injective w d p fit r j).ne (by decide))
        ((framePort_injective w d p fit r j).ne (by decide))
        ((framePort_injective w d p fit r j).ne (by decide)) := by
  rw [frameSite,site,toffoli_rename]
  rfl

theorem frameTree_clock (up : Bool) (w d p k : ℕ)
    (fit : nodes (d+1+p) = rowNodes w) (clock : k < toffoliDepth) :
    gates (frameTreeProgram up w (d+1+p) fit) (clockNumber up d p k) =
      (List.finRange (clauseRows w)).flatMap (fun r =>
        (List.range (2^p)).flatMap (fun j => gates (frameSite w d p fit r j) k)) := by
  rw [frameTreeProgram,family_gates]
  apply List.flatMap_congr
  intro r _
  have row : gates (pass up (shapedTree w (d+1+p))) (clockNumber up d p k) =
      levelGates (paddedLabel w) d p 0 k := by
    cases up
    · exact down_clock _ _ _ _ _ clock
    · exact up_clock _ _ _ _ _ clock
  rw [row]
  unfold levelGates
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro j _
  exact (rename_gates _ _ _).symm

theorem frameTree_depth_le (up : Bool) (w h : ℕ) (fit : nodes h = rowNodes w) :
    depth (frameTreeProgram up w h fit) ≤ toffoliDepth*h := by
  unfold frameTreeProgram
  apply FamilyPreparation.program_depth
  intro i _
  cases up
  · simp [pass,shapedTree,AndTree.depth_down,full_height]
  · simp [pass,shapedTree,AndTree.depth_up,full_height]

theorem frameTree_depth (up : Bool) (w h : ℕ) (fit : nodes h = rowNodes w)
    (pos : 0 < w) : depth (frameTreeProgram up w h fit) = toffoliDepth*h := by
  have bound := frameTree_depth_le up w h fit
  have rows : 0 < clauseRows w := Nat.mul_pos (by omega) pos
  have drow : depth (pass up (shapedTree w h)) = toffoliDepth*h := by
    cases up
    · simp [pass,shapedTree,AndTree.depth_down,full_height]
    · simp [pass,shapedTree,AndTree.depth_up,full_height]
  apply Nat.le_antisymm bound
  unfold frameTreeProgram FamilyPreparation.program
  change _ ≤ ((parallel (FamilyPreparation.runTogether _ _ _) []).map (Layer.rename _)).length
  rw [List.length_map]
  change _ ≤ depth (parallel _ _)
  rw [parallel_depth]
  apply le_trans _ (le_max_left _ _)
  have nonempty : (List.finRange (clauseRows w)).length > 0 := by simpa using rows
  generalize List.finRange (clauseRows w) = rs at *
  cases rs with
  | nil => simp at nonempty
  | cons r rs =>
    change _ ≤ depth (parallel (pass up (shapedTree w h)) _)
    rw [parallel_depth,drow]
    exact le_max_left _ _

end DepthReduction.Uniform.ShorIntervalTreeClock

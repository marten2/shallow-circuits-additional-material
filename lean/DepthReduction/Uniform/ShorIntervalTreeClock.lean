module

public import DepthReduction.Uniform.ShorCountingReadout
public import DepthReduction.Manuscript.PairProgramsAux

/-! # Numbered native clocks of the complete interval AND tree -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalTreeClock

open Circuit ShorCountingReadout

set_option backward.isDefEq.respectTransparency false

/-- The offset of a complete subtree, starting with a block of height
(d+1) and descending through (p) larger subtrees. -/
def subtreeOffset (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | p+1, i =>
    if i < 2^p then subtreeOffset d p i
    else nodes (d+1+p) + subtreeOffset d p (i-2^p)

def localPort (d : ℕ) (k : Fin 3) : ℕ :=
  if k.val = 0 then nodes d-1 else if k.val = 1 then nodes d+nodes d-1 else nodes d+nodes d

private theorem nodes_pos (h : ℕ) : 0 < nodes h := by cases h <;> simp [nodes]

theorem localPort_injective (d : ℕ) : Function.Injective (localPort d) := by
  intro j k eq
  have pos := nodes_pos d
  fin_cases j <;> fin_cases k <;> simp_all [localPort] <;> omega

/-- Typed control/control/target wires of the actual AND tree. Node
indices within a level run from left to right. -/
def ports (label : ℕ → α) (d : ℕ) :
    (p base : ℕ) → ℕ → Fin 3 → (full label (d+1+p) base).Wires
  | 0, base, _, k =>
    if k.val = 0 then .inl (.inl (full label d base).root)
    else if k.val = 1 then .inl (.inr (full label d (base+2^d)).root)
    else .inr ()
  | p+1, base, j, k =>
    if j < 2^p then .inl (.inl (ports label d p base j k))
    else .inl (.inr (ports label d p (base+2^(d+1+p)) (j-2^p) k))

theorem ports_numbered (label : ℕ → α) (d p base j : ℕ) (k : Fin 3) :
    (numbered label (d+1+p) base (ports label d p base j k)).val =
      subtreeOffset d p j + localPort d k := by
  induction p generalizing base j with
  | zero =>
    fin_cases k
    · change (numbered label d base (full label d base).root).val = 0 + (nodes d-1)
      rw [numbered_root,Nat.zero_add]
    · change nodes d + (numbered label d (base+2^d) (full label d (base+2^d)).root).val =
        0 + (nodes d+nodes d-1)
      rw [numbered_root]
      have pos := nodes_pos d
      omega
    · change nodes d+nodes d+0 = 0 + (nodes d+nodes d)
      omega
  | succ p ih =>
    by_cases left : j < 2^p
    · rw [ports,ite_eq_left left,subtreeOffset,ite_eq_left left]
      change (numbered label (d+1+p) base (ports label d p base j k)).val = _
      exact ih base j
    · rw [ports,ite_eq_right left,subtreeOffset,ite_eq_right left]
      let base' := base+2^(d+1+p)
      change nodes (d+1+p) +
        (numbered label (d+1+p) base' (ports label d p base' (j-2^p) k)).val = nodes (d+1+p) + subtreeOffset d p (j-2^p) + localPort d k
      rw [ih base' (j-2^p)]
      omega

theorem ports_injective (label : ℕ → α) (d p base j : ℕ) :
    Function.Injective (ports label d p base j) := by
  intro i k eq
  have h := congrArg (fun g => (numbered label (d+1+p) base g).val) eq
  rw [ports_numbered,ports_numbered] at h
  exact localPort_injective d (Nat.add_left_cancel h)

def site (label : ℕ → α) (d p base j : ℕ) :
    Program (full label (d+1+p) base).Wires :=
  let f := ports label d p base j
  let e := ports_injective label d p base j
  toffoliLayers (f 0) (f 1) (f 2)
    (e.ne (by decide)) (e.ne (by decide)) (e.ne (by decide))

/-- A total clock view used to state the ordered native gate list. -/
def gates {W : Type} [DecidableEq W] (p : Program W) (i : ℕ) : List (Gate W) :=
  (p[i]?.getD idle).gates

theorem rename_gates {W V : Type} [DecidableEq W] [DecidableEq V]
    (e : W ↪ V) (p : Program W) (i : ℕ) :
    gates (p.map (Layer.rename e)) i = (gates p i).map (Gate.rename e) := by
  unfold gates
  rw [List.getElem?_map]
  cases p[i]? <;> rfl

private theorem gates_append_left {W : Type} [DecidableEq W] (p q : Program W) (i : ℕ)
    (h : i < depth p) : gates (p++q) i = gates p i := by
  unfold gates
  rw [List.getElem?_append_left h]

private theorem gates_append_right {W : Type} [DecidableEq W] (p q : Program W) (i : ℕ)
    (h : depth p ≤ i) : gates (p++q) i = gates q (i-depth p) := by
  unfold gates
  rw [List.getElem?_append_right h]
  rfl

theorem gates_parallel {W V : Type} [DecidableEq W] [DecidableEq V]
    (p : Program W) (q : Program V) (i : ℕ) :
    gates (parallel p q) i =
      (gates p i).map (Gate.rename Function.Embedding.inl) ++
      (gates q i).map (Gate.rename Function.Embedding.inr) := by
  have eq (a : Layer W) (b : Layer V) :
      (parallelLayer a b).gates =
        a.gates.map (Gate.rename Function.Embedding.inl) ++
          b.gates.map (Gate.rename Function.Embedding.inr) := rfl
  induction i generalizing p q with
  | zero => cases p <;> cases q <;> simp [gates, parallel, eq, idle]
  | succ i ih =>
    cases p with
    | nil =>
      rw [Manuscript.Pair.nil_parallel_eq,rename_gates]
      rfl
    | cons l ps =>
      cases q with
      | nil =>
        rw [Manuscript.Pair.parallel_nil_eq,rename_gates]
        simp [gates,idle]
      | cons k qs => exact ih ps qs

theorem toffoli_rename {W V : Type} [DecidableEq W] [DecidableEq V]
    (e : W ↪ V) (a b t : W) (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t) :
    (toffoliLayers a b t ab at' bt).map (Layer.rename e) =
      toffoliLayers (e a) (e b) (e t) (e.injective.ne ab) (e.injective.ne at') (e.injective.ne bt) := by
  simp [toffoliLayers,cczLayers,cczClocks,Layer.rename,Gate.rename]

abbrev block (label : ℕ → α) (d p base : ℕ) := full label (d+1+p) base

private def leftEmbedding (label : ℕ → α) (d p base : ℕ) :
    (block label d p base).Wires ↪ (block label d (p+1) base).Wires :=
  Function.Embedding.inl.trans Function.Embedding.inl

private def rightEmbedding (label : ℕ → α) (d p base : ℕ) :
    (block label d p (base+2^(d+1+p))).Wires ↪ (block label d (p+1) base).Wires :=
  Function.Embedding.inr.trans Function.Embedding.inl

private theorem site_left (label : ℕ → α) (d p base j : ℕ) (left : j < 2^p) :
    site label d (p+1) base j =
      (site label d p base j).map (Layer.rename (leftEmbedding label d p base)) := by
  unfold site
  rw [toffoli_rename]
  simp only [ports,ite_eq_left left]
  rfl

private theorem site_right (label : ℕ → α) (d p base j : ℕ) (right : 2^p ≤ j) :
    site label d (p+1) base j =
      (site label d p (base+2^(d+1+p)) (j-2^p)).map
        (Layer.rename (rightEmbedding label d p base)) := by
  unfold site
  rw [toffoli_rename]
  simp only [ports,ite_eq_right right.not_gt]
  rfl

/-- One clock of one tree level, with sites in increasing left-to-right order. -/
def levelGates (label : ℕ → α) (d p base k : ℕ) :
    List (Gate (block label d p base).Wires) :=
  (List.range (2^p)).flatMap (fun j => gates (site label d p base j) k)

private theorem level_split (label : ℕ → α) (d p base k : ℕ) :
    levelGates label d (p+1) base k =
      (levelGates label d p base k).map (Gate.rename (leftEmbedding label d p base)) ++
      (levelGates label d p (base+2^(d+1+p)) k).map
        (Gate.rename (rightEmbedding label d p base)) := by
  unfold levelGates
  rw [pow_succ,Nat.mul_two,List.range_add,List.flatMap_append,List.flatMap_map]
  simp only [List.map_flatMap]
  congr 1
  · apply List.flatMap_congr
    intro j hj
    rw [site_left _ _ _ _ _ (List.mem_range.mp hj),rename_gates]
  · apply List.flatMap_congr
    intro j _
    change gates (site label d (p+1) base (2^p+j)) k = _
    rw [site_right _ _ _ _ _ (by omega),Nat.add_sub_cancel_left,rename_gates]

private theorem forest_clocks {α : Type*} (l r : AndTree α) (p : Program l.Wires)
    (q : Program r.Wires) (i : ℕ) :
    gates (parallel (parallel p q) ([] : Program Unit)) i =
      (gates p i).map (Gate.rename (Function.Embedding.inl.trans Function.Embedding.inl)) ++
      (gates q i).map (Gate.rename (Function.Embedding.inr.trans Function.Embedding.inl)) := by
  rw [gates_parallel,gates_parallel]
  simp [gates,idle,List.map_map,Function.comp_def,Manuscript.Pair.gate_rename_rename]

private theorem join_site (label : ℕ → α) (d base : ℕ) :
    AndTree.join (full label d base) (full label d (base+2^d)) = site label d 0 base 0 := rfl

theorem up_clock (label : ℕ → α) (d p base k : ℕ) (fits : k < toffoliDepth) :
    gates (block label d p base).up (toffoliDepth*d+k) = levelGates label d p base k := by
  induction p generalizing base with
  | zero =>
    let l := full label d base
    let r := full label d (base+2^d)
    let prev := parallel (parallel l.up r.up) ([] : Program Unit)
    have dep : depth prev = toffoliDepth*d := by
      simp [prev,parallel_depth,AndTree.depth_up,l,r,full_height,show depth ([] : Program Unit)=0 from rfl]
    change gates (prev ++ AndTree.join l r) _ = _
    rw [gates_append_right _ _ _ (by omega),dep, Nat.add_sub_cancel_left]
    simpa only [levelGates,pow_zero,show List.range 1=[0] from rfl,
      List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      congrArg (fun q => gates q k) (join_site label d base)
  | succ p ih =>
    let l := block label d p base
    let r := block label d p (base+2^(d+1+p))
    let prev := parallel (parallel l.up r.up) ([] : Program Unit)
    have dep : depth prev = toffoliDepth*(d+1+p) := by
      simp [prev,parallel_depth,AndTree.depth_up,l,r,block,full_height,show depth ([] : Program Unit)=0 from rfl]
    change gates (prev ++ AndTree.join l r) _ = _
    have inPrev : toffoliDepth*d+k < depth prev := by
      rw [dep]
      unfold toffoliDepth at fits ⊢
      omega
    rw [gates_append_left _ _ _ inPrev,level_split]
    exact (forest_clocks l r l.up r.up _).trans (congrArg₂ (· ++ ·)
      (congrArg (List.map (Gate.rename (leftEmbedding label d p base))) (ih base))
      (congrArg (List.map (Gate.rename (rightEmbedding label d p base))) (ih (base+2^(d+1+p)))))

theorem down_clock (label : ℕ → α) (d p base k : ℕ) (fits : k < toffoliDepth) :
    gates (block label d p base).down (toffoliDepth*p+k) = levelGates label d p base k := by
  induction p generalizing base with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add]
    let l := full label d base
    let r := full label d (base+2^d)
    have dep : depth (AndTree.join l r) = toffoliDepth := toffoliLayers_depth ..
    change gates (AndTree.join l r ++ parallel (parallel l.down r.down) ([] : Program Unit)) k = _
    rw [gates_append_left _ _ _ (by omega)]
    simpa only [levelGates,pow_zero,show List.range 1=[0] from rfl,
      List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      congrArg (fun q => gates q k) (join_site label d base)
  | succ p ih =>
    let l := block label d p base
    let r := block label d p (base+2^(d+1+p))
    have dep : depth (AndTree.join l r) = toffoliDepth := toffoliLayers_depth ..
    change gates (AndTree.join l r ++ parallel (parallel l.down r.down) ([] : Program Unit))
      (toffoliDepth*(p+1)+k) = _
    have eq : toffoliDepth*(p+1)+k-depth (AndTree.join l r) = toffoliDepth*p+k := by
      rw [dep,Nat.mul_succ]
      omega
    rw [gates_append_right _ _ _ (by rw [dep,Nat.mul_succ]; omega),eq,level_split]
    exact (forest_clocks l r l.down r.down _).trans (congrArg₂ (· ++ ·)
      (congrArg (List.map (Gate.rename (leftEmbedding label d p base))) (ih base))
      (congrArg (List.map (Gate.rename (rightEmbedding label d p base))) (ih (base+2^(d+1+p)))))

end DepthReduction.Uniform.ShorIntervalTreeClock

module

public import DepthReduction.Uniform.ShorOrdinaryZeroReadout

/-! # Ordinary native conjunction passes on the numbered Shor readout -/

@[expose] public section

namespace DepthReduction.Uniform.ShorOrdinaryZeroBody

open Circuit Circuit.NativeBank Exact.FanoutExpansion
open ShorCountingReadout (full full_height full_all numbered numbered_root)
open ShorIntervalTreeClock (gates ports ports_numbered ports_injective gates_parallel rename_gates)

set_option backward.isDefEq.respectTransparency false

section Local

variable {W : Type} [DecidableEq W]
variable (a b t : W) (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t)

/-- Split the single two-target fanout of the ten-clock Toffoli. -/
def ordinaryToffoliClocks : List (List (Gate W)) :=
  [[.H t, .cnot a b ab],
   [.S a, .cnot t b bt.symm],
   [.cnot b a ab.symm],
   [.cnot b t bt],
   [.T a, .T b, .T t],
   [.S b, .cnot t a at'.symm],
   [.T a, .cnot b t bt],
   [.S t, .cnot a b ab],
   [.S b, .cnot t a at'.symm],
   [.T a, .T b, .T t],
   [.H t]]

theorem ordinaryToffoliClocks_disjoint :
    ∀ gs ∈ ordinaryToffoliClocks a b t ab at' bt,
      gs.Pairwise (fun g h => Disjoint g.support h.support) := by
  intro gs hgs
  simp only [ordinaryToffoliClocks, List.mem_cons, List.not_mem_nil, or_false] at hgs
  rcases hgs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Gate.support, ab, ab.symm, at', at'.symm, bt, bt.symm]

def ordinaryToffoli : Program W :=
  (ordinaryToffoliClocks a b t ab at' bt).attach.map
    fun gs => ⟨gs.val, ordinaryToffoliClocks_disjoint a b t ab at' bt gs.val gs.property⟩

theorem ordinaryToffoli_depth : depth (ordinaryToffoli a b t ab at' bt) = 11 := by
  simp [ordinaryToffoli, depth, ordinaryToffoliClocks]

theorem ordinaryToffoli_gates (k : ℕ) :
    gates (ordinaryToffoli a b t ab at' bt) k =
      ((ordinaryToffoliClocks a b t ab at' bt)[k]?).getD [] := by
  by_cases hk : k < (ordinaryToffoliClocks a b t ab at' bt).length
  · simp [gates,ordinaryToffoli,List.getElem?_eq_getElem hk]
  · have fit : (ordinaryToffoli a b t ab at' bt).length ≤ k := by simpa [ordinaryToffoli] using Nat.le_of_not_gt hk
    simp [gates,List.getElem?_eq_none fit,List.getElem?_eq_none (Nat.le_of_not_gt hk),idle]

theorem ordinaryToffoli_ordinary : OrdinaryProgram (ordinaryToffoli a b t ab at' bt) := by
  intro l hl g hg
  obtain ⟨gs, _, rfl⟩ := List.mem_map.mp hl
  have side := gs.property
  simp only [ordinaryToffoliClocks, List.mem_cons, List.not_mem_nil, or_false] at side
  rcases side with h|h|h|h|h|h|h|h|h|h|h <;>
    change g ∈ gs.val at hg <;> rw [h] at hg <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;>
    aesop (add simp IsOrdinary)

theorem ordinaryToffoli_rename {V : Type} [DecidableEq V] (e : W ↪ V) :
    (ordinaryToffoli a b t ab at' bt).map (Layer.rename e) =
      ordinaryToffoli (e a) (e b) (e t) (e.injective.ne ab) (e.injective.ne at') (e.injective.ne bt) := by
  simp [ordinaryToffoli, ordinaryToffoliClocks, Layer.rename, Gate.rename]

private theorem splitFanout (distinct : a ≠ t) (ψ : Ket W) :
    sweep [.cnot b a ab.symm, .cnot b t bt] ψ =
      (Gate.fanout b {a,t} (by simp [ab.symm,bt])).act ψ := by
  funext x
  simp only [sweep_cons, sweep_nil, Gate.act]
  congr 1
  funext j
  by_cases ja : j = a <;> by_cases jt : j = t <;>
    simp_all [flipTargets, distinct.symm]

theorem ordinaryToffoli_exact (ψ : Ket W) :
    run (ordinaryToffoli a b t ab at' bt) ψ =
      run (toffoliLayers a b t ab at' bt) ψ := by
  have flatten : (ordinaryToffoli a b t ab at' bt).flatMap Layer.gates =
      (ordinaryToffoliClocks a b t ab at' bt).flatten := by
    simp [ordinaryToffoli, List.flatMap_def, List.map_map, Function.comp_def]
  rw [run_flatten, flatten, run_flatten]
  let head : List (Gate W) := [.H t, .cnot a b ab, .S a, .cnot t b bt.symm]
  let tail : List (Gate W) :=
    [.T a, .T b, .T t, .S b, .cnot t a at'.symm, .T a, .cnot b t bt,
      .S t, .cnot a b ab, .S b, .cnot t a at'.symm, .T a, .T b, .T t, .H t]
  change sweep (head ++ [.cnot b a ab.symm, .cnot b t bt] ++ tail) ψ =
    sweep (head ++ [.fanout b {a,t} (by simp [ab.symm,bt])] ++ tail) ψ
  rw [sweep_append, sweep_append, sweep_append, sweep_append, splitFanout a b t ab bt at']
  rfl

end Local

section Tree

variable {α : Type}

def join (l r : AndTree α) : Program (AndTree.node l r).Wires :=
  ordinaryToffoli (.inl (.inl l.root)) (.inl (.inr r.root)) (.inr ())
    (by simp) (by simp) (by simp)

def up : (t : AndTree α) → Program t.Wires
  | .leaf _ => []
  | .node l r => parallel (parallel (up l) (up r)) ([] : Program Unit) ++ join l r

def down : (t : AndTree α) → Program t.Wires
  | .leaf _ => []
  | .node l r => join l r ++ parallel (parallel (down l) (down r)) ([] : Program Unit)

theorem up_ordinary (t : AndTree α) : OrdinaryProgram (up t) := by
  induction t with
  | leaf => simp [up, OrdinaryProgram]
  | node l r hl hr =>
    exact ordinary_append (ordinary_parallel _ _ (ordinary_parallel _ _ hl hr)
      (by simp [OrdinaryProgram])) (ordinaryToffoli_ordinary _ _ _ _ _ _)

theorem down_ordinary (t : AndTree α) : OrdinaryProgram (down t) := by
  induction t with
  | leaf => simp [down, OrdinaryProgram]
  | node l r hl hr =>
    exact ordinary_append (ordinaryToffoli_ordinary _ _ _ _ _ _)
      (ordinary_parallel _ _ (ordinary_parallel _ _ hl hr) (by simp [OrdinaryProgram]))

theorem up_depth (t : AndTree α) : depth (up t) = 11*t.height := by
  induction t with
  | leaf => rfl
  | node l r hl hr =>
    change depth (parallel (parallel (up l) (up r)) ([] : Program Unit) ++ join l r) = _
    simp only [show ∀ p q : Program (AndTree.node l r).Wires,
      depth (p++q) = depth p + depth q from fun _ _ => List.length_append,
      join, ordinaryToffoli_depth, parallel_depth, hl, hr, AndTree.height]
    change max (max (11*l.height) (11*r.height)) 0 + 11 = _
    omega

theorem down_depth (t : AndTree α) : depth (down t) = 11*t.height := by
  induction t with
  | leaf => rfl
  | node l r hl hr =>
    change depth (join l r ++ parallel (parallel (down l) (down r)) ([] : Program Unit)) = _
    simp only [show ∀ p q : Program (AndTree.node l r).Wires,
      depth (p++q) = depth p + depth q from fun _ _ => List.length_append,
      join, ordinaryToffoli_depth, parallel_depth, hl, hr, AndTree.height]
    change 11 + max (max (11*l.height) (11*r.height)) 0 = _
    omega

private theorem join_run (l r : AndTree α) (ψ : Ket (AndTree.node l r).Wires) :
    run (join l r) ψ = run (AndTree.join l r) ψ := ordinaryToffoli_exact _ _ _ _ _ _ ψ

theorem up_basis (t : AndTree α) (x : α → Bool) :
    run (up t) (basis (t.loaded x)) = basis (t.raised x) := by
  induction t with
  | leaf => rfl
  | node l r hl hr =>
    rw [up,run_append,AndTree.loaded_node,tensor_basis,tensor_basis,parallel_run,
      parallel_run,run_nil,hl,hr,join_run]
    have h := AndTree.up_basis x (.node l r)
    rwa [AndTree.up,run_append,AndTree.loaded_node,tensor_basis,tensor_basis,
      parallel_run,parallel_run,run_nil,AndTree.up_basis,AndTree.up_basis] at h

theorem down_basis (t : AndTree α) (x : α → Bool) :
    run (down t) (basis (t.raised x)) = basis (t.loaded x) := by
  induction t with
  | leaf => rfl
  | node l r hl hr =>
    have joinBasis (v : (AndTree.node l r).Wires → Bool) :
        run (AndTree.join l r) (basis v) =
          basis (Function.update v (.inr ()) (xor (v (.inr ()))
            (v (.inl (.inl l.root)) && v (.inl (.inr r.root))))) := by
      exact Circuit.toffoliLayers_basis ..
    rw [down,run_append,join_run,joinBasis]
    have word : Function.update ((AndTree.node l r).raised x) (.inr ())
        (xor ((AndTree.node l r).raised x (.inr ()))
          ((AndTree.node l r).raised x (.inl (.inl l.root)) &&
            (AndTree.node l r).raised x (.inl (.inr r.root)))) =
        Sum.elim (Sum.elim (l.raised x) (r.raised x)) (fun _ => false) := by
      funext i
      rcases i with (i|i)|i
      · rfl
      · rfl
      · cases i
        simp [AndTree.raised, AndTree.raised_root]
    rw [word,tensor_basis,tensor_basis,parallel_run,parallel_run,run_nil,hl,hr,
      ← tensor_basis,← tensor_basis,AndTree.loaded_node]

def site (label : ℕ → α) (d p base j : ℕ) :
    Program (full label (d+1+p) base).Wires :=
  let f := ports label d p base j
  let e := ports_injective label d p base j
  ordinaryToffoli (f 0) (f 1) (f 2)
    (e.ne (by decide)) (e.ne (by decide)) (e.ne (by decide))

private theorem gates_append_left {W : Type} [DecidableEq W] (p q : Program W) (i : ℕ)
    (h : i < depth p) : gates (p++q) i = gates p i := by
  unfold gates
  rw [List.getElem?_append_left h]

private theorem gates_append_right {W : Type} [DecidableEq W] (p q : Program W) (i : ℕ)
    (h : depth p ≤ i) : gates (p++q) i = gates q (i-depth p) := by
  unfold gates
  rw [List.getElem?_append_right h]
  rfl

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
  rw [ordinaryToffoli_rename]
  simp only [ports,ite_eq_left left]
  rfl

private theorem site_right (label : ℕ → α) (d p base j : ℕ) (right : 2^p ≤ j) :
    site label d (p+1) base j =
      (site label d p (base+2^(d+1+p)) (j-2^p)).map
        (Layer.rename (rightEmbedding label d p base)) := by
  unfold site
  rw [ordinaryToffoli_rename]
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

private theorem forest_clocks {α : Type} (l r : AndTree α) (p : Program l.Wires)
    (q : Program r.Wires) (i : ℕ) :
    gates (parallel (parallel p q) ([] : Program Unit)) i =
      (gates p i).map (Gate.rename (Function.Embedding.inl.trans Function.Embedding.inl)) ++
      (gates q i).map (Gate.rename (Function.Embedding.inr.trans Function.Embedding.inl)) := by
  rw [gates_parallel,gates_parallel]
  simp [gates,idle,List.map_map,Function.comp_def,Manuscript.Pair.gate_rename_rename]

private theorem join_site (label : ℕ → α) (d base : ℕ) :
    join (full label d base) (full label d (base+2^d)) = site label d 0 base 0 := rfl

theorem up_clock (label : ℕ → α) (d p base k : ℕ) (fits : k < 11) :
    gates (up (block label d p base)) (11*d+k) = levelGates label d p base k := by
  induction p generalizing base with
  | zero =>
    let l := full label d base
    let r := full label d (base+2^d)
    let prev := parallel (parallel (up l) (up r)) ([] : Program Unit)
    have dep : depth prev = 11*d := by
      simp [prev,parallel_depth,up_depth,l,r,full_height,show depth ([] : Program Unit)=0 from rfl]
    change gates (prev ++ join l r) _ = _
    rw [gates_append_right _ _ _ (by omega),dep, Nat.add_sub_cancel_left]
    simpa only [levelGates,pow_zero,show List.range 1=[0] from rfl,
      List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      congrArg (fun q => gates q k) (join_site label d base)
  | succ p ih =>
    let l := block label d p base
    let r := block label d p (base+2^(d+1+p))
    let prev := parallel (parallel (up l) (up r)) ([] : Program Unit)
    have dep : depth prev = 11*(d+1+p) := by
      simp [prev,parallel_depth,up_depth,l,r,block,full_height,show depth ([] : Program Unit)=0 from rfl]
    change gates (prev ++ join l r) _ = _
    have inPrev : 11*d+k < depth prev := by
      rw [dep]
      omega
    rw [gates_append_left _ _ _ inPrev,level_split]
    exact (forest_clocks l r (up l) (up r) _).trans (congrArg₂ (· ++ ·)
      (congrArg (List.map (Gate.rename (leftEmbedding label d p base))) (ih base))
      (congrArg (List.map (Gate.rename (rightEmbedding label d p base))) (ih (base+2^(d+1+p)))))

theorem down_clock (label : ℕ → α) (d p base k : ℕ) (fits : k < 11) :
    gates (down (block label d p base)) (11*p+k) = levelGates label d p base k := by
  induction p generalizing base with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add]
    let l := full label d base
    let r := full label d (base+2^d)
    have dep : depth (join l r) = 11 := ordinaryToffoli_depth _ _ _ _ _ _
    change gates (join l r ++ parallel (parallel (down l) (down r)) ([] : Program Unit)) k = _
    rw [gates_append_left _ _ _ (by omega)]
    simpa only [levelGates,pow_zero,show List.range 1=[0] from rfl,
      List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      congrArg (fun q => gates q k) (join_site label d base)
  | succ p ih =>
    let l := block label d p base
    let r := block label d p (base+2^(d+1+p))
    have dep : depth (join l r) = 11 := ordinaryToffoli_depth _ _ _ _ _ _
    change gates (join l r ++ parallel (parallel (down l) (down r)) ([] : Program Unit))
      (11*(p+1)+k) = _
    have eq : 11*(p+1)+k-depth (join l r) = 11*p+k := by
      rw [dep,Nat.mul_succ]
      omega
    rw [gates_append_right _ _ _ (by rw [dep,Nat.mul_succ]; omega),eq,level_split]
    exact (forest_clocks l r (down l) (down r) _).trans (congrArg₂ (· ++ ·)
      (congrArg (List.map (Gate.rename (leftEmbedding label d p base))) (ih base))
      (congrArg (List.map (Gate.rename (rightEmbedding label d p base))) (ih (base+2^(d+1+p)))))

end Tree

open ShorOrdinaryZeroReadout (treeHeight width workWidth)
open Exact.SmallArithmetic (Logical)

abbrev sourceTree (n : ℕ) := full id (treeHeight n) 0

def chart (n : ℕ) : (Logical n ⊕ (sourceTree n).Wires) ≃ Fin (width n) :=
  (Equiv.sumCongr (Equiv.refl _) (numbered id (treeHeight n) 0)).trans
    (ShorOrdinaryZeroReadout.layout n)

def upProgram (n : ℕ) : Program (Fin (width n)) :=
  (up (sourceTree n)).map (Layer.rename
    (Function.Embedding.inr.trans (chart n).toEmbedding))

def downProgram (n : ℕ) : Program (Fin (width n)) :=
  (down (sourceTree n)).map (Layer.rename
    (Function.Embedding.inr.trans (chart n).toEmbedding))

theorem upProgram_depth (n : ℕ) : depth (upProgram n) = 11 * treeHeight n := by
  change ((up (sourceTree n)).map _).length = _
  rw [List.length_map]
  change depth (up (sourceTree n)) = _
  rw [up_depth, full_height]

theorem downProgram_depth (n : ℕ) : depth (downProgram n) = 11 * treeHeight n := by
  change ((down (sourceTree n)).map _).length = _
  rw [List.length_map]
  change depth (down (sourceTree n)) = _
  rw [down_depth, full_height]

theorem upProgram_ordinary (n : ℕ) : OrdinaryProgram (upProgram n) :=
  ordinary_rename _ (up_ordinary _)

theorem downProgram_ordinary (n : ℕ) : OrdinaryProgram (downProgram n) :=
  ordinary_rename _ (down_ordinary _)

def levelEmbedding (n h : ℕ) (fits : h = treeHeight n) :
    (full id h 0).Wires ↪ Fin (width n) := by
  subst h
  exact Function.Embedding.inr.trans (chart n).toEmbedding

theorem levelEmbedding_val (n h : ℕ) (fits : h = treeHeight n) (w : (full id h 0).Wires) :
    (levelEmbedding n h fits w).val = n+1+(numbered id h 0 w).val := by
  subst h
  exact ShorOrdinaryZeroReadout.layout_work n _

def sitePort (n d p j : ℕ) (fits : d+1+p = treeHeight n) (i : Fin 3) : Fin (width n) :=
  levelEmbedding n (d+1+p) fits (ports id d p 0 j i)

theorem sitePort_val (n d p j : ℕ) (fits : d+1+p = treeHeight n) (i : Fin 3) :
    (sitePort n d p j fits i).val =
      n+1+ShorIntervalTreeClock.subtreeOffset d p j+ShorIntervalTreeClock.localPort d i := by
  rw [sitePort,levelEmbedding_val,ports_numbered]
  omega

theorem sitePort_injective (n d p j : ℕ) (fits : d+1+p = treeHeight n) :
    Function.Injective (sitePort n d p j fits) :=
  (levelEmbedding n _ fits).injective.comp (ports_injective id d p 0 j)

def levelClock (n d p k : ℕ) (fits : d+1+p = treeHeight n) : List (Gate (Fin (width n))) :=
  (List.range (2^p)).flatMap fun j =>
    let f := sitePort n d p j fits
    let e := sitePort_injective n d p j fits
    ((ordinaryToffoliClocks (f 0) (f 1) (f 2)
      (e.ne (by decide)) (e.ne (by decide)) (e.ne (by decide)))[k]?).getD []

private theorem levelClock_eq (n d p k : ℕ) (fits : d+1+p = treeHeight n) :
    (levelGates id d p 0 k).map (Gate.rename (levelEmbedding n _ fits)) =
      levelClock n d p k fits := by
  unfold levelClock levelGates
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro j _
  rw [← rename_gates,site,ordinaryToffoli_rename,ordinaryToffoli_gates]
  rfl

theorem upProgram_clock (n d p k : ℕ) (fits : d+1+p = treeHeight n) (inClock : k < 11) :
    gates (upProgram n) (11*d+k) = levelClock n d p k fits := by
  rw [← levelClock_eq,upProgram,rename_gates]
  have h := up_clock id d p 0 k inClock
  unfold block at h
  have move (h : ℕ) (eq : h = treeHeight n) (i : ℕ) :
      (gates (up (full id h 0)) i).map (Gate.rename (levelEmbedding n h eq)) =
        (gates (up (sourceTree n)) i).map (Gate.rename
          (Function.Embedding.inr.trans (chart n).toEmbedding)) := by
    subst h
    rfl
  rw [← move _ fits,h]

theorem downProgram_clock (n d p k : ℕ) (fits : d+1+p = treeHeight n) (inClock : k < 11) :
    gates (downProgram n) (11*p+k) = levelClock n d p k fits := by
  rw [← levelClock_eq,downProgram,rename_gates]
  have h := down_clock id d p 0 k inClock
  unfold block at h
  have move (h : ℕ) (eq : h = treeHeight n) (i : ℕ) :
      (gates (down (full id h 0)) i).map (Gate.rename (levelEmbedding n h eq)) =
        (gates (down (sourceTree n)) i).map (Gate.rename
          (Function.Embedding.inr.trans (chart n).toEmbedding)) := by
    subst h
    rfl
  rw [← move _ fits,h]

open ShorOrdinaryZeroReadout (loadProgram maskProgram rootCopy)
open Exact.SmallArithmetic (zeroWord zeroTest toggleWord)

/-- The complete ordinary source, with one dirty target and clean tree
work. The same load and mask are used to erase their own changes. -/
def program (n : ℕ) : Program (Fin (width n)) :=
  loadProgram n ++ maskProgram n ++ upProgram n ++ rootCopy n ++
    downProgram n ++ maskProgram n ++ loadProgram n

theorem program_depth (n : ℕ) : depth (program n) = 22*treeHeight n+15 := by
  simp only [program,show ∀ p q : Program (Fin (width n)), depth (p++q) =
    depth p + depth q from fun _ _ => List.length_append,upProgram_depth,downProgram_depth,
    ShorOrdinaryZeroReadout.load_depth,ShorOrdinaryZeroReadout.mask_depth,
    ShorOrdinaryZeroReadout.rootCopy_depth]
  omega

theorem program_width (n : ℕ) : width n ≤ 5*(n+1) := ShorOrdinaryZeroReadout.width_le n

theorem program_ordinary (n : ℕ) : OrdinaryProgram (program n) := by
  unfold program
  apply ordinary_append
  · apply ordinary_append
    · apply ordinary_append
      · apply ordinary_append
        · apply ordinary_append
          · exact ordinary_append (ShorOrdinaryZeroReadout.load_ordinary n)
              (ShorOrdinaryZeroReadout.mask_ordinary n)
          · exact upProgram_ordinary n
        · exact ShorOrdinaryZeroReadout.rootCopy_ordinary n
      · exact downProgram_ordinary n
    · exact ShorOrdinaryZeroReadout.mask_ordinary n
  · exact ShorOrdinaryZeroReadout.load_ordinary n

private theorem relabel_basis {A B : Type} (e : A ≃ B) (x : A → Bool) :
    relabel e (basis x) = basis (x ∘ e.symm) := by
  classical
  funext y
  have test : y ∘ e = x ↔ y = x ∘ e.symm := by
    constructor
    · intro h
      funext i
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun h (e.symm i)
    · rintro rfl
      funext i
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
  simp [relabel,basis,test]

private theorem basis_pullback {A : Type} (f : (A → Bool) → A → Bool)
    (inv : Function.Involutive f) (x : A → Bool) :
    basis x ∘ f = basis (f x) := by
  classical
  funext y
  have eq : f y = x ↔ y = f x :=
    ⟨fun h => by rw [← h, inv], fun h => by rw [h, inv]⟩
  simp [basis,Function.comp_apply,eq]

theorem upProgram_basis (n : ℕ) (u : Logical n → Bool) (x : ℕ → Bool) :
    run (upProgram n) (relabel (chart n) (basis (Sum.elim u ((sourceTree n).loaded x)))) =
      relabel (chart n) (basis (Sum.elim u ((sourceTree n).raised x))) := by
  rw [upProgram,← Manuscript.Pair.map_rename_rename,← Manuscript.Pair.nil_parallel_eq,
    rename_run,tensor_basis,parallel_run,run_nil,up_basis,← tensor_basis]

theorem downProgram_basis (n : ℕ) (u : Logical n → Bool) (x : ℕ → Bool) :
    run (downProgram n) (relabel (chart n) (basis (Sum.elim u ((sourceTree n).raised x)))) =
      relabel (chart n) (basis (Sum.elim u ((sourceTree n).loaded x))) := by
  rw [downProgram,← Manuscript.Pair.map_rename_rename,← Manuscript.Pair.nil_parallel_eq,
    rename_run,tensor_basis,parallel_run,run_nil,down_basis,← tensor_basis]

private theorem chart_root (n : ℕ) :
    chart n (.inr (sourceTree n).root) = ShorOrdinaryZeroReadout.rootPort n := by
  apply Fin.ext
  change (ShorOrdinaryZeroReadout.layout n (.inr (numbered id (treeHeight n) 0
    (sourceTree n).root))).val = _
  rw [ShorOrdinaryZeroReadout.layout_work,numbered_root]
  rfl

private theorem chart_target (n : ℕ) :
    chart n (.inl (.inr ())) = ShorOrdinaryZeroReadout.targetPort n := by
  apply Fin.ext
  exact ShorOrdinaryZeroReadout.layout_target n

theorem rootCopy_basis (n : ℕ) (u : Logical n → Bool) (x : ℕ → Bool) :
    run (rootCopy n) (relabel (chart n) (basis (Sum.elim u ((sourceTree n).raised x)))) =
      relabel (chart n) (basis (Sum.elim (toggleWord u ((sourceTree n).all x))
        ((sourceTree n).raised x))) := by
  let c := ShorOrdinaryZeroReadout.rootPort n
  let t := ShorOrdinaryZeroReadout.targetPort n
  have disjoint : c ∉ ({t} : Finset (Fin (width n))) := by
    change ShorOrdinaryZeroReadout.rootPort n ∉ ({ShorOrdinaryZeroReadout.targetPort n} : Finset _)
    rw [← chart_root n, ← chart_target n]
    simp
  rw [ShorOrdinaryZeroReadout.rootCopy_exact,relabel_basis,basis_pullback
    (flipTargets c {t}) (flipTargets_twice c {t} disjoint),relabel_basis]
  congr 1
  funext y
  obtain ⟨j,rfl⟩ := (chart n).surjective y
  rcases j with (i|u')|w
  · simp [t,← chart_target n,flipTargets,toggleWord]
  · cases u'
    simp [c,t,← chart_root n,← chart_target n,flipTargets,toggleWord,AndTree.raised_root]
  · simp [t,← chart_target n,flipTargets]

/-- The placed tree, root copy and inverse tree leave precisely the
loaded work state while XORing the full conjunction into the target. -/
theorem body_basis (n : ℕ) (u : Logical n → Bool) (x : ℕ → Bool) :
    run (upProgram n ++ rootCopy n ++ downProgram n)
        (relabel (chart n) (basis (Sum.elim u ((sourceTree n).loaded x)))) =
      relabel (chart n) (basis (Sum.elim (toggleWord u ((sourceTree n).all x))
        ((sourceTree n).loaded x))) := by
  rw [run_append,run_append,upProgram_basis,rootCopy_basis,downProgram_basis]

open ShorOrdinaryZeroReadout (layout leaf leafAt leafAt_origin leafEmbedding loadOrigin)

private theorem originRange (h b : ℕ) (w : (full id h b).Wires) (j : ℕ)
    (hj : (full id h b).origin w = some j) : b ≤ j ∧ j < b+2^h := by
  induction h generalizing b with
  | zero =>
    have e : b = j := Option.some.inj hj
    simp [← e]
  | succ h ih =>
    rcases w with (w|w)|w
    · have h' := ih b w hj
      rw [pow_succ]
      omega
    · have h' := ih (b+2^h) w hj
      rw [pow_succ]
      omega
    · contradiction

private theorem originUnique (h b : ℕ) (w v : (full id h b).Wires) (j : ℕ)
    (hw : (full id h b).origin w = some j) (hv : (full id h b).origin v = some j) : w = v := by
  induction h generalizing b with
  | zero => cases w; cases v; rfl
  | succ h ih =>
    rcases w with (w|w)|w <;> rcases v with (v|v)|v
    · exact congrArg Sum.inl (congrArg Sum.inl (ih b w v hw hv))
    · have left := originRange h b w j hw
      have right := originRange h (b+2^h) v j hv
      omega
    · contradiction
    · have left := originRange h b v j hv
      have right := originRange h (b+2^h) w j hw
      omega
    · exact congrArg Sum.inl (congrArg Sum.inr (ih (b+2^h) w v hw hv))
    · contradiction
    · contradiction
    · contradiction
    · contradiction

private theorem leafRange_iff (n : ℕ) (w : (sourceTree n).Wires) :
    (∃ i : Fin (2^treeHeight n), leafAt (treeHeight n) i = w) ↔
      ∃ j, (sourceTree n).origin w = some j := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.val,leafAt_origin _ i⟩
  · rintro ⟨j,h⟩
    have le := (originRange (treeHeight n) 0 w j h).2
    exact ⟨⟨j,by simpa using le⟩,originUnique _ _ _ _ j (leafAt_origin _ _) h⟩

private def labels (n : ℕ) (x : Logical n → Bool) (j : ℕ) : Bool :=
  if hj : j<n then x (.inl ⟨j,hj⟩) else false

private theorem originChart (n : ℕ) (w : (sourceTree n).Wires) :
    loadOrigin n (numbered id (treeHeight n) 0 w) =
      ((sourceTree n).origin w).bind
        (fun j => if hj : j<n then some (.inl ⟨j,hj⟩) else none) := by
  rw [ShorOrdinaryZeroReadout.loadOrigin_eq]
  split
  · rename_i h
    have e : leafAt (treeHeight n)
        ⟨h.choose.val,h.choose.isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩ = w :=
      (numbered id (treeHeight n) 0).injective h.choose_spec
    have tag := congrArg (sourceTree n).origin e
    rw [leafAt_origin] at tag
    rw [← tag]
    simp [h.choose.isLt]
  · rename_i absent
    cases how : (sourceTree n).origin w with
    | none => rfl
    | some j =>
      by_cases hj : j<n
      · exfalso
        refine absent ⟨⟨j,hj⟩, ?_⟩
        exact congrArg (numbered id (treeHeight n) 0)
          (originUnique _ _ _ _ j (leafAt_origin _ _) how)
      · simp [hj]

private theorem relabel_twice {A B C : Type} (e : A ≃ B) (f : B ≃ C) (ψ : Ket A) :
    relabel f (relabel e ψ) = relabel (e.trans f) ψ := rfl

private theorem load_basis (n : ℕ) (x : Logical n → Bool) :
    run (loadProgram n) (relabel (chart n) (basis (Sum.elim x (fun _ => false)))) =
      relabel (chart n) (basis (Sum.elim x ((sourceTree n).loaded (labels n x)))) := by
  let e := Equiv.sumCongr (Equiv.refl (Logical n)) (numbered id (treeHeight n) 0)
  rw [show chart n = e.trans (layout n) from rfl,← relabel_twice,
    ShorOrdinaryZeroReadout.load_exact,← relabel_twice]
  apply congrArg (relabel (layout n))
  rw [relabel_basis,basis_pullback (Scatter.copyWord (loadOrigin n)) (Scatter.copy_twice _),
    relabel_basis]
  apply congrArg basis
  funext y
  obtain ⟨j,rfl⟩ := e.surjective y
  have blank : (Sum.elim x (fun _ => false)) ∘ e.symm =
      Sum.elim x (fun _ => false) := by
    funext j
    cases j <;> rfl
  rw [blank,Function.comp_apply,Equiv.symm_apply_apply]
  rcases j with u|w
  · rfl
  · change xor false ((loadOrigin n (numbered id (treeHeight n) 0 w)).map x |>.getD false) =
      (sourceTree n).loaded (labels n x) w
    rw [originChart]
    cases hw : (sourceTree n).origin w with
    | none => simp [AndTree.loaded,hw]
    | some l =>
      by_cases hl : l<n <;> simp [AndTree.loaded,hw,labels,hl]

private theorem isLeaf_chart (n : ℕ) (v : Logical n ⊕ (sourceTree n).Wires) :
    (∃ i, leafEmbedding n i = chart n v) ↔
      (Sum.elim (fun _ : Logical n => False) (fun w : (sourceTree n).Wires =>
        ∃ j, (sourceTree n).origin w = some j) v) := by
  have same (i : Fin (2^treeHeight n)) :
      leafEmbedding n i = chart n (.inr (leafAt _ i)) := rfl
  cases v with
  | inl v =>
    simp only [same, (chart n).injective.eq_iff, Sum.inr_ne_inl, exists_false, Sum.elim_inl]
  | inr w =>
    simp only [same, (chart n).injective.eq_iff, Sum.inr.injEq, Sum.elim_inr]
    exact leafRange_iff _ _

private def maskBits (n : ℕ) (v : Fin (width n) → Bool) (j : Fin (width n)) : Bool :=
  if ∃ i, leafEmbedding n i = j then !v j else v j

private theorem maskBasis (n : ℕ) (v : Fin (width n) → Bool) :
    run (maskProgram n) (basis v) = basis (maskBits n v) := by
  let e := Manuscript.Pair.placeEquiv (leafEmbedding n)
  have changeBasis : relabel e (basis (v ∘ e)) = basis v := by
    rw [relabel_basis]
    apply congrArg basis
    funext j
    simp [Function.comp_apply]
  rw [← changeBasis,ShorOrdinaryZeroReadout.mask_exact]
  have rv : (basis (v ∘ e) ∘ fun x => Sum.elim (fun i => !x (.inl i)) (x ∘ Sum.inr)) =
      basis (Sum.elim (fun i => !v (e (.inl i))) (fun j => v (e (.inr j)))) := by
    rw [basis_pullback]
    · apply congrArg basis
      funext j
      cases j <;> rfl
    · intro x
      funext j
      cases j <;> simp [Function.comp_apply]
  rw [rv,relabel_basis]
  congr 1
  funext j
  obtain ⟨k,rfl⟩ := e.surjective j
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  rcases k with i|i
  · have exists' : ∃ z, leafEmbedding n z = e (.inl i) := ⟨i,rfl⟩
    simp [maskBits,exists']
  · have outside : ¬∃ z, leafEmbedding n z = e (.inr i) := by
      rintro ⟨z,h⟩
      change e (.inl z) = e (.inr i) at h
      exact Sum.inl_ne_inr (e.injective h)
    simp [maskBits,outside]

private theorem mask_chart (n : ℕ) (u : Logical n → Bool) (x : ℕ → Bool) :
    run (maskProgram n) (relabel (chart n) (basis (Sum.elim u ((sourceTree n).loaded x)))) =
      relabel (chart n) (basis (Sum.elim u ((sourceTree n).loaded (!x ·)))) := by
  rw [relabel_basis,maskBasis,relabel_basis]
  congr 1
  funext j
  obtain ⟨v,rfl⟩ := (chart n).surjective j
  rcases v with u|w
  · have no : ¬∃ i, leafEmbedding n i = chart n (.inl u) :=
      fun h => (isLeaf_chart n (.inl u)).mp h
    simp [maskBits,no,Function.comp_apply]
  · cases h : (sourceTree n).origin w with
    | none =>
      have no : ¬∃ i, leafEmbedding n i = chart n (.inr w) := by
        intro hit
        obtain ⟨j,hj⟩ := (isLeaf_chart n (.inr w)).mp hit
        simp [h] at hj
      simp [maskBits,no,Function.comp_apply,AndTree.loaded,h]
    | some j =>
      have yes : ∃ i, leafEmbedding n i = chart n (.inr w) :=
        (isLeaf_chart n (.inr w)).mpr ⟨j,h⟩
      simp [maskBits,yes,Function.comp_apply,AndTree.loaded,h]

private theorem labels_toggle (n : ℕ) (x : Logical n → Bool) (b : Bool) :
    labels n (toggleWord x b) = labels n x := by
  funext j
  by_cases h : j<n <;> simp [labels,h,toggleWord]

private theorem source_all (n : ℕ) (x : Logical n → Bool) :
    (sourceTree n).all (!labels n x ·) = decide (∀ i : Fin n, x (.inl i) = false) := by
  apply Bool.eq_iff_iff.mpr
  rw [full_all,decide_eq_true_eq]
  constructor
  · intro h i
    have h' := h i.val (i.isLt.trans_le (Nat.le_pow_clog (by decide) _))
    simpa [labels,i.isLt] using h'
  · intro h j hj
    by_cases small : j<n
    · simpa [labels,small] using h ⟨j,small⟩
    · simp [labels,small]

/-- Every input basis word, including its dirty target, receives phase
one and all the tree workspace returns to zero. -/
theorem program_basis (n : ℕ) (x : Logical n → Bool) :
    run (program n) (relabel (chart n) (basis (Sum.elim x (fun _ => false)))) =
      relabel (chart n) (basis (Sum.elim (zeroWord x) (fun _ => false))) := by
  simp only [program,run_append]
  rw [load_basis,mask_chart,upProgram_basis,rootCopy_basis,downProgram_basis,mask_chart]
  simp only [Bool.not_not]
  rw [source_all]
  change run (loadProgram n) (relabel (chart n) (basis (Sum.elim (zeroWord x)
    ((sourceTree n).loaded (labels n x))))) = _
  rw [← show labels n (zeroWord x) = labels n x from labels_toggle _ _ _,← load_basis]
  rw [← run_append,chart,← relabel_twice,ShorOrdinaryZeroReadout.load_twice]

private theorem zero_basis (n : ℕ) (x : Logical n → Bool) :
    zeroTest (basis x) = basis (zeroWord x) := by
  apply basis_pullback
  intro x
  funext j
  cases j with
  | inl i => rfl
  | inr i =>
    let b := decide (∀ i : Fin n, x (.inl i) = false)
    change xor (xor (x (.inr i)) b) b = x (.inr i)
    simp

private def cleanChart (n : ℕ) : Ket (Logical n) →ₗ[ℂ] Ket (Fin (width n)) where
  toFun := fun ψ => relabel (chart n) (cleanInput ψ)
  map_add' x y := by
    funext j
    by_cases h : ∀ a : (sourceTree n).Wires, j (chart n (.inr a)) = false <;>
      simp [relabel,cleanInput,h,Function.comp_def]
  map_smul' c x := by
    funext j
    by_cases h : ∀ a : (sourceTree n).Wires, j (chart n (.inr a)) = false <;>
      simp [relabel,cleanInput,h,Function.comp_def]

/-- The numbered ordinary program implements the all-zero XOR on
arbitrary logical kets with clean scratch and exact absolute phase. -/
theorem program_exact_chart (n : ℕ) (ψ : Ket (Logical n)) :
    run (program n) (relabel (chart n) (cleanInput ψ)) =
      relabel (chart n) (cleanInput (zeroTest ψ)) := by
  classical
  let zeroLinear : Ket (Logical n) →ₗ[ℂ] Ket (Logical n) :=
    ⟨⟨zeroTest,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  have expand : ψ = ∑ x, ψ x • basis x := by
    funext y
    simp [basis, Finset.sum_apply, mul_ite]
  rw [← linearRun_apply]
  change ((linearRun (program n)).comp (cleanChart n)) ψ =
    ((cleanChart n).comp zeroLinear) ψ
  rw [expand,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul,map_smul]
  congr 1
  change linearRun (program n) (relabel (chart n) (cleanInput (basis x))) =
    relabel (chart n) (cleanInput (zeroTest (basis x)))
  rw [linearRun_apply,zero_basis,clean_tensor,clean_tensor,← tensor_basis,← tensor_basis]
  exact program_basis n x

private theorem chart_clean (n : ℕ) (ψ : Ket (Logical n)) :
    relabel (chart n) (cleanInput ψ) = relabel (layout n) (cleanInput ψ) := by
  let e := Equiv.sumCongr (Equiv.refl (Logical n)) (numbered id (treeHeight n) 0)
  rw [show chart n = e.trans (layout n) from rfl,← relabel_twice]
  apply congrArg (relabel (layout n))
  funext y
  have work : (∀ i, y (.inr (numbered id (treeHeight n) 0 i)) = false) ↔
      ∀ i, y (.inr i) = false :=
    ⟨fun h i => by obtain ⟨j,rfl⟩ := (numbered id (treeHeight n) 0).surjective i; exact h j,
      fun h i => h _⟩
  simp [relabel,cleanInput,e,Function.comp_def,work]

theorem program_exact (n : ℕ) (ψ : Ket (Logical n)) :
    run (program n) (relabel (layout n) (cleanInput ψ)) =
      relabel (layout n) (cleanInput (zeroTest ψ)) := by
  simpa only [chart_clean] using program_exact_chart n ψ

end DepthReduction.Uniform.ShorOrdinaryZeroBody

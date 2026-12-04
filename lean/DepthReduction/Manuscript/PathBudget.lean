module

public import DepthReduction.Manuscript.WeightedRetime

/-! # Compositional certificates for physical T counts on paths -/

@[expose] public section

namespace DepthReduction.Manuscript.PathBudget

open Circuit WeightedRetime

variable {W : Type} [DecidableEq W]

def charge (g : Gate W) : ℕ := if tGate g then 1 else 0

/-- Across a clock, every wire counter is monotone. At each gate the
counter at every output port pays for the largest incoming path. -/
structure Clock (l : Layer W) (a b : W → ℕ) : Prop where
  mono : ∀ i, a i ≤ b i
  gate : ∀ g ∈ l.gates, ∀ x ∈ g.support, ∀ y ∈ g.support, a x+charge g ≤ b y

inductive Bound : Program W → (W → ℕ) → (W → ℕ) → Prop where
  | nil {a b} (h : ∀ i, a i ≤ b i) : Bound [] a b
  | cons {a b c l p} : Clock l a b → Bound p b c → Bound (l::p) a c

theorem bound_mono {p : Program W} {a b : W → ℕ} (h : Bound p a b) (i : W) : a i ≤ b i := by
  induction h with
  | nil h => exact h i
  | cons h _ ih => exact (h.mono i).trans ih

theorem weaken {p : Program W} {a b c d : W → ℕ}
    (h : Bound p a b) (ha : ∀ i, c i ≤ a i) (hb : ∀ i, b i ≤ d i) : Bound p c d := by
  induction h generalizing c d with
  | nil h => exact .nil (fun i => (ha i).trans ((h i).trans (hb i)))
  | cons h _ ih =>
    exact .cons ⟨fun i => (ha i).trans (h.mono i),
      fun g hg x hx y hy => (Nat.add_le_add_right (ha x) _).trans (h.gate g hg x hx y hy)⟩
      (ih (fun _ => le_rfl) hb)

theorem append {p q : Program W} {a b c : W → ℕ}
    (hp : Bound p a b) (hq : Bound q b c) : Bound (p++q) a c := by
  induction hp with
  | nil h => exact weaken hq h (fun _ => le_rfl)
  | cons h _ ih => exact .cons h (ih hq)

theorem translate {p : Program W} {a b : W → ℕ} (h : Bound p a b) (n : ℕ) :
    Bound p (fun i => a i+n) (fun i => b i+n) := by
  induction h with
  | nil h => exact .nil (fun i => Nat.add_le_add_right (h i) n)
  | cons h _ ih =>
    refine .cons ⟨fun i => Nat.add_le_add_right (h.mono i) n,fun g hg x hx y hy => ?_⟩ ih
    rw [Nat.add_right_comm]
    exact Nat.add_le_add_right (h.gate g hg x hx y hy) n

theorem append_uniform {p q : Program W} {a b : ℕ}
    (hp : Bound p (fun _ => 0) (fun _ => a)) (hq : Bound q (fun _ => 0) (fun _ => b)) :
    Bound (p++q) (fun _ => 0) (fun _ => a+b) := by
  apply append hp
  simpa only [Nat.zero_add,Nat.add_comm b] using translate hq a

theorem noT {p : Program W} (h : GeneralClifford.IsClifford p) :
    Bound p (fun _ => 0) (fun _ => 0) := by
  induction p with
  | nil => exact .nil (fun _ => le_rfl)
  | cons l p ih =>
    refine .cons ⟨fun _ => le_rfl,fun g hg _ _ _ _ => ?_⟩
      (ih (fun r hr => h r (List.mem_cons_of_mem _ hr)))
    have hg' := h l List.mem_cons_self g hg
    cases g <;> simp_all [charge,tGate]

theorem depth_bound (p : Program W) : Bound p (fun _ => 0) (fun _ => p.length) := by
  induction p with
  | nil => exact .nil (fun _ => le_rfl)
  | cons l p ih =>
    have h : Bound [l] (fun _ => 0) (fun _ => 1) := by
      refine .cons ⟨fun _ => Nat.zero_le _,fun g _ _ _ _ _ => ?_⟩ (.nil (fun _ => le_rfl))
      unfold charge
      split <;> omega
    simpa [Nat.add_comm] using append_uniform h ih

theorem charge_rename {V : Type} [DecidableEq V] (e : W ↪ V) (g : Gate W) :
    charge (g.rename e) = charge g := by cases g <;> rfl

private theorem clock_parallel {V : Type} [DecidableEq V] {l : Layer W} {r : Layer V}
    {a b : W → ℕ} {c d : V → ℕ} (h : Clock l a b) (j : Clock r c d) :
    Clock (parallelLayer l r) (Sum.elim a c) (Sum.elim b d) := by
  refine ⟨fun i => ?_,fun g hg x hx y hy => ?_⟩
  · cases i with
    | inl i => exact h.mono i
    | inr i => exact j.mono i
  · rcases List.mem_append.mp hg with hg|hg
    · change g ∈ l.gates.map (Gate.rename Function.Embedding.inl) at hg
      obtain ⟨g,sourceMem,rfl⟩ := List.mem_map.mp hg
      rw [Gate.support_rename,Finset.mem_map] at hx hy
      obtain ⟨x,hx,rfl⟩ := hx
      obtain ⟨y,hy,rfl⟩ := hy
      rw [charge_rename]
      exact h.gate g sourceMem x hx y hy
    · change g ∈ r.gates.map (Gate.rename Function.Embedding.inr) at hg
      obtain ⟨g,sourceMem,rfl⟩ := List.mem_map.mp hg
      rw [Gate.support_rename,Finset.mem_map] at hx hy
      obtain ⟨x,hx,rfl⟩ := hx
      obtain ⟨y,hy,rfl⟩ := hy
      rw [charge_rename]
      exact j.gate g sourceMem x hx y hy

theorem parallel_bound {V : Type} [DecidableEq V] {p : Program W} {q : Program V}
    {a b : W → ℕ} {c d : V → ℕ} (h : Bound p a b) (j : Bound q c d) :
    Bound (parallel p q) (Sum.elim a c) (Sum.elim b d) := by
  have idleL {q : Program V} {c d : V → ℕ} (j : Bound q c d) (a : W → ℕ) :
      Bound (q.map (parallelLayer idle)) (Sum.elim a c) (Sum.elim a d) := by
    induction j with
    | nil h => exact .nil (by rintro (i|i); exact le_rfl; exact h i)
    | cons k _ ih => exact .cons (clock_parallel ⟨fun _ => le_rfl,by simp [idle]⟩ k) ih
  have idleR {p : Program W} {a b : W → ℕ} (h : Bound p a b) (c : V → ℕ) :
      Bound (p.map (parallelLayer · idle)) (Sum.elim a c) (Sum.elim b c) := by
    induction h with
    | nil h => exact .nil (by rintro (i|i); exact h i; exact le_rfl)
    | cons k _ ih => exact .cons (clock_parallel k ⟨fun _ => le_rfl,by simp [idle]⟩) ih
  induction h generalizing q c d with
  | @nil a b h =>
    exact weaken (idleL j a) (fun _ => le_rfl) (by rintro (i|i); exact h i; exact le_rfl)
  | @cons a m b l p k h ih =>
    cases j with
    | nil j =>
      have r := idleR (.cons k h) c
      exact weaken r (fun _ => le_rfl) (by rintro (i|i); exact le_rfl; exact j i)
    | cons s j => exact .cons (clock_parallel k s) (ih j)

theorem parallel_uniform {V : Type} [DecidableEq V] {p : Program W} {q : Program V} {t u : ℕ}
    (h : Bound p (fun _ => 0) (fun _ => t)) (j : Bound q (fun _ => 0) (fun _ => u)) :
    Bound (parallel p q) (fun _ => 0) (fun _ => max t u) :=
  weaken (parallel_bound h j) (by rintro (i|i) <;> exact le_rfl)
    (by rintro (i|i); exact le_max_left ..; exact le_max_right ..)

theorem rename {V : Type} [DecidableEq V] {p : Program W} {a b : W → ℕ} (e : W ≃ V)
    (h : Bound p a b) : Bound (p.map (Layer.rename e.toEmbedding)) (a ∘ e.symm) (b ∘ e.symm) := by
  induction h with
  | nil h => exact .nil (fun i => h (e.symm i))
  | @cons a m b l p h _ ih =>
    refine .cons ⟨fun i => h.mono (e.symm i),fun g hg x hx y hy => ?_⟩ ih
    change g ∈ l.gates.map (Gate.rename e.toEmbedding) at hg
    obtain ⟨g,sourceMem,rfl⟩ := List.mem_map.mp hg
    rw [Gate.support_rename,Finset.mem_map] at hx hy
    obtain ⟨x,hx,rfl⟩ := hx
    obtain ⟨y,hy,rfl⟩ := hy
    simp only [charge_rename,Function.comp_apply,Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
    exact h.gate _ sourceMem x hx y hy

theorem inverse_bound {p : Program W} {a b : W → ℕ} (h : Bound p a b) (T : ℕ)
    (hb : ∀ i, b i ≤ T) : Bound (Inverse.program p) (fun i => T-b i) (fun i => T-a i) := by
  induction h with
  | nil h => exact .nil (fun i => Nat.sub_le_sub_left (h i) _)
  | @cons a m b l p k h ih =>
    apply append (ih hb)
    have cor (l : Layer W) (β : Bool) (c : W → ℕ) :
        Bound [Inverse.correctionLayer (Inverse.reversed l) β] c c := by
      refine .cons ⟨fun _ => le_rfl,fun g hg x hx y hy => ?_⟩ (.nil (fun _ => le_rfl))
      obtain ⟨s,_,hs⟩ := List.mem_filterMap.mp hg
      cases s <;> cases β <;> simp [Inverse.corrector] at hs <;> subst g <;>
        simp_all [Gate.support,charge,tGate]
    let Q := Inverse.reversed l
    change Bound ([Inverse.correctionLayer Q false] ++ [Inverse.correctionLayer Q false] ++
      [Inverse.correctionLayer Q true] ++ [Q]) _ _
    apply append (append (append (cor _ _ _) (cor _ _ _)) (cor _ _ _))
    refine .cons ⟨fun i => Nat.sub_le_sub_left (k.mono i) _,fun g hg x hx y hy => ?_⟩ (.nil (fun _ => le_rfl))
    have fwd := k.gate g (List.mem_reverse.mp hg) y hy x hx
    have bx := (bound_mono h x).trans (hb x)
    have by' := (k.mono y).trans ((bound_mono h y).trans (hb y))
    omega

private def gateList (p : Program W) := p.flatMap Layer.gates

private structure Rank (p : Program W) (a b : W → ℕ) (r : ℕ → ℕ) : Prop where
  port : ∀ i (hi : i < (gateList p).length), ∀ x ∈ (gateList p)[i].support,
    a x+charge (gateList p)[i] ≤ r i ∧ r i ≤ b x
  edge : ∀ i j (hi : i < (gateList p).length) (hj : j < (gateList p).length), i < j →
    ¬ Disjoint (gateList p)[i].support (gateList p)[j].support →
    r i+charge (gateList p)[j] ≤ r j

private theorem rank_exists {p : Program W} {a b : W → ℕ} (h : Bound p a b) :
    ∃ r, Rank p a b r := by
  induction h with
  | nil h =>
    exact ⟨fun _ => 0,⟨fun i hi => by simp [gateList] at hi,fun i j hi => by simp [gateList] at hi⟩⟩
  | @cons a m b l p k h ih =>
    obtain ⟨old,r⟩ := ih
    let top (g : Gate W) := g.support.sup a + charge g
    let R (i : ℕ) := if hi : i < l.gates.length then top l.gates[i] else old (i-l.gates.length)
    have start (g : Gate W) (hg : g ∈ l.gates) (x : W) (hx : x ∈ g.support) :
        a x+charge g ≤ top g ∧ top g ≤ m x := by
      refine ⟨Nat.add_le_add_right (Finset.le_sup (f := a) hx) _,?_⟩
      have hb : charge g ≤ m x := (Nat.le_add_left _ _).trans (k.gate g hg x hx x hx)
      have hs : g.support.sup a ≤ m x-charge g := by
        apply Finset.sup_le
        intro y hy
        have h := k.gate g hg y hy x hx
        omega
      change g.support.sup a+charge g ≤ m x
      omega
    refine ⟨R,⟨?_,?_⟩⟩
    · intro i hi x hx
      change i < (l.gates ++ gateList p).length at hi
      change x ∈ (l.gates ++ gateList p)[i].support at hx
      change a x + charge (l.gates ++ gateList p)[i] ≤ R i ∧ R i ≤ b x
      by_cases h1 : i < l.gates.length
      · rw [List.getElem_append_left h1] at hx ⊢
        rw [show R i = top l.gates[i] from dite_eq_left h1]
        obtain ⟨ra,rb⟩ := start l.gates[i] (List.getElem_mem _) x hx
        exact ⟨ra,rb.trans (bound_mono h x)⟩
      · have h1' : l.gates.length ≤ i := Nat.le_of_not_lt h1
        rw [List.getElem_append_right h1'] at hx ⊢
        rw [show R i = old (i-l.gates.length) from dite_eq_right h1]
        have hI : i-l.gates.length < (gateList p).length := by
          simp only [List.length_append] at hi
          omega
        obtain ⟨ra,rb⟩ := r.port _ hI x hx
        exact ⟨(Nat.add_le_add_right (k.mono x) _).trans ra,rb⟩
    · intro i j hi hj lt intersects
      change i < (l.gates ++ gateList p).length at hi
      change j < (l.gates ++ gateList p).length at hj
      change ¬Disjoint (l.gates ++ gateList p)[i].support (l.gates ++ gateList p)[j].support at intersects
      change R i+charge (l.gates ++ gateList p)[j] ≤ R j
      by_cases jl : j < l.gates.length
      · have il := lt.trans jl
        rw [List.getElem_append_left il,List.getElem_append_left jl] at intersects
        exact (intersects ((List.pairwise_iff_getElem.mp l.disjoint) i j il jl lt)).elim
      · have jr := Nat.le_of_not_lt jl
        have hJ : j-l.gates.length < (gateList p).length := by
          simp only [List.length_append] at hj
          omega
        rw [List.getElem_append_right jr] at intersects ⊢
        rw [show R j = old (j-l.gates.length) from dite_eq_right jl]
        by_cases il : i < l.gates.length
        · rw [List.getElem_append_left il] at intersects
          rw [show R i = top l.gates[i] from dite_eq_left il]
          obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp intersects
          exact (Nat.add_le_add_right (start _ (List.getElem_mem _) _ hx).2 _).trans
            (r.port _ hJ _ hy).1
        · have ir := Nat.le_of_not_lt il
          rw [List.getElem_append_right ir] at intersects
          rw [show R i = old (i-l.gates.length) from dite_eq_right il]
          exact r.edge _ _ (by omega) hJ (by omega) intersects

private theorem support_has_port (g : Gate W) : ∃ x, x ∈ g.support := by
  cases g <;> simp [Gate.support]

/-- The counters bound the T count of the actual flattened overlap
graph, including edges that skip intervening clocks. -/
theorem paths {p : Program W} {T : ℕ} (h : Bound p (fun _ => 0) (fun _ => T))
    (i : ℕ) (hi : i < (p.flatMap Layer.gates).length) (xs : List ℕ)
    (path : Path (overlapEdge (p.flatMap Layer.gates)) i xs) :
    xs.countP (tAt (p.flatMap Layer.gates)) ≤ T := by
  obtain ⟨r,cert⟩ := rank_exists h
  change i < (gateList p).length at hi
  have counted : xs.countP (tAt (gateList p)) ≤ r i := by
    induction path with
    | start i =>
      obtain ⟨x,hx⟩ := support_has_port (gateList p)[i]
      have z := (cert.port i hi x hx).1
      simpa only [List.countP_cons,List.countP_nil,tAt,dite_eq_left hi,charge,Nat.zero_add,add_zero] using z
    | @step i j xs _ lt adj ih =>
      have pil := lt.trans hi
      have dis : ¬Disjoint (gateList p)[i].support (gateList p)[j].support := by
        change overlapEdge (gateList p) i j = true at adj
        simpa only [overlapEdge,dite_eq_left pil,dite_eq_left hi,decide_eq_true_eq] using adj
      have step := (Nat.add_le_add_right (ih pil) _).trans (cert.edge i j pil hi lt dis)
      simpa only [List.countP_cons,tAt,dite_eq_left hi,charge,Nat.add_comm] using step
  obtain ⟨x,hx⟩ := support_has_port (gateList p)[i]
  exact counted.trans (cert.port i hi x hx).2

end DepthReduction.Manuscript.PathBudget

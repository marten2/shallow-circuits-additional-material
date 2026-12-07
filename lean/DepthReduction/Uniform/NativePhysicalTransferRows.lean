module

public import DepthReduction.Uniform.TerminalSeedTransfer

/-! # Exact local transfer rows of physical clocks with fanout -/

@[expose] public section

namespace DepthReduction.Uniform.NativePhysicalTransferRows

open Circuit Seed

abbrev Reg (n : ℕ) := Coord n → List (Coord n)

def localRow {n : ℕ} (g : Gate (Fin n)) (i : Coord n) : List (Coord n) :=
  transferGate g (fun x => [x]) i

private theorem gate_outside {n : ℕ} (g : Gate (Fin n))
    (r : Reg n) (i : Coord n) (h : i.1 ∉ g.support) : transferGate g r i = r i := by
  obtain ⟨q,a⟩ := i
  cases g with
  | H j => simp [Gate.support] at h; simp [transferGate,h]
  | S j => simp [Gate.support] at h; simp [transferGate,Prod.mk.injEq,h]
  | T j => rfl
  | cnot c t _ =>
    simp [Gate.support] at h
    simp [transferGate,Prod.mk.injEq,h.1,h.2]
  | fanout c ts _ =>
    simp [Gate.support] at h
    simp [transferGate,Prod.mk.injEq,h.1,h.2]

private theorem fold_outside {n : ℕ} (gs : List (Gate (Fin n)))
    (r : Reg n) (i : Coord n) (none : ∀ g ∈ gs, i.1 ∉ g.support) :
    gs.foldl (fun r g => transferGate g r) r i = r i := by
  induction gs generalizing r with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun h hh => none h (List.mem_cons_of_mem _ hh)),gate_outside g r i (none g (by simp))]

private theorem gate_on_fresh {n : ℕ} (g : Gate (Fin n)) (r : Reg n) (i : Coord n)
    (hit : i.1 ∈ g.support) (fresh : ∀ q ∈ g.support, ∀ a, r (q,a) = [(q,a)]) :
    transferGate g r i = localRow g i := by
  obtain ⟨q,a⟩ := i
  have root := fresh q hit a
  unfold localRow
  cases g with
  | H j =>
    have eq : q = j := by simpa [Gate.support] using hit
    subst j
    have fq (a : Axis) : r (q,a) = [(q,a)] := fresh q (by simp [Gate.support]) a
    cases a <;> simp [transferGate,fq]
  | S j =>
    have eq : q = j := by simpa [Gate.support] using hit
    subst j
    have fq (a : Axis) : r (q,a) = [(q,a)] := fresh q (by simp [Gate.support]) a
    cases a <;> simp [transferGate,fq]
  | T j => exact root
  | cnot c t separate =>
    simp only [transferGate,root]
    rw [fresh c (by simp [Gate.support]),fresh t (by simp [Gate.support])]
  | fanout c ts separate =>
    simp only [transferGate,root]
    rw [fresh c (by simp [Gate.support])]
    split <;> try rfl
    split <;> try rfl
    apply congrArg ([ (q,a) ] ++ ·)
    apply List.flatMap_congr
    intro j _
    by_cases inside : j ∈ ts
    · simp [inside,fresh j (by simp [Gate.support,inside])]
    · simp [inside]

/-- The order of the stored row also agrees with the unique supporting
physical gate. Fanout's appended target entries remain in `finRange` order. -/
theorem transfer_of_gate {n : ℕ} (l : Layer (Fin n)) (i : Coord n)
    (g : Gate (Fin n)) (inside : g ∈ l.gates) (hit : i.1 ∈ g.support) :
    (ofPhysical l).transfer i = localRow g i := by
  obtain ⟨prior,later,split⟩ := List.append_of_mem inside
  have ds := l.disjoint
  rw [split,List.pairwise_append] at ds
  have front (h : Gate (Fin n)) (hh : h ∈ prior) : Disjoint h.support g.support :=
    ds.2.2 h hh g (by simp)
  have tail (h : Gate (Fin n)) (hh : h ∈ later) : i.1 ∉ h.support := fun forb => by
    have apart := (List.pairwise_cons.mp ds.2.1).1 h hh
    exact Finset.disjoint_left.mp apart hit forb
  change (l.gates.foldl (fun r g => transferGate g r) (fun x => [x])) i = _
  rw [split,List.foldl_append,List.foldl_cons,fold_outside _ _ _ tail]
  apply gate_on_fresh _ _ _ hit
  intro q qh a
  exact fold_outside _ _ _ (fun h hh forb => Finset.disjoint_left.mp (front h hh) forb qh)

/-- An untouched coordinate has the identity transfer row. -/
theorem transfer_of_untouched {n : ℕ} (l : Layer (Fin n)) (i : Coord n)
    (none : ∀ g ∈ l.gates, i.1 ∉ g.support) : (ofPhysical l).transfer i = [i] :=
  fold_outside l.gates (fun x => [x]) i none

/-- A row of disjoint gates is either untouched or is obtained from its
unique supporting gate. Each supporting fanout retains all its targets. -/
theorem transfer_mem {n : ℕ} (l : Layer (Fin n)) (i j : Coord n) :
    j ∈ (ofPhysical l).transfer i ↔
      (∀ g ∈ l.gates, i.1 ∉ g.support) ∧ j = i ∨
        ∃ g ∈ l.gates, i.1 ∈ g.support ∧ j ∈ localRow g i := by
  change j ∈ (l.gates.foldl (fun r g => transferGate g r) (fun x => [x])) i ↔ _
  have disjoint := l.disjoint
  generalize l.gates = gates at disjoint ⊢
  induction gates using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    simp only [List.pairwise_append,List.pairwise_singleton,List.mem_singleton,forall_eq,true_and] at disjoint
    let r := gs.foldl (fun r g => transferGate g r) (fun i => [i])
    have earlier := ih disjoint.1
    change j ∈ r i ↔ _ at earlier
    have onFresh (q : Fin n) (hq : q ∈ g.support) (a : Axis) : r (q,a) = [(q,a)] := by
      apply fold_outside
      exact fun h hh forbidden => (Finset.disjoint_left.mp (disjoint.2 h hh) forbidden hq).elim
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    change j ∈ transferGate g r i ↔ _
    by_cases hit : i.1 ∈ g.support
    · rw [gate_on_fresh g r i hit onFresh]
      have forbid (h : Gate (Fin n)) (hh : h ∈ gs) : i.1 ∉ h.support :=
        fun both => Finset.disjoint_left.mp (disjoint.2 h hh) both hit
      constructor
      · intro hj
        exact Or.inr ⟨g,by simp,hit,hj⟩
      · intro hj
        rcases hj with ⟨none,_⟩ | ⟨h,hh,has,hj⟩
        · exact (none g (by simp) hit).elim
        · rcases List.mem_append.mp hh with earlier | last
          · exact (forbid h earlier has).elim
          · simpa only [List.mem_singleton.mp last] using hj
    · rw [gate_outside g r i hit,earlier]
      simp only [List.mem_append,List.mem_singleton,or_imp,forall_and,forall_eq,hit,not_false_eq_true,and_true]
      constructor
      · rintro (off | ⟨h,hh,hi,hj⟩)
        · exact Or.inl off
        · exact Or.inr ⟨h,Or.inl hh,hi,hj⟩
      · rintro (off | ⟨h,hh,hi,hj⟩)
        · exact Or.inl off
        · rcases hh with hh | rfl
          · exact Or.inr ⟨h,hh,hi,hj⟩
          · exact (hit hi).elim

private theorem targetFlatMap_eq {A : Type} (ls : List A) (s : A → Prop) [DecidablePred s]
    (f : A → Coord n) :
    ls.flatMap (fun x => if s x then [f x] else []) = (ls.filter s).map f := by
  induction ls with
  | nil => rfl
  | cons x xs ih => by_cases h : s x <;> simp [h,ih]

private theorem localRow_nodup {n : ℕ} (g : Gate (Fin n)) (i : Coord n) : (localRow g i).Nodup := by
  obtain ⟨q,a⟩ := i
  cases g with
  | H j => by_cases eq : q = j <;> cases a <;> simp [localRow,transferGate,eq]
  | S j => by_cases eq : q = j <;> cases a <;> simp [localRow,transferGate,eq]
  | T j => simp [localRow,transferGate]
  | cnot c t separate =>
    by_cases hc : q = c <;> by_cases ht : q = t <;> cases a <;>
      simp_all [localRow,transferGate,Eq.comm]
  | fanout c ts separate =>
    by_cases root : q = c <;> by_cases target : q ∈ ts <;> cases a <;>
      simp_all [localRow,transferGate]
    rw [targetFlatMap_eq]
    apply List.Nodup.map
    · intro x y eq
      exact congrArg Prod.fst eq
    · exact (List.nodup_finRange _).filter _

/-- Each row contains unique source coordinates, even when a native fanout
has a target list growing with the source width. -/
theorem physicalRow_nodup {n : ℕ} (l : Layer (Fin n)) (i : Coord n) :
    ((ofPhysical l).transfer i).Nodup := by
  change ((l.gates.foldl (fun r g => transferGate g r) (fun x => [x])) i).Nodup
  have disjoint := l.disjoint
  generalize l.gates = gates at disjoint ⊢
  induction gates using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    simp only [List.pairwise_append,List.pairwise_singleton,List.mem_singleton,forall_eq,true_and] at disjoint
    let r := gs.foldl (fun r g => transferGate g r) (fun i => [i])
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    change (transferGate g r i).Nodup
    by_cases hit : i.1 ∈ g.support
    · have onFresh (q : Fin n) (hq : q ∈ g.support) (a : Axis) : r (q,a) = [(q,a)] := by
        apply fold_outside
        exact fun h hh forbidden => (Finset.disjoint_left.mp (disjoint.2 h hh) forbidden hq).elim
      rw [gate_on_fresh g r i hit onFresh]
      exact localRow_nodup _ _
    · rw [gate_outside g r i hit]
      exact ih disjoint.1

private theorem rows_filter_clifford {n : ℕ} (gs : List (Gate (Fin n))) (rs : Reg n) :
    (gs.filter (FlagEncoding.keep (fun _ => false))).foldl (fun r g => transferGate g r) rs =
      gs.foldl (fun r g => transferGate g r) rs := by
  induction gs generalizing rs with
  | nil => rfl
  | cons g gs ih =>
    cases g with
    | T j =>
      have tj : transferGate (Gate.T j) rs = rs := rfl
      simpa [List.filter_cons,FlagEncoding.keep,FlagEncoding.tWire,tj] using ih rs
    | H j | S j | cnot j k distinct | fanout j ks separate =>
      simpa [List.filter_cons,FlagEncoding.keep,FlagEncoding.tWire] using ih _

private theorem indicator_parity {A : Type} [DecidableEq A] (ls : List A) (h : ls.Nodup) (j : A) :
    Junction.parity (ls.map fun k => decide (k = j)) = decide (j ∈ ls) := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    have nd := List.nodup_cons.mp h
    simp only [List.map_cons,Junction.parity,List.foldr_cons]
    change xor (decide (x = j)) (Junction.parity (xs.map fun k => decide (k = j))) = _
    rw [ih nd.2]
    by_cases he : x = j
    · subst x
      simp [nd.1]
    · simp [he,Ne.symm he]

open Seed.Native.Spread in
/-- Native physical row support agrees, with multiplicity, with the
Clifford support of the compiler's corresponding relayed source stage. -/
theorem nativeStage_transfer_perm {n : ℕ} (l : Layer (Fin n)) (i : Coord n) :
    ((ofPhysical l).transfer i).Perm (transfers (Manuscript.ordinaryStage l).clifford i) := by
  let p := (Manuscript.ordinaryStage l).clifford
  let rs := (ofPhysical l).transfer
  have mat : CliffordFactor.matrix rs = CliffordFactor.matrix (transfers p) := by
    rw [transfer_matrix_eq,tableau]
    simp only [p,Manuscript.ordinaryStage,List.flatMap_cons,List.flatMap_nil,List.append_nil,FlagEncoding.selected]
    change CliffordFactor.matrix rs =
      CliffordFactor.gateProduct (l.gates.filter (FlagEncoding.keep (fun _ => false)))
    rw [← CliffordFactor.product_eq_rows,rows_filter_clifford]
    rfl
  have nr : (rs i).Nodup := physicalRow_nodup l i
  have ns : (transfers p i).Nodup := (support p i).nodup_toList
  apply List.perm_iff_count.mpr
  intro j
  rw [nr.count,ns.count]
  have parity := congrFun (CliffordFactor.readout_eq rs (transfers p) mat (fun k => decide (k = j))) i
  change Junction.parity ((rs i).map fun k => decide (k = j)) =
    Junction.parity ((transfers p i).map fun k => decide (k = j)) at parity
  rw [indicator_parity _ nr,indicator_parity _ ns] at parity
  by_cases hr : j ∈ rs i <;> by_cases hs : j ∈ transfers p i <;> simp [hr,hs] at parity ⊢

end DepthReduction.Uniform.NativePhysicalTransferRows

module

public import DepthReduction.Manuscript.MergePassAuxT
public import DepthReduction.Uniform.ShorIntervalTreeFrame

/-! # The within-round entry needs just one routing and two Bell clocks -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] Merge.decRes

abbrev BellSite (c : ActiveChain) := Σ j : Fin (nPairs c), ActiveY c j

private theorem shared_pair_twoSided {c : ActiveChain} (hd : IsHD c) {a : c.Register}
    (ro : NoReadOnly c) {i j : ℕ} (lt : i < j)
    (hi : inPair c i a.val = true) (hj : inPair c j a.val = true) :
    isTwoSided c j a.val = true := by
  obtain ⟨b,hb⟩ := ro a
  obtain ⟨ilo,ihi⟩ := inPair_cut_range hd hi hb
  obtain ⟨jlo,jhi⟩ := inPair_cut_range hd hj hb
  have bi : b = 2*i+2 := by omega
  have bj : b = 2*j := by omega
  have before : uses c (2*i+1) a.val = true := by
    simp only [inPair,Bool.or_eq_true,Bool.and_eq_true] at hi
    rcases hi with (⟨cut,_⟩ | cut) | ⟨_,use⟩
    · have eq := hd.unique _ _ _ cut hb
      omega
    · have eq := hd.unique _ _ _ cut hb
      omega
    · exact use
  have after : uses c (2*j) a.val = true := by
    simp only [inPair,Bool.or_eq_true,Bool.and_eq_true] at hj
    rcases hj with (⟨_,use⟩ | cut) | ⟨cut,_⟩
    · exact use
    · have eq := hd.unique _ _ _ cut hb
      omega
    · have eq := hd.unique _ _ _ cut hb
      omega
  simp only [isTwoSided,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨by omega,bj ▸ hb⟩,by rwa [show 2*j-1 = 2*i+1 by omega]⟩,after⟩

private theorem dataSite_injective (c : ActiveChain) (hd : IsHD c) (ro : NoReadOnly c) :
    Function.Injective (fun s : BellSite c => dataPos s.1 s.2) := by
  intro s t same
  rcases s with ⟨i,a⟩
  rcases t with ⟨j,b⟩
  change dataPos i a = dataPos j b at same
  have stage : i = j := by
    apply Fin.ext
    unfold dataPos at same
    rcases dataPosN_cases i.val i.isLt a with ⟨x,hx⟩ | ⟨x,hx⟩ <;>
      rcases dataPosN_cases j.val j.isLt b with ⟨y,hy⟩ | ⟨y,hy⟩ <;>
      rw [hx,hy] at same
    · have sameOld : x = y := Sum.inl.inj same
      subst y
      obtain ⟨ax,an⟩ := dataPosN_old hx
      obtain ⟨bx,bn⟩ := dataPosN_old hy
      have ha : inPair c i x.val = true := ax ▸ a.property
      have hb : inPair c j x.val = true := bx ▸ b.property
      rcases lt_trichotomy i.val j.val with ij | eq | ji
      · exact absurd (shared_pair_twoSided hd ro ij ha hb) (by rw [bx] ; exact Bool.ne_true_of_eq_false bn)
      · exact eq
      · exact absurd (shared_pair_twoSided hd ro ji hb ha) (by rw [ax] ; exact Bool.ne_true_of_eq_false an)
    · cases same
    · cases same
    · have q : x = y := Sum.inl.inj (Sum.inr.inj same)
      subst y
      exact (dataPosN_wire hx).1.trans (dataPosN_wire hy).1.symm
  subst j
  have arg : a = b := dataPosN_inj (V := PEmpty) (congrArg wl same)
  subst b
  rfl

private theorem portSite_injective (c : ActiveChain) :
    Function.Injective (fun s : BellSite c => portPos s.1 s.2) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ same
  have q : (⟨i,⟨PairWire.port a,rfl⟩⟩ : PairRes c) = ⟨j,⟨PairWire.port b,rfl⟩⟩ :=
    Sum.inl.inj (Sum.inr.inj same)
  obtain ⟨rfl,q⟩ := Sigma.mk.inj_iff.mp q
  have sameWire := congrArg Subtype.val (eq_of_heq q)
  have := PairWire.port.inj sameWire
  subst b
  rfl

private theorem dataSite_ne_portSite (c : ActiveChain) (s t : BellSite c) :
    dataPos s.1 s.2 ≠ portPos t.1 t.2 := by
  intro same
  rcases dataPosN_cases s.1.val s.1.isLt s.2 with ⟨x,hx⟩ | ⟨x,hx⟩
  · unfold dataPos at same
    rw [hx] at same
    cases same
  · unfold dataPos at same
    rw [hx] at same
    obtain ⟨j,a,rfl,_⟩ := dataPosN_wire_val hx
    have q : (⟨j,⟨PairWire.work a,rfl⟩⟩ : PairRes c) =
        ⟨t.1,⟨PairWire.port t.2,rfl⟩⟩ := Sum.inl.inj (Sum.inr.inj same)
    rcases t with ⟨i,b⟩
    obtain ⟨rfl,q⟩ := Sigma.mk.inj_iff.mp q
    have same := congrArg Subtype.val (eq_of_heq q)
    cases same

def bellPlacement (c : ActiveChain) (V : Type) (hd : IsHD c) (ro : NoReadOnly c) :
    (Σ _ : BellSite c, Bool) ↪ Wl c V where
  toFun x := wl (if x.2 then portPos x.1.1 x.1.2 else dataPos x.1.1 x.1.2)
  inj' := by
    rintro ⟨s,a⟩ ⟨t,b⟩ eq
    have same := wl_injective eq
    cases a <;> cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false] at same
    · rw [dataSite_injective c hd ro same]
    · exact (dataSite_ne_portSite c s t same).elim
    · exact (dataSite_ne_portSite c t s same.symm).elim
    · rw [portSite_injective c same]

def bellOrder (c : ActiveChain) : List (BellSite c) :=
  (List.finRange (nPairs c)).flatMap fun (i : Fin (nPairs c)) =>
    (Finset.univ : Finset (ActiveY c i)).toList.map (fun x => (⟨i,x⟩ : BellSite c))

theorem bellOrder_nodup (c : ActiveChain) : (bellOrder c).Nodup := by
  rw [bellOrder,List.nodup_flatMap]
  constructor
  · intro j _
    apply (Finset.nodup_toList _).map
    intro a b eq
    exact eq_of_heq (Sigma.mk.inj_iff.mp eq).2
  · apply (List.nodup_finRange _).pairwise_of_forall_ne
    intro i hi j hj ne
    apply List.disjoint_left.mpr
    intro s hi hj
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨b,_,h⟩ := List.mem_map.mp hj
    exact ne (congrArg Sigma.fst h).symm

def compactBellAll (c : ActiveChain) (V : Type) [DecidableEq V] (hd : IsHD c) (ro : NoReadOnly c) :
    Program (Wl c V) :=
  FamilyPreparation.program (fun _ => Bool) (bellPlacement c V hd ro)
    (bellOrder c) (bellOrder_nodup c) (fun _ => Teleport.bellMeasure false true (by decide))

theorem compactBellAll_depth (c : ActiveChain) (V : Type) [DecidableEq V]
    (hd : IsHD c) (ro : NoReadOnly c) : depth (compactBellAll c V hd ro) ≤ 2 :=
  FamilyPreparation.program_depth _ _ _ _ _ _ (fun _ _ => le_rfl)

private theorem flatMap_run {I W : Type} [DecidableEq W] (l : List I) (f : I → Program W) (ψ : Ket W) :
    run (l.flatMap f) ψ = l.foldl (fun x i => run (f i) x) ψ := by
  induction l generalizing ψ with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons,run_append,List.foldl_cons,ih]

theorem compactBellAll_run (c : ActiveChain) (V : Type) [Fintype V] [DecidableEq V]
    (hd : IsHD c) (ro : NoReadOnly c) (ψ : Ket (Wl c V)) :
    run (compactBellAll c V hd ro) ψ = run (bellAll c V) ψ := by
  unfold compactBellAll
  rw [Relay.family_seq]
  unfold bellAll bellPair
  simp only [bellOrder,List.foldl_flatMap,List.foldl_map,flatMap_run]
  apply foldl_congr_mem
  intro i hi x
  apply foldl_congr_mem
  intro a ha y
  let e := Relay.member (fun _ => Bool) (bellPlacement c V hd ro) ⟨i,a⟩
  change run (Seed.Native.Spatial.placed e (Teleport.bellMeasure false true (by decide))) y = _
  unfold Seed.Native.Spatial.placed
  rw [Relay.parallel_seq,List.map_nil,run_nil]
  rfl

def compactEnter (c : ActiveChain) (V : Type) [Fintype V] [DecidableEq V] (hd : IsHD c) (ro : NoReadOnly c) :
    Program (Wl c V) :=
  cInLayer c V :: compactBellAll c V hd ro

theorem compactEnter_depth (c : ActiveChain) (V : Type) [Fintype V] [DecidableEq V]
    (hd : IsHD c) (ro : NoReadOnly c) : depth (compactEnter c V hd ro) ≤ 3 :=
  Nat.succ_le_succ (compactBellAll_depth c V hd ro)

theorem compactEnter_run (c : ActiveChain) (V : Type) [Fintype V] [DecidableEq V]
    (hd : IsHD c) (ro : NoReadOnly c) (ψ : Ket (Wl c V)) :
    run (compactEnter c V hd ro) ψ = run (enterProg c V) ψ := by
  change run (compactBellAll c V hd ro) (sweep (cInLayer c V).gates ψ) =
    run (bellAll c V) (sweep (cInLayer c V).gates ψ)
  exact compactBellAll_run c V hd ro _

/-- Every gate of a compact Bell layer is one of the serial Bell gates. -/
theorem compactBellAll_gate (c : ActiveChain) (V : Type) [Fintype V] [DecidableEq V]
    (hd : IsHD c) (ro : NoReadOnly c) (l : Layer (Wl c V))
    (hl : l ∈ compactBellAll c V hd ro) (g : Gate (Wl c V)) (hg : g ∈ l.gates) :
    ∃ r ∈ bellAll c V, g ∈ r.gates := by
  obtain ⟨clock,inside,atClock⟩ := List.getElem_of_mem hl
  have fit : clock < 2 := inside.trans_le (compactBellAll_depth c V hd ro)
  have hg' : g ∈ ShorIntervalTreeClock.gates (compactBellAll c V hd ro) clock := by
    simpa only [ShorIntervalTreeClock.gates,List.getElem?_eq_getElem inside] using atClock ▸ hg
  rw [compactBellAll,ShorIntervalTreeClock.family_gates] at hg'
  obtain ⟨site,_,mem⟩ := List.mem_flatMap.mp hg'
  rcases site with ⟨i,a⟩
  let e := ShorIntervalTreeClock.portEmbedding (bellPlacement c V hd ro) ⟨i,a⟩
  have eq : (Teleport.bellMeasure false true (by decide)).map (Layer.rename e) =
      Teleport.bellMeasure (wl (dataPos i a)) (wl (portPos i a)) (wl_injective.ne (dataPos_ne_portPos i a)) := rfl
  change g ∈ (ShorIntervalTreeClock.gates (Teleport.bellMeasure false true (by decide)) clock).map
    (Gate.rename e) at mem
  rw [← ShorIntervalTreeClock.rename_gates,eq] at mem
  have clockFit : clock < (Teleport.bellMeasure (wl (V := V) (dataPos i a))
      (wl (portPos i a)) (wl_injective.ne (dataPos_ne_portPos i a))).length := fit
  refine ⟨_,List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_flatMap.mpr
    ⟨a,Finset.mem_toList.mpr (Finset.mem_univ _),List.getElem_mem clockFit⟩⟩,?_⟩
  simpa only [ShorIntervalTreeClock.gates,List.getElem?_eq_getElem clockFit,Option.getD_some] using mem

theorem compactEnter_gate (c : ActiveChain) (V : Type) [Fintype V] [DecidableEq V]
    (hd : IsHD c) (ro : NoReadOnly c) (l : Layer (Wl c V))
    (hl : l ∈ compactEnter c V hd ro) (g : Gate (Wl c V)) (hg : g ∈ l.gates) :
    ∃ r ∈ enterProg c V, g ∈ r.gates := by
  rcases List.mem_cons.mp hl with rfl | tail
  · exact ⟨_,by simp [enterProg],hg⟩
  · obtain ⟨r,hr,mem⟩ := compactBellAll_gate c V hd ro l tail g hg
    exact ⟨r,by simp [enterProg,hr],mem⟩

theorem compactEnter_clifford (c : ActiveChain) (V : Type) [Fintype V] [DecidableEq V]
    (hd : IsHD c) (ro : NoReadOnly c) : CliffordProgram (compactEnter c V hd ro) := by
  intro l hl g hg
  obtain ⟨r,hr,mem⟩ := compactEnter_gate c V hd ro l hl g hg
  exact enterProg_clifford c V r hr g mem

theorem compactEnter_touches (c : ActiveChain) (V : Type) [Fintype V] [DecidableEq V]
    (hd : IsHD c) (ro : NoReadOnly c) {w : Wl c V}
    (used : Relay.Touches (compactEnter c V hd ro) w) : Relay.Touches (enterProg c V) w := by
  obtain ⟨l,hl,g,hg,hw⟩ := used
  obtain ⟨r,hr,mem⟩ := compactEnter_gate c V hd ro l hl g hg
  exact ⟨r,hr,g,mem,hw⟩

theorem serialEnter_depth (c : ActiveChain) (V : Type) [Fintype V] [DecidableEq V] :
    depth (enterProg c V) = 1 + 2*(bellOrder c).length := by
  unfold enterProg bellAll bellPair bellOrder depth
  simp only [List.singleton_append,List.length_cons, List.length_flatMap, List.length_map,
    Teleport.bellMeasure, List.length_cons,List.length_nil,List.map_const',
    Finset.length_toList,List.sum_replicate,Nat.nsmul_eq_mul]
  let sz : Fin (nPairs c) → ℕ := fun i => (Finset.univ : Finset (ActiveY c i)).card
  change ((List.finRange _).map (fun i => sz i*2)).sum + 1 =
    1+2*((List.finRange _).map sz).sum
  have add (l : List (Fin (nPairs c))) :
      (l.map (fun i => sz i*2)).sum = 2*(l.map sz).sum := by
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.map_cons,List.sum_cons,ih]; ring
  rw [add,Nat.add_comm]

end

end DepthReduction.Uniform.TerminalMergeReceiver

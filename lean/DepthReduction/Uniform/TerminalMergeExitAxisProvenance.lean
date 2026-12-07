module

public import DepthReduction.Uniform.TerminalMergeCollectedExitSupport

/-! # Functional provenance of the selected output-frame ports -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair ExtractionClifford Paper.Composition

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
attribute [local instance] Merge.decRes

/-- The logical site named by an extraction record's pair-wire descriptor.
Catalyst coordinates are never extraction axes. -/
def exitPairPortSite {c : ActiveChain} (p : PairRes c) : Option c.Register :=
  match p.2.1 with
  | .data a | .work a | .port a => some a.val
  | .lab a | .pre a => some a.val.val
  | _ => none

/-- A receiver copy has the same site as its head. Retirement descriptors
already carry both their component and the old logical site. -/
def exitPortSite {c : ActiveChain} : Res c → Option c.Register
  | .inl p => exitPairPortSite p
  | .inr (.inl ⟨p,_⟩) => exitPairPortSite p
  | .inr (.inr (.inl p)) => some p.2.val.2.val
  | .inr (.inr (.inr _)) => none

theorem exitPortSite_resourceRelabel {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (r : Res c) :
    exitPortSite (resourceRelabel h r) = exitPortSite r := by
  rcases r with w | ⟨w,k⟩ | x
  · change exitPortSite ((resFamilyChart c).symm (.inl ⟨w,receiverSlotPerm h w none⟩)) = _
    cases receiverSlotPerm h w none <;> rfl
  · change exitPortSite ((resFamilyChart c).symm (.inl ⟨w,receiverSlotPerm h w (some k)⟩)) = _
    cases receiverSlotPerm h w (some k) <;> rfl
  · rfl

theorem exitPortSite_resourceRelabel_symm {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (r : Res c) :
    exitPortSite ((resourceRelabel h).symm r) = exitPortSite r := by
  rw [← exitPortSite_resourceRelabel h ((resourceRelabel h).symm r),Equiv.apply_symm_apply]

private theorem betaRes_isWork {c : ActiveChain} (J : Fin (nPairs c)) (a : ActiveY c J) :
    ∃ (K : Fin (nPairs c)) (b : ActiveY c K), b.val = a.val ∧
      betaRes J a = headRes K (.work b) rfl := by
  rcases J with ⟨j,hj⟩
  cases j with
  | zero => exact ⟨⟨0,hj⟩,a,rfl,rfl⟩
  | succ j =>
    by_cases two : isTwoSided c (j+1) a.val.val = true
    · refine ⟨⟨j,by omega⟩,prevY a two,rfl,?_⟩
      unfold betaRes
      rw [dataPosN,dite_eq_left two]
      rfl
    · refine ⟨⟨j+1,hj⟩,a,rfl,?_⟩
      unfold betaRes
      rw [dataPosN,dite_eq_right two]
      rfl

private theorem exitPortSite_beta {c : ActiveChain} (J : Fin (nPairs c)) (a : ActiveY c J) :
    exitPortSite (betaRes J a) = some a.val := by
  obtain ⟨K,b,eq,h⟩ := betaRes_isWork J a
  rw [h]
  exact congrArg some eq

private theorem exitPortSite_preceding {c : ActiveChain} (J : Fin (nPairs c)) (a : ActiveY c J)
    {r : Res c} (found : r ∈ cInPorts J.val J.isLt a) : exitPortSite r = some a.val := by
  rcases J with ⟨j,hj⟩
  cases j with
  | zero => exact (List.not_mem_nil found).elim
  | succ j =>
    by_cases two : isTwoSided c (j+1) a.val.val = true
    · rw [cInPorts,dite_eq_left two,List.mem_singleton] at found
      subst r
      rfl
    · rw [cInPorts,dite_eq_right two] at found
      exact (List.not_mem_nil found).elim

/-- The actual frame correction from a given raw record can only target the
old site named in that record. This holds before any cut or read filtering. -/
theorem axesOf_exitPortSite {c : ActiveChain} (V : Type) [Fintype V] [DecidableEq V]
    (a : c.Register) (J : Fin (nPairs c)) (b : ActiveY c J) (key : b.val = a)
    (u : Axis (c.Register ⊕ V) (Res c)) (mem : u ∈ axesOf V a J b) :
    exitPortSite u.port = some a ∧ u.data = .inl a := by
  subst a
  unfold axesOf at mem
  split at mem
  · simp only [List.mem_append,List.mem_cons,List.mem_map,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | ⟨r,(rfl | in_) | rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
    · exact ⟨exitPortSite_beta J b,rfl⟩
    · exact ⟨exitPortSite_preceding J b in_,rfl⟩
    · exact ⟨rfl,rfl⟩
  · simp only [List.mem_append,List.mem_cons,List.mem_map,List.mem_nil_iff,or_false] at mem
    rcases mem with ⟨r,rfl | rfl | rfl,rfl⟩ | ⟨r,rfl | rfl,rfl⟩
    · exact ⟨exitPortSite_beta J b,rfl⟩
    all_goals exact ⟨rfl,rfl⟩
  · simp only [List.mem_append,List.mem_cons,List.mem_map,List.mem_nil_iff,or_false] at mem
    rcases mem with ⟨r,rfl | found,rfl⟩ | rfl
    · exact ⟨exitPortSite_beta J b,rfl⟩
    · split at found
      · rw [List.mem_singleton] at found
        subst r
        exact ⟨rfl,rfl⟩
      · exact (List.not_mem_nil found).elim
    · exact ⟨rfl,rfl⟩

/-- Head selection from the emitted bank keeps the logical target functional:
if two physical axes read the same physical port, they target the same site. -/
theorem selectedExitAxis_portSite {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (V : Type) [Fintype V] [DecidableEq V]
    (u : Axis (c.Register ⊕ V) (Res c))
    (mem : u ∈ ((mergeAxes c V).map (selectPort (resourceRelabel h).symm)).reverse) :
    ∃ a : c.Register, exitPortSite u.port = some a ∧ u.data = .inl a := by
  rw [List.mem_reverse] at mem
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
  obtain ⟨a,_,hv⟩ := List.mem_flatMap.mp hv
  cases picked : outOwner c a with
  | none => simp [picked] at hv
  | some o =>
    rw [picked,Option.elim_some] at hv
    have key : o.2.val = a := by
      exact outAt_spec (outOwner_spec picked)
    obtain ⟨owner,data⟩ := axesOf_exitPortSite V a o.1 o.2 key v hv
    exact ⟨a,(exitPortSite_resourceRelabel_symm h v.port).trans owner,data⟩

theorem selectedExitAxis_same_port_data {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (V : Type) [Fintype V] [DecidableEq V]
    {u v : Axis (c.Register ⊕ V) (Res c)}
    (hu : u ∈ ((mergeAxes c V).map (selectPort (resourceRelabel h).symm)).reverse)
    (hv : v ∈ ((mergeAxes c V).map (selectPort (resourceRelabel h).symm)).reverse)
    (same : u.port = v.port) : u.data = v.data := by
  obtain ⟨a,ha,da⟩ := selectedExitAxis_portSite h V u hu
  obtain ⟨b,hb,db⟩ := selectedExitAxis_portSite h V v hv
  rw [da,db,Option.some.inj (ha.symm.trans ((congrArg exitPortSite same).trans hb))]


/-- A final Z on the corrected old output pulls back through the exact
physical interactions as a Z on the original output and the parity of the
selected X-axis control ports. Z-axis corrections add no term. -/
theorem exitInteractions_Z_pullback {A R : Type} [DecidableEq A] [DecidableEq R]
    (q : A) (axes : List (Axis A R)) (ψ : Ket (A ⊕ R)) (d : A → Bool) (r : R → Bool) :
    Slots.phase (d q) * run (interactions axes) ψ (Sum.elim d r) =
      Slots.phase (offset q false axes r) *
        run (interactions axes) (fun w => Slots.phase (w (.inl q)) * ψ w) (Sum.elim d r) := by
  have step_ := congrFun (commute_word q false axes r (slice ψ r)) d
  change observable q false (slice (run (interactions axes) ψ) r) d = _
  rw [forward]
  rw [show (run (interactions axes) (fun w => Slots.phase (w (.inl q)) * ψ w) (Sum.elim d r)) =
      word axes r (observable q false (slice ψ r)) d from
    congrFun (forward axes r (fun w => Slots.phase (w (.inl q)) * ψ w)) d]
  exact step_

private theorem cut_selected_iff {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (r : Res c) (k : ℕ) :
    mergeCut c k (.inr ((resourceRelabel h).symm r)) = mergeCut c k (.inr r) := by
  have cut := receiverRelabel_cut h k (.inr ((resourceRelabel h).symm r))
  rw [receiverRelabel_fresh,Equiv.apply_symm_apply] at cut
  exact cut.symm

/-- At a Y1 output, the backward Z dependence uses exactly the selected
retirement X port, pre-erasure port, and beta port in this order. The
first two are distinct cut coordinates. The beta coordinate is never cut. -/
theorem selectedY1_Z_split {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (V : Type) [Fintype V] [DecidableEq V]
    (J : Fin (nPairs c)) (a : ActiveY c J) (side : ySide c J a = .y1) :
    let x := (resourceRelabel h).symm (retRes J .w1X a (by simp [retActive,side]))
    let p := (resourceRelabel h).symm (headRes J (.pre ⟨a,side⟩) rfl)
    let b := (resourceRelabel h).symm (betaRes J a)
    x ≠ p ∧ b ≠ x ∧ b ≠ p ∧ mergeCut c (J.val+2) (.inr x) = true ∧
      mergeCut c (J.val+1) (.inr p) = true ∧ (∀ k, mergeCut c k (.inr b) = false) ∧
      ∀ r : Res c → Bool,
        offset (.inl a.val) false (((axesOf V a.val J a).map (selectPort (resourceRelabel h).symm)).reverse) r =
          xor (r x) (xor (r p) (r b)) := by
  intro x p b
  have xcut : mergeCut c (J.val+2) (.inr x) = true := by
    change mergeCut c (J.val+2) (.inr ((resourceRelabel h).symm _)) = true
    rw [cut_selected_iff]
    simp [retRes,mergeCut]
  have pcut : mergeCut c (J.val+1) (.inr p) = true := by
    change mergeCut c (J.val+1) (.inr ((resourceRelabel h).symm _)) = true
    rw [cut_selected_iff]
    simp [headRes,mergeCut,PairData.PairWire.readSet]
  have bcut (k : ℕ) : mergeCut c k (.inr b) = false := by
    change mergeCut c k (.inr ((resourceRelabel h).symm _)) = false
    rw [cut_selected_iff]
    obtain ⟨I,w,_,work⟩ := betaRes_isWork J a
    rw [work]
    simp [headRes,mergeCut,PairData.PairWire.readSet]
  refine ⟨?_,?_,?_,xcut,pcut,bcut,?_⟩
  · intro same
    have no : mergeCut c (J.val+2) (.inr p) = false := by
      change mergeCut c (J.val+2) (.inr ((resourceRelabel h).symm _)) = false
      rw [cut_selected_iff]
      simp [headRes,mergeCut,PairData.PairWire.readSet]
    rw [same,no] at xcut
    contradiction
  · intro same
    rw [← same,bcut] at xcut
    contradiction
  · intro same
    rw [← same,bcut] at pcut
    contradiction
  · intro r
    rw [← List.map_reverse,← extractionFrameControls_axes V J a]
    have w1x : retActive c J.val .w1X a = true := by simp [retActive,side]
    have w1z : retActive c J.val .w1Z a = true := by simp [retActive,side]
    simp [extractionFrameControls,extractionFrameResource,side,w1x,w1z,
      selectPort,offset,toggles,x,p,b]



private def exitPairPortRole {c : ActiveChain} (p : PairRes c) : Option ExtractionControl :=
  match p.2.1 with
  | .work _ => some .beta
  | .port _ => some .port
  | .lab _ => some .lab
  | .pre _ => some .pre
  | _ => none

private def exitPortRole {c : ActiveChain} : Res c → Option ExtractionControl
  | .inl p => exitPairPortRole p
  | .inr (.inl ⟨p,_⟩) => exitPairPortRole p
  | .inr (.inr (.inl p)) => some (.retired p.2.val.1)
  | .inr (.inr (.inr _)) => none

private theorem exitPortRole_beta {c : ActiveChain} (J : Fin (nPairs c)) (a : ActiveY c J) :
    exitPortRole (betaRes J a) = some .beta := by
  obtain ⟨K,b,_,h⟩ := betaRes_isWork J a
  rw [h]
  rfl

private theorem precedingRoles {c : ActiveChain} (J : Fin (nPairs c)) (a : ActiveY c J) :
    (cInPorts J.val J.isLt a).map exitPortRole =
      if isTwoSided c J.val a.val.val then [some .port] else [] := by
  rcases J with ⟨j,hj⟩
  cases j with
  | zero => rfl
  | succ j =>
    by_cases two : isTwoSided c (j+1) a.val.val = true
    · rw [cInPorts,dite_eq_left two,ite_eq_left two]
      rfl
    · rw [cInPorts,dite_eq_right two,ite_eq_right two]
      rfl

/-- Every axis on one output uses a distinct record port. The proof checks
its actual pair role, which distinguishes the two Y1 retirement records. -/
theorem axesOf_ports_nodup {c : ActiveChain} (V : Type) [Fintype V] [DecidableEq V]
    (a : c.Register) (J : Fin (nPairs c)) (b : ActiveY c J) :
    ((axesOf V a J b).map Axis.port).Nodup := by
  apply List.Nodup.of_map exitPortRole
  unfold axesOf
  split
  · simp only [List.map_append,List.map_map,List.map_cons,List.map_nil]
    change ([exitPortRole (headRes J (.lab ⟨b,by assumption⟩) rfl),exitPortRole (betaRes J b)] ++
      (cInPorts J.val J.isLt b).map exitPortRole ++ [some (ExtractionControl.retired .w0Z)]).Nodup
    rw [exitPortRole_beta,precedingRoles]
    cases isTwoSided c J.val b.val.val <;> simp [headRes,exitPortRole,exitPairPortRole]
  · simp only [List.map_append,List.map_cons,List.map_nil]
    rw [exitPortRole_beta]
    simp [headRes,exitPortRole,exitPairPortRole,retRes]
  · by_cases w2 : retActive c J.val .w2X b = true
    · rw [dite_eq_left w2]
      simp only [List.map_append,List.map_cons,List.map_nil]
      rw [exitPortRole_beta]
      simp [headRes,exitPortRole,exitPairPortRole,retRes]
    · rw [dite_eq_right w2]
      simp only [List.map_append,List.map_cons,List.map_nil]
      rw [exitPortRole_beta]
      simp [headRes,exitPortRole,exitPairPortRole]

/-- Distinct old sites cannot read the same record coordinate, and the
coordinates within each output record are unique. -/
theorem mergeAxes_ports_nodup (c : ActiveChain) (V : Type) [Fintype V] [DecidableEq V] :
    ((mergeAxes c V).map Axis.port).Nodup := by
  let keys := (Finset.univ : Finset c.Register).toList
  let blocks := fun a => (outOwner c a).elim [] (fun o => axesOf V a o.1 o.2)
  have portOf (a : c.Register) (u : Axis (c.Register ⊕ V) (Res c)) (mem : u ∈ blocks a) :
      exitPortSite u.port = some a := by
    change u ∈ (outOwner c a).elim [] _ at mem
    cases picked : outOwner c a with
    | none => simp [picked] at mem
    | some o =>
      rw [picked,Option.elim_some] at mem
      exact (axesOf_exitPortSite V a o.1 o.2 (outAt_spec (outOwner_spec picked)) u mem).1
  change ((keys.flatMap blocks).map Axis.port).Nodup
  rw [List.map_flatMap]
  apply List.nodup_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro a _
    change ((outOwner c a).elim [] _ |>.map Axis.port).Nodup
    cases picked : outOwner c a with
    | none => simp
    | some o => exact axesOf_ports_nodup V a o.1 o.2
  · exact (Finset.nodup_toList _ : keys.Nodup).imp (fun {a b} ne => by
      intro w first second
      obtain ⟨u,hu,ur⟩ := List.mem_map.mp first
      obtain ⟨v,hv,vr⟩ := List.mem_map.mp second
      have au := portOf a u hu
      have bv := portOf b v hv
      rw [ur] at au
      rw [vr,au] at bv
      exact ne (Option.some.inj bv))

/-- The selected, reversed extraction list is unique on **all** physical
controls. In particular its X-axis port projection is duplicate-free. -/
theorem selectedExitAxes_ports_nodup {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (V : Type) [Fintype V] [DecidableEq V] :
    ((((mergeAxes c V).map (selectPort (resourceRelabel h).symm)).reverse).map Axis.port).Nodup := by
  rw [List.map_reverse,List.nodup_reverse,List.map_map]
  rw [show (Axis.port ∘ selectPort (A := c.Register ⊕ V) (resourceRelabel h).symm) =
    (resourceRelabel h).symm ∘ Axis.port from rfl, ← List.map_map]
  exact (mergeAxes_ports_nodup c V).map (resourceRelabel h).symm.injective

/-- Filter the selected correction list to its X ports. This is the exact
hypothesis consumed by the path influence theorem. -/
theorem selectedExitAxes_xPorts_nodup {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (V : Type) [Fintype V] [DecidableEq V] :
    ((((mergeAxes c V).map (selectPort (resourceRelabel h).symm)).reverse).filterMap
      (fun a => if a.x then some a.port else none)).Nodup := by
  have sub : ∀ l : List (Axis (c.Register ⊕ V) (Res c)),
      List.Sublist (l.filterMap (fun a => if a.x then some a.port else none)) (l.map Axis.port) := by
    intro l
    induction l with
    | nil => exact .slnil
    | cons a l ih =>
      cases flag : a.x <;> simp only [List.filterMap_cons,List.map_cons,flag,ite_true,Bool.false_eq_true,ite_false]
      · exact .cons _ ih
      · exact .cons_cons _ ih
  exact (selectedExitAxes_ports_nodup h V).sublist (sub _)

end
end DepthReduction.Uniform.TerminalMergeReceiver

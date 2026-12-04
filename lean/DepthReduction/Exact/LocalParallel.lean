module

public import DepthReduction.Exact.TwoQubitElimination
public import DepthReduction.ExtractionOrdering

/-! # Parallel placement of disjoint local synthesis programs -/

@[expose] public section

namespace DepthReduction.Exact.LocalParallel

open Circuit

noncomputable section

variable {W : Type} [DecidableEq W]

/-- Every physical gate in a program is confined to the indicated wires. -/
def OnWires (p : CProgram W) (s : Finset W) : Prop :=
  ∀ l ∈ p, ∀ g ∈ l.gates, g.support ⊆ s

theorem onWires_place {X : Type} [DecidableEq X] [Fintype X]
    (e : X ↪ W) (p : CProgram X) : OnWires (cplace e p) (Finset.univ.map e) := by
  intro l hl g hg
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hl
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hg
  rw [CGate.support_rename]
  exact Finset.map_subset_map.mpr (Finset.subset_univ _)

private theorem native_phase_commute (g : Gate W) (w : W) (θ : ℝ)
    (fresh : w ∉ g.support) (ψ : Ket W) :
    g.act ((CGate.phase w θ).act ψ) = (CGate.phase w θ).act (g.act ψ) := by
  funext x
  cases g with
  | H q =>
    have ne : w ≠ q := by simpa [Gate.support] using fresh
    simp only [Gate.act,CGate.act,Slots.H,Function.update_of_ne ne]
    ring
  | S q => simp only [Gate.act,CGate.act]; ring
  | T q => simp only [Gate.act,CGate.act]; ring
  | cnot c q h =>
    have ne : w ≠ q := fun e => fresh (by simp [Gate.support,e])
    simp [Gate.act,CGate.act,flipTargets,ne]
  | fanout c qs h =>
    have ne : w ∉ qs := fun e => fresh (by simp [Gate.support,e])
    simp [Gate.act,CGate.act,flipTargets,ne]

theorem gate_commute (a b : CGate W) (ha : a.NativePhase) (hb : b.NativePhase)
    (h : Disjoint a.support b.support) (ψ : Ket W) :
    a.act (b.act ψ) = b.act (a.act ψ) := by
  cases a with
  | native a =>
    cases b with
    | native b => exact ExtractionOrdering.gate_commute _ _ h _
    | phase w t =>
      exact native_phase_commute _ _ _ (by simpa [CGate.support,Finset.disjoint_singleton_right] using h) _
    | «local» | mcx | cnz => exact False.elim hb
  | phase w t =>
    cases b with
    | native b =>
      exact (native_phase_commute _ _ _ (by simpa [CGate.support,Finset.disjoint_singleton_left] using h) _).symm
    | phase u s =>
      funext x
      simp only [CGate.act]
      ring
    | «local» | mcx | cnz => exact False.elim hb
  | «local» | mcx | cnz => exact False.elim ha

private theorem sweep_gate (gs : List (CGate W)) (b : CGate W)
    (ok : ∀ g ∈ gs, g.NativePhase) (ob : b.NativePhase)
    (hd : ∀ g ∈ gs, Disjoint g.support b.support) (ψ : Ket W) :
    csweep gs (b.act ψ) = b.act (csweep gs ψ) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change csweep gs (g.act (b.act ψ)) = b.act (csweep gs (g.act ψ))
    rw [gate_commute g b (ok _ List.mem_cons_self) ob (hd _ List.mem_cons_self),
      ih (fun a ha => ok a (List.mem_cons_of_mem _ ha)) (fun a ha => hd a (List.mem_cons_of_mem _ ha))]

private theorem sweep_sweep (gs hs : List (CGate W))
    (ok : ∀ g ∈ gs, g.NativePhase) (oh : ∀ g ∈ hs, g.NativePhase)
    (hd : ∀ g ∈ gs, ∀ h ∈ hs, Disjoint g.support h.support) (ψ : Ket W) :
    csweep gs (csweep hs ψ) = csweep hs (csweep gs ψ) := by
  induction hs generalizing ψ with
  | nil => rfl
  | cons h hs ih =>
    change csweep gs (csweep hs (h.act ψ)) = csweep hs (h.act (csweep gs ψ))
    rw [ih (fun g hg => oh g (List.mem_cons_of_mem _ hg))
      (fun a ha b hb => hd a ha b (List.mem_cons_of_mem _ hb)),
      sweep_gate gs h ok (oh _ List.mem_cons_self) (fun a ha => hd a ha _ List.mem_cons_self)]

private theorem run_sweep (p : CProgram W) (l : CLayer W) (P Q : Finset W)
    (pp : OnWires p P) (lp : OnWires [l] Q) (pd : Disjoint P Q)
    (ok : NativePhase p) (ol : NativePhase [l]) (ψ : Ket W) :
    crun p (csweep l.gates ψ) = csweep l.gates (crun p ψ) := by
  induction p generalizing ψ with
  | nil => rfl
  | cons m p ih =>
    change crun p (csweep m.gates (csweep l.gates ψ)) = csweep l.gates (crun p (csweep m.gates ψ))
    rw [sweep_sweep m.gates l.gates (ok _ List.mem_cons_self) (ol _ List.mem_cons_self)
      (fun g hg h hh => pd.mono (pp _ List.mem_cons_self _ hg) (lp _ List.mem_cons_self _ hh)),
      ih (fun m hm => pp m (List.mem_cons_of_mem _ hm)) (fun m hm => ok m (List.mem_cons_of_mem _ hm))]

def Gatewise (test : CGate W → Prop) (p : CProgram W) : Prop :=
  ∀ l ∈ p, ∀ g ∈ l.gates, test g

/-- Gate occurrences, including gates in parallel clocks. -/
def cgateCount (p : CProgram W) : ℕ := (p.map fun l => l.gates.length).sum

theorem cgateCount_append (p q : CProgram W) :
    cgateCount (p++q) = cgateCount p + cgateCount q := by
  simp [cgateCount]

/-- Zipping preserves gate count and serial action. -/
theorem zip_gatewise_count (test : CGate W → Prop) (p q : CProgram W) (P Q : Finset W) (pp : OnWires p P) (qp : OnWires q Q)
    (h : Disjoint P Q) (okp : NativePhase p) (okq : NativePhase q)
    (tp : Gatewise test p) (tq : Gatewise test q) :
    ∃ r : CProgram W, OnWires r (P ∪ Q) ∧ NativePhase r ∧ Gatewise test r ∧
      cgateCount r = cgateCount p + cgateCount q ∧
      cdepth r = max (cdepth p) (cdepth q) ∧ ∀ ψ, crun r ψ = crun q (crun p ψ) := by
  induction p generalizing q with
  | nil =>
    exact ⟨q,fun l hl g hg => (qp l hl g hg).trans Finset.subset_union_right,okq,tq,by simp [cgateCount],by simp [cdepth],fun _ => rfl⟩
  | cons l p ih =>
    cases q with
    | nil =>
      exact ⟨l::p,fun l hl g hg => (pp l hl g hg).trans Finset.subset_union_left,okp,tp,by simp [cgateCount],
        by simp [cdepth],fun _ => rfl⟩
    | cons m q =>
      have pt : OnWires p P := fun a ha => pp a (List.mem_cons_of_mem _ ha)
      have qt : OnWires q Q := fun a ha => qp a (List.mem_cons_of_mem _ ha)
      have ph : OnWires [l] P := fun _ hl => (List.mem_singleton.mp hl) ▸ pp l List.mem_cons_self
      have qh : OnWires [m] Q := fun _ hl => (List.mem_singleton.mp hl) ▸ qp m List.mem_cons_self
      have op : NativePhase p := fun a ha => okp a (List.mem_cons_of_mem _ ha)
      have oq : NativePhase q := fun a ha => okq a (List.mem_cons_of_mem _ ha)
      have oh : NativePhase [m] := fun _ hl => (List.mem_singleton.mp hl) ▸ okq m List.mem_cons_self
      obtain ⟨r,rw,ro,rt,rc,rd,ra⟩ := ih q pt qt op oq
        (fun a ha => tp a (List.mem_cons_of_mem _ ha)) (fun a ha => tq a (List.mem_cons_of_mem _ ha))
      let k : CLayer W := ⟨l.gates++m.gates,List.pairwise_append.mpr ⟨l.disjoint,m.disjoint,
        fun g hg b hb => h.mono (ph _ List.mem_cons_self _ hg) (qh _ List.mem_cons_self _ hb)⟩⟩
      refine ⟨k::r,?_,?_,?_,?_,?_,?_⟩
      · intro t ht g hg
        rcases List.mem_cons.mp ht with rfl | ht
        · rcases List.mem_append.mp hg with hg | hg
          · exact (pp _ List.mem_cons_self _ hg).trans Finset.subset_union_left
          · exact (qp _ List.mem_cons_self _ hg).trans Finset.subset_union_right
        · exact rw _ ht _ hg
      · intro t ht g hg
        rcases List.mem_cons.mp ht with rfl | ht
        · rcases List.mem_append.mp hg with hg | hg
          · exact okp _ List.mem_cons_self _ hg
          · exact okq _ List.mem_cons_self _ hg
        · exact ro _ ht _ hg
      · intro t ht g hg
        rcases List.mem_cons.mp ht with rfl | ht
        · rcases List.mem_append.mp hg with hg | hg
          · exact tp _ List.mem_cons_self _ hg
          · exact tq _ List.mem_cons_self _ hg
        · exact rt _ ht _ hg
      · simp only [cgateCount,List.map_cons,List.sum_cons,k,List.length_append] at rc ⊢
        omega
      · simp only [cdepth,List.length_cons] at rd ⊢
        omega
      · intro ψ
        change crun r (csweep (l.gates++m.gates) ψ) =
          crun q (csweep m.gates (crun p (csweep l.gates ψ)))
        rw [show ∀ χ, csweep (l.gates++m.gates) χ = csweep m.gates (csweep l.gates χ) from
          fun _ => List.foldl_append,ra,run_sweep p m P Q pt qh h op oh]

theorem zip_gatewise (test : CGate W → Prop) (p q : CProgram W) (P Q : Finset W) (pp : OnWires p P) (qp : OnWires q Q)
    (h : Disjoint P Q) (okp : NativePhase p) (okq : NativePhase q)
    (tp : Gatewise test p) (tq : Gatewise test q) :
    ∃ r : CProgram W, OnWires r (P ∪ Q) ∧ NativePhase r ∧ Gatewise test r ∧
      cdepth r = max (cdepth p) (cdepth q) ∧ ∀ ψ, crun r ψ = crun q (crun p ψ) := by
  obtain ⟨r,rw,ro,rt,_,rd,ra⟩ := zip_gatewise_count test p q P Q pp qp h okp okq tp tq
  exact ⟨r,rw,ro,rt,rd,ra⟩

/-- Zip two disjoint-support programs, with maximum child depth. -/
theorem zip (p q : CProgram W) (P Q : Finset W) (pp : OnWires p P) (qp : OnWires q Q)
    (h : Disjoint P Q) (okp : NativePhase p) (okq : NativePhase q) :
    ∃ r : CProgram W, OnWires r (P ∪ Q) ∧ NativePhase r ∧
      cdepth r = max (cdepth p) (cdepth q) ∧ ∀ ψ, crun r ψ = crun q (crun p ψ) := by
  obtain ⟨r,rw,ro,_,rd,ra⟩ := zip_gatewise (fun _ => True) p q P Q pp qp h okp okq
    (fun _ _ _ _ => True.intro) (fun _ _ _ _ => True.intro)
  exact ⟨r,rw,ro,rd,ra⟩

theorem commute (p q : CProgram W) (P Q : Finset W) (pp : OnWires p P) (qp : OnWires q Q)
    (h : Disjoint P Q) (okp : NativePhase p) (okq : NativePhase q) (ψ : Ket W) :
    crun p (crun q ψ) = crun q (crun p ψ) := by
  induction q generalizing ψ with
  | nil => rfl
  | cons l q ih =>
    have ol : NativePhase [l] := fun _ h => (List.mem_singleton.mp h) ▸ okq l List.mem_cons_self
    have ql : OnWires [l] Q := fun _ h => (List.mem_singleton.mp h) ▸ qp l List.mem_cons_self
    change crun p (crun q (csweep l.gates ψ)) = crun q (csweep l.gates (crun p ψ))
    rw [ih (fun m hm => qp m (List.mem_cons_of_mem _ hm)) (fun m hm => okq m (List.mem_cons_of_mem _ hm)),
      run_sweep p l P Q pp ql h okp ol]

/-- Native gates and explicit phases are already physical. Arbitrary
local unitaries are accepted up to two ports. -/
def NormalizableGate (g : CGate W) : Prop :=
  match g with
  | .native _ | .phase .. => True
  | .local k _ _ => k ≤ 2
  | .mcx cs _ _ | .cnz cs _ _ => cs.card ≤ 1

def Normalizable (p : CProgram W) : Prop :=
  ∀ l ∈ p, ∀ g ∈ l.gates, NormalizableGate g

def replacementDepth : ℕ := 233

private theorem native_singleton (g : CGate W) (h : g.NativePhase) :
    ∃ (p : CProgram W) (z : ℂ), OnWires p g.support ∧ NativePhase p ∧ ‖z‖ = 1 ∧
      cdepth p ≤ replacementDepth ∧ ∀ ψ, crun p ψ = z • g.act ψ := by
  refine ⟨[⟨[g],by simp⟩],1,?_,?_,by simp,by change 1 ≤ 233; decide,fun ψ => ?_⟩
  · intro l hl t ht
    obtain rfl := List.mem_singleton.mp hl
    obtain rfl := List.mem_singleton.mp ht
    exact Finset.Subset.rfl
  · intro l hl t ht
    obtain rfl := List.mem_singleton.mp hl
    obtain rfl := List.mem_singleton.mp ht
    exact h
  · simp [crun,csweep]

theorem disjoint_foldr (g : CGate W) (gs : List (CGate W))
    (h : ∀ t ∈ gs, Disjoint g.support t.support) :
    Disjoint g.support (gs.foldr (fun t s => t.support ∪ s) ∅) := by
  induction gs with
  | nil => simp
  | cons t ts ih =>
    exact Finset.disjoint_union_right.mpr ⟨h t List.mem_cons_self,
      ih (fun u hu => h u (List.mem_cons_of_mem _ hu))⟩


private theorem serial_on (gs : List (Gate W)) (S : Finset W)
    (h : ∀ g ∈ gs, g.support ⊆ S) : OnWires (ofNative (serial gs)) S := by
  intro l hl g hg
  change l ∈ (serial gs).map CLayer.ofNative at hl
  obtain ⟨l,hl',rfl⟩ := List.mem_map.mp hl
  change l ∈ gs.map (fun u => ⟨[u],by simp⟩) at hl'
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl'
  change g ∈ [CGate.native u] at hg
  obtain rfl := List.mem_singleton.mp hg
  exact h u hu

private theorem controls_small (cs : Finset W) (h : cs.card ≤ 1) :
    cs = ∅ ∨ ∃ a, cs = {a} := by
  by_cases e : cs.card = 0
  · exact Or.inl (Finset.card_eq_zero.mp e)
  · exact Or.inr (Finset.card_eq_one.mp (by omega))

private theorem normalize_mcx (cs : Finset W) (t : W) (ht : t ∉ cs) (h : cs.card ≤ 1) :
    ∃ (p : CProgram W) (z : ℂ), OnWires p (insert t cs) ∧ NativePhase p ∧ ‖z‖ = 1 ∧
      cdepth p ≤ replacementDepth ∧ ∀ ψ, crun p ψ = z • (CGate.mcx cs t ht).act ψ := by
  rcases controls_small cs h with rfl | ⟨a,rfl⟩
  · refine ⟨ofNative (serial (xGate t)),1,serial_on _ _ ?_,nativePhase_ofNative _,by simp,
      by change 4 ≤ 233; decide,?_⟩
    · intro g hg
      simp only [xGate,zGate,List.singleton_append,List.cons_append,List.nil_append,List.mem_cons,
        List.mem_nil_iff,or_false] at hg
      rcases hg with rfl|rfl|rfl|rfl <;> simp [Gate.support]
    · intro ψ
      rw [crun_ofNative,run_serial,one_smul]
      funext x
      rw [xGate_act]
      change _ = ψ (Function.update x t (xor (x t) (decide (∀ j ∈ (∅ : Finset W), x j = true))))
      cases hx : x t <;> simp [hx]
  · have ne : a ≠ t := fun e => ht (by simp [e])
    obtain ⟨p,z,ps,po,hz,d,e⟩ := native_singleton (.native (.cnot a t ne)) trivial
    refine ⟨p,z,?_,po,hz,d,?_⟩
    · simpa only [CGate.support,Gate.support,Finset.pair_comm] using ps
    · intro ψ
      rw [e]
      congr 1
      funext x
      change ψ (flipTargets a {t} x) =
        ψ (Function.update x t (xor (x t) (decide (∀ j ∈ ({a} : Finset W), x j = true))))
      congr 1
      funext j
      by_cases hj : j = t
      · subst j; simp [flipTargets]
      · simp [flipTargets,hj,Function.update_of_ne hj]

private theorem normalize_cnz (cs : Finset W) (t : W) (ht : t ∉ cs) (h : cs.card ≤ 1) :
    ∃ (p : CProgram W) (z : ℂ), OnWires p (insert t cs) ∧ NativePhase p ∧ ‖z‖ = 1 ∧
      cdepth p ≤ replacementDepth ∧ ∀ ψ, crun p ψ = z • (CGate.cnz cs t ht).act ψ := by
  rcases controls_small cs h with rfl | ⟨a,rfl⟩
  · obtain ⟨p,z,ps,po,hz,d,e⟩ := native_singleton (.phase t Real.pi) trivial
    refine ⟨p,z,by simpa [CGate.support] using ps,po,hz,d,?_⟩
    · intro ψ
      rw [e]
      congr 1
      funext x
      cases hx : x t <;> simp [CGate.act,hx,Slots.phase,mul_comm Complex.I,Complex.exp_pi_mul_I]
  · have ne : a ≠ t := fun e => ht (by simp [e])
    refine ⟨LocalSynthesis.controlledPhase a t ne Real.pi,1,?_,
      LocalSynthesis.controlledPhase_supported _ _ _ _,by simp,by change 4 ≤ 233; decide,?_⟩
    · intro l hl g hg
      simp only [LocalSynthesis.controlledPhase,List.mem_cons,List.mem_nil_iff,or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;>
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at hg
      · rcases hg with rfl | rfl <;> simp [CGate.support]
      all_goals subst g; simp [CGate.support,Gate.support,Finset.pair_comm]
    · intro ψ
      rw [one_smul]
      funext x
      rw [LocalSynthesis.controlledPhase_action]
      cases ha : x a <;> cases ht' : x t <;> simp [CGate.act,ha,ht',Slots.phase,Complex.exp_pi_mul_I]

theorem normalize_gate [Fintype W] (g : CGate W) (h : NormalizableGate g) :
    ∃ (p : CProgram W) (z : ℂ), OnWires p g.support ∧ NativePhase p ∧ ‖z‖ = 1 ∧
      cdepth p ≤ replacementDepth ∧ ∀ ψ, crun p ψ = z • g.act ψ := by
  cases g with
  | native g => exact native_singleton (.native g) trivial
  | phase q θ => exact native_singleton (.phase q θ) trivial
  | «local» k f u =>
    obtain ⟨p,z,_,ok,hz,d,e⟩ := TwoQubitElimination.normalize_local h f u
    exact ⟨cplace f p,z,onWires_place f p,ok,hz,d,e⟩
  | mcx cs t ht => exact normalize_mcx cs t ht h
  | cnz cs t ht => exact normalize_cnz cs t ht h

theorem normalize_gates [Fintype W] (gs : List (CGate W))
    (dis : gs.Pairwise (fun a b => Disjoint a.support b.support))
    (ok : ∀ g ∈ gs, NormalizableGate g) :
    ∃ (p : CProgram W) (z : ℂ), OnWires p (gs.foldr (fun g s => g.support ∪ s) ∅) ∧
      NativePhase p ∧ ‖z‖ = 1 ∧ cdepth p ≤ replacementDepth ∧
      ∀ ψ, crun p ψ = z • csweep gs ψ := by
  induction gs with
  | nil =>
    exact ⟨[],1,(by intro l hl; cases hl),nativePhase_ofNative [],by simp,by change 0 ≤ _; omega,by simp [crun,csweep]⟩
  | cons g gs ih =>
    obtain ⟨dis,pt⟩ := List.pairwise_cons.mp dis
    obtain ⟨p,z,ps,po,hz,pd,pe⟩ := normalize_gate g (ok _ List.mem_cons_self)
    obtain ⟨q,w,qs,qo,hw,qd,qe⟩ := ih pt (fun t ht => ok t (List.mem_cons_of_mem _ ht))
    have cross := disjoint_foldr g gs dis
    obtain ⟨r,s,ro,rd,re⟩ := zip p q _ _ ps qs cross po qo
    refine ⟨r,z*w,s,ro,by rw [norm_mul,hz,hw,mul_one],rd.le.trans (max_le pd qd),?_⟩
    intro ψ
    rw [re,pe,← crunLinear_apply,map_smul,crunLinear_apply,qe,smul_smul]
    rfl

theorem normalize_layer [Fintype W] (l : CLayer W) (ok : ∀ g ∈ l.gates, NormalizableGate g) :
    ∃ (p : CProgram W) (z : ℂ), NativePhase p ∧ ‖z‖ = 1 ∧ cdepth p ≤ replacementDepth ∧
      ∀ ψ, crun p ψ = z • csweep l.gates ψ := by
  obtain ⟨p,z,_,o,hz,d,a⟩ := normalize_gates l.gates l.disjoint ok
  exact ⟨p,z,o,hz,d,a⟩


theorem normalizable_of_local (l : CLayer W) (h : l.Local 2) :
    ∀ g ∈ l.gates, NormalizableGate g := by
  intro g hg
  have hc := h g hg
  cases g with
  | native | phase => trivial
  | «local» k f u =>
    simpa [CGate.support,NormalizableGate] using hc
  | mcx cs t ht | cnz cs t ht =>
    change (insert t cs).card ≤ 2 at hc
    rw [Finset.card_insert_of_notMem ht] at hc
    change cs.card ≤ 1
    omega
/-- Bounded local layers normalize with no extra wires, constant
clock overhead per input layer, and a single common phase. -/
theorem normalize_program [Fintype W] (p : CProgram W) (ok : Normalizable p) :
    ∃ (q : CProgram W) (z : ℂ), NativePhase q ∧ ‖z‖ = 1 ∧
      cdepth q ≤ replacementDepth*cdepth p ∧ ∀ ψ, crun q ψ = z • crun p ψ := by
  induction p with
  | nil => exact ⟨[],1,nativePhase_ofNative [],by simp,by change 0 ≤ _; omega,by simp [crun]⟩
  | cons l p ih =>
    obtain ⟨q,z,qo,hz,qd,qe⟩ := normalize_layer l (ok _ List.mem_cons_self)
    obtain ⟨r,w,ro,hw,rd,re⟩ := ih (fun t ht => ok t (List.mem_cons_of_mem _ ht))
    refine ⟨q++r,z*w,nativePhase_append qo ro,by rw [norm_mul,hz,hw,mul_one],?_,?_⟩
    · have eq : cdepth (q++r) = cdepth q+cdepth r := List.length_append
      rw [eq]
      change _ ≤ replacementDepth*(p.length+1)
      rw [Nat.mul_succ]
      exact (add_comm _ _).le.trans (Nat.add_le_add rd qd)
    · intro ψ
      rw [crun_append,qe,← crunLinear_apply,map_smul,crunLinear_apply,re,smul_smul]
      rfl

private theorem native_support_positive (g : CGate W) (h : g.NativePhase) :
    1 ≤ g.support.card := by
  cases g with
  | native g =>
    apply Finset.card_pos.mpr
    cases g <;> simp [CGate.support,Gate.support]
  | phase => simp [CGate.support]
  | «local» | mcx | cnz => exact False.elim h

private theorem layer_count_le (gs : List (CGate W))
    (dis : gs.Pairwise (fun a b => Disjoint a.support b.support))
    (ok : ∀ g ∈ gs, g.NativePhase) :
    gs.length ≤ (gs.foldr (fun (g : CGate W) s => g.support ∪ s) ∅).card := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨hd,hs⟩ := List.pairwise_cons.mp dis
    change gs.length+1 ≤ (g.support ∪ gs.foldr (fun g s => g.support ∪ s) ∅).card
    rw [Finset.card_union_of_disjoint (disjoint_foldr g gs hd)]
    have a := ih hs (fun t ht => ok t (List.mem_cons_of_mem _ ht))
    have b := native_support_positive g (ok g List.mem_cons_self)
    omega

private theorem count_on_support (p : CProgram W) (S : Finset W)
    (wires : OnWires p S) (ok : NativePhase p) : cgateCount p ≤ S.card*cdepth p := by
  have layer (l : CLayer W) (hl : l ∈ p) : l.gates.length ≤ S.card := by
    apply (layer_count_le l.gates l.disjoint (ok l hl)).trans
    apply Finset.card_le_card
    have subset (gs : List (CGate W)) (h : ∀ g ∈ gs, g.support ⊆ S) :
        gs.foldr (fun g s => g.support ∪ s) ∅ ⊆ S := by
      induction gs with
      | nil => simp
      | cons g gs ih =>
        exact Finset.union_subset (h _ List.mem_cons_self)
          (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))
    exact subset l.gates (wires l hl)
  unfold cgateCount cdepth
  rw [Nat.mul_comm]
  simpa using List.sum_le_length_nsmul (p.map fun l => l.gates.length) S.card
    (by simpa using layer)

/-- Place a fixed-arity gatewise decomposition on the same wires.
Parallel clocks preserve the depth cap, and the total gate budget is
linear in the source gate count. -/
theorem normalize_local_with [Fintype W] (p : CProgram W) (k d : ℕ)
    (input test : CGate W → Prop)
    (decompose : ∀ g : CGate W, input g → g.support.card ≤ k →
      ∃ (q : CProgram W) (z : ℂ), OnWires q g.support ∧ NativePhase q ∧ Gatewise test q ∧
        ‖z‖ = 1 ∧ cdepth q ≤ d ∧ ∀ x, crun q x = z • g.act x)
    (admitted : Gatewise input p) (locality : ∀ l ∈ p, l.Local k) :
    ∃ (q : CProgram W) (z : ℂ), NativePhase q ∧ Gatewise test q ∧
      ‖z‖ = 1 ∧ cdepth q ≤ d*cdepth p ∧
      cgateCount q ≤ (k*d)*cgateCount p ∧
      ∀ ψ, crun q ψ = z • crun p ψ := by
  have clock (gs : List (CGate W))
      (dis : gs.Pairwise (fun a b => Disjoint a.support b.support))
      (ok : ∀ g ∈ gs, input g) (ar : ∀ g ∈ gs, g.support.card ≤ k) :
      ∃ (q : CProgram W) (z : ℂ), OnWires q (gs.foldr (fun g s => g.support ∪ s) ∅) ∧
        NativePhase q ∧ Gatewise test q ∧ ‖z‖ = 1 ∧ cdepth q ≤ d ∧
        cgateCount q ≤ (k*d)*gs.length ∧
        ∀ ψ, crun q ψ = z • csweep gs ψ := by
    induction gs with
    | nil => exact ⟨[],1,(by simp [OnWires]),nativePhase_ofNative [],(by simp [Gatewise]),
        by simp,by simp [cdepth],by simp [cgateCount],fun ψ => by simp [crun,csweep]⟩
    | cons g gs ih =>
      obtain ⟨hd,hs⟩ := List.pairwise_cons.mp dis
      obtain ⟨a,z,aw,ao,aa,hz,ad,ae⟩ := decompose g (ok g List.mem_cons_self) (ar g List.mem_cons_self)
      have ac : cgateCount a ≤ k*d :=
        (count_on_support a g.support aw ao).trans (Nat.mul_le_mul (ar g List.mem_cons_self) ad)
      obtain ⟨b,w,bw,bo,ba,hw,bd,bc,be⟩ := ih hs
        (fun t ht => ok t (List.mem_cons_of_mem _ ht)) (fun t ht => ar t (List.mem_cons_of_mem _ ht))
      obtain ⟨q,qw,qo,qa,qc,qd,qe⟩ := zip_gatewise_count test a b _ _ aw bw
        (disjoint_foldr g gs hd) ao bo aa ba
      refine ⟨q,z*w,qw,qo,qa,by rw [norm_mul,hz,hw,mul_one],qd.le.trans (max_le ad bd),?_,?_⟩
      · rw [qc,List.length_cons,Nat.mul_succ]
        exact (add_comm _ _).le.trans (Nat.add_le_add bc ac)
      · intro ψ
        rw [qe,ae,← crunLinear_apply,map_smul,crunLinear_apply,be,smul_smul]
        rfl
  induction p with
  | nil => exact ⟨[],1,nativePhase_ofNative [],by simp [Gatewise],by simp,
      by simp [cdepth],by simp [cgateCount],by simp [crun]⟩
  | cons l p ih =>
    have hl := locality l List.mem_cons_self
    obtain ⟨a,z,_,ao,aa,hz,ad,ac,ae⟩ := clock l.gates l.disjoint (admitted l List.mem_cons_self) hl
    obtain ⟨b,w,bo,ba,hw,bd,bc,be⟩ := ih (fun t ht => admitted t (List.mem_cons_of_mem _ ht))
      (fun t ht => locality t (List.mem_cons_of_mem _ ht))
    refine ⟨a++b,z*w,nativePhase_append ao bo,
      (fun l hl => (List.mem_append.mp hl).elim (aa l) (ba l)),
      by rw [norm_mul,hz,hw,mul_one],?_,?_,?_⟩
    · simp only [cdepth,List.length_append,List.length_cons,Nat.mul_succ]
      exact (add_comm _ _).le.trans (Nat.add_le_add bd ad)
    · rw [cgateCount_append]
      change _ ≤ (k*d)*(l.gates.length+cgateCount p)
      rw [Nat.mul_add]
      exact Nat.add_le_add ac bc
    · intro ψ
      rw [crun_append,ae,← crunLinear_apply,map_smul,crunLinear_apply,be,smul_smul]
      rfl

/-- Normalize a bounded-local program while retaining arity and a
linear bound on the number of synthesized gate occurrences. -/
theorem normalize_local_program [Fintype W] (p : CProgram W)
    (locality : ∀ l ∈ p, l.Local 2) :
    ∃ (q : CProgram W) (z : ℂ), NativePhase q ∧ Gatewise (fun g => g.support.card ≤ 2) q ∧
      ‖z‖ = 1 ∧ cdepth q ≤ replacementDepth*cdepth p ∧
      cgateCount q ≤ (2*replacementDepth)*cgateCount p ∧
      ∀ ψ, crun q ψ = z • crun p ψ := by
  apply normalize_local_with p 2 replacementDepth NormalizableGate _ _ _ locality
  · intro g ok hg
    obtain ⟨q,z,hw,np,hz,hd,act⟩ := normalize_gate g ok
    exact ⟨q,z,hw,np,fun l hl t ht => (Finset.card_le_card (hw l hl t ht)).trans hg,hz,hd,act⟩
  · intro l hl
    exact normalizable_of_local l (locality l hl)

/-- Partition one clock into two subclocks, without changing its action. -/
theorem sweep_partition (gs : List (CGate W)) (f : CGate W → Bool)
    (dis : gs.Pairwise (fun a b => Disjoint a.support b.support))
    (ok : ∀ g ∈ gs, g.NativePhase) (ψ : Ket W) :
    csweep gs ψ = csweep (gs.filter (fun g => !f g)) (csweep (gs.filter f) ψ) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨hd,hp⟩ := List.pairwise_cons.mp dis
    have ot : ∀ a ∈ gs, a.NativePhase := fun a ha => ok a (List.mem_cons_of_mem _ ha)
    change csweep gs (g.act ψ) = _
    rw [ih hp ot]
    cases hf : f g
    · simp only [List.filter_cons,hf,Bool.false_eq_true,Bool.not_false,ite_false,ite_true]
      have o (a : CGate W) (ha : a ∈ gs.filter f) : a.NativePhase := ot a (List.mem_of_mem_filter ha)
      have hd' (a : CGate W) (ha : a ∈ gs.filter f) : Disjoint a.support g.support :=
        (hd a (List.mem_of_mem_filter ha)).symm
      rw [sweep_gate _ g o (ok _ List.mem_cons_self) hd']
      rfl
    · simp only [List.filter_cons,hf,Bool.not_true,Bool.false_eq_true,ite_true,ite_false]
      rfl

end
end DepthReduction.Exact.LocalParallel

module

public import DepthReduction.Exact.CompilerWidth
public import DepthReduction.Exact.CompilerCompression
public import DepthReduction.Exact.SharpenedApprox

/-! # Exact finite-basis collapse with disjoint symmetric gates -/

@[expose] public section

namespace DepthReduction.Exact.FiniteBasisCollapse

open Circuit LocalParallel GeneralizedParallel GeneralizedCollapse Manuscript
open AbsoluteCollapse (PolynomialWidth)
open Paper.Composition (Register)
open WeightFlagBank (oracle)
open WeightFlagDecoder (symmetricTable)

noncomputable section

/-- Symmetric oracles XOR their Boolean function of the control count
into one target. The port embedding separates the target from its
controls and witnesses the wires of the whole gate. -/
inductive FiniteGate (W : Type) [DecidableEq W]
  | native (g : Gate W)
  | symmetric (k : ℕ) (ports : Fin k ⊕ Unit ↪ W) (f : ℕ → Bool)

variable {W : Type} [DecidableEq W]

def FiniteGate.support : FiniteGate W → Finset W
  | .native g => g.support
  | .symmetric _ ports _ => Finset.univ.map ports

def FiniteGate.act : FiniteGate W → Ket W → Ket W
  | .native g => g.act
  | .symmetric k ports f =>
    localAction ports (oracle (symmetricTable (fun w : Fin (k+1) => f w.val)))

/-- The AND and threshold subalphabets of the symmetric syntax. -/
def FiniteGate.toffoli (k : ℕ) (ports : Fin k ⊕ Unit ↪ W) : FiniteGate W :=
  .symmetric k ports (fun w => decide (w = k))

def FiniteGate.threshold (k : ℕ) (ports : Fin k ⊕ Unit ↪ W) (t : ℕ) : FiniteGate W :=
  .symmetric k ports (fun w => decide (t ≤ w))

structure FiniteLayer (W : Type) [DecidableEq W] where
  gates : List (FiniteGate W)
  disjoint : gates.Pairwise (fun a b => Disjoint a.support b.support)

abbrev FiniteProgram (W : Type) [DecidableEq W] := List (FiniteLayer W)

def run (ps : FiniteProgram W) (ψ : Ket W) : Ket W :=
  ps.foldl (fun x l => l.gates.foldl (fun v g => g.act v) x) ψ

def ofCircuit (p : Program W) : FiniteProgram W :=
  p.map fun l => ⟨l.gates.map FiniteGate.native,l.disjoint.map _ (fun _ _ h => h)⟩

theorem run_ofCircuit (p : Program W) (ψ : Ket W) : run (ofCircuit p) ψ = Circuit.run p ψ := by
  have act (gs : List (Gate W)) (x : Ket W) :
      (gs.map FiniteGate.native).foldl (fun v g => g.act v) x = sweep gs x := by
    induction gs generalizing x with
    | nil => rfl
    | cons g gs ih => exact ih (g.act x)
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih =>
    change run (ofCircuit p) ((l.gates.map FiniteGate.native).foldl (fun v g => g.act v) ψ) =
      Circuit.run p (sweep l.gates ψ)
    rw [act,ih]

private abbrev nativeAngles : ℝ → Prop := fun _ => False

private theorem finite_gate_uniform :
    ∃ B E : ℕ, ∀ {W : Type} [DecidableEq W] [Fintype W], ∀ g : FiniteGate W,
      ∃ (R : Register) (p : CProgram (W ⊕ R.Wire)),
        OnWires p (workspace g.support R.Wire) ∧ NativePhase p ∧ Gatewise (AllowedAngle nativeAngles) p ∧
        CClean p g.act ∧ cdepth p ≤ max 1 depthBound ∧ Fintype.card R.Wire ≤ B*(Fintype.card W+4)^E := by
  obtain ⟨B,E,H⟩ := exact_symmetric_oracle
  refine ⟨B,E,fun {W} _ _ g => ?_⟩
  cases g with
  | native x =>
    let R : Register := ⟨Empty,inferInstance,inferInstance⟩
    let l : Layer W := ⟨[x],by simp⟩
    let p : CProgram (W ⊕ R.Wire) := cplace Function.Embedding.inl (ofNative [l])
    refine ⟨R,p,?_,nativePhase_place _ (nativePhase_ofNative _),
      allowedAngle_place _ _ (allowedAngle_ofNative _ _),?_,?_,?_⟩
    · intro a ha b hb
      change a ∈ (ofNative [l]).map (CLayer.rename Function.Embedding.inl) at ha
      obtain ⟨a,hm,rfl⟩ := List.mem_map.mp ha
      obtain rfl : a = CLayer.ofNative l := List.mem_singleton.mp hm
      change b ∈ ([CGate.native x] : List (CGate W)).map (CGate.rename Function.Embedding.inl) at hb
      obtain ⟨b,hmem,rfl⟩ := List.mem_map.mp hb
      obtain rfl : b = CGate.native x := List.mem_singleton.mp hmem
      intro i hi
      rw [CGate.support_rename] at hi
      exact Finset.mem_union_left _ hi
    · refine ⟨1,by simp,fun ψ => ?_⟩
      rw [crun_idle_clean _ (nativePhase_ofNative _),crun_ofNative,Circuit.run_singleton]
      simp [l,sweep_cons,sweep_nil,FiniteGate.act]
    · rw [cplace_depth,cdepth_ofNative]
      exact le_max_left _ _
    · simp [R]
  | symmetric k e f =>
    obtain ⟨R,p,hp,dp,wp⟩ := H k f
    let q := cplace (includeWork e) (ofNative p)
    have np := nativePhase_ofNative p
    have placeBound : OnWires q (workspace (FiniteGate.support (.symmetric k e f)) R.Wire) :=
      onWires_include e _ _ Finset.Subset.rfl
    have sem : CClean (ofNative p) (oracle (symmetricTable (fun w : Fin (k+1) => f w.val))) :=
      (cclean_ofNative _ _).2 hp
    have hcard := Fintype.card_le_of_injective e e.injective
    simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit] at hcard wp
    refine ⟨R,q,placeBound,nativePhase_place _ np,allowedAngle_place _ _ (allowedAngle_ofNative _ _),
      clean_place e _ np _ sem,?_,?_⟩
    · change cdepth (cplace (includeWork e) (ofNative p)) ≤ _
      rw [cplace_depth,cdepth_ofNative]
      exact dp.trans (le_max_right _ _)
    · exact (Nat.le_add_left _ _).trans (wp.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))

private theorem finite_layer
    (C : ℕ) {W : Type} [DecidableEq W] [Fintype W]
    (H : ∀ g : FiniteGate W, ∃ (R : Register) (p : CProgram (W ⊕ R.Wire)),
      OnWires p (workspace g.support R.Wire) ∧ NativePhase p ∧ Gatewise (AllowedAngle nativeAngles) p ∧
      CClean p g.act ∧ cdepth p ≤ max 1 depthBound ∧ Fintype.card R.Wire ≤ C)
    (gs : List (FiniteGate W)) (dis : gs.Pairwise (fun a b => Disjoint a.support b.support)) :
    ∃ (R : Register) (p : CProgram (W ⊕ R.Wire)),
      OnWires p (workspace (gs.foldr (fun (g : FiniteGate W) s => g.support ∪ s) ∅) R.Wire) ∧
      NativePhase p ∧ Gatewise (AllowedAngle nativeAngles) p ∧
      CClean p (fun ψ => gs.foldl (fun v g => g.act v) ψ) ∧ cdepth p ≤ max 1 depthBound ∧
      Fintype.card R.Wire ≤ gs.length*C := by
  induction gs with
  | nil =>
    let R : Register := ⟨Empty,inferInstance,inferInstance⟩
    exact ⟨R,[],by simp [OnWires],nativePhase_ofNative [],allowedAngle_ofNative _ [],
      ⟨1,by simp,by simp [crun]⟩,Nat.zero_le _,by simp [R]⟩
  | cons g gs ih =>
    obtain ⟨h,hs⟩ := List.pairwise_cons.mp dis
    have disjoint_tail (ts : List (FiniteGate W)) (hd : ∀ t ∈ ts, Disjoint g.support t.support) :
        Disjoint g.support (ts.foldr (fun t S => t.support ∪ S) ∅) := by
      induction ts with
      | nil => simp
      | cons t ts ih =>
        exact Finset.disjoint_union_right.mpr ⟨hd t List.mem_cons_self,
          ih (fun u hu => hd u (List.mem_cons_of_mem _ hu))⟩
    obtain ⟨A,p,ps,po,pa,hp,dp,wp⟩ := H g
    obtain ⟨B,q,qs,qo,qa,hq,dq,wq⟩ := ih hs
    obtain ⟨r,rr,ro,ra,dr,hr⟩ := parallel_clean_angles nativeAngles p q _ _
      (disjoint_tail gs h) ps qs po qo hp hq pa qa
    refine ⟨A.sum B,r,rr,ro,ra,hr,dr.le.trans (max_le dp dq),?_⟩
    change Fintype.card (A.Wire ⊕ B.Wire) ≤ (gs.length+1)*C
    rw [Fintype.card_sum,Nat.succ_mul]
    exact (Nat.add_le_add wp wq).trans_eq (Nat.add_comm ..)

private theorem depth_compile (C E : ℕ) {W : Type} [Fintype W] [DecidableEq W]
    (H : ∀ g : FiniteGate W, ∃ (R : Register) (p : CProgram (W ⊕ R.Wire)),
      OnWires p (workspace g.support R.Wire) ∧ NativePhase p ∧ Gatewise (AllowedAngle nativeAngles) p ∧
      CClean p g.act ∧ cdepth p ≤ max 1 depthBound ∧ Fintype.card R.Wire ≤ C*(Fintype.card W+4)^E)
    (ps : FiniteProgram W) :
    ∃ (R : Register) (p : Program (W ⊕ R.Wire)), Clean p (run ps) ∧
      depth p ≤ 3*(ps.length*max 1 depthBound) ∧
      Fintype.card (W ⊕ R.Wire) ≤ Fintype.card W+ps.length*(Fintype.card W*(C*(Fintype.card W+4)^E)) := by
  let B := C*(Fintype.card W+4)^E
  have h (p : FiniteProgram W) : ∃ (R : Register) (q : CProgram (W ⊕ R.Wire)),
      NativePhase q ∧ Gatewise (AllowedAngle nativeAngles) q ∧ CClean q (run p) ∧
      cdepth q ≤ p.length*max 1 depthBound ∧ Fintype.card R.Wire ≤ ((p.map fun l => l.gates.length).sum)*B := by
    induction p with
    | nil =>
      let R : Register := ⟨Empty,inferInstance,inferInstance⟩
      exact ⟨R,[],nativePhase_ofNative [],allowedAngle_ofNative _ [],⟨1,by simp,by simp [run,crun]⟩,
        by simp [cdepth],by simp [R]⟩
    | cons l p ih =>
      obtain ⟨A,q,_,qo,qa,qc,qd,qw⟩ := finite_layer B H l.gates l.disjoint
      obtain ⟨R,r,ro,ra,rc,rd,rw⟩ := ih
      let q' : CProgram (W ⊕ (A.Wire ⊕ R.Wire)) := cplace (leftWork (B := R.Wire)) q
      let r' : CProgram (W ⊕ (A.Wire ⊕ R.Wire)) := cplace (rightWork (A := A.Wire)) r
      obtain ⟨z,hz,hzAct⟩ := cserial_clean q r qo ro qc rc
      have act : CClean (q'++r') (run (l :: p)) := by
        refine ⟨z,hz,fun ψ => ?_⟩
        rw [← cserial_eq]
        exact hzAct ψ
      refine ⟨A.sum R,q'++r',nativePhase_append (nativePhase_place _ qo) (nativePhase_place _ ro),
        fun l hl => (List.mem_append.mp hl).elim (allowedAngle_place _ _ qa l) (allowedAngle_place _ _ ra l),
        act,?_,?_⟩
      · change cdepth (q'++r') ≤ (p.length+1)*max 1 depthBound
        rw [show cdepth (q'++r') = cdepth q'+cdepth r' from List.length_append]
        dsimp only [q',r']
        rw [cplace_depth,cplace_depth,Nat.succ_mul]
        exact (Nat.add_le_add qd rd).trans_eq (Nat.add_comm ..)
      · change Fintype.card (A.Wire ⊕ R.Wire) ≤ (l.gates.length+(p.map fun l => l.gates.length).sum)*B
        rw [Fintype.card_sum,Nat.add_mul]
        exact Nat.add_le_add qw rw
  obtain ⟨R,q,qo,qa,⟨z,hz,act⟩,dq,wq⟩ := h ps
  have fixed : Gatewise SharpenedApprox.FixedPhaseGate q := by
    intro l hl g hg
    have n := qo l hl g hg
    have a := qa l hl g hg
    cases g with
    | native => trivial
    | phase => exact False.elim a
    | «local» | mcx | cnz => exact False.elim n
  obtain ⟨p,d,e⟩ := SharpenedApprox.lower_fixed_phase_program q fixed
  refine ⟨R,p,⟨z,hz,fun ψ => (e (cleanInput ψ)).trans (act ψ)⟩,
    d.trans (Nat.mul_le_mul_left _ dq),?_⟩
  rw [Fintype.card_sum]
  apply Nat.add_le_add_left
  apply wq.trans
  change _ * B ≤ ps.length*(Fintype.card W*B)
  rw [← Nat.mul_assoc ps.length]
  apply Nat.mul_le_mul_right
  have layer (l : FiniteLayer W) : l.gates.length ≤ Fintype.card W := by
    have cards (gs : List (FiniteGate W)) (dis : gs.Pairwise (fun a b => Disjoint a.support b.support)) :
        gs.length ≤ (gs.foldr (fun (g : FiniteGate W) s => g.support ∪ s) ∅).card := by
      induction gs with
      | nil => simp
      | cons g gs ih =>
        obtain ⟨dis,rest⟩ := List.pairwise_cons.mp dis
        have cross (ts : List (FiniteGate W)) (hd : ∀ t ∈ ts, Disjoint g.support t.support) :
            Disjoint g.support (ts.foldr (fun t S => t.support ∪ S) ∅) := by
          induction ts with
          | nil => simp
          | cons t ts ih =>
            exact Finset.disjoint_union_right.mpr ⟨hd t List.mem_cons_self,
              ih (fun u hu => hd u (List.mem_cons_of_mem _ hu))⟩
        have pos : 1 ≤ g.support.card := by
          cases g with
          | native t => cases t <;> simp [FiniteGate.support,Gate.support]
          | symmetric k ports f => simp [FiniteGate.support,Fintype.card_sum]
        rw [List.foldr_cons,Finset.card_union_of_disjoint (cross gs dis)]
        simpa only [List.length_cons,Nat.add_comm gs.length 1] using Nat.add_le_add pos (ih rest)
    exact (cards l.gates l.disjoint).trans (Finset.card_le_univ _)
  have := List.sum_le_length_nsmul (ps.map fun l => l.gates.length) (Fintype.card W)
    (fun n hn => by obtain ⟨l,_,rfl⟩ := List.mem_map.mp hn; exact layer l)
  simpa only [List.length_map,nsmul_eq_mul,Nat.cast_id] using this

/-- Corollary 1.5, the inclusion from the largest finite-basis alphabet
into native depth (h_*), uniformly for a fixed source depth.
All four finite-basis classes embed into the symmetric syntax or
contain the native depth-(h_*) outputs. -/
theorem exact_four_way_finite_basis_collapse (C : DepthCompiler) (d : ℕ) :
    ∃ B E : ℕ, ∀ {W : Type} [DecidableEq W] [Fintype W]
      (p : FiniteProgram W), p.length ≤ d → ∃ (R : Register) (q : Program (W ⊕ R.Wire)),
        Clean q (run p) ∧ depth q ≤ C.hStar ∧ Fintype.card (W ⊕ R.Wire) ≤ B*(Fintype.card W+4)^E := by
  obtain ⟨A,F,H⟩ := finite_gate_uniform
  let D := 3*(d*max 1 depthBound)
  let N (n : ℕ) := n+d*(n*(A*(n+4)^F))
  let v := PolynomialWidth.identity
  let c := PolynomialWidth.constant
  have hN : PolynomialWidth N := v.add ((c d).mul (v.mul ((c A).mul ((v.add (c 4)).pow F))))
  obtain ⟨B,E,hB⟩ := (native_spread_width_polynomial C D).comp hN
  refine ⟨B,E,fun p hp => ?_⟩
  obtain ⟨R,q,eq,dep,width⟩ := depth_compile A F H p
  have dcap : depth q ≤ D :=
    dep.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp))
  have wcap : Fintype.card (_ ⊕ R.Wire) ≤ N (Fintype.card _) :=
    width.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp) _)
  obtain ⟨S,compiled,act,cd,cw⟩ := CompilerCompression.native_clean C R q _ _ D wcap dcap eq
  exact ⟨S,compiled,act,cd,cw.trans (hB _)⟩

end
end DepthReduction.Exact.FiniteBasisCollapse

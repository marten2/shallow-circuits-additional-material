module

public import DepthReduction.Exact.MagicNormalization
public import DepthReduction.Exact.SupportedCollapse

/-! # Exact collapse for bounded magic presentations -/

@[expose] public section

namespace DepthReduction.Exact.MagicExactCollapse

open Circuit LocalParallel MagicNormalization
open Paper.Composition (Register)

noncomputable section

variable {W : Type} [DecidableEq W] [Fintype W]

def cliffordWidth (n : ℕ) : ℕ := 69*n+86*n^2

def depthEnvelope (k : ℕ) : ℕ := (k+1)*GeneralClifford.depthBound+k*replacementDepth

private theorem crun_smul {V : Type} [DecidableEq V] (p : CProgram V) (z : ℂ) (v : Ket V) :
    crun p (z • v) = z • crun p v := by rw [← crunLinear_apply,map_smul,crunLinear_apply]

private theorem compile_stage (p : Program W) (hp : GeneralClifford.IsClifford p)
    (l : CLayer W) (hl : l.Local 2) :
    ∃ (R : Register) (q : CProgram (W ⊕ R.Wire)),
      NativePhase q ∧ CClean q (crun (ofNative p ++ [l])) ∧
      cdepth q ≤ GeneralClifford.depthBound+replacementDepth ∧
      Fintype.card R.Wire ≤ cliffordWidth (Fintype.card W) := by
  obtain ⟨cl,d,w⟩ := GeneralClifford.finite_depth_reduction p hp
  obtain ⟨r,z,ok,hz,d',e⟩ := normalize_layer l (normalizable_of_local l hl)
  let R : Register := ⟨GeneralClifford.WorkW p hp,inferInstance,inferInstance⟩
  let q := ofNative (GeneralClifford.compileW p hp)
  let placed := cplace (Function.Embedding.inl : W ↪ W ⊕ GeneralClifford.WorkW p hp) r
  refine ⟨R,?_⟩
  dsimp only [R]
  refine ⟨q++placed,nativePhase_append (nativePhase_ofNative (GeneralClifford.compileW p hp))
    (nativePhase_place (Function.Embedding.inl : W ↪ W ⊕ GeneralClifford.WorkW p hp) ok),?_,?_,?_⟩
  · obtain ⟨c,hc,ce⟩ := cl
    refine ⟨c*z,by rw [norm_mul,hc,hz,mul_one],fun ψ => ?_⟩
    change crun (q++placed) (cleanInput ψ) = _
    dsimp only [q,placed]
    rw [crun_append,crun_ofNative,ce,crun_smul,crun_idle_clean r ok,e,Manuscript.cleanInput_smul,smul_smul]
    rw [crun_append,crun_ofNative]
    rfl
  · have eq : cdepth (q++placed) = cdepth q+cdepth placed := List.length_append
    rw [eq,cdepth_ofNative,cplace_depth]
    exact Nat.add_le_add d d'
  · change Fintype.card (GeneralClifford.WorkW p hp) ≤ cliffordWidth (Fintype.card W)
    change Fintype.card (W ⊕ GeneralClifford.WorkW p hp) ≤ _ at w
    rw [Fintype.card_sum] at w
    unfold cliffordWidth
    omega

private theorem compile_sequence (xs : List (Program W × CLayer W)) (tail : Program W)
    (hcl : ∀ s ∈ xs, GeneralClifford.IsClifford s.1) (hloc : ∀ s ∈ xs, s.2.Local 2)
    (ht : GeneralClifford.IsClifford tail) :
    ∃ (R : Register) (q : CProgram (W ⊕ R.Wire)),
      NativePhase q ∧ CClean q (crun (xs.flatMap (fun s => ofNative s.1 ++ [s.2]) ++ ofNative tail)) ∧
      cdepth q ≤ depthEnvelope xs.length ∧
      Fintype.card R.Wire ≤ (xs.length+1)*cliffordWidth (Fintype.card W) := by
  induction xs with
  | nil =>
    obtain ⟨c,d,w⟩ := GeneralClifford.finite_depth_reduction tail ht
    let R : Register := ⟨GeneralClifford.WorkW tail ht,inferInstance,inferInstance⟩
    let q := ofNative (GeneralClifford.compileW tail ht)
    have oq : NativePhase q := nativePhase_ofNative (GeneralClifford.compileW tail ht)
    refine ⟨R,?_⟩
    dsimp only [R]
    refine ⟨q,oq,?_,?_,?_⟩
    · have eq : crun (ofNative tail) = run tail := funext (crun_ofNative _)
      change CClean (ofNative (GeneralClifford.compileW tail ht)) (crun (ofNative tail))
      rw [eq]
      exact (cclean_ofNative _ _).mpr c
    · exact (cdepth_ofNative (GeneralClifford.compileW tail ht)).le.trans d
    · simp only [List.length_nil,zero_add,one_mul]
      change Fintype.card (GeneralClifford.WorkW tail ht) ≤ cliffordWidth (Fintype.card W)
      change Fintype.card (W ⊕ GeneralClifford.WorkW tail ht) ≤ _ at w
      rw [Fintype.card_sum] at w
      unfold cliffordWidth
      omega
  | cons s xs ih =>
    obtain ⟨A,p,po,pc,pd,pw⟩ := compile_stage s.1 (hcl _ List.mem_cons_self) s.2 (hloc _ List.mem_cons_self)
    obtain ⟨B,q,qo,qc,qd,qw⟩ := ih (fun a ha => hcl _ (List.mem_cons_of_mem _ ha))
      (fun a ha => hloc _ (List.mem_cons_of_mem _ ha))
    refine ⟨A.sum B,cserial p q,cserial_supported p q po qo,?_,?_,?_⟩
    · simp only [List.flatMap_cons]
      rw [List.append_assoc (ofNative s.1 ++ [s.2])]
      rw [show crun (ofNative s.1 ++ [s.2] ++ (xs.flatMap (fun s => ofNative s.1 ++ [s.2]) ++ ofNative tail)) =
          crun (xs.flatMap (fun s => ofNative s.1 ++ [s.2]) ++ ofNative tail) ∘ crun (ofNative s.1 ++ [s.2])
          from funext (crun_append _ _)]
      exact cserial_clean p q po qo pc qc
    · rw [cserial_depth]
      rw [show depthEnvelope (s::xs).length =
          GeneralClifford.depthBound+replacementDepth+depthEnvelope xs.length by
        simp only [depthEnvelope,List.length_cons,Nat.succ_mul]; omega]
      exact Nat.add_le_add pd qd
    · change Fintype.card (A.Wire ⊕ B.Wire) ≤ _
      rw [Fintype.card_sum,show (s::xs).length+1 = (xs.length+1)+1 by simp,
        Nat.succ_mul,add_comm ((xs.length+1)*cliffordWidth (Fintype.card W))]
      exact Nat.add_le_add pw qw

theorem depthEnvelope_mono {a b : ℕ} (h : a ≤ b) : depthEnvelope a ≤ depthEnvelope b :=
  Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_right h _)) (Nat.mul_le_mul_right _ h)

/-- The whole magic presentation is compressed, including arbitrarily
long Clifford prefixes. Width depends on logical width and the stage
count only. The output itself has a certified bounded MagicLevel. -/
theorem exact_magic_collapse (p : CProgram W) (k : ℕ) (h : MagicLevel p k) :
    ∃ (R : Register) (q : CProgram (W ⊕ R.Wire)),
      NativePhase q ∧ CClean q (crun p) ∧ MagicLevel q (depthEnvelope k) ∧
      cdepth q ≤ 2*depthEnvelope k ∧ nativeTDepth q ≤ depthEnvelope k ∧
      Fintype.card (W ⊕ R.Wire) ≤ Fintype.card W+(k+1)*cliffordWidth (Fintype.card W) := by
  obtain ⟨m,hm,rfl⟩ := h
  obtain ⟨R,c,ok,clean,d,w⟩ := compile_sequence m.stages m.tail m.clifford m.localLayer m.tailClifford
  obtain ⟨q,qo,magic,qd,eq⟩ := magic_of_nativePhase c ok
  have dc := d.trans (depthEnvelope_mono hm)
  have bd := qd.trans (Nat.mul_le_mul_left 2 dc)
  have mag : MagicLevel q (depthEnvelope k) := by
    obtain ⟨m,hm,eq⟩ := magic
    exact ⟨m,hm.trans dc,eq⟩
  refine ⟨R,q,qo,?_,mag,bd,nativeTDepth_le_magicLevel _ _ mag,?_⟩
  · obtain ⟨z,hz,h⟩ := clean
    exact ⟨z,hz,fun ψ => (eq _).trans (h ψ)⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add_left (w.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hm 1))) _

end
end DepthReduction.Exact.MagicExactCollapse

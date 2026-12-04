module

public import DepthReduction.Exact.PhaseLanes
public import DepthReduction.Manuscript.Consequences

/-! # Exact composition for supported native and phase chunks -/

@[expose] public section

namespace DepthReduction.Exact

open Circuit
open Paper.Composition (Register)

noncomputable section

variable {L A B : Type} [DecidableEq L] [DecidableEq A] [DecidableEq B] [Fintype L] [Fintype A] [Fintype B]

/-- Compose two programs on the same logical wires, with disjoint work. -/
def cserial (p : CProgram (L ⊕ A)) (q : CProgram (L ⊕ B)) :
    CProgram (L ⊕ (A ⊕ B)) :=
  cplace (Equiv.sumAssoc L A B).toEmbedding
    (cplace Function.Embedding.inl p ++
      cplace (Function.Embedding.inl.trans (PhysicalBlocks.secondLayout L A B).toEmbedding) q)

omit [Fintype L] [Fintype A] [Fintype B] in
theorem cserial_supported (p : CProgram (L ⊕ A)) (q : CProgram (L ⊕ B))
    (okp : NativePhase p) (okq : NativePhase q) : NativePhase (cserial p q) :=
  nativePhase_place _ (nativePhase_append (nativePhase_place _ okp) (nativePhase_place _ okq))

omit [Fintype L] [Fintype A] [Fintype B] in
theorem cserial_depth (p : CProgram (L ⊕ A)) (q : CProgram (L ⊕ B)) :
    cdepth (cserial p q) = cdepth p + cdepth q := by
  unfold cserial
  rw [cplace_depth]
  simp only [cdepth,List.length_append,cplace,List.length_map]

omit [DecidableEq L] [DecidableEq A] [DecidableEq B] [Fintype L] in
private theorem swap_nested (ψ : Ket L) :
    relabel (PhysicalBlocks.secondLayout L A B) (cleanInput (A := A) (cleanInput (A := B) ψ)) =
      cleanInput (A := B) (cleanInput (A := A) ψ) := by
  funext x
  change (if ∀ a : A, x (.inl (.inr a)) = false then
      (if ∀ b : B, x (.inr b) = false then ψ (fun l => x (.inl (.inl l))) else 0) else 0) =
    (if ∀ b : B, x (.inr b) = false then
      (if ∀ a : A, x (.inl (.inr a)) = false then ψ (fun l => x (.inl (.inl l))) else 0) else 0)
  split_ifs <;> rfl

theorem cserial_clean (p : CProgram (L ⊕ A)) (q : CProgram (L ⊕ B))
    (okp : NativePhase p) (okq : NativePhase q) {f g : Ket L → Ket L}
    (cp : CClean p f) (cq : CClean q g) : CClean (cserial p q) (g ∘ f) := by
  obtain ⟨z,hz,cz⟩ := cp
  obtain ⟨w,hw,cw⟩ := cq
  refine ⟨z*w,by rw [norm_mul,hz,hw,mul_one],fun ψ => ?_⟩
  let e := Equiv.sumAssoc L A B
  let s := PhysicalBlocks.secondLayout L A B
  let P : CProgram ((L ⊕ A) ⊕ B) := cplace Function.Embedding.inl p
  let Q : CProgram ((L ⊕ B) ⊕ A) := cplace Function.Embedding.inl q
  have sq : NativePhase Q := nativePhase_place _ okq
  have core : NativePhase (P ++ cplace s.toEmbedding Q) :=
    nativePhase_append (nativePhase_place _ okp) (nativePhase_place _ sq)
  have scalar {U V : Type} (e' : U ≃ V) (x : ℂ) (χ : Ket U) :
      relabel e' (x • χ) = x • relabel e' χ := rfl
  change crun (cplace e.toEmbedding (cplace Function.Embedding.inl p ++
    cplace (Function.Embedding.inl.trans s.toEmbedding) q)) (cleanInput ψ) = _
  rw [← cplace_comp,← nested_input (A := A) (B := B) ψ,crun_place_equiv e _ core,
    crun_append,crun_idle_clean p okp,cz,Manuscript.cleanInput_smul]
  rw [← crunLinear_apply,map_smul,crunLinear_apply,← swap_nested (A := A) (B := B) (f ψ),
    crun_place_equiv s Q sq]
  rw [crun_idle_clean q okq,cw,Manuscript.cleanInput_smul]
  simp only [scalar,smul_smul,Function.comp_apply]
  rw [swap_nested (A := A) (B := B) (g (f ψ)),nested_input (A := A) (B := B)]

variable {M : Type} [DecidableEq M] [Fintype M]

omit [DecidableEq L] [DecidableEq A] [Fintype L] [DecidableEq M] [Fintype M] in
private theorem clean_logical_relabel (e : L ≃ M) (ψ : Ket L) :
    relabel (Equiv.sumCongr e (Equiv.refl A)) (cleanInput (A := A) ψ) =
      cleanInput (relabel e ψ) := by
  funext v
  rfl

theorem cclean_rename_logical (e : L ≃ M) (p : CProgram (L ⊕ A)) (u : CProgram L)
    (okp : NativePhase p) (oku : NativePhase u) (cp : CClean p (crun u)) :
    CClean (cplace (Equiv.sumCongr e (Equiv.refl A)).toEmbedding p)
      (crun (cplace e.toEmbedding u)) := by
  obtain ⟨z,hz,cz⟩ := cp
  refine ⟨z,hz,fun ψ => ?_⟩
  have eq : relabel e (relabel e.symm ψ) = ψ := by
    funext x
    simp [relabel,Function.comp_def]
  nth_rw 1 2 [← eq]
  rw [← clean_logical_relabel,crun_place_equiv _ _ okp,cz,crun_place_equiv _ _ oku,
    ← clean_logical_relabel]
  rfl

/-- One certified bounded-T-depth native source followed by an
independent-wire continuous phase chunk on the same logical register.
The T-depth assumption applies to the native source. -/
theorem native_then_independent_phases :
    ∃ D N : ℕ, ∀ {n d : ℕ} (S : Manuscript.Source n) (_hd : S.tDepth ≤ d)
      (lanes : PhaseLanes.Lanes) (e : lanes.register.Wire ≃ Fin n),
      ∃ (R : Register) (p : CProgram (Fin n ⊕ R.Wire)),
        NativePhase p ∧
        CClean p (crun (ofNative S.program ++ cplace e.toEmbedding lanes.target)) ∧
        cdepth p ≤ Manuscript.depthBound+D ∧
        Fintype.card (Fin n ⊕ R.Wire) ≤
          Manuscript.Assembly.mainPolynomial n d * (2*n+2)^(Manuscript.Assembly.mainExponent*(d+1)^2) + n*N := by
  obtain ⟨D,N,H⟩ := PhaseLanes.collapse_independent_phases
  refine ⟨D,N,fun {n d} S hd lanes e => ?_⟩
  obtain ⟨A,p,pc,pd,pw⟩ := Manuscript.const_t_fanout S hd
  obtain ⟨B,q,qs,qc,qd,qw⟩ := H lanes
  let b := cplace (Equiv.sumCongr e (Equiv.refl B.Wire)).toEmbedding q
  let a := ofNative p
  refine ⟨A.sum B,cserial a b,cserial_supported a b (nativePhase_ofNative _) (nativePhase_place _ qs),?_,?_,?_⟩
  · have c := cserial_clean a b (nativePhase_ofNative _) (nativePhase_place _ qs)
        ((cclean_ofNative _ _).mpr pc) (cclean_rename_logical e q lanes.target qs lanes.target_supported qc)
    rw [show crun (ofNative S.program ++ cplace e.toEmbedding lanes.target) =
      crun (cplace e.toEmbedding lanes.target) ∘ crun (ofNative S.program) from funext (crun_append _ _)]
    simpa only [show crun (ofNative S.program) = run S.program from funext (crun_ofNative _)] using c
  · rw [cserial_depth,cdepth_ofNative]
    exact Nat.add_le_add pd (by simpa only [b,cplace_depth] using qd)
  · have card : Fintype.card lanes.register.Wire = n := (Fintype.card_congr e).trans (Fintype.card_fin n)
    simp only [Fintype.card_sum,Fintype.card_fin,card] at pw qw ⊢
    omega

/-- A supported chunk carries its native source and the actual
identification of its phase lanes with the same logical wires. -/
structure SupportedChunk (n : ℕ) where
  source : Manuscript.Source n
  lanes : PhaseLanes.Lanes
  layout : lanes.register.Wire ≃ Fin n

def SupportedChunk.target {n : ℕ} (x : SupportedChunk n) : CProgram (Fin n) :=
  ofNative x.source.program ++ cplace x.layout.toEmbedding x.lanes.target

/-- Uniform compilation of lists of the supported chunks. A fixed
chunk count and a fixed native T-depth cap yield absolute depth and
polynomial total width. -/
theorem supported_chunk_collapse :
    ∃ D N : ℕ, ∀ {n d : ℕ} (xs : List (SupportedChunk n))
      (_ok : ∀ x ∈ xs, x.source.tDepth ≤ d),
      ∃ (R : Register) (p : CProgram (Fin n ⊕ R.Wire)),
        let W := Manuscript.Assembly.mainPolynomial n d *
          (2*n+2)^(Manuscript.Assembly.mainExponent*(d+1)^2) + n*N
        NativePhase p ∧ CClean p (crun (xs.flatMap SupportedChunk.target)) ∧
        cdepth p ≤ xs.length * (Manuscript.depthBound+D) ∧
        Fintype.card (Fin n ⊕ R.Wire) ≤ n+xs.length*W := by
  obtain ⟨D,N,H⟩ := native_then_independent_phases
  refine ⟨D,N,fun {n d} xs ok => ?_⟩
  let W := Manuscript.Assembly.mainPolynomial n d *
    (2*n+2)^(Manuscript.Assembly.mainExponent*(d+1)^2) + n*N
  induction xs with
  | nil =>
    let R : Register := ⟨Empty,inferInstance,inferInstance⟩
    refine ⟨R,[],nativePhase_ofNative [],⟨1,by simp,fun ψ => by simp [crun]⟩,?_,?_⟩
    · simp [cdepth]
    · simp [R]
  | cons x xs ih =>
    obtain ⟨A,p,ps,pc,pd,pw⟩ := H x.source (ok x List.mem_cons_self) x.lanes x.layout
    obtain ⟨B,q,qs,qc,qd,qw⟩ := ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))
    refine ⟨A.sum B,cserial p q,cserial_supported p q ps qs,?_,?_,?_⟩
    · rw [List.flatMap_cons,show crun (x.target ++ xs.flatMap SupportedChunk.target) =
        crun (xs.flatMap SupportedChunk.target) ∘ crun x.target from funext (crun_append _ _)]
      exact cserial_clean p q ps qs pc qc
    · rw [cserial_depth]
      simp only [List.length_cons,Nat.succ_mul]
      omega
    · change Fintype.card (Fin n ⊕ (A.Wire ⊕ B.Wire)) ≤ n+(x::xs).length*W
      change Fintype.card (Fin n ⊕ B.Wire) ≤ n+xs.length*W at qw
      change Fintype.card (Fin n ⊕ A.Wire) ≤ W at pw
      simp only [Fintype.card_sum,Fintype.card_fin,List.length_cons,Nat.succ_mul] at pw qw ⊢
      omega

/-- A synthesis certificate on the small register transfers to every
injective port map and every ambient ket, with the same global phase. -/
theorem local_synthesis_place {k : ℕ} (ports : Fin k ↪ L) (U : LocalUnitary k)
    (p : CProgram (Fin k)) (ok : NativePhase p) (z : ℂ)
    (h : ∀ ψ : Ket (Fin k),
      crun p ψ = z • (U (WithLp.toLp 2 ψ)).ofLp) (ψ : Ket L) :
    crun (cplace ports p) ψ = z • (CGate.local k ports U).act ψ := by
  classical
  let C := {i : L // i ∉ Set.range ports}
  let _ : Fintype C := Fintype.ofFinite C
  let e : Fin k ⊕ C ≃ L :=
    (Equiv.sumCongr (Equiv.ofInjective ports ports.injective) (Equiv.refl C)).trans
      (Equiv.sumCompl (· ∈ Set.range ports))
  have inl (i : Fin k) : e (.inl i) = ports i := rfl
  have inr (i : C) : e (.inr i) = i.val := rfl
  have pe : Function.Embedding.inl.trans e.toEmbedding = ports :=
    Function.Embedding.ext inl
  funext x
  rw [← pe,crun_place_split p ok e,h]
  have coords (y : Fin k → Bool) :
      Sum.elim y (x ∘ e ∘ Sum.inr) ∘ e.symm = overwrite ports x y := by
    funext j
    by_cases hj : j ∈ Set.range ports
    · obtain ⟨i,rfl⟩ := hj
      rw [← inl i]
      change (Sum.elim y (x ∘ e ∘ Sum.inr)) (e.symm (e (.inl i))) = overwrite ports x y (e (.inl i))
      rw [e.symm_apply_apply,inl]
      exact (congrFun (overwrite_on ports x y) i).symm
    · let j' : C := ⟨j,hj⟩
      have eq : e (.inr j') = j := inr j'
      rw [← eq]
      change (Sum.elim y (x ∘ e ∘ Sum.inr)) (e.symm (e (.inr j'))) = overwrite ports x y (e (.inr j'))
      rw [e.symm_apply_apply,overwrite_off ports x y (e (.inr j')) (fun hm => hj (eq ▸ hm))]
      rfl
  have labels : x ∘ e ∘ Sum.inl = x ∘ ports := funext fun _ => rfl
  have slice : (fun y => ψ (Sum.elim y (x ∘ e ∘ Sum.inr) ∘ e.symm)) =
      (fun y => ψ (overwrite ports x y)) := funext fun y => congrArg ψ (coords y)
  rw [slice,labels]
  rfl

end
end DepthReduction.Exact

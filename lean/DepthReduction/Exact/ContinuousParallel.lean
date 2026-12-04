module

public import DepthReduction.Exact.ContinuousInverse

/-! # Parallel placement for continuous native/phase clocks -/

@[expose] public section

namespace DepthReduction.Exact

open Circuit

noncomputable section

variable {A B : Type} [DecidableEq A] [DecidableEq B]

/-- Merge a pair of clocks on disjoint summands. -/
def cparallelLayer (p : CLayer A) (q : CLayer B) : CLayer (A ⊕ B) :=
  let l := p.rename (Function.Embedding.inl : A ↪ A ⊕ B)
  let r := q.rename (Function.Embedding.inr : B ↪ A ⊕ B)
  ⟨l.gates ++ r.gates,List.pairwise_append.mpr ⟨l.disjoint,r.disjoint,by
    intro g hg h hh
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hg
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hh
    simp only [CGate.support_rename,Finset.disjoint_left,Finset.mem_map]
    rintro _ ⟨a,_,rfl⟩ ⟨b,_,e⟩
    cases e⟩⟩

def cidle : CLayer A := ⟨[],by simp⟩

/-- Zip the clocks, using idle clocks past either input's end. -/
def cparallel : CProgram A → CProgram B → CProgram (A ⊕ B)
  | [], qs => qs.map (cparallelLayer cidle)
  | p :: ps, [] => cparallelLayer p cidle :: ps.map (cparallelLayer · cidle)
  | p :: ps, q :: qs => cparallelLayer p q :: cparallel ps qs

theorem cparallel_depth (p : CProgram A) (q : CProgram B) :
    cdepth (cparallel p q) = max (cdepth p) (cdepth q) := by
  induction p generalizing q with
  | nil => simp [cparallel,cdepth]
  | cons l p ih =>
    cases q with
    | nil => simp [cparallel,cdepth]
    | cons h q =>
      change (cparallel p q).length + 1 = max (p.length + 1) (q.length + 1)
      have h := ih q
      unfold cdepth at h
      omega

private theorem cparallelLayer_supported (p : CLayer A) (q : CLayer B)
    (hp : NativePhase [p]) (hq : NativePhase [q]) : NativePhase [cparallelLayer p q] := by
  intro l hl g hg
  obtain rfl := List.mem_singleton.mp hl
  change g ∈ (p.rename Function.Embedding.inl).gates ++ (q.rename Function.Embedding.inr).gates at hg
  rcases List.mem_append.mp hg with h | h
  · exact nativePhase_place Function.Embedding.inl hp _ List.mem_cons_self _ h
  · exact nativePhase_place Function.Embedding.inr hq _ List.mem_cons_self _ h

private theorem idle_supported {X : Type} [DecidableEq X] : NativePhase ([cidle] : CProgram X) := by
  intro l hl g hg
  obtain rfl := List.mem_singleton.mp hl
  exact False.elim (List.not_mem_nil hg)

private theorem supported_tail {X : Type} [DecidableEq X] {l : CLayer X} {ls : CProgram X}
    (ok : NativePhase (l::ls)) : NativePhase ls :=
  fun m hm => ok m (List.mem_cons_of_mem _ hm)

private theorem supported_head {X : Type} [DecidableEq X] {l : CLayer X} {ls : CProgram X}
    (ok : NativePhase (l::ls)) : NativePhase [l] := by
  intro m hm
  obtain rfl := List.mem_singleton.mp hm
  exact ok _ List.mem_cons_self

private theorem cparallel_pad (v : CProgram A) :
    cparallel v ([] : CProgram B) = v.map (cparallelLayer · cidle) := by
  cases v <;> rfl

theorem cparallel_supported (p : CProgram A) (q : CProgram B)
    (hp : NativePhase p) (hq : NativePhase q) : NativePhase (cparallel p q) := by
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => exact nativePhase_ofNative []
    | cons q qs ih =>
      exact nativePhase_append (cparallelLayer_supported cidle q idle_supported (supported_head hq))
        (ih (supported_tail hq))
  | cons p ps ih =>
    cases q with
    | nil =>
      change NativePhase (cparallelLayer p cidle :: ps.map (cparallelLayer · cidle))
      rw [← cparallel_pad]
      exact nativePhase_append (cparallelLayer_supported p cidle (supported_head hp) idle_supported)
        (ih [] (supported_tail hp) hq)
    | cons q qs =>
      exact nativePhase_append (cparallelLayer_supported p q (supported_head hp) (supported_head hq))
        (ih qs (supported_tail hp) (supported_tail hq))

variable [Fintype A] [Fintype B]

private theorem left_tensor (p : CProgram A) (ok : NativePhase p) (ψ : Ket A) (φ : Ket B) :
    crun (cplace (Function.Embedding.inl : A ↪ A ⊕ B) p) (tensor ψ φ) =
      tensor (crun p ψ) φ := by
  funext x
  let a := x ∘ Sum.inl
  let b := x ∘ Sum.inr
  have act := congrFun (crun_place_slice p ok (tensor ψ φ) b) a
  change crun _ _ (Sum.elim a b) = crun p _ a at act
  have he : Sum.elim a b = x := by funext i; cases i <;> rfl
  rw [he] at act
  rw [act]
  have slice : Spectator.slice (tensor ψ φ) b = φ b • ψ := by
    funext y
    change ψ y * φ b = φ b * ψ y
    exact mul_comm _ _
  rw [slice,← crunLinear_apply,map_smul,crunLinear_apply]
  change φ b * crun p ψ a = crun p ψ a * φ b
  exact mul_comm _ _

private theorem right_tensor (p : CProgram B) (ok : NativePhase p) (ψ : Ket A) (φ : Ket B) :
    crun (cplace (Function.Embedding.inr : B ↪ A ⊕ B) p) (tensor ψ φ) =
      tensor ψ (crun p φ) := by
  let e := Equiv.sumComm B A
  have hp : (Function.Embedding.inl : B ↪ B ⊕ A).trans e.toEmbedding =
      (Function.Embedding.inr : B ↪ A ⊕ B) := Function.Embedding.ext fun _ => rfl
  have t (u : Ket B) : relabel e (tensor u ψ) = tensor ψ u := by
    funext x
    change u (x ∘ Sum.inr) * ψ (x ∘ Sum.inl) = ψ (x ∘ Sum.inl) * u (x ∘ Sum.inr)
    exact mul_comm _ _
  rw [← hp,← cplace_comp,← t φ,
    crun_place_equiv e _ (nativePhase_place _ ok),left_tensor p ok,t]

private theorem ctensor_layer (p : CLayer A) (q : CLayer B)
    (hp : NativePhase [p]) (hq : NativePhase [q]) (ψ : Ket A) (φ : Ket B) :
    csweep (cparallelLayer p q).gates (tensor ψ φ) =
      tensor (csweep p.gates ψ) (csweep q.gates φ) := by
  change csweep (_ ++ _) _ = _
  rw [show ∀ (ps qs : List (CGate (A ⊕ B))) χ,
    csweep (ps++qs) χ = csweep qs (csweep ps χ) from fun _ _ _ => List.foldl_append]
  exact ((congrArg (crun (cplace Function.Embedding.inr [q])) (left_tensor [p] hp ψ φ)).trans
    (right_tensor [q] hq (csweep p.gates ψ) φ))

/-- The zipper implements the tensor product with maximum depth. -/
theorem cparallel_tensor (p : CProgram A) (q : CProgram B)
    (hp : NativePhase p) (hq : NativePhase q) (ψ : Ket A) (φ : Ket B) :
    crun (cparallel p q) (tensor ψ φ) = tensor (crun p ψ) (crun q φ) := by
  induction p generalizing q ψ φ with
  | nil =>
    induction q generalizing φ with
    | nil => rfl
    | cons q qs ih =>
      change crun (cparallel [] qs) (csweep (cparallelLayer cidle q).gates (tensor ψ φ)) = _
      rw [ctensor_layer cidle q idle_supported (supported_head hq)]
      exact ih (supported_tail hq) (csweep q.gates φ)
  | cons p ps ih =>
    cases q with
    | nil =>
      change crun (ps.map (cparallelLayer · cidle)) (csweep (cparallelLayer p cidle).gates (tensor ψ φ)) = _
      rw [← cparallel_pad,ctensor_layer p cidle (supported_head hp) idle_supported]
      exact ih [] (supported_tail hp) hq (csweep p.gates ψ) φ
    | cons q qs =>
      change crun (cparallel ps qs) (csweep (cparallelLayer p q).gates (tensor ψ φ)) = _
      rw [ctensor_layer p q (supported_head hp) (supported_head hq)]
      exact ih qs (supported_tail hp) (supported_tail hq) (csweep p.gates ψ) (csweep q.gates φ)

section Clean

variable {X Y : Type} [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]

/-- Collect the logical wires first and the private work wires second. -/
def parallelLayout (A B X Y : Type) : (A ⊕ X) ⊕ (B ⊕ Y) ≃ (A ⊕ B) ⊕ (X ⊕ Y) where
  toFun
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr x) => .inr (.inl x)
    | .inr (.inl b) => .inl (.inr b)
    | .inr (.inr y) => .inr (.inr y)
  invFun
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr b) => .inr (.inl b)
    | .inr (.inl x) => .inl (.inr x)
    | .inr (.inr y) => .inr (.inr y)
  left_inv := by rintro ((a|x)|(b|y)) <;> rfl
  right_inv := by rintro ((a|b)|(x|y)) <;> rfl

theorem parallelLayout_clean_tensor (ψ : Ket A) (φ : Ket B) :
    relabel (parallelLayout A B X Y) (tensor (cleanInput (A := X) ψ) (cleanInput (A := Y) φ)) =
      cleanInput (A := X ⊕ Y) (tensor ψ φ) := by
  funext v
  let a := fun i : A => v (.inl (.inl i))
  let b := fun i : B => v (.inl (.inr i))
  let x := fun i : X => v (.inr (.inl i))
  let y := fun i : Y => v (.inr (.inr i))
  change (if ∀ i, x i = false then ψ a else 0) * (if ∀ i, y i = false then φ b else 0) =
    if ∀ i : X ⊕ Y, v (.inr i) = false then ψ a * φ b else 0
  simp only [Sum.forall]
  by_cases hx : ∀ i, x i = false <;> by_cases hy : ∀ i, y i = false <;> simp [hx,hy,x,y] at *

private def cleanLinear {L W : Type} [Fintype W] : Ket L →ₗ[ℂ] Ket (L ⊕ W) where
  toFun := cleanInput
  map_add' x y := by
    funext j
    by_cases h : ∀ a : W, j (.inr a) = false <;> simp [cleanInput,h]
  map_smul' c x := by
    funext j
    by_cases h : ∀ a : W, j (.inr a) = false <;> simp [cleanInput,h]

private theorem cleanLinear_apply {L W : Type} [Fintype W] (ψ : Ket L) :
    cleanLinear (W := W) ψ = cleanInput ψ := rfl

/-- Place two clean circuits in parallel. The conclusion holds on
arbitrary joint kets, including entangled inputs. -/
theorem cparallel_clean (p : CProgram (A ⊕ X)) (q : CProgram (B ⊕ Y))
    (u : CProgram A) (v : CProgram B) (hp : NativePhase p) (hq : NativePhase q)
    (hu : NativePhase u) (hv : NativePhase v)
    (cp : CClean p (crun u)) (cq : CClean q (crun v)) :
    CClean (cplace (parallelLayout A B X Y).toEmbedding (cparallel p q)) (crun (cparallel u v)) := by
  obtain ⟨z,hz,cz⟩ := cp
  obtain ⟨w,hw,cw⟩ := cq
  refine ⟨z*w,by rw [norm_mul,hz,hw,mul_one],fun ψ => ?_⟩
  let e := parallelLayout A B X Y
  let a := (crunLinear (cplace e.toEmbedding (cparallel p q))).comp cleanLinear
  let b := (z*w) • (cleanLinear (W := X ⊕ Y)).comp (crunLinear (cparallel u v))
  suffices h : a ψ = b ψ by
    simpa only [a,b,LinearMap.comp_apply,LinearMap.smul_apply,cleanLinear_apply,crunLinear_apply] using h
  have prod (f : Ket A) (g : Ket B) : a (tensor f g) = b (tensor f g) := by
    simp only [a,b,LinearMap.comp_apply,LinearMap.smul_apply,cleanLinear_apply,crunLinear_apply]
    rw [← parallelLayout_clean_tensor f g,crun_place_equiv e _ (cparallel_supported p q hp hq),
      cparallel_tensor p q hp hq,cz,cw,cparallel_tensor u v hu hv]
    rw [← parallelLayout_clean_tensor (crun u f) (crun v g)]
    funext i
    simp only [relabel,tensor,Pi.smul_apply,smul_eq_mul]
    ring
  have expansion : ψ = ∑ x, ψ x • NativeBank.basis x := by
    funext y
    simp [NativeBank.basis,Finset.sum_apply,mul_ite]
  nth_rw 1 2 [expansion]
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul,map_smul]
  congr 1
  have hx : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext j; cases j <;> rfl
  rw [← hx,NativeBank.tensor_basis]
  exact prod _ _

end Clean

end
end DepthReduction.Exact

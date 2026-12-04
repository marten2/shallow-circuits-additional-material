module

public import DepthReduction.Exact.DyadicResidual
public import DepthReduction.Efficient.OverlappingPrograms
public import DepthReduction.NativePauli

/-! # Native implementation of the second cyclotomic embedding -/

@[expose] public section

namespace DepthReduction.Exact.SmallRegister.SigmaNative

open Circuit

noncomputable section

/-- Under the sign embedding a T needs two extra S gates. The minus
sign on H is tracked as a scalar. -/
def gateProgram {W : Type} [DecidableEq W] (g : Gate W) : Program W :=
  match g with
  | .T w => serial [.T w,.S w,.S w]
  | _ => serial [g]

def gateSign {W : Type} [DecidableEq W] (g : Gate W) : ℂ :=
  match g with | .H _ => -1 | _ => 1

theorem gateProgram_depth {W : Type} [DecidableEq W] (g : Gate W) :
    depth (gateProgram g) ≤ 3 := by cases g <;> simp [gateProgram,serial,depth]

theorem gateSign_unit {W : Type} [DecidableEq W] (g : Gate W) : ‖gateSign g‖ = 1 := by
  cases g <;> simp [gateSign]

theorem gate_embedding {W : Type} [DecidableEq W] (g : Gate W) (v : (W → Bool) → K8) :
    complexEmbedding ∘ sigma ∘ fieldAct g v =
      gateSign g • run (gateProgram g) (complexEmbedding ∘ sigma ∘ v) := by
  have act (x : W → Bool) :
      complexEmbedding (fieldAct g (sigma ∘ v) x) = g.act (complexEmbedding ∘ sigma ∘ v) x :=
    fieldAct_embedding g (sigma ∘ v) x
  funext x
  cases g with
  | H q =>
    simp only [Function.comp_apply,fieldAct,map_add,map_mul,sigma_hEntry,map_neg,
      gateSign,gateProgram,run_serial,sweep_cons,sweep_nil,Pi.smul_apply,smul_eq_mul] at *
    rw [← act]
    ring
  | S q =>
    simp only [Function.comp_apply,fieldAct,map_mul,sigma_sEntry,gateSign,gateProgram,
      run_serial,sweep_cons,sweep_nil,Pi.smul_apply,smul_eq_mul,one_mul] at *
    exact act x
  | T q =>
    simp only [Function.comp_apply,fieldAct,map_mul,sigma_tEntry,gateSign,gateProgram,
      run_serial,sweep_cons,sweep_nil,Pi.smul_apply,smul_eq_mul,one_mul,Gate.act] at *
    cases h : x q <;> simp [h,tEntry,complexEmbedding_zeta] <;> ring_nf <;> simp [Complex.I_sq]
  | cnot c t h => simp [gateSign,gateProgram,run_serial,sweep_cons,Gate.act,fieldAct]
  | fanout c ts h => simp [gateSign,gateProgram,run_serial,sweep_cons,Gate.act,fieldAct]

def gateListProgram {W : Type} [DecidableEq W] (gs : List (Gate W)) : Program W :=
  gs.flatMap gateProgram

def gateListSign {W : Type} [DecidableEq W] (gs : List (Gate W)) : ℂ :=
  (gs.map gateSign).prod

theorem gateListSign_unit {W : Type} [DecidableEq W] (gs : List (Gate W)) :
    ‖gateListSign gs‖ = 1 := by
  induction gs with
  | nil => simp [gateListSign]
  | cons g gs ih =>
    change ‖gateSign g * gateListSign gs‖ = 1
    rw [norm_mul,gateSign_unit,ih,one_mul]

theorem gateListProgram_depth {W : Type} [DecidableEq W] (gs : List (Gate W)) :
    depth (gateListProgram gs) ≤ 3*gs.length := by
  induction gs with
  | nil => simp [gateListProgram,depth]
  | cons g gs ih =>
    have d := gateProgram_depth g
    simp only [gateListProgram,depth,List.flatMap_cons,List.length_append,List.length_cons] at *
    omega

theorem gateList_embedding {W : Type} [DecidableEq W] (gs : List (Gate W))
    (v : (W → Bool) → K8) :
    complexEmbedding ∘ sigma ∘ gs.foldl (fun u g => fieldAct g u) v =
      gateListSign gs • run (gateListProgram gs) (complexEmbedding ∘ sigma ∘ v) := by
  induction gs generalizing v with
  | nil => simp [gateListSign,gateListProgram,run_nil]
  | cons g gs ih =>
    change complexEmbedding ∘ sigma ∘ gs.foldl (fun u g => fieldAct g u) (fieldAct g v) = _
    rw [ih,gate_embedding]
    simp only [gateListSign,gateListProgram,List.map_cons,List.prod_cons,List.flatMap_cons,run_append]
    rw [← linearRun_apply,map_smul,linearRun_apply,smul_smul]
    rw [mul_comm]

/-- Compile a conjugate native circuit with an explicit sign and at
most three clocks per original gate. This is a gate-count bound. -/
theorem native_second_embedding {W : Type} [DecidableEq W] (p : Program W) :
    ∃ (q : Program W) (z : ℂ),
      ‖z‖ = 1 ∧ depth q ≤ 3*(p.flatMap Layer.gates).length ∧
      ∀ v, complexEmbedding ∘ sigma ∘ fieldRun p v =
        z • run q (complexEmbedding ∘ sigma ∘ v) := by
  let gs := p.flatMap Layer.gates
  exact ⟨gateListProgram gs,gateListSign gs,gateListSign_unit gs,
    gateListProgram_depth gs,gateList_embedding gs⟩

open OverlappingPrograms

private theorem gateProgram_uses {W : Type} [DecidableEq W] (g : Gate W) :
    Uses (gateProgram g) (fun w => w ∈ g.support) := by
  intro l hl k hk w hw
  cases g <;> simp [gateProgram,serial] at hl
  all_goals rcases hl with rfl | rfl | rfl <;> simp_all [Gate.support]

private theorem zip_uses {W : Type} [DecidableEq W] {S : W → Prop}
    (p q : Program W) (h : Separate p q) (hp : Uses p S) (hq : Uses q S) :
    Uses (zip p q h) S := by
  induction p generalizing q with
  | nil => exact hq
  | cons l p ih =>
    cases q with
    | nil => exact hp
    | cons r q =>
      intro a ha g hg w hw
      change a ∈ _ :: _ at ha
      rcases List.mem_cons.mp ha with rfl|ha
      · change g ∈ l.gates ++ r.gates at hg
        rcases List.mem_append.mp hg with hg|hg
        · exact hp l (by simp) g hg w hw
        · exact hq r (by simp) g hg w hw
      · exact ih _ _ (fun b hb => hp b (List.mem_cons_of_mem _ hb))
          (fun b hb => hq b (List.mem_cons_of_mem _ hb)) a ha g hg w hw

private theorem parallel_gateList {W : Type} [DecidableEq W] (gs : List (Gate W))
    (h : gs.Pairwise (fun a b => Disjoint a.support b.support)) :
    ∃ r : Program W, depth r ≤ 3 ∧
      Uses r (fun w => ∃ g ∈ gs, w ∈ g.support) ∧
      ∀ ψ, run r ψ = run (gateListProgram gs) ψ := by
  induction gs with
  | nil =>
    exact ⟨[],by simp [depth],fun _ hl => (List.not_mem_nil hl).elim,fun _ => rfl⟩
  | cons g gs ih =>
    obtain ⟨q,d,qu,act⟩ := ih h.of_cons
    have gh (k : Gate W) (hk : k ∈ gs) : Disjoint g.support k.support :=
      (List.pairwise_cons.mp h).1 k hk
    have separate : Separate (gateProgram g) q := by
      intro a ha b hb k hk l hl
      rw [Finset.disjoint_left]
      intro w wk wl
      have wg := gateProgram_uses g a ha k hk w wk
      obtain ⟨j,hj,wj⟩ := qu b hb l hl w wl
      exact (Finset.disjoint_left.mp (gh j hj)) wg wj
    refine ⟨zip (gateProgram g) q separate,?_,?_,?_⟩
    · rw [zip_depth]
      exact max_le (gateProgram_depth g) d
    · exact zip_uses _ _ separate
        ((gateProgram_uses g).mono (fun w hw => ⟨g,by simp,hw⟩))
        (qu.mono (fun w ⟨j,hj,hw⟩ => ⟨j,List.mem_cons_of_mem _ hj,hw⟩))
    · intro ψ
      rw [zip_run,act]
      exact (run_append _ _ _).symm

/-- Preserve clock parallelism in the second embedding. Every
original layer uses at most three native clocks. -/
theorem native_second_embedding_depth {W : Type} [DecidableEq W] (p : Program W) :
    ∃ (q : Program W) (z : ℂ),
      (z = 1 ∨ z = -1) ∧ depth q ≤ 3*depth p ∧
      ∀ v, complexEmbedding ∘ sigma ∘ fieldRun p v =
        z • run q (complexEmbedding ∘ sigma ∘ v) := by
  induction p with
  | nil => exact ⟨[],1,Or.inl rfl,by simp [depth],fun _ => by simp [fieldRun,run_nil]⟩
  | cons l p ih =>
    obtain ⟨q,z,hz,d,e⟩ := ih
    obtain ⟨r,dr,_,er⟩ := parallel_gateList l.gates l.disjoint
    let s := gateListSign l.gates
    have signs (gs : List (Gate W)) : gateListSign gs = 1 ∨ gateListSign gs = -1 := by
      induction gs with
      | nil => exact Or.inl rfl
      | cons g gs ih =>
        change gateSign g * gateListSign gs = 1 ∨ gateSign g * gateListSign gs = -1
        cases g <;> rcases ih with h|h <;> simp [gateSign,h]
    have zsign : z*s = 1 ∨ z*s = -1 := by
      rcases hz with h|h <;> rcases signs l.gates with j|j <;>
        simp [h,show s = gateListSign l.gates from rfl,j]
    refine ⟨r++q,z*s,zsign,?_,?_⟩
    · simp only [depth,List.length_append,List.length_cons] at *
      omega
    · intro v
      let w := l.gates.foldl (fun u g => fieldAct g u) v
      have f : fieldRun (l::p) v = fieldRun p w := by
        exact List.foldl_append
      rw [f,e,gateList_embedding,run_append,er,← linearRun_apply,map_smul,linearRun_apply,smul_smul]

/-- The second embedding of the actual zero-block matrix is the
physical zero-block matrix of a native program up to its one scalar
sign, uniformly over all input and output basis states. -/
theorem native_zero_second_embedding {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (p : Program (L ⊕ R)) :
    ∃ (q : Program (L ⊕ R)) (z : ℂ),
      ‖z‖ = 1 ∧ depth q ≤ 3*depth p ∧
      ∀ i j, complexEmbedding (sigma (nativeZeroMatrix p i j)) =
        z * run q (NativeBank.basis (Sum.elim j (fun _ => false))) (Sum.elim i (fun _ => false)) := by
  obtain ⟨q,z,hz,d,e⟩ := native_second_embedding_depth p
  refine ⟨q,z,by rcases hz with h|h <;> simp [h],d,?_⟩
  intro i j
  let v : (L ⊕ R → Bool) → K8 := fun x => if x = Sum.elim j (fun _ => false) then 1 else 0
  have inp : complexEmbedding ∘ sigma ∘ v = NativeBank.basis (Sum.elim j (fun _ => false)) := by
    funext x
    by_cases h : x = Sum.elim j (fun _ => false) <;> simp [v,h,Function.comp_def,NativeBank.basis]
  have h := congrFun (e v) (Sum.elim i (fun _ => false))
  rw [inp] at h
  exact h

private def xClock : Program (Fin 1) := NativePauli.program (fun _ => true) (fun _ => false)
private def zClock : Program (Fin 1) := [⟨[.S 0],by simp⟩,⟨[.S 0],by simp⟩]

private theorem xClock_action (ψ : Ket (Fin 1)) (x : Fin 1 → Bool) :
    run xClock ψ x = ψ (fun i => !(x i)) := by
  rw [xClock,NativePauli.exact_action]
  have shift : PauliRigidity.shift (fun _ : Fin 1 => true) x = fun i => !(x i) := by
    funext j
    cases h : x j <;> simp [PauliRigidity.shift,h]
  simp [PauliRigidity.pauli,PauliRigidity.weight,shift,Slots.phase]

private theorem zClock_action (ψ : Ket (Fin 1)) (x : Fin 1 → Bool) :
    run zClock ψ x = Slots.phase (x 0) * ψ x := by
  change (if x 0 then Complex.I else 1) * ((if x 0 then Complex.I else 1) * ψ x) = _
  cases h : x 0 <;> simp [h,Slots.phase,← mul_assoc]

private def negativeClock : Program (Fin 1) := xClock++zClock++xClock++zClock

private theorem negativeClock_action (ψ : Ket (Fin 1)) : run negativeClock ψ = -ψ := by
  funext x
  rw [negativeClock,run_append,run_append,run_append,zClock_action,xClock_action,zClock_action,xClock_action]
  have cfg : (fun i => !(!(x i))) = x := by funext i; simp
  rw [cfg]
  cases h : x 0 <;> simp [h,Slots.phase]

/-- Implement the second embedding with phase one on a fresh zero
wire. The exact negative circuit cancels an odd Hadamard sign. -/
theorem native_second_embedding_exact {W : Type} [DecidableEq W] (p : Program W) :
    ∃ r : Program (W ⊕ Fin 1), depth r ≤ 3*depth p+16 ∧
      ∀ v, run r (cleanInput (complexEmbedding ∘ sigma ∘ v)) =
        cleanInput (complexEmbedding ∘ sigma ∘ fieldRun p v) := by
  obtain ⟨q,z,hz,d,e⟩ := native_second_embedding_depth p
  let c := if z = 1 then ([] : Program (Fin 1)) else negativeClock
  have cd : depth c ≤ 16 := by
    by_cases h : z = 1
    · simp [c,h,depth]
    · have h' : depth negativeClock = 16 := rfl
      simpa [c,h,h']
  refine ⟨parallel q c,?_,?_⟩
  · rw [parallel_depth]
    omega
  · intro v
    rw [clean_tensor,parallel_run,e v,clean_tensor]
    rcases hz with h|h
    · simp [c,h,run_nil]
    · have ne : z ≠ 1 := by rw [h]; norm_num
      rw [show c = negativeClock from if_neg ne,negativeClock_action,h]
      funext x
      simp [tensor,Pi.smul_apply,smul_eq_mul]

/-- Raw field matrix of a native circuit with no work interface. -/
def nativeMatrix {W : Type} [Fintype W] [DecidableEq W] (p : Program W) :
    Matrix (W → Bool) (W → Bool) K8 :=
  fun i j => fieldRun p (fun x => if x = j then 1 else 0) i

/-- Turn a branch synthesized in the ordinary embedding into a branch
with exactly that matrix in the second embedding. This transports
absolute accuracy already certified on the input branch. -/
theorem native_branch_second_embedding {W : Type} [Fintype W] [DecidableEq W] (p : Program W) :
    ∃ r : Program (W ⊕ Fin 1), depth r ≤ 3*depth p+16 ∧
      ∀ i j, sigma (nativeZeroMatrix r i j) = nativeMatrix p i j := by
  obtain ⟨r,d,h⟩ := native_second_embedding_exact p
  refine ⟨r,d,?_⟩
  intro i j
  let v : (W → Bool) → K8 := fun x => if x = j then 1 else 0
  have inp : complexEmbedding ∘ sigma ∘ v = NativeBank.basis j := by
    funext x
    by_cases h : x = j <;> simp [v,h,Function.comp_def,NativeBank.basis]
  have e := congrFun (h v) (Sum.elim i (fun _ => false))
  rw [inp,clean_tensor] at e
  have tensorBasis : tensor (NativeBank.basis j) (NativeBank.basis (fun _ : Fin 1 => false)) =
      NativeBank.basis (Sum.elim j (fun _ => false)) := by
    funext x
    have cfg : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by
      funext a
      cases a <;> rfl
    have eq : x = Sum.elim j (fun _ => false) ↔
        x ∘ Sum.inl = j ∧ x ∘ Sum.inr = (fun _ : Fin 1 => false) := by
      constructor
      · intro h
        rw [h]
        exact ⟨rfl,rfl⟩
      · rintro ⟨a,b⟩
        rw [cfg,a,b]
    simp only [tensor,NativeBank.basis,eq]
    by_cases a : x ∘ Sum.inl = j <;> by_cases b : x ∘ Sum.inr = (fun _ : Fin 1 => false) <;>
      simp [a,b]
  rw [tensorBasis,← nativeZeroMatrix_embedding] at e
  have ex : cleanInput (complexEmbedding ∘ sigma ∘ fieldRun p v)
      (Sum.elim i (fun _ : Fin 1 => false)) = complexEmbedding (sigma (nativeMatrix p i j)) := by
    simp [cleanInput,nativeMatrix,v,Function.comp_def]
  rw [ex] at e
  have eq := congrArg sigma (complexEmbedding.injective e)
  rw [sigma_involutive] at eq
  exact eq

/-- Transfer a branch with private work to the second embedding. Its
zero-work block reproduces the original branch matrix exactly. -/
theorem native_branch_second_embedding_work {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (p : Program (L ⊕ R)) :
    ∃ r : Program (L ⊕ (R ⊕ Fin 1)), depth r ≤ 3*depth p+16 ∧
      ∀ i j, sigma (nativeZeroMatrix r i j) = nativeZeroMatrix p i j := by
  obtain ⟨q,d,h⟩ := native_branch_second_embedding p
  let e := Equiv.sumAssoc L R (Fin 1)
  let r := q.map (Layer.rename e.toEmbedding)
  refine ⟨r,by simpa [r,depth] using d,?_⟩
  intro i j
  let iz : L ⊕ R → Bool := Sum.elim i (fun _ => false)
  let jz : L ⊕ R → Bool := Sum.elim j (fun _ => false)
  have matrix : nativeZeroMatrix r i j = nativeZeroMatrix q iz jz := by
    apply complexEmbedding.injective
    change complexEmbedding (nativeZeroMatrix r i j) =
      complexEmbedding (nativeZeroMatrix q iz jz)
    rw [nativeZeroMatrix_embedding,nativeZeroMatrix_embedding]
    have inp : relabel e (NativeBank.basis (Sum.elim jz (fun _ : Fin 1 => false))) =
        NativeBank.basis (Sum.elim j (fun _ : R ⊕ Fin 1 => false)) := by
      funext x
      have cfg : (x ∘ e = Sum.elim jz (fun _ => false)) ↔ x = Sum.elim j (fun _ => false) := by
        constructor
        · intro hx
          funext a
          rcases a with a|(a|a)
          · exact congrFun hx (.inl (.inl a))
          · exact congrFun hx (.inl (.inr a))
          · exact congrFun hx (.inr a)
        · rintro rfl
          funext a
          rcases a with (a|a)|a <;> rfl
      simp only [relabel,NativeBank.basis]
      by_cases hx : x = Sum.elim j (fun _ => false)
      · rw [ite_eq_left (cfg.mpr hx),ite_eq_left hx]
      · rw [ite_eq_right (fun he => hx (cfg.mp he)),ite_eq_right hx]
    rw [← inp,show r = q.map (Layer.rename e.toEmbedding) from rfl,rename_run]
    have coord : Sum.elim i (fun _ : R ⊕ Fin 1 => false) ∘ e =
        Sum.elim iz (fun _ : Fin 1 => false) := by
      funext a
      rcases a with (a|a)|a <;> rfl
    simp only [relabel,coord]
  rw [matrix,h]
  rfl

end
end DepthReduction.Exact.SmallRegister.SigmaNative

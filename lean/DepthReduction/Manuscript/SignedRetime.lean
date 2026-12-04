module

public import DepthReduction.Manuscript.SignedPath

/-! # Physical gate origins for signed weighted retiming -/

@[expose] public section

namespace DepthReduction.Manuscript.WeightedRetime

open Circuit Exact
open scoped Nat

variable {W : Type} [DecidableEq W]

def port : Gate W → W
  | .H x | .S x | .T x | .cnot x .. | .fanout x .. => x

private theorem port_mem (g : Gate W) : port g ∈ g.support := by
  cases g <;> simp [port,Gate.support]

def idleAt (g : Gate W) : Gate W := .fanout (port g) ∅ (by simp)

def tailGate (negative : Bool) (g : Gate W) : Gate W :=
  match g with
  | .T q => if negative then .S q else idleAt g
  | g => idleAt g

/-- A four-position segment. The signed T is executed as T followed
by three S gates. Clifford identity gates fill the unused positions. -/
def signedGroup (negative : Bool) (g : Gate W) : List (Gate W) :=
  [g,tailGate negative g,tailGate negative g,tailGate negative g]

private theorem tail_support (b : Bool) (g : Gate W) : (tailGate b g).support ⊆ g.support := by
  cases g <;> cases b <;> simp [tailGate,idleAt,port,Gate.support]

private theorem tail_noT (b : Bool) (g : Gate W) : tGate (tailGate b g) = false := by
  cases g <;> cases b <;> rfl

theorem signedGroup_action (b : Bool) (g : Gate W) (ψ : Ket W) :
    sweep (signedGroup b g) ψ =
      (match g with
      | .T q => if b then run (daggerT q) ψ else g.act ψ
      | _ => g.act ψ) := by
  have idle (g : Gate W) (state : Ket W) : (idleAt g).act state = state := by
    funext x
    change state (flipTargets (port g) ∅ x) = state x
    congr 1
  cases g <;> cases b <;> simp [signedGroup,sweep_cons,tailGate,idle,daggerT,run_serial]

/-- Lower signed occurrences in their source order. Indices at
positions `4*i` through `4*i+3` all originate at source occurrence `i`. -/
def signedLower (negative : ℕ → Bool) : List (Gate W) → List (Gate W)
  | [] => []
  | g :: gs => signedGroup (negative 0) g ++ signedLower (negative ∘ Nat.succ) gs

/-- Signed source action in chronological gate order. The sign bit
selects the native adjoint exactly when the source occurrence is T. -/
noncomputable def signedAction (negative : ℕ → Bool) : List (Gate W) → Ket W → Ket W
  | [], ψ => ψ
  | g::gs, ψ =>
    let next := match g with
      | .T q => if negative 0 then run (daggerT q) ψ else g.act ψ
      | _ => g.act ψ
    signedAction (negative ∘ Nat.succ) gs next

theorem signedLower_action (negative : ℕ → Bool) (gs : List (Gate W)) (ψ : Ket W) :
    sweep (signedLower negative gs) ψ = signedAction negative gs ψ := by
  induction gs generalizing negative ψ with
  | nil => rfl
  | cons g gs ih =>
    rw [signedLower,sweep_append,signedGroup_action,ih]
    cases g <;> rfl

@[simp] theorem signedLower_length (negative : ℕ → Bool) (gs : List (Gate W)) :
    (signedLower negative gs).length = 4*gs.length := by
  induction gs generalizing negative with
  | nil => simp [signedLower]
  | cons g gs ih => simp [signedLower,signedGroup,ih]; omega

/-- The original occurrence index for each flattened lowered gate. -/
def signedOrigin (i : ℕ) : ℕ := i/4

private theorem signedLower_get (negative : ℕ → Bool) (gs : List (Gate W))
    (i : ℕ) (h : i < (signedLower negative gs).length) :
    ∃ hi : signedOrigin i < gs.length,
      (signedLower negative gs)[i].support ⊆ gs[signedOrigin i].support ∧
      (tGate (signedLower negative gs)[i] = true →
        i%4 = 0 ∧ tGate gs[signedOrigin i] = true) := by
  induction gs generalizing negative i with
  | nil => simp at h
  | cons g gs ih =>
    have hg : (signedGroup (negative 0) g).length = 4 := rfl
    simp only [signedLower] at h ⊢
    by_cases lo : i < 4
    · rw [List.getElem_append_left (by omega : i < (signedGroup (negative 0) g).length)]
      have origin : signedOrigin i = 0 := Nat.div_eq_of_lt lo
      simp only [origin,List.getElem_cons_zero]
      refine ⟨by simp,?_⟩
      interval_cases i
      · exact ⟨fun _ hx => hx,fun ht => ⟨rfl,ht⟩⟩
      all_goals
        simp only [signedGroup,List.getElem_cons_succ,List.getElem_cons_zero]
        exact ⟨tail_support _ _,fun ht => by rw [tail_noT] at ht; contradiction⟩
    · rw [List.getElem_append_right (by omega : (signedGroup (negative 0) g).length ≤ i)]
      simp only [hg]
      have hh : i-4 < (signedLower (negative ∘ Nat.succ) gs).length := by
        simp only [List.length_append,hg] at h
        omega
      obtain ⟨j,sub,marked⟩ := ih (negative ∘ Nat.succ) (i-4) hh
      have origin : signedOrigin i = (signedOrigin (i-4)).succ := by
        unfold signedOrigin
        omega
      simp only [origin,List.getElem_cons_succ]
      refine ⟨Nat.succ_lt_succ j,sub,fun ht => ?_⟩
      obtain ⟨zero,tt⟩ := marked ht
      exact ⟨by omega,tt⟩

private theorem edge_support {gs : List (Gate W)} {i j : ℕ} (h : overlapEdge gs i j = true) :
    ∃ hi : i < gs.length, ∃ hj : j < gs.length, ¬Disjoint gs[i].support gs[j].support := by
  unfold overlapEdge at h
  split at h
  · rename_i hi
    split at h
    · exact ⟨hi,‹j < gs.length›,of_decide_eq_true h⟩
    · contradiction
  · contradiction

private theorem tAt_get (gs : List (Gate W)) (i : ℕ) (h : i < gs.length) :
    tAt gs i = tGate gs[i] := dite_eq_left h

/-- A concrete lowered path contracts to a source path. Each source
occurrence contributes at most four positions and at most one T. -/
theorem signed_path_contraction (negative : ℕ → Bool) (gs : List (Gate W))
    {i : ℕ} (hi : i < (signedLower negative gs).length) {xs : List ℕ}
    (path : Path (overlapEdge (signedLower negative gs)) i xs) :
    ∃ ys, Path (overlapEdge gs) (signedOrigin i) ys ∧
      xs.countP (tAt (signedLower negative gs)) ≤ ys.countP (tAt gs) ∧
      xs.length ≤ 4*(ys.length-1)+i%4+1 := by
  induction path with
  | start j =>
    obtain ⟨hj,_,ht⟩ := signedLower_get negative gs j hi
    refine ⟨[signedOrigin j],.start _,?_,by simp⟩
    simp only [List.countP_cons,List.countP_nil,tAt_get _ _ hi,tAt_get _ _ hj]
    cases h : tGate (signedLower negative gs)[j]
    · simp
    · simp [(ht h).2]
  | @step i j xs _ lt adj ih =>
    have hlow := lt.trans hi
    obtain ⟨ys,path,counts,len⟩ := ih hlow
    obtain ⟨origI,subI,_⟩ := signedLower_get negative gs i hlow
    obtain ⟨origJ,subJ,ht⟩ := signedLower_get negative gs j hi
    by_cases same : signedOrigin i = signedOrigin j
    · have mod : i%4 < j%4 := by unfold signedOrigin at same; omega
      have unmarked : tGate (signedLower negative gs)[j] = false := by
        cases h : tGate (signedLower negative gs)[j]
        · rfl
        · have zero := (ht h).1
          omega
      refine ⟨ys,same ▸ path,?_,?_⟩
      · simp only [List.countP_cons,tAt_get _ _ hi,unmarked,Bool.false_eq_true,ite_false,add_zero]
        exact counts
      · simp only [List.length_cons]
        omega
    · have ol : signedOrigin i < signedOrigin j := by unfold signedOrigin at same ⊢; omega
      have overlap : ¬ Disjoint gs[signedOrigin i].support gs[signedOrigin j].support :=
        fun disj => (edge_support adj).choose_spec.choose_spec (Disjoint.mono subI subJ disj)
      have link : overlapEdge gs (signedOrigin i) (signedOrigin j) = true := by
        simp [overlapEdge,origI,origJ,overlap]
      refine ⟨signedOrigin j :: ys,.step path ol link,?_,?_⟩
      · simp only [List.countP_cons,tAt_get _ _ hi,tAt_get _ _ origJ]
        cases h : tGate (signedLower negative gs)[j]
        · cases g : tGate gs[signedOrigin j] <;> simp <;> omega
        · simpa [(ht h).2] using Nat.add_le_add_right counts 1
      · have ne : ys ≠ [] := by cases path <;> simp
        simp only [List.length_cons]
        have plen : 0 < ys.length := List.length_pos_iff.mpr ne
        omega

/-- Signed retiming works on the actual lowered gates. The weighted
bucket height uses the four-position upper bound on source paths,
and the number of buckets remains at most `2*t+1`. -/
theorem signed_retimed_source_arity {n : ℕ} (p : Program (Fin n)) (negative : ℕ → Bool) (t k : ℕ) (hk : 1 ≤ k)
    (arity : ∀ l ∈ p, ∀ g ∈ l.gates, g.support.card ≤ k)
    (paths : ∀ i < (p.flatMap Layer.gates).length, ∀ xs,
      Path (overlapEdge (p.flatMap Layer.gates)) i xs →
      xs.countP (tAt (p.flatMap Layer.gates)) ≤ t) :
    ∃ s : Source n, s.tDepth ≤ 2*t+1 ∧ s.Sparse (2*k^(bucketSize (4*p.length) t)) ∧
      ∀ ψ, run s.program ψ = sweep (signedLower negative (p.flatMap Layer.gates)) ψ := by
  let gs := p.flatMap Layer.gates
  let lowered := signedLower negative gs
  have small (g : Gate (Fin n)) (h : g ∈ lowered) : g.support.card ≤ k := by
    obtain ⟨i,hi,hg⟩ := List.getElem_of_mem h
    obtain ⟨oi,sub,_⟩ := signedLower_get negative gs i hi
    obtain ⟨l,hl,hm⟩ := List.mem_flatMap.mp (List.getElem_mem (l := gs) oi)
    rw [← hg]
    exact (Finset.card_le_card sub).trans (arity l hl _ hm)
  have budget (i : ℕ) (hi : i < lowered.length) (xs : List ℕ)
      (path : Path (overlapEdge lowered) i xs) :
      xs.length ≤ 4*p.length ∧ xs.countP (tAt lowered) ≤ t := by
    obtain ⟨ys,yp,yc,yl⟩ := signed_path_contraction negative gs hi path
    obtain ⟨oi,_,_⟩ := signedLower_get negative gs i hi
    have D := path_length_le_depth p oi yp
    have nonempty : 0 < ys.length := by cases yp <;> simp
    exact ⟨by omega,yc.trans (paths _ oi _ yp)⟩
  obtain ⟨s,depth,spread,action⟩ := retimed_source lowered (4*p.length) t k hk small budget
  exact ⟨s,depth.le,spread,action⟩

/-- The ordinary signed alphabet is the two-local instance. -/
theorem signed_retimed_source {n : ℕ} (p : Program (Fin n)) (negative : ℕ → Bool) (t : ℕ)
    (arity : ∀ l ∈ p, ∀ g ∈ l.gates, g.support.card ≤ 2)
    (paths : ∀ i < (p.flatMap Layer.gates).length, ∀ xs,
      Path (overlapEdge (p.flatMap Layer.gates)) i xs →
      xs.countP (tAt (p.flatMap Layer.gates)) ≤ t) :
    ∃ s : Source n, s.tDepth ≤ 2*t+1 ∧ s.Sparse (2*2^(bucketSize (4*p.length) t)) ∧
      ∀ ψ, run s.program ψ = sweep (signedLower negative (p.flatMap Layer.gates)) ψ :=
  signed_retimed_source_arity p negative t 2 (by decide) arity paths

/-- Signed compilation at any fixed native support cap. The factor
`clog 2 k` accounts for the wider Clifford light cones. -/
theorem signed_retimed_compilation_arity (C : DepthCompiler) {n : ℕ} (p : Program (Fin n))
    (negative : ℕ → Bool) (t k : ℕ) (hk : 2 ≤ k) (tD : t ≤ p.length)
    (arity : ∀ l ∈ p, ∀ g ∈ l.gates, g.support.card ≤ k)
    (paths : ∀ i < (p.flatMap Layer.gates).length, ∀ xs,
      Path (overlapEdge (p.flatMap Layer.gates)) i xs →
      xs.countP (tAt (p.flatMap Layer.gates)) ≤ t) :
    Paper.implementsWithin (serial (signedLower negative (p.flatMap Layer.gates))) C.hStar
      (C.widthFactor*((n+1)*(8*p.length+2))^8 *
        2^((16*C.spreadExponent)*(Nat.clog 2 k)*(4*p.length+1)*(t+1))) := by
  let D := 4*p.length
  let b := Nat.clog 2 k
  let h := bucketSize D t
  have bp : 1 ≤ b := Nat.clog_pos (by decide) (by omega)
  have kb : k ≤ 2^b := Nat.le_pow_clog (by decide) _
  obtain ⟨s,dt,sp,act⟩ := signed_retimed_source_arity p negative t k (by omega) arity paths
  have widened : s.Sparse (2*2^(b*h)) := by
    have mono : 2*k^h ≤ 2*2^(b*h) := by
      rw [pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left kb _)
    exact ⟨fun st hs => Sparse.mono mono (sp.1 st hs),Sparse.mono mono sp.2⟩
  obtain ⟨R,q,cl,dq,wq⟩ := C.spread n (2*2^(b*h)) s widened
  have equal : run s.program = run (serial (signedLower negative (p.flatMap Layer.gates))) :=
    funext fun ψ => (act ψ).trans (run_serial _ _).symm
  refine ⟨R,q,equal ▸ cl,dq,wq.trans ((bucket_group_envelope C n s.tDepth (b*h)).trans ?_)⟩
  have depthCap : s.tDepth+1 ≤ 8*p.length+2 := by omega
  apply Nat.mul_le_mul
  · gcongr
  apply Nat.pow_le_pow_right (by decide)
  have hlen := bucketSize_mul D t
  change h*(t+1) ≤ D+t+1 at hlen
  have ht : t ≤ D := by dsimp [D]; omega
  have hcap : (b*h+2)*(t+1) ≤ 4*b*(D+1) := by
    calc
      _ = b*(h*(t+1))+2*(t+1) := by ring
      _ ≤ b*(D+t+1)+2*(b*(t+1)) := Nat.add_le_add (Nat.mul_le_mul_left _ hlen)
        (Nat.mul_le_mul_left _ (by simpa using Nat.mul_le_mul_right (t+1) bp))
      _ = b*(D+t+1+2*(t+1)) := by ring
      _ ≤ _ := by rw [show 4*b*(D+1) = b*(4*(D+1)) by ring]; gcongr; omega
  have sq : (s.tDepth+1)^2 ≤ (2*(t+1))^2 := Nat.pow_le_pow_left (by omega) _
  calc
    _ ≤ (b*h+2)*(C.spreadExponent*(2*(t+1))^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sq)
    _ = (4*C.spreadExponent)*((b*h+2)*(t+1))*(t+1) := by ring
    _ ≤ (4*C.spreadExponent)*(4*b*(D+1))*(t+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcap)
    _ = _ := by dsimp [D,b]; ring

/-- The exact signed endpoint for the two-local alphabet. -/
theorem signed_retimed_compilation (C : DepthCompiler) {n : ℕ} (p : Program (Fin n))
    (negative : ℕ → Bool) (t : ℕ) (tD : t ≤ p.length)
    (arity : ∀ l ∈ p, ∀ g ∈ l.gates, g.support.card ≤ 2)
    (paths : ∀ i < (p.flatMap Layer.gates).length, ∀ xs,
      Path (overlapEdge (p.flatMap Layer.gates)) i xs →
      xs.countP (tAt (p.flatMap Layer.gates)) ≤ t) :
    Paper.implementsWithin (serial (signedLower negative (p.flatMap Layer.gates))) C.hStar
      (C.widthFactor*((n+1)*(8*p.length+2))^8 *
        2^((16*C.spreadExponent)*(4*p.length+1)*(t+1))) := by
  simpa only [show Nat.clog 2 2 = 1 by decide,Nat.mul_one] using
    signed_retimed_compilation_arity C p negative t 2 le_rfl tD arity paths

/-- Serial signed compilation reuses one zeroed work bank. The
square-root bucket threshold is evaluated at the explicit depth cap. -/
theorem signed_retimed_serial_arity (C : DepthCompiler) {n : ℕ} (p : Program (Fin n))
    (negative : ℕ → Bool) (t k : ℕ) (hk : 2 ≤ k)
    (arity : ∀ l ∈ p, ∀ g ∈ l.gates, g.support.card ≤ k)
    (paths : ∀ i < (p.flatMap Layer.gates).length, ∀ xs,
      Path (overlapEdge (p.flatMap Layer.gates)) i xs →
      xs.countP (tAt (p.flatMap Layer.gates)) ≤ t) :
    let q := max 1 (((n+2).log2 / (Nat.clog 2 k*bucketSize (4*p.length) t+2)).sqrt)
    Paper.implementsWithin (serial (signedLower negative (p.flatMap Layer.gates)))
      (((2*t+1) ⌈/⌉ q+1)*C.hStar)
      (C.widthFactor * 2^8 * (n+2)^(16+8*C.spreadExponent)) := by
  obtain ⟨s,dt,sp,act⟩ := signed_retimed_source_arity p negative t k (by omega) arity paths
  let b := Nat.clog 2 k
  let h := bucketSize (4*p.length) t
  have kb : k ≤ 2^b := Nat.le_pow_clog (by decide) _
  have widened : s.Sparse (2*2^(b*h)) := by
    have mono : 2*k^h ≤ 2*2^(b*h) := by
      rw [pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left kb _)
    exact ⟨fun st hs => Sparse.mono mono (sp.1 st hs),Sparse.mono mono sp.2⟩
  obtain ⟨R,r,cr,dr,wr⟩ := serial_source_polynomial C s (b*h) widened
  have equal : run s.program = run (serial (signedLower negative (p.flatMap Layer.gates))) :=
    funext fun ψ => (act ψ).trans (run_serial _ _).symm
  let q := max 1 (((n+2).log2 / (Nat.clog 2 k*bucketSize (4*p.length) t+2)).sqrt)
  have pos : 0 < q := (by decide : 0 < 1).trans_le (le_max_left ..)
  have chunks : s.tDepth ⌈/⌉ q ≤ (2*t+1) ⌈/⌉ q :=
    (ceilDiv_le_iff_le_mul pos).mpr (dt.trans ((ceilDiv_le_iff_le_mul pos).mp le_rfl))
  exact ⟨R,r,equal ▸ cr,dr.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right chunks 1)),wr⟩

/-- Serial signed compilation reuses one zeroed work bank. The
square-root bucket threshold is evaluated at the explicit depth cap. -/
theorem signed_retimed_serial (C : DepthCompiler) {n : ℕ} (p : Program (Fin n))
    (negative : ℕ → Bool) (t : ℕ)
    (arity : ∀ l ∈ p, ∀ g ∈ l.gates, g.support.card ≤ 2)
    (paths : ∀ i < (p.flatMap Layer.gates).length, ∀ xs,
      Path (overlapEdge (p.flatMap Layer.gates)) i xs →
      xs.countP (tAt (p.flatMap Layer.gates)) ≤ t) :
    let q := max 1 (((n+2).log2 / (bucketSize (4*p.length) t+2)).sqrt)
    Paper.implementsWithin (serial (signedLower negative (p.flatMap Layer.gates)))
      (((2*t+1) ⌈/⌉ q+1)*C.hStar)
      (C.widthFactor * 2^8 * (n+2)^(16+8*C.spreadExponent)) := by
  simpa only [show Nat.clog 2 2 = 1 by decide,Nat.one_mul] using
    signed_retimed_serial_arity C p negative t 2 le_rfl arity paths

end DepthReduction.Manuscript.WeightedRetime

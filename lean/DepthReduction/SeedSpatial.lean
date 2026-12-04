module

public import DepthReduction.NativeSeedChain
public import DepthReduction.FamilyPreparation
public import DepthReduction.BankLocality
public import DepthReduction.GeneratedMiddle

/-! # Spatial preparation of all seed Choi resources

A clock has a Choi pair of registers for its source layer. Each rotated
wire also has a two-rail pair for each of the two consecutive stations.
Their output halves carry the source rotation and the middle signed S,
respectively. Bell endpoints share the physical names of the half-pairs
to which the generated seed banks apply.
-/

@[expose] public section
namespace DepthReduction.Seed.Native.Spatial
open Circuit NativeBank Slots

abbrev Pair (n : ℕ) := Native.Register n
abbrev Rails := Pair 2 ⊕ Pair 2
abbrev Stage (n : ℕ) := Pair n ⊕ ((Fin n × Rails) ⊕ (Fin n ⊕ (Pair n ⊕ Pair n)))
abbrev Fresh (n D : ℕ) := (Fin D × Stage n) ⊕ Pair n
abbrev Physical (n D : ℕ) := Fin n ⊕ Fresh n D

set_option synthInstance.maxSize 256 in
instance stageEq (n : ℕ) : DecidableEq (Stage n) := by
  unfold Stage Rails Pair Native.Register
  infer_instance
instance freshEq (n D : ℕ) : DecidableEq (Fresh n D) := by unfold Fresh; infer_instance

def coordinate : Coord n ≃ Pair n where
  toFun := fun (q,a) => match a with | .X => .inl q | .Z => .inr q
  invFun := Sum.elim (·,Axis.X) (·,Axis.Z)
  left_inv := by rintro ⟨q,(_|_)⟩ <;> rfl
  right_inv := by rintro (q|q) <;> rfl

def rail (b : Bool) : Fin 2 := if b then 1 else 0

/-- The forward station consumes the output of the source-layer Choi state
and a zero dummy. Its two output rails are the inputs of the return station. -/
def bell (q : Fin n) : Bool → Bool → Bool → Stage n
  | false,true,false => .inl (.inr q)
  | false,true,true => .inr (.inr (.inl q))
  | false,false,b => .inr (.inl (q,.inl (.inl (rail b))))
  | true,true,b => .inr (.inl (q,.inl (.inr (rail b))))
  | true,false,b => .inr (.inl (q,.inr (.inl (rail b))))

def sourceAt (i : Coord n) : Stage n := .inr (.inr (.inr (.inl (coordinate i))))
def writeAt (i : Coord n) : Stage n := .inr (.inr (.inr (.inr (coordinate i))))

/-- Turn a physical endpoint back into the corresponding active wire name.
Source-layer input halves and the unmeasured live outputs have no bank names. -/
def unname (D : ℕ) : Fresh n D → Option (Wire n)
  | .inr c => some (.output (coordinate.symm c))
  | .inl (_,.inl (.inl _)) => none
  | .inl (j,.inl (.inr q)) => some (.bell j q false true false)
  | .inl (j,.inr (.inl (q,.inl (.inl b)))) => some (.bell j q false false (b != 0))
  | .inl (j,.inr (.inl (q,.inl (.inr b)))) => some (.bell j q true true (b != 0))
  | .inl (j,.inr (.inl (q,.inr (.inl b)))) => some (.bell j q true false (b != 0))
  | .inl (_,.inr (.inl (_,.inr (.inr _)))) => none
  | .inl (j,.inr (.inr (.inl q))) => some (.bell j q false true true)
  | .inl (j,.inr (.inr (.inr (.inl c)))) => some (.source j (coordinate.symm c))
  | .inl (j,.inr (.inr (.inr (.inr c)))) => some (.write j (coordinate.symm c))

def clock : Wire n → Option ℕ
  | .source j _ | .write j _ | .bell j .. => some j
  | .output _ => none

def Valid (D : ℕ) (w : Wire n) := ∀ j ∈ clock w, j < D

def locate (D : ℕ) (w : Wire n) (h : Valid D w) : Fresh n D :=
  match w with
  | .output c => .inr (coordinate c)
  | .source j c => .inl (⟨j,h _ rfl⟩, sourceAt c)
  | .write j c => .inl (⟨j,h _ rfl⟩, writeAt c)
  | .bell j q t side b => .inl (⟨j,h _ rfl⟩,bell q t side b)

theorem unname_locate (D : ℕ) (w : Wire n) (h : Valid D w) : unname D (locate D w h) = some w := by
  cases w with
  | output c => simp [locate,unname]
  | source j c => simp [locate,sourceAt,unname]
  | write j c => simp [locate,writeAt,unname]
  | bell j q t side b => cases t <;> cases side <;> cases b <;> rfl

private theorem phase_valid (D j : ℕ) (l : Layer n) (hj : j < D) (i : Coord n) :
    Pairing.From (Valid D) (Seed.phase l j i) := by
  apply Pairing.from_add (Pairing.from_lit (by simpa [Valid,clock] using hj))
  split
  · simp [switchPhase,Bank.quadratic,Bank.sum,Bank.mul,Bank.lit,Pairing.From,Valid,clock,hj]
  · simp [Pairing.From]

private theorem frame_valid (D j : ℕ) (l : Layer n) (hj : j < D) (i : Coord n) :
    Pairing.From (Valid D) (frame l j i) := by
  obtain ⟨q,a⟩ := i
  cases h : l.rotation q <;> cases a <;>
    simp [Pairing.From,frame,h,Bank.seedFrame,Bank.lit,Bank.select,Bank.mul,Valid,clock,hj]

private theorem emit_valid (D j : ℕ) (ls : List (Layer n)) (hj : j + ls.length ≤ D)
    (prev : Coord n → Bank.Poly (Wire n)) (old : ∀ i, Pairing.From (Valid D) (prev i)) :
    ∀ p ∈ emit j prev ls, Pairing.From (Valid D) p := by
  induction ls generalizing j prev with
  | nil =>
    intro p hp
    obtain rfl : p = _ := List.mem_singleton.mp hp
    apply Pairing.from_rows; intro i _
    exact Pairing.from_mul (old i) (Pairing.from_lit (by simp [Valid,clock]))
  | cons l ls ih =>
    have hi : j < D := by simp only [List.length_cons] at hj; omega
    intro p hp; rcases List.mem_cons.mp hp with eq|tail
    · subst p; apply Pairing.from_rows; intro i _
      apply Pairing.from_mul _ (phase_valid D j l hi i)
      exact Pairing.from_add (Pairing.from_lit (by simpa [Valid,clock] using hi))
        (Pairing.from_rows _ _ (fun i _ => old i))
    · exact ih (j+1) (by simp only [List.length_cons] at hj; omega) _ (frame_valid D j l hi) p tail

def chain (p : Program (Fin n)) : ActiveChain :=
  ⟨Wire n,emit 0 (fun _ => []) (p.map ofPhysical),Seed.cut⟩

theorem active_valid (p : Program (Fin n)) (w : (chain p).Register) : Valid p.length w.val := by
  obtain ⟨b,hb,hw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp w.property)
  obtain ⟨t,ht,hw⟩ := List.mem_flatten.mp hw
  exact ((emit_valid p.length 0 (p.map ofPhysical) (by simp) (fun _ => []) (by simp [Pairing.From]) b hb) t ht).2 w.val hw

/-- Inject every name occurring in an actual seed bank into the physical
register, including the final output targets. -/
def active (p : Program (Fin n)) : (chain p).Register ↪ Fresh n p.length where
  toFun := fun w => locate _ w.val (active_valid p w)
  inj' := by
    intro i j h
    apply Subtype.ext
    exact Option.some.inj ((unname_locate _ _ _).symm.trans ((congrArg (unname _) h).trans (unname_locate _ _ _)))

private theorem blank_split (A B : Type) :
    basis (fun _ : A ⊕ B => false) = tensor (basis (fun _ : A => false)) (basis (fun _ : B => false)) := by
  rw [← tensor_basis]; congr 1; funext i; cases i <;> rfl

noncomputable def railProgram (r : Rotation) : Program Rails :=
  if r = .identity then [] else parallel (choiProgram (serial (middle r))) (choiProgram [])

noncomputable def railState (r : Rotation) : Ket Rails :=
  if r = .identity then basis fun _ => false else tensor (choiState (serial (middle r))) (choiState [])

theorem rails_exact (r : Rotation) : run (railProgram r) (basis fun _ => false) = railState r := by
  by_cases h : r = .identity
  · simp [railProgram,railState,h]
  · rw [railProgram,railState,ite_eq_right h,ite_eq_right h,blank_split (Pair 2) (Pair 2),parallel_run,choi_prepare,choi_prepare]

private theorem choi_depth (p : Program (Fin n)) : depth (choiProgram p) = 2 + depth p := by
  simp [choiProgram,depth,parallel]; omega

theorem rails_depth (r : Rotation) : depth (railProgram r) ≤ 5 := by
  by_cases h : r = .identity
  · simp [railProgram,h,depth]
  · rw [railProgram,ite_eq_right h,parallel_depth,choi_depth,choi_depth]
    cases r <;> decide

variable {W : Type} [DecidableEq W]

def sigmaProduct {k : ℕ} (W : Type) : ((_:Fin k) × W) ↪ Fin k × W :=
  ⟨fun ⟨j,w⟩ => (j,w),by rintro ⟨i,x⟩ ⟨j,y⟩ h; simpa using h⟩

noncomputable def together (k : ℕ) (p : Fin k → Program W) : Program (Fin k × W) :=
  FamilyPreparation.program (fun _ => W) (sigmaProduct W) (List.finRange k) (List.nodup_finRange k) p

noncomputable def packed (k : ℕ) (φ : Fin k → Ket W) : Ket (Fin k × W) :=
  let f := sigmaProduct (k := k) W
  let ids := List.finRange k
  relabel (FamilyPreparation.layout (fun _ => W) f ids (List.nodup_finRange k))
    (tensor (FamilyPreparation.product (fun _ => W) φ ids) (basis fun _ => false))

theorem together_exact (k : ℕ) (p : Fin k → Program W) (φ : Fin k → Ket W)
    (h : ∀ i, run (p i) (basis fun _ => false) = φ i) :
    run (together k p) (basis fun _ => false) = packed k φ := by
  have eq := FamilyPreparation.program_basis (fun _ => W) (sigmaProduct W) (List.finRange k)
    (List.nodup_finRange k) p (fun _ => false)
  exact eq.trans (by simp only [h,packed])

theorem together_depth (k : ℕ) (p : Fin k → Program W) (d : ℕ) (h : ∀ i, depth (p i) ≤ d) :
    depth (together k p) ≤ d := FamilyPreparation.program_depth _ _ _ _ _ _ fun i _ => h i

/-- Fourier-write targets start in plus and the native Bell labels start
in zero, ready for the entrance Clifford's symplectic transfer. -/
def plus (n : ℕ) : Program (Pair n) := parallel [allH n] [allH n]

noncomputable def plusState (n : ℕ) : Ket (Pair n) := fun _ => scale^(2*n)

theorem plus_exact (n : ℕ) : run (plus n) (basis fun _ => false) = plusState n := by
  rw [plus,blank_split _ _,parallel_run]
  funext y
  simp [run_singleton,tensor,hadamard_basis,character,Slots.phase,plusState,
    show 2*n=n+n by omega,pow_add]

noncomputable def stageProgram (l : Circuit.Layer (Fin n)) : Program (Stage n) :=
  parallel (choiProgram [l]) (parallel (together n (fun q => railProgram ((ofPhysical l).rotation q)))
    (parallel ([] : Program (Fin n)) (parallel ([] : Program (Pair n)) (plus n))))

noncomputable def stageState (l : Circuit.Layer (Fin n)) : Ket (Stage n) :=
  tensor (choiState [l]) (tensor (packed n (fun q => railState ((ofPhysical l).rotation q)))
    (tensor (basis fun _ => false) (tensor (basis fun _ => false) (plusState n))))

theorem stage_exact (l : Circuit.Layer (Fin n)) : run (stageProgram l) (basis fun _ => false) = stageState l := by
  rw [stageProgram,blank_split _ _,parallel_run,choi_prepare,blank_split _ _,parallel_run]
  rw [together_exact _ _ _ (fun q => rails_exact ((ofPhysical l).rotation q))]
  rw [blank_split _ _,parallel_run,blank_split _ _,parallel_run,plus_exact]; rfl

theorem stage_depth (l : Circuit.Layer (Fin n)) : depth (stageProgram l) ≤ 5 := by
  simp only [stageProgram,parallel_depth,max_le_iff,choi_depth]
  exact ⟨by change 3 ≤ 5; decide, together_depth _ _ _ (fun _ => rails_depth _),by change 0 ≤ 5; decide,by change 0 ≤ 5; decide,by change 1 ≤ 5; decide⟩

/-- All source clocks, both route resources per rotation, and the output
Fourier targets are prepared simultaneously. -/
noncomputable def prepare (p : Program (Fin n)) : Program (Fresh n p.length) :=
  parallel (together p.length (fun j => stageProgram (p.get j))) (plus n)

noncomputable def state (p : Program (Fin n)) : Ket (Fresh n p.length) :=
  tensor (packed p.length (fun j => stageState (p.get j))) (plusState n)

theorem prepare_exact (p : Program (Fin n)) :
    run (prepare p) (basis fun _ => false) = state p := by
  rw [prepare,blank_split _ _,parallel_run,plus_exact,together_exact _ _ _ (fun j => stage_exact (p.get j))]
  rfl

theorem state_normalized (p : Program (Fin n)) : mass (state p) = 1 := by
  rw [← prepare_exact,mass_run,mass_basis]

theorem prepare_depth (p : Program (Fin n)) : depth (prepare p) ≤ 5 := by
  rw [prepare,parallel_depth]
  exact max_le (together_depth _ _ _ fun j => stage_depth (p.get j)) (by change 1 ≤ 5; decide)

theorem register_width (n D : ℕ) : Fintype.card (Physical n D) = 15*n*D+3*n := by
  simp [Physical,Fresh,Stage,Rails,Pair,Native.Register,Fintype.card_sum,Fintype.card_prod]
  ring

/-- The T sign in the Choi resource is precisely the rotation used in the
native source branch, on the output side of its Clifford transfer. -/
theorem layer_choi (l : Circuit.Layer (Fin n)) (bits : Pair n → Bool) :
    run (choiProgram [l]) (basis fun _ => false) bits =
      scale^n * ((∏ q, if (ofPhysical l).rotation q = .T ∧ bits (.inr q) then eighthRoot else 1) *
        run [physicalBoundary l] (basis (bits ∘ Sum.inl)) (bits ∘ Sum.inr)) := by
  rw [choi_amplitude,ofPhysical_action]; rfl

end DepthReduction.Seed.Native.Spatial

module

public import DepthReduction.SeedSemantics

/-! # Source action of the seed on a Bell transcript

The local branch starts on the physical (possibly Pauli shifted) basis word.
It runs both selected stations on that word and retains the dummy output.
Tensor contraction therefore works for arbitrary entangled logical inputs.
-/

@[expose] public section

namespace DepthReduction.Seed
open Circuit Teleportation Bank

def angle : Rotation → Exponent
  | .identity => 0
  | .T => 1
  | .invT => -1

noncomputable def rootPhase (e : Exponent) : ℂ := eighthRoot ^ e.toNat

theorem root_add (e f : Exponent) : rootPhase (e+f) = rootPhase e * rootPhase f := by
  have reduce (k : ℕ) : eighthRoot ^ (k%8) = eighthRoot ^ k := by
    calc
      _ = eighthRoot ^ (k % 8 + 8 * (k/8)) := by rw [pow_add,pow_mul,root_eight,one_pow,mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  simp only [rootPhase,BitVec.toNat_add,show 2^3=8 by decide,reduce,pow_add]

theorem root_sign (b : Bool) : rootPhase (4 * bit b) = Slots.phase b := by
  cases b
  · change eighthRoot^0 = 1; simp
  · exact root_four

/-- Raw live and dummy output at a rotation site, before correcting the
outgoing Pauli. The input bit here is the physical, already shifted bit. -/
def route (l : Layer n) (j : ℕ) (q : Fin n) (raw : Wire n → Bool) (b : Bool) : Rails :=
  match l.rotation q with
  | .identity => ⟨b,false,0⟩
  | r =>
    let ε := angle r
    let x := raw (.write j (q,.X))
    let mid := station x (record j q raw false) ⟨b,false,ε * bit b⟩
    station x (record j q raw true) {mid with exp := mid.exp - 2*ε*bit mid.bottom}

def incoming (j : ℕ) (raw : Wire n → Bool) : PauliBits n := fun i => raw (.write j i)
def outgoing (l : Layer n) (j : ℕ) (raw : Wire n → Bool) : PauliBits n := fun i => eval (frame l j i) raw

private theorem stationary_offset (x : Bool) (r : Teleportation.Record) (s : Rails) (c : Exponent) :
    station x r {s with exp := s.exp + c} =
      {station x r s with exp := (station x r s).exp + c} := by
  have swap (a b c : Exponent) : a+c+b = a+b+c := by
    rw [BitVec.add_assoc,BitVec.add_comm c b,←BitVec.add_assoc]
  simp only [station,Rails.mk.injEq,true_and]
  rw [swap s.exp _ c, swap (_ + _) _ c]

private theorem station_add (x : Bool) (r : Teleportation.Record) (top bot : Bool) (e c : Exponent) :
    station x r ⟨top,bot,e+c⟩ = {station x r ⟨top,bot,e⟩ with exp := (station x r ⟨top,bot,e⟩).exp + c} :=
  stationary_offset x r ⟨top,bot,e⟩ c

private theorem offset_sub (e c a : Exponent) : e+c-a = (e-a)+c := by
  simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_comm c (-a)]

private theorem local_branch (l : Layer n) (j : ℕ) (q : Fin n) (raw : Wire n → Bool) (b : Bool) :
    let x := incoming j raw (q,.X)
    let z := incoming j raw (q,.Z)
    let u := outgoing l j raw (q,.X)
    let v := outgoing l j raw (q,.Z)
    let r := route l j q raw (xor x b)
    let zero := route l j q raw x
    r.top = xor u b ∧ r.bottom = zero.bottom ∧
      r.exp + 4*bit (z && b) = zero.exp + angle (l.rotation q) * bit b + 4*bit (v && b) := by
  dsimp only
  by_cases rot : l.rotation q = .identity
  · simp [route,rot,incoming,outgoing,frame,eval_lit,angle]
  · have h := generated_branch l j q raw rot b
    have εeq : (if l.rotation q = .T then (1 : Exponent) else -1) = angle (l.rotation q) := by
      cases eq : l.rotation q <;> simp_all [angle]
    dsimp only at h
    rw [εeq] at h
    have route_seed (t : Bool) :
        seed (angle (l.rotation q)) (raw (.write j (q,.X))) (raw (.write j (q,.Z)))
          (record j q raw false) (record j q raw true) t =
        let a := route l j q raw (xor (incoming j raw (q,.X)) t)
        {a with exp := a.exp + 4*bit (incoming j raw (q,.Z) && t)} := by
      cases eq : l.rotation q with
      | identity => contradiction
      | T | invT =>
        unfold seed
        change station _ _ _ = _
        simp only [route,eq,incoming]
        rw [BitVec.add_comm (4 * bit _) (angle _ * bit _)]
        rw [station_add]
        simp only
        rw [offset_sub]
        exact station_add ..
    have zero (a : Exponent) : a + 0 = a := BitVec.add_zero a
    simp only [route_seed,Bool.and_false,Bool.xor_false,show bit false = 0 by rfl, show (4*0:Exponent)=0 by decide,zero,Rails.mk.injEq] at h
    exact h

/-- Signed amplitude of the native rotation on one unshifted input. -/
noncomputable def rotWeight (r : Rotation) (b : Bool) := rootPhase (angle r * bit b)

private noncomputable def recordPhase (l : Layer n) (j : ℕ) (q : Fin n) (raw : Wire n → Bool) :=
  let f := incoming j raw
  let g := outgoing l j raw
  rootPhase (route l j q raw (f (q,.X))).exp * Slots.phase (f (q,.Z) && f (q,.X)) *
    Slots.phase (g (q,.Z) && g (q,.X))

private theorem local_weight (l : Layer n) (j : ℕ) (q : Fin n) (raw : Wire n → Bool) (b : Bool) :
    let f := incoming j raw
    let g := outgoing l j raw
    rootPhase (route l j q raw (xor (f (q,.X)) b)).exp * Slots.phase (f (q,.Z) && xor (f (q,.X)) b) =
      recordPhase l j q raw * Slots.phase (g (q,.Z) && xor (g (q,.X)) b) * rotWeight (l.rotation q) b := by
  dsimp only
  have h := congrArg rootPhase (local_branch l j q raw b).2.2
  simp only [root_add,root_sign] at h
  simp only [recordPhase,rotWeight]
  generalize rootPhase (route l j q raw (xor (incoming j raw (q,.X)) b)).exp = A at h ⊢
  generalize rootPhase (route l j q raw (incoming j raw (q,.X))).exp = B at h ⊢
  generalize rootPhase (angle (l.rotation q) * bit b) = C at h ⊢
  generalize incoming j raw (q,.X) = x, incoming j raw (q,.Z) = z,
    outgoing l j raw (q,.X) = u, outgoing l j raw (q,.Z) = v at h ⊢
  cases x <;> cases z <;> cases u <;> cases v <;> cases b <;>
    simp_all [Slots.phase] <;> first | linear_combination h | linear_combination -h


/-- Normalized-action branch with the common Bell normalization stripped off.
The sum ranges over physical input words, including all spectators in ψ. -/
noncomputable def routeAction (l : Layer n) (j : ℕ) (raw : Wire n → Bool)
    (dummy : Fin n → Bool) (ψ : Ket (Fin n)) (out : Fin n → Bool) : ℂ :=
  ∑ y : Fin n → Bool,
    if (∀ q, (route l j q raw (y q)).top = out q) ∧ (∀ q, (route l j q raw (y q)).bottom = dummy q) then
      (∏ q, rootPhase (route l j q raw (y q)).exp) * ψ y else 0

private theorem route_physical (l : Layer n) (j : ℕ) (q : Fin n) (raw : Wire n → Bool) (t : Bool) :
    let x := incoming j raw (q,.X)
    (route l j q raw t).top = xor (outgoing l j raw (q,.X)) (xor x t) ∧
    (route l j q raw t).bottom = (route l j q raw x).bottom := by
  have h := local_branch l j q raw (xor (incoming j raw (q,.X)) t)
  exact ⟨by simpa using h.1,by simpa using h.2.1⟩

theorem route_exact (l : Layer n) (j : ℕ) (raw : Wire n → Bool) (dummy : Fin n → Bool) :
    ∃ η : ℂ, ∀ ψ, routeAction l j raw dummy (pauliAct (incoming j raw) ψ) =
      η • pauliAct (outgoing l j raw) (fun y => (∏ q, rotWeight (l.rotation q) (y q)) * ψ y) := by
  let f := incoming j raw
  let g := outgoing l j raw
  let valid := ∀ q, (route l j q raw (f (q,.X))).bottom = dummy q
  refine ⟨if valid then ∏ q, recordPhase l j q raw else 0,?_⟩
  intro ψ
  funext out
  let b := shiftedBits g out
  let y := fun q => xor (f (q,.X)) (b q)
  have key (t : Fin n → Bool) :
      (∀ q, (route l j q raw (t q)).top = out q) ↔ t = y := by
    simp_rw [(route_physical ..).1]
    constructor
    · intro h
      funext q
      have eq := h q
      change t q = xor (f (q,.X)) (xor (out q) (g (q,.X)))
      rw [←eq]
      simp [f,g,Bool.xor_comm,Bool.xor_left_comm]
    · rintro rfl q
      simp [y,b,f,g,shiftedBits,Bool.xor_comm,Bool.xor_left_comm]
  have bottom (t : Fin n → Bool) :
      (∀ q, (route l j q raw (t q)).bottom = dummy q) ↔ valid := by
    simp only [valid,f,(route_physical l j _ raw _).2]
  simp only [routeAction,key,bottom]
  by_cases ok : valid
  · simp only [ok,and_true,ite_true,Finset.sum_ite_eq',Finset.mem_univ,Pi.smul_apply,smul_eq_mul]
    change (∏ q, rootPhase (route l j q raw (y q)).exp) * pauliAct f ψ y =
      (∏ q, recordPhase l j q raw) * pauliAct g _ out
    have recover : shiftedBits f y = b := by funext q; simp [shiftedBits,y,Bool.xor_comm]
    change _ * (signWeight f y * ψ (shiftedBits f y)) =
      _ * (signWeight g out * ((∏ q, rotWeight (l.rotation q) (b q)) * ψ b))
    rw [recover]
    simp only [signWeight,←mul_assoc]
    congr 1
    simp only [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q _
    have eq := local_weight l j q raw (b q)
    have hb : xor (g (q,.X)) (b q) = out q := by change xor _ (xor (out q) _) = _; cases g (q,.X) <;> simp
    exact eq.trans (by change _ = (_ * Slots.phase (_ && out q)) * _; rw [←hb])
  · simp [ok]

theorem route_smul (l : Layer n) (j : ℕ) (raw : Wire n → Bool) (dummy : Fin n → Bool) (a : ℂ)
    (ψ : Ket (Fin n)) : routeAction l j raw dummy (a • ψ) = a • routeAction l j raw dummy ψ := by
  funext out
  simp only [Pi.smul_apply,smul_eq_mul,routeAction,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  split <;> simp [mul_assoc,mul_comm]


/-- Branch map of a physical seed stage. Unsupported Fourier writes vanish.
The two-rail unitary routing acts only after the native Bell frame has
reached the physical input rail. -/
noncomputable def stageBranch (l : Circuit.Layer (Fin n)) (j : ℕ) (prev : Coord n → Poly (Wire n))
    (raw : Wire n → Bool) (dummy : Fin n → Bool) (ψ : Ket (Fin n)) : Ket (Fin n) :=
  if incoming j raw = correctedLabel (ofPhysical l) j raw prev then
    routeAction (ofPhysical l) j raw dummy (pauliAct (fun i => raw (.source j i)) (sweep (cliffordGates l.gates) ψ))
  else 0

private theorem rotWeight_physical (l : Circuit.Layer (Fin n)) (q : Fin n) (b : Bool) :
    rotWeight ((ofPhysical l).rotation q) b =
      if (ofPhysical l).rotation q = .T ∧ b then eighthRoot else 1 := by
  simp only [ofPhysical]
  split <;> cases b <;> simp [rotWeight,rootPhase,angle,bit]

theorem stage_exact (l : Circuit.Layer (Fin n)) (j : ℕ) (prev : Coord n → Poly (Wire n))
    (raw : Wire n → Bool) (dummy : Fin n → Bool) :
    ∃ η : ℂ, ∀ ψ, stageBranch l j prev raw dummy (pauliAct (fun i => eval (prev i) raw) ψ) =
      η • pauliAct (outgoing (ofPhysical l) j raw) (run [l] ψ) := by
  by_cases valid : incoming j raw = correctedLabel (ofPhysical l) j raw prev
  · obtain ⟨a,_,conn⟩ := connected_transport l j prev raw
    obtain ⟨b,routeEq⟩ := route_exact (ofPhysical l) j raw dummy
    refine ⟨a*b,?_⟩
    intro ψ
    rw [stageBranch,ite_eq_left valid,conn,←valid,route_smul,routeEq,smul_smul]
    apply congrArg (_ • ·)
    apply congrArg (pauliAct _)
    funext y
    simp only [rotWeight_physical,ofPhysical_action]
  · exact ⟨0,fun _ => by simp [stageBranch,valid]⟩

private theorem stage_smul (l : Circuit.Layer (Fin n)) (j : ℕ) (prev : Coord n → Poly (Wire n))
    (raw : Wire n → Bool) (d : Fin n → Bool) (a : ℂ) (ψ : Ket (Fin n)) :
    stageBranch l j prev raw d (a • ψ) = a • stageBranch l j prev raw d ψ := by
  unfold stageBranch
  split
  · rw [←linearSweep_apply,map_smul,linearSweep_apply]
    have shift (f : PauliBits n) (φ : Ket (Fin n)) : pauliAct f (a • φ) = a • pauliAct f φ := by
      funext y; simp [pauliAct,mul_left_comm]
    rw [shift,route_smul]
  · simp

/-- The final frame written at the end of the seed chain. -/
def finalFrame (j : ℕ) (prev : Coord n → Poly (Wire n)) : Circuit.Program (Fin n) → Coord n → Poly (Wire n)
  | [] => prev
  | l :: ls => finalFrame (j+1) (frame (ofPhysical l) j) ls

/-- Ordered contraction at fixed Bell and dummy-rail outputs. -/
noncomputable def runBranch (j : ℕ) (prev : Coord n → Poly (Wire n)) (raw : Wire n → Bool)
    (d : ℕ → Fin n → Bool) : Circuit.Program (Fin n) → Ket (Fin n) → Ket (Fin n)
  | [],ψ => ψ
  | l::ls,ψ => runBranch (j+1) (frame (ofPhysical l) j) raw d ls (stageBranch l j prev raw (d j) ψ)

theorem runBranch_smul (ls : Circuit.Program (Fin n)) (j : ℕ) (prev : Coord n → Poly (Wire n))
    (raw : Wire n → Bool) (d : ℕ → Fin n → Bool) (a : ℂ) (ψ : Ket (Fin n)) :
    runBranch j prev raw d ls (a • ψ) = a • runBranch j prev raw d ls ψ := by
  induction ls generalizing j prev ψ with
  | nil => rfl
  | cons l ls ih => rw [runBranch,stage_smul,ih]; rfl

/-- The branch on the live register is the full layered source up to the
computed final Pauli and one scalar for its records. This includes the zero
operator for an impossible write or dummy outcome. -/
theorem source_branch (ls : Circuit.Program (Fin n)) (j : ℕ) (prev : Coord n → Poly (Wire n))
    (raw : Wire n → Bool) (d : ℕ → Fin n → Bool) :
    ∃ η : ℂ, ∀ ψ, runBranch j prev raw d ls (pauliAct (fun i => eval (prev i) raw) ψ) =
      η • pauliAct (fun i => eval (finalFrame j prev ls i) raw) (run ls ψ) := by
  induction ls generalizing j prev with
  | nil => exact ⟨1,fun _ => (one_smul _ _).symm⟩
  | cons l ls ih =>
    obtain ⟨a,step⟩ := stage_exact l j prev raw (d j)
    obtain ⟨b,tail⟩ := ih (j+1) (frame (ofPhysical l) j)
    refine ⟨a*b,?_⟩
    intro ψ
    rw [runBranch,step,runBranch_smul]
    change a • runBranch _ _ _ _ _ (pauliAct (fun i => eval (frame _ _ i) raw) _) = _
    rw [tail,smul_smul]
    rfl

theorem last_emitted_bank (ls : Circuit.Program (Fin n)) (j : ℕ) (prev : Coord n → Poly (Wire n)) :
    (emit j prev (ls.map ofPhysical)).getLast? = some (outputBank (finalFrame j prev ls)) := by
  induction ls generalizing j prev with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons,emit,finalFrame,List.getLast?_cons]
    rw [ih]
    rfl

private theorem final_independent (ls : Circuit.Program (Fin n)) (j : ℕ) (prev : Coord n → Poly (Wire n))
    (h : OutputIndependent prev) : OutputIndependent (finalFrame j prev ls) := by
  induction ls generalizing j prev with
  | nil => exact h
  | cons l ls ih => exact ih _ _ (frame_output_independent (ofPhysical l) j)

theorem final_frame_write (ls : Circuit.Program (Fin n)) (raw : Wire n → Bool) (out : Coord n → Bool) :
    let f := finalFrame 0 (fun _ => []) ls
    (∑ t : Coord n → Bool, writeKernel t out * Slots.phase (eval (outputBank f) (atOutputs raw t))) =
      if out = (fun i => eval (f i) raw) then 1 else 0 :=
  output_write _ (final_independent _ _ _ (fun _ _ _ => rfl)) raw out

/-- Apply the physically read terminal frame to the conditional live output.
After correction the branch scalar is independent of the entire logical input. -/
theorem corrected_source_branch (ls : Circuit.Program (Fin n)) (raw : Wire n → Bool)
    (d : ℕ → Fin n → Bool) :
    let f := fun i => eval (finalFrame 0 (fun _ => []) ls i) raw
    ∃ η : ℂ, ∀ ψ, pauliAct f (runBranch 0 (fun _ => []) raw d ls ψ) = η • run ls ψ := by
  intro f
  obtain ⟨c,action⟩ := source_branch ls 0 (fun _ => []) raw d
  have noPauli (ψ : Ket (Fin n)) : pauliAct (fun _ => false) ψ = ψ := by
    funext y
    have hy : shiftedBits (fun _ => false) y = y := by funext q; simp [shiftedBits]
    simp only [pauliAct,signWeight,Bool.false_and,Slots.phase,reduceCtorEq,ite_false,Finset.prod_const_one,one_mul,hy]
  change ∀ ψ, runBranch 0 (fun _ => []) raw d ls (pauliAct (fun _ => false) ψ) = c • pauliAct f (run ls ψ) at action
  simp only [noPauli] at action
  refine ⟨c * ∏ i, Slots.phase (f (i,.Z) && f (i,.X)),?_⟩
  intro ψ
  have move := congrArg (pauliAct f) (action ψ)
  rw [move]
  have commute (φ : Ket (Fin n)) : pauliAct f (c • φ) = c • pauliAct f φ := by
    funext y; simp [pauliAct,mul_left_comm]
  change pauliAct f (c • pauliAct f _) = _
  simp only [commute,pauli_product,Bool.xor_self,noPauli,smul_smul]

end DepthReduction.Seed

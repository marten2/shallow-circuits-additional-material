module

public import DepthReduction.Uniform.TerminalMergeExitTransfer

/-! # Follow a single input bit through ranked exit controls -/

@[expose] public section

namespace DepthReduction.Uniform.ExitTransfer

open Circuit

variable {W : Type} [DecidableEq W]

/-- The basis bit at one physical coordinate. -/
def wireBit (src : W) (w : W) : Bool := decide (w = src)

/-- The wire half of the transfer is linear over binary parity. -/
theorem Axis.pull_xor (a : Axis W) (v w : W → Bool) :
    a.pull (fun j => xor (v j) (w j)) = fun j => xor (a.pull v j) (a.pull w j) := by
  funext j
  by_cases same : j = a.data
  · subst j
    cases ea : a.x <;> cases va : v a.data <;> cases wa : w a.data <;>
      cases vp : v a.port <;> cases wp : w a.port <;> simp [Axis.pull,ea,va,wa,vp,wp]
  · cases e : a.x <;> simp [Axis.pull,e,same]

theorem transfer_bits_xor (us : List (Axis W)) (v w : W → Bool) :
    (transfer us (fun j => xor (v j) (w j))).1 =
      fun j => xor ((transfer us v).1 j) ((transfer us w).1 j) := by
  induction us with
  | nil => rfl
  | cons a us ih =>
    simp only [transfer_cons,ih,Axis.pull_xor]

/-- Ignore diagonal signs and run the binary words in physical clock order. -/
def forwardBits (us : List (Axis W)) (y : W → Bool) : W → Bool :=
  us.foldl (fun w a => a.pull w) y

theorem transfer_reverse_bits (us : List (Axis W)) (y : W → Bool) :
    (transfer us.reverse y).1 = forwardBits us y := by
  have p (s : List (Axis W)) (z : (W → Bool) × Bool) :
      (s.foldr (fun a z => (a.pull z.1, xor z.2 (a.sign z.1))) z).1 =
        s.foldr (fun a w => a.pull w) z.1 := by
    induction s with
    | nil => rfl
    | cons h t ih => simp only [List.foldr_cons,ih]
  rw [transfer,p,List.foldr_reverse]
  rfl

/-- Only X corrections propagate bit dependence. The scan retains
one current wire and the bit recording whether the requested endpoint
has been visited. -/
def pathStep (target : W) (s : W × Bool) (a : Axis W) : W × Bool :=
  if a.x && decide (s.1 = a.port) then (a.data,s.2 || decide (a.data = target)) else s

def pathInfluence (us : List (Axis W)) (src target : W) : Bool :=
  (us.foldl (pathStep target) (src,decide (src = target))).2

def xPorts (us : List (Axis W)) : List W :=
  us.filterMap fun a => if a.x then some a.port else none

omit [DecidableEq W] in
theorem xPorts_sublist (us : List (Axis W)) : (xPorts us).Sublist (us.map Axis.port) := by
  induction us with
  | nil => exact .slnil
  | cons a us ih =>
    cases x : a.x
    · simpa only [xPorts,List.filterMap_cons,List.map_cons,x,Bool.false_eq_true,ite_false] using
        List.Sublist.cons a.port ih
    · simpa only [xPorts,List.filterMap_cons,List.map_cons,x,ite_true] using
        List.Sublist.cons_cons a.port ih

omit [DecidableEq W] in
private theorem mem_xPorts {us : List (Axis W)} {a : Axis W} (ha : a ∈ us) (x : a.x = true) :
    a.port ∈ xPorts us :=
  List.mem_filterMap.mpr ⟨a,ha,by simp [x]⟩

private def activeWord (current : W) (trail : List W) (j : W) : Bool :=
  decide (j = current ∨ j ∈ trail)

private theorem activeWord_extend {a : Axis W} {trail : List W}
    (fresh : a.data ∉ trail) (active : a.x = true) :
    a.pull (activeWord a.port trail) = activeWord a.data (a.port :: trail) := by
  funext w
  by_cases same : w = a.data
  · subst w
    simp [Axis.pull,active,activeWord,fresh,a.distinct.symm]
  · simp [Axis.pull,active,activeWord,same,List.mem_cons]

private theorem walk_sound (level : W → ℕ) (us : List (Axis W))
    (functional : (xPorts us).Nodup)
    (ranked : ∀ a ∈ us, a.x = true → level a.data < level a.port)
    (target current : W) (trail : List W)
    (past : ∀ v ∈ trail, level current < level v)
    (used : ∀ v ∈ trail, v ∉ xPorts us) :
    forwardBits us (activeWord current trail) target =
      (us.foldl (pathStep target) (current,activeWord current trail target)).2 := by
  induction us generalizing current trail with
  | nil => rfl
  | cons a as ih =>
    change forwardBits as (a.pull (activeWord current trail)) target =
      (as.foldl (pathStep target) (pathStep target (current,activeWord current trail target) a)).2
    have assRank : ∀ b ∈ as, b.x = true → level b.data < level b.port :=
      fun b hb => ranked b (List.mem_cons_of_mem _ hb)
    have assUsed : ∀ v ∈ trail, v ∉ xPorts as := by
      intro v hv hm
      apply used v hv
      unfold xPorts at hm ⊢
      rw [List.filterMap_cons]
      split <;> simp_all
    cases hx : a.x
    · have assFun : (xPorts as).Nodup := by simpa [xPorts,hx] using functional
      simpa only [Axis.pull,hx,Bool.false_eq_true,ite_false,pathStep,Bool.false_and] using
        ih assFun assRank current trail past assUsed
    · have usedPort : a.port ∉ xPorts as ∧ (xPorts as).Nodup := by
        simpa [xPorts,hx,List.nodup_cons] using functional
      by_cases hit : current = a.port
      · subst current
        have lower := ranked a List.mem_cons_self hx
        have fresh : a.data ∉ trail := fun h => (Nat.lt_asymm lower (past _ h)).elim
        rw [activeWord_extend fresh hx]
        have nextPast : ∀ v ∈ a.port :: trail, level a.data < level v := by
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact lower
          · exact lower.trans (past _ hv)
        have nextUsed : ∀ v ∈ a.port :: trail, v ∉ xPorts as := by
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact usedPort.1
          · exact assUsed _ hv
        have bit : activeWord a.data (a.port :: trail) target =
            (activeWord a.port trail target || decide (a.data = target)) := by
          have eqData : a.data = target ↔ target = a.data := eq_comm
          by_cases ep : target = a.port <;> by_cases ed : target = a.data <;>
            by_cases mem : target ∈ trail <;> simp [activeWord,ep,ed,mem,eqData]
        simpa only [pathStep,hx,Bool.true_and,decide_true,ite_true,← bit] using
          ih usedPort.2 assRank a.data (a.port :: trail) nextPast nextUsed
      · have dead : a.port ∉ trail := fun h => used _ h (mem_xPorts List.mem_cons_self hx)
        have unchanged : a.pull (activeWord current trail) = activeWord current trail := by
          funext q
          by_cases eq : q = a.data
          · subst q
            simp [Axis.pull,hx,activeWord,Ne.symm hit,dead]
          · simp [Axis.pull,hx,Function.update_of_ne eq]
        rw [unchanged]
        simpa only [pathStep,hx,Bool.true_and,decide_eq_false hit,Bool.false_eq_true,ite_false] using
          ih usedPort.2 assRank current trail past assUsed

/-- A column of the exact forward binary transfer can be obtained by
following one current port. The other accumulated coordinates only
occur in the proof. Unique outgoing X ports and strictly decreasing
rank are sufficient for this evaluator. -/
theorem pathInfluence_exact (level : W → ℕ) (us : List (Axis W))
    (functional : (xPorts us).Nodup)
    (ranked : ∀ a ∈ us, a.x = true → level a.data < level a.port)
    (src target : W) :
    forwardBits us (wireBit src) target = pathInfluence us src target := by
  have base : activeWord src [] = wireBit src := by
    funext j
    simp [activeWord,wireBit]
  rw [← base,pathInfluence]
  have first : activeWord src [] target = decide (src = target) := by
    simp [activeWord,eq_comm]
  rw [← first]
  apply walk_sound level us functional ranked target src [] <;> simp

end DepthReduction.Uniform.ExitTransfer

module

public import DepthReduction.Exact.ControlledSynthesis

/-! # Exact two-level rotations on any ordered basis pair -/

@[expose] public section

namespace DepthReduction.Exact.SelectedPair

open Circuit ControlledSynthesis LocalSynthesis ObliviousAA

noncomputable section

abbrev Word := Bool × Bool

def read (x : PairWires → Bool) : Word := (x (.inl 0), x (.inr 0))

def word (w : Word) : PairWires → Bool := Sum.elim (label w.1) (label w.2)

theorem read_word (w : Word) : read (word w) = w := by cases w; rfl

theorem word_read (x : PairWires → Bool) : word (read x) = x := by
  funext j
  rcases j with i | i <;> fin_cases i <;> rfl

inductive Move where
  | left | right | shear | exchange
  deriving DecidableEq

def Move.act : Move → Word → Word
  | .left, (l,r) => (!l,r)
  | .right, (l,r) => (l,!r)
  | .shear, (l,r) => (l,xor r l)
  | .exchange, (l,r) => (r,l)

def Move.gates : Move → List (Gate PairWires)
  | .left => xGate (.inl 0)
  | .right => xGate (.inr 0)
  | .shear => [.cnot (.inl 0) (.inr 0) (by simp)]
  | .exchange => [.cnot (.inl 0) (.inr 0) (by simp),
      .cnot (.inr 0) (.inl 0) (by simp),.cnot (.inl 0) (.inr 0) (by simp)]

theorem Move.involutive (m : Move) : Function.Involutive m.act := by
  rintro ⟨l,r⟩
  cases m <;> cases l <;> cases r <;> rfl

theorem Move.action (m : Move) (ψ : Ket PairWires) (x : Word) :
    sweep m.gates ψ (word x) = ψ (word (m.act x)) := by
  rcases x with ⟨l,r⟩
  cases m
  · rw [Move.gates,xGate_act]
    congr 1
    funext j
    rcases j with i | i <;> fin_cases i <;> simp [word,Move.act,label]
  · rw [Move.gates,xGate_act]
    congr 1
    funext j
    rcases j with i | i <;> fin_cases i <;> simp [word,Move.act,label]
  · change ψ (flipTargets (.inl 0) {Sum.inr 0} (word (l,r))) = _
    congr 1
    funext j
    rcases j with i | i <;> fin_cases i <;> simp [word,Move.act,label,flipTargets]
  · change ψ (flipTargets (.inl 0) {Sum.inr 0}
      (flipTargets (.inr 0) {Sum.inl 0} (flipTargets (.inl 0) {Sum.inr 0} (word (l,r))))) = _
    congr 1
    funext j
    rcases j with i | i <;> fin_cases i <;> cases l <;> cases r <;>
      simp [word,Move.act,label,flipTargets]

def pull (ms : List Move) : Word → Word := ms.foldr (fun m f x => m.act (f x)) id

def program (ms : List Move) : CProgram PairWires := ofNative (serial (ms.flatMap Move.gates))

theorem program_action (ms : List Move) (ψ : Ket PairWires) (x : Word) :
    crun (program ms) ψ (word x) = ψ (word (pull ms x)) := by
  rw [program,crun_ofNative,run_serial]
  induction ms generalizing ψ with
  | nil => rfl
  | cons m ms ih =>
    rw [List.flatMap_cons,sweep_append,ih,m.action]
    rfl

theorem program_depth (ms : List Move) : cdepth (program ms) ≤ 4*ms.length := by
  rw [program,cdepth_ofNative]
  change (List.map _ (ms.flatMap Move.gates)).length ≤ _
  rw [List.length_map]
  induction ms with
  | nil => decide
  | cons m ms ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    have h : m.gates.length ≤ 4 := by cases m <;> decide
    omega

theorem pull_append (a b : List Move) (x : Word) : pull (a++b) x = pull a (pull b x) := by
  induction a with
  | nil => rfl
  | cons m a ih =>
    change m.act (pull (a++b) x) = m.act (pull a (pull b x))
    rw [ih]

theorem pull_reverse (a : List Move) (x : Word) : pull a.reverse (pull a x) = x := by
  induction a generalizing x with
  | nil => rfl
  | cons m a ih =>
    rw [List.reverse_cons,pull_append]
    change pull a.reverse (m.act (m.act (pull a x))) = x
    rw [m.involutive,ih]

theorem pull_injective (a : List Move) : Function.Injective (pull a) :=
  fun x y h => by have eq := congrArg (pull a.reverse) h; simpa only [pull_reverse] using eq

/-- At most one linear change makes the control common, followed by
two optional translations. The schedule is listed in circuit order. -/
def route (a b : Word) : List Move :=
  let linear := if a.2 = b.2 then [] else if a.1 = b.1 then [.exchange] else [.shear]
  let a' := pull linear a
  (if a'.1 then [.left] else []) ++ (if a'.2 then [] else [.right]) ++ linear

theorem route_spec (a b : Word) (hne : a ≠ b) :
    pull (route a b) a = (false,true) ∧ pull (route a b) b = (true,true) ∧
      (route a b).length ≤ 3 := by
  rcases a with ⟨al,ar⟩
  rcases b with ⟨bl,br⟩
  revert hne
  cases al <;> cases ar <;> cases bl <;> cases br <;> decide

/-- Act by a one-qubit unitary on the two indicated components,
in the indicated order, leaving other components fixed. -/
def pairAction (U : LocalUnitary 1) (a b : Word) (ψ : Ket PairWires) (x : Word) : ℂ :=
  let v : RegisterKet (Fin 1) := WithLp.toLp 2 (fun y => if y 0 then ψ (word b) else ψ (word a))
  if x = a then U v (label false) else if x = b then U v (label true) else ψ (word x)

theorem selected_pair (U : LocalUnitary 1) (a b : Word) (hne : a ≠ b) :
    ∃ (p : CProgram PairWires) (z : ℂ), NativePhase p ∧ ‖z‖ = 1 ∧ cdepth p ≤ 38 ∧
      ∀ ψ x, crun p ψ (word x) = z * pairAction U a b ψ x := by
  obtain ⟨q,z,ok,hz,d,h⟩ := controlled_one_qubit U
  let ms := route a b
  obtain ⟨ha,hb,hm⟩ := route_spec a b hne
  have sm (xs : List Move) : NativePhase (program xs) := nativePhase_ofNative _
  refine ⟨program ms.reverse ++ q ++ program ms,z,
    nativePhase_append (nativePhase_append (sm _) ok) (sm _),hz,?_,?_⟩
  · have d1 := program_depth ms
    have d2 := program_depth ms.reverse
    rw [List.length_reverse] at d2
    have eq (p r : CProgram PairWires) : cdepth (p++r) = cdepth p+cdepth r := List.length_append
    rw [eq,eq]
    change ms.length ≤ 3 at hm
    omega
  · intro ψ x
    rw [crun_append,crun_append,program_action,h]
    let χ := crun (program ms.reverse) ψ
    let y := pull ms x
    have action (v : Word) : χ (word v) = ψ (word (pull ms.reverse v)) := program_action _ _ _
    have ha' : y = (false,true) ↔ x = a :=
      ⟨fun h => pull_injective ms (h.trans ha.symm),fun h => by change pull ms x = _; rw [h]; exact ha⟩
    have hb' : y = (true,true) ↔ x = b :=
      ⟨fun h => pull_injective ms (h.trans hb.symm),fun h => by change pull ms x = _; rw [h]; exact hb⟩
    have slice : Spectator.slice χ (label true) =
        (fun v => if v 0 then ψ (word b) else ψ (word a)) := by
      funext v
      rw [show v = label (v 0) from (labelEquiv.symm_apply_apply v).symm]
      change χ (word (v 0,true)) = _
      rw [action]
      cases v 0
      · change ψ (word (pull ms.reverse (false,true))) = ψ (word a)
        rw [← ha,pull_reverse]
      · change ψ (word (pull ms.reverse (true,true))) = ψ (word b)
        rw [← hb,pull_reverse]
    change z * controlledAction U χ (word y) = _
    congr 1
    have inv : pull ms.reverse y = x := pull_reverse ms x
    obtain ⟨l,r⟩ := y
    cases r
    · have hxa : x ≠ a := fun e => by have h := ha'.mpr e; cases h
      have hxb : x ≠ b := fun e => by have h := hb'.mpr e; cases h
      change χ (word (l,false)) = _
      rw [pairAction,ite_eq_right hxa,ite_eq_right hxb,action]
      exact congrArg (fun w => ψ (word w)) inv
    · cases l
      · have xa := ha'.mp rfl
        simp only [pairAction,xa,ite_true]
        change U (WithLp.toLp 2 (Spectator.slice χ (label true))) (label false) = _
        rw [slice]
      · have xb := hb'.mp rfl
        simp only [pairAction,xb,Ne.symm hne,ite_false,ite_true]
        change U (WithLp.toLp 2 (Spectator.slice χ (label true))) (label true) = _
        rw [slice]

end
end DepthReduction.Exact.SelectedPair

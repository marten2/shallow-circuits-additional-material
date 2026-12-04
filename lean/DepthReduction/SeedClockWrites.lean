module

public import DepthReduction.SeedScheduled

/-! # Fourier variables in the physical seed schedule

Each clock reads its own station in the input basis and the preceding
clock's frame in the output basis. The private Fourier variables can
therefore be summed independently even when the input is entangled.
-/

@[expose] public section
namespace DepthReduction.Seed.Native.Spatial
open Circuit Bank Circuit.CutKernel

variable (p : Program (Fin n))

/-- Change the pre-Hadamard inputs of all private writes and the final
frame register, retaining the station coordinates. -/
def withWrites (x : Bits (Physical n p.length)) (t : ℕ → Coord n → Bool)
    (o : Coord n → Bool) : Bits (Physical n p.length)
  | .inr a => match unname _ a with
    | some (.write j i) => t j i
    | some (.output i) => o i
    | _ => x (.inr a)
  | .inl q => x (.inl q)

noncomputable def reading (j : ℕ) (x y : Bits (Physical n p.length)) :=
  values p (mix (crossed (transition p) j) x y)

private theorem valid_at {j : ℕ} (h : j < p.length) (w : Wire n) (hw : clock w = some j) :
    Valid p.length w := by simpa [Valid,hw] using h

private theorem reading_at (j : ℕ) (x y) (w : Wire n) (h : Valid p.length w) :
    reading p j x y w =
      if (((transition p (.inr (locate _ w h))).map (fun k => decide (k < j))).getD false)
      then values p y w else values p x w := by
  classical
  simp [reading,values,h,mix,crossed]

private theorem values_with (x t o) (w : Wire n) (h : Valid p.length w) :
    values p (withWrites p x t o) w =
      match w with
      | .write j i => t j i
      | .output i => o i
      | _ => values p x w := by
  cases w <;> simp [values,h,withWrites,unname_locate]

private theorem at_write (j : ℕ) (hj : j < p.length) (x y t o) (i : Coord n) :
    reading p j (withWrites p x t o) y (.write j i) = t j i := by
  have h := valid_at p hj (.write j i) rfl
  rw [reading_at _ _ _ _ _ h]
  simp [transition,unname_locate,values_with _ _ _ _ _ h]

private theorem at_bell (j : ℕ) (hj : j < p.length) (x y t o) (q : Fin n) (a b c : Bool) :
    reading p j (withWrites p x t o) y (.bell j q a b c) = values p x (.bell j q a b c) := by
  have h := valid_at p hj (.bell j q a b c) rfl
  rw [reading_at _ _ _ _ _ h]
  cases e : rotates p j q <;> simp [transition,unname_locate,e,values_with _ _ _ _ _ h]

private theorem at_source (j : ℕ) (hj : j < p.length) (x y t o) (i : Coord n) :
    reading p j (withWrites p x t o) y (.source j i) = values p x (.source j i) := by
  have h := valid_at p hj (.source j i) rfl
  rw [reading_at _ _ _ _ _ h]
  simp [transition,unname_locate,values_with _ _ _ _ _ h]

private theorem at_output (j : ℕ) (x y t o) (i : Coord n) :
    reading p j (withWrites p x t o) y (.output i) = o i := by
  have h : Valid p.length (.output i) := by simp [Valid,clock]
  rw [reading_at _ _ _ _ _ h]
  simp [transition,unname_locate,values_with _ _ _ _ _ h]

/-- Every variable in the propagated frame has already crossed its Hadamard.
On an idle rail the propagated frame reads only the two written labels. -/
theorem frame_reading {j : ℕ} (hj : j < p.length) (x y) (i : Coord n) :
    eval (frame (ofPhysical p[j]) j i) (reading p (j+1) x y) =
      eval (frame (ofPhysical p[j]) j i) (values p y) := by
  have wr (i : Coord n) : reading p (j+1) x y (.write j i) = values p y (.write j i) := by
    rw [reading_at _ _ _ _ _ (valid_at p hj _ rfl)]
    simp [transition,unname_locate]
  have bellRead (q : Fin n) (on : (ofPhysical p[j]).rotation q ≠ .identity) (a b c : Bool) :
      reading p (j+1) x y (.bell j q a b c) = values p y (.bell j q a b c) := by
    rw [reading_at _ _ _ _ _ (valid_at p hj _ rfl)]
    simp [transition,unname_locate,rotates,List.getElem?_eq_getElem hj,on]
  obtain ⟨q,a⟩ := i
  cases e : (ofPhysical p[j]).rotation q with
  | identity => cases a <;> simp [frame,e,eval_lit,wr]
  | T | invT =>
    have br := bellRead q (by simp [e])
    cases a <;> simp [frame,e,seedFrame,eval_add,eval_select,eval_mul,eval_lit,wr,br]

/-- Source Bell labels are unchanged throughout the schedule. The equality
below is the support condition from the delta function on that wire. -/
def SourceAgreement (x y : Bits (Physical n p.length)) :=
  ∀ (j : Fin p.length) (i : Coord n), x (.inr (.inl (j,sourceAt i))) = y (.inr (.inl (j,sourceAt i)))

private theorem same_source {x y} (h : SourceAgreement p x y) (j : ℕ) (hj : j < p.length) (i : Coord n) :
    values p x (.source j i) = values p y (.source j i) := by
  simp only [values,dite_eq_left (valid_at p hj (.source j i) rfl)]
  exact h ⟨j,hj⟩ i

private theorem atTargets_self (j : ℕ) (v : Wire n → Bool) :
    atTargets j v (fun i => v (.write j i)) = v := by
  funext w; cases w <;> simp [atTargets]; rintro rfl; rfl

private theorem atOutputs_self (v : Wire n → Bool) :
    atOutputs v (fun i => v (.output i)) = v := by
  funext w; cases w <;> rfl

private theorem stage_phase {j : ℕ} (hj : j < p.length) (x y t o) (agree : SourceAgreement p x y)
    (prev : Coord n → Poly (Wire n)) (fresh : Independent j prev)
    (post : ∀ i, eval (prev i) (reading p j (withWrites p x t o) y) = eval (prev i) (values p y)) :
    Slots.phase (eval (bank (ofPhysical p[j]) j prev) (reading p j (withWrites p x t o) y)) =
      ∏ i, Slots.phase (correctedLabel (ofPhysical p[j]) j (values p y) prev i &&
        xor (difference (ofPhysical p[j]) j (values p x) i) (t j i)) := by
  let v := reading p j (withWrites p x t o) y
  have lab (i) : correctedLabel (ofPhysical p[j]) j v prev i =
      correctedLabel (ofPhysical p[j]) j (values p y) prev i := by
    simp [correctedLabel,v,at_source _ _ hj,same_source p agree j hj,post]
  have dif (i) : difference (ofPhysical p[j]) j v i = difference (ofPhysical p[j]) j (values p x) i := by
    simp [difference,stationGraph,v,at_bell _ _ hj]
  have step := bank_phase (ofPhysical p[j]) j prev fresh v (fun i => v (.write j i))
  rw [atTargets_self] at step
  rw [step]
  simp only [lab,dif,v,at_write _ _ hj]



/-- The row polynomial seen immediately before an emitted bank. -/
def prior (p : Program (Fin n)) : ℕ → Coord n → Poly (Wire n)
  | 0 => fun _ => []
  | j+1 => match p[j]? with
    | none => fun _ => []
    | some l => frame (ofPhysical l) j

private theorem prior_fresh (j : ℕ) : Independent j (prior p j) ∧ OutputIndependent (prior p j) := by
  cases j with
  | zero => exact ⟨first_independent,fun _ _ _ => rfl⟩
  | succ j =>
    cases e : p[j]? with
    | none => simpa only [prior,e] using
        (show Independent (j+1) (n := n) (fun _ => []) ∧ OutputIndependent (fun _ => []) from
          ⟨first_independent,fun _ _ _ => rfl⟩)
    | some l => simpa only [prior,e] using
        And.intro (frame_independent (ofPhysical l) j) (frame_output_independent (ofPhysical l) j)

private theorem prior_reading (j : ℕ) (x y) (i) :
    eval (prior p j i) (reading p j x y) = eval (prior p j i) (values p y) := by
  cases j with
  | zero => rfl
  | succ j =>
    by_cases hj : j < p.length
    · simpa only [prior,List.getElem?_eq_getElem hj] using frame_reading p hj x y i
    · simp [prior,List.getElem?_eq_none (by omega : p.length ≤ j),eval]

noncomputable def signAt (j : ℕ) (l : Circuit.Layer (Fin n)) (x y : Bits (Physical n p.length)) (t : Coord n → Bool) : ℂ :=
  ∏ i, Slots.phase (correctedLabel (ofPhysical l) j (values p y) (prior p j) i &&
    xor (difference (ofPhysical l) j (values p x) i) (t i))

noncomputable def lastSign (y : Bits (Physical n p.length)) (o : Coord n → Bool) :=
  Slots.phase (eval (outputBank (prior p p.length)) (atOutputs (values p y) o))

private theorem last_phase (x y t o) :
    Slots.phase (eval (outputBank (prior p p.length)) (reading p p.length (withWrites p x t o) y)) =
      lastSign p y o := by
  unfold lastSign
  apply congrArg Slots.phase
  simp only [outputBank,Junction.eval_sum,List.map_map,Function.comp_def,eval_mul,eval_lit,
    prior_reading,at_output,(prior_fresh p p.length).2 (values p y) o,atOutputs]

private theorem factor_tail (ls : Program (Fin n)) (j : ℕ) (x y t o) (agree : SourceAgreement p x y)
    (source : p.drop j = ls) (len : j + ls.length = p.length) :
    bankFactors p (withWrites p x t o) y j (emit j (prior p j) (ls.map ofPhysical)) =
      (∏ i : Fin ls.length, signAt p (j+i.val) ls[i.val] x y (t (j+i.val))) * lastSign p y o := by
  induction ls generalizing j with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at len
    subst j
    change Slots.phase _ * 1 = _ * _
    simp only [List.length_nil,Finset.prod_of_isEmpty,mul_one,one_mul]
    exact last_phase p x y t o
  | cons l ls ih =>
    have hj : j < p.length := by simp only [List.length_cons] at len; omega
    have head : p[j] = l := by
      have h := congrArg (fun xs : Program (Fin n) => xs[0]?) source
      simpa only [List.getElem?_drop,Nat.add_zero,List.getElem?_eq_getElem hj, List.getElem?_cons_zero,Option.some.injEq] using h
    have tail : p.drop (j+1) = ls := by simpa [←List.drop_one,List.drop_drop] using congrArg List.tail source
    have next : frame (ofPhysical l) j = prior p (j+1) := by simp [prior,List.getElem?_eq_getElem hj,head]
    change Slots.phase (eval (bank (ofPhysical l) j (prior p j)) (reading p j (withWrites p x t o) y)) *
      bankFactors _ _ _ (j+1) (emit (j+1) (frame (ofPhysical l) j) _) = _
    rw [next,ih (j+1) tail (by simp only [List.length_cons] at len; omega)]
    have current := stage_phase p hj x y t o agree (prior p j) (prior_fresh p j).1
      (prior_reading p j (withWrites p x t o) y)
    rw [head] at current
    rw [current]
    simp only [List.length_cons]
    rw [Fin.prod_univ_succ (fun i : Fin (ls.length+1) => signAt p (j+i.val) (l::ls)[i.val] x y (t (j+i.val)))]
    simp only [Fin.val_zero,Nat.add_zero,List.getElem_cons_zero,Fin.val_succ,List.getElem_cons_succ,
      Nat.add_succ,show ∀ k : ℕ, j+1+k = (j+k)+1 by omega,mul_assoc]
    rfl

/-- Factor all actual seed bank signs, including the terminal bank. Each
pre-Hadamard write word occurs in exactly one factor. -/
theorem bankFactors_withWrites (x y t o) (agree : SourceAgreement p x y) :
    bankFactors p (withWrites p x t o) y 0 (emit 0 (fun _ => []) (p.map ofPhysical)) =
      (∏ j : Fin p.length, signAt p j.val p[j.val] x y (t j.val)) * lastSign p y o := by
  simpa only [Nat.zero_add,prior] using factor_tail p p 0 x y t o agree (List.drop_zero) (Nat.zero_add _)

/-- The fixed records enforcing the seed's switch controls. -/
def labelsAgree (x : Bits (Physical n p.length)) (j : Fin p.length) :=
  (fun i => values p x (.write j i)) = correctedLabel (ofPhysical p[j.val]) j (values p x) (prior p j)

noncomputable def graphSign (x y : Bits (Physical n p.length)) (j : Fin p.length) :=
  ∏ i, Slots.phase (values p y (.write j i) && difference (ofPhysical p[j.val]) j (values p x) i)

private theorem one_write (u g o : Bool) :
    (∑ b : Bool, (Slots.scale * Slots.scale * Slots.phase (o && b)) * Slots.phase (u && xor g b)) =
      if o = u then Slots.phase (u && g) else 0 := by
  cases u <;> cases g <;> cases o <;> norm_num [Fintype.sum_bool,Slots.phase,Slots.scale_sq]

open scoped Classical in
private theorem sum_clock (j : Fin p.length) (x y) :
    (∑ t, writeKernel t (fun i => values p y (.write j i)) * signAt p j.val p[j.val] x y t) =
      if labelsAgree p y j then graphSign p x y j else 0 := by
  classical
  simp only [writeKernel,signAt,←Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => (Slots.scale * Slots.scale * Slots.phase (values p y (.write j i) && b)) *
    Slots.phase (correctedLabel (ofPhysical p[j.val]) j (values p y) (prior p j) i &&
      xor (difference (ofPhysical p[j.val]) j (values p x) i) b))]
  simp only [one_write,Finset.prod_ite_zero,
    Finset.mem_univ,true_implies]
  by_cases h : labelsAgree p y j
  · rw [ite_eq_left h,ite_eq_left (congrFun h)]
    simp only [graphSign,congrFun h]
  · rw [ite_eq_right h,ite_eq_right (fun e => h (funext e))]

def extendWrites (t : Fin D → Coord n → Bool) (j : ℕ) : Coord n → Bool :=
  if h : j < D then t ⟨j,h⟩ else fun _ => false

open scoped Classical in
/-- The simultaneous Fourier transform of *every* private write and the
terminal frame in the emitted physical schedule. At fixed remaining bits
it vanishes off the correct transcript and otherwise leaves the switch
phases for the native station measurements. -/
theorem all_writes (x y) (agree : SourceAgreement p x y) (out : Coord n → Bool) :
    (∑ o : Coord n → Bool, ∑ t : Fin p.length → Coord n → Bool,
      writeKernel o out * (∏ j, writeKernel (t j) (fun i => values p y (.write j i))) *
        bankFactors p (withWrites p x (extendWrites t) o) y 0 (emit 0 (fun _ => []) (p.map ofPhysical))) =
      if (∀ j, labelsAgree p y j) ∧ out = (fun i => eval (prior p p.length i) (values p y)) then
        ∏ j, graphSign p x y j else 0 := by
  classical
  simp only [bankFactors_withWrites p _ _ _ _ agree,extendWrites,dite_true,Fin.is_lt]
  have eq (o : Coord n → Bool) (t : Fin p.length → Coord n → Bool) :
      writeKernel o out * (∏ j, writeKernel (t j) (fun i => values p y (.write j i))) *
        ((∏ j : Fin p.length, signAt p j.val p[j.val] x y (t j)) * lastSign p y o) =
      (writeKernel o out * lastSign p y o) * ∏ j : Fin p.length,
        (writeKernel (t j) (fun i => values p y (.write j i)) * signAt p j.val p[j.val] x y (t j)) := by
    rw [Finset.prod_mul_distrib]; ring
  simp only [eq,←Finset.mul_sum,←Finset.sum_mul]
  rw [← Fintype.prod_sum (fun (j : Fin p.length) (b : Coord n → Bool) =>
    writeKernel b (fun i => values p y (.write j i)) * signAt p j.val p[j.val] x y b)]
  simp only [sum_clock,
    Finset.prod_ite_zero,Finset.mem_univ,true_implies]
  unfold lastSign
  rw [output_write _ (prior_fresh p p.length).2]
  by_cases h : ∀ j, labelsAgree p y j <;>
    by_cases e : out = (fun i => eval (prior p p.length i) (values p y)) <;> simp [h,e]

end DepthReduction.Seed.Native.Spatial

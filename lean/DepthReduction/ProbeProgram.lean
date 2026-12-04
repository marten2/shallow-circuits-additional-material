module

public import DepthReduction.Junction
public import DepthReduction.Readout

/-! # Routing records of a single pair probe

Both probes visit the same sequence of paths. A hop reads the Z record at
the incoming endpoint and the X record at the selected outgoing endpoint.
Inactive paths contribute only to the branch scalar. This is the full-record
convention of the project's symbolic rewrite.
-/

@[expose] public section

namespace DepthReduction.ProbeProgram

open Bank

/-- One pair of switched matching stations, addressed by rail and path. -/
structure Hop (α : Type*) where
  incoming : Bool → ℕ → α
  outgoing : Bool → ℕ → α

structure Route (α : Type*) where
  program : List (α × Hop α)
  exits : Bool → ℕ → α
  small : program.length ≤ 3

/-- Follow the live path, collecting the record on each station. Paths reached
on t cyclic steps starting at zero are in [0,t], so no wraparound is needed. -/
def walk (rail : Bool) : List (Hop α) → List Bool → ℕ → ℕ × List α × List α
  | h :: hs, b :: bs, path =>
    let next := path + b.toNat
    let (last, z, x) := walk rail hs bs next
    (last, h.incoming rail path :: z, h.outgoing rail next :: x)
  | _, _, path => (path, [], [])

theorem walk_end (hs : List (Hop α)) (bits : List Bool) (h : hs.length = bits.length)
    (rail : Bool) (p : ℕ) : (walk rail hs bits p).1 = p + bits.count true := by
  induction hs generalizing bits p with
  | nil => cases bits <;> simp_all [walk]
  | cons hop hs ih =>
    cases bits with
    | nil => simp at h
    | cons b bits =>
      simp only [List.length_cons, Nat.add_left_inj] at h
      simp only [walk, ih bits h]
      cases b <;> simp [Nat.add_comm, Nat.add_left_comm]

/-- The correction e + v + b·u on one rail, including the other rail's X
records only when the live path reaches the accepting exit. -/
def Route.records (r : Route α) (rail : Bool) (bits : List Bool) : List α :=
  let hops := r.program.map Prod.snd
  let (p, z, _) := walk rail hops bits 0
  let (_, _, otherX) := walk (!rail) hops bits 0
  r.exits rail p :: (z ++ if p = r.program.length then otherX else [])

def Route.controls (r : Route α) := r.program.map Prod.fst

theorem accepts (r : Route α) (v : α → Bool) (rail : Bool) :
    (walk rail (r.program.map Prod.snd) (r.controls.map v) 0).1 = r.program.length ↔
      r.controls.all v := by
  rw [walk_end _ _ (by simp [Route.controls]), Nat.zero_add]
  have h := Readout.accepts (r.controls.map v)
  unfold Readout.exitPath at h
  rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le (List.count_le_length ..))] at h
  simpa [Route.controls, Function.comp_def] using h

/-- Compile a record list for each selector row by Shannon expansion.
Leaves are linear in fresh records. Repeated wire names have XOR semantics. -/
def interpolate : List α → (List Bool → List α) → Poly α
  | [], rows => sum ((rows []).map lit)
  | a :: as, rows => select (lit a)
      (interpolate as (fun bs => rows (false::bs)))
      (interpolate as (fun bs => rows (true::bs)))

theorem interpolate_correct (as : List α) (rows : List Bool → List α) (v : α → Bool) :
    eval (interpolate as rows) v = Junction.parity ((rows (as.map v)).map v) := by
  induction as generalizing rows with
  | nil => simp [interpolate, Junction.eval_sum, eval_lit, Function.comp_def]
  | cons a as ih => simp [interpolate, eval_select, eval_lit, ih]; cases v a <;> simp

theorem interpolate_degree (as : List α) (rows : List Bool → List α) :
    degreeLE (interpolate as rows) (as.length + 1) := by
  induction as generalizing rows with
  | nil =>
    apply degree_sum
    intro p hp
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
    exact degree_lit a
  | cons a as ih =>
    simpa [interpolate, Nat.add_comm] using degree_select (degree_lit a)
      (ih (fun bs => rows (false::bs))) (ih (fun bs => rows (true::bs)))

def Route.compile (r : Route α) (rail : Bool) := interpolate r.controls (r.records rail)

theorem Route.correct (r : Route α) (rail : Bool) (v : α → Bool) :
    eval (r.compile rail) v = Junction.parity ((r.records rail (r.controls.map v)).map v) :=
  interpolate_correct ..

theorem Route.degree (r : Route α) (rail : Bool) : degreeLE (r.compile rail) 4 := by
  apply degree_mono (interpolate_degree _ _)
  simp only [controls, List.length_map]; have := r.small; omega

end DepthReduction.ProbeProgram

module

public import DepthReduction.Uniform.TerminalSeedSerializeSource

/-! # Addressed source seed candidates

Only the fixed set of coordinate-axis and term-slot templates is
dispatched from a numerical index. The circuit-dependent part of each
template rereads the original source tape. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalSeedSerialize

open Seed Circuit CircuitCode

/-- Dispatch a numerical input to a fixed list of bounded term queries. -/
@[no_expose] def termDispatch (idx : Query) : List TermQuery → TermQuery
  | [] => .empty
  | q :: qs => TermQuery.select (eqQuery idx (smallQuery 0)) q
      (termDispatch (.arithAt .sub idx (smallQuery 1)) qs)

theorem termDispatch_matches {α : Type} (t : Input) (pos : ℕ) (name : α → ℕ)
    (idx : Query) (i : ℕ) (hi : idx.eval t pos = i) (qs : List TermQuery)
    (row : Option (List α))
    (agreement : ∀ q, qs[i]? = some q → q.Matches t pos name row)
    (absent : qs[i]? = none → row = none) :
    (termDispatch idx qs).Matches t pos name row := by
  induction qs generalizing idx i row with
  | nil =>
    have emp : row = none := absent rfl
    rw [emp]
    exact TermQuery.empty_matches t pos name
  | cons q qs ih =>
    cases i with
    | zero =>
      have qok := agreement q rfl
      have flag : (eqQuery idx (smallQuery 0)).eval t pos = true.toNat := by simp [hi]
      have disjoint : (TermQuery.select (eqQuery idx (smallQuery 0)) q
          (termDispatch (.arithAt .sub idx (smallQuery 1)) qs)).arity.eval t pos =
            q.arity.eval t pos := by
        unfold TermQuery.select
        rw [chooseQuery_eval _ _ _ _ _ (by simp [flag]), flag]
        rfl
      have fields (k : Fin 4) : ((TermQuery.select (eqQuery idx (smallQuery 0)) q
          (termDispatch (.arithAt .sub idx (smallQuery 1)) qs)).literal k).eval t pos =
            (q.literal k).eval t pos := by
        unfold TermQuery.select
        rw [chooseQuery_eval _ _ _ _ _ (by simp [flag]), flag]
        rfl
      unfold termDispatch
      cases row <;> simpa only [TermQuery.Matches, disjoint, fields] using qok
    | succ i =>
      let j := Query.arithAt .sub idx (smallQuery 1)
      have step : j.eval t pos = i := by simp [j, hi, Query.eval, Arith.eval]
      have exactTail := ih j i step row (fun x hx => agreement x hx) (fun hx => absent hx)
      have flag : (eqQuery idx (smallQuery 0)).eval t pos = false.toNat := by simp [hi]
      have disjoint : (TermQuery.select (eqQuery idx (smallQuery 0)) q
          (termDispatch j qs)).arity.eval t pos = (termDispatch j qs).arity.eval t pos := by
        unfold TermQuery.select
        rw [chooseQuery_eval _ _ _ _ _ (by simp [flag]), flag]
        rfl
      have fields (k : Fin 4) : ((TermQuery.select (eqQuery idx (smallQuery 0)) q
          (termDispatch j qs)).literal k).eval t pos = ((termDispatch j qs).literal k).eval t pos := by
        unfold TermQuery.select
        rw [chooseQuery_eval _ _ _ _ _ (by simp [flag]), flag]
        rfl
      change (TermQuery.select (eqQuery idx (smallQuery 0)) q (termDispatch j qs)).Matches t pos name row
      cases row <;> simpa only [TermQuery.Matches, disjoint, fields] using exactTail

def axisFromTemplate (r : Fin 234) : Axis := if r.val < 117 then .X else .Z

def leftFromTemplate (r : Fin 234) : Fin 13 := ⟨(r.val%117)/9, by omega⟩

def rightFromTemplate (r : Fin 234) : Fin 9 := ⟨r.val%9, by omega⟩

@[no_expose] def ordinaryTemplates (clock wire : Query) : List TermQuery :=
  List.ofFn (fun r : Fin 234 => sourceTermQuery clock wire (axisFromTemplate r)
    (leftFromTemplate r) (rightFromTemplate r))

@[no_expose] def addressedTermQuery (clock wire template : Query) : TermQuery :=
  termDispatch template (ordinaryTemplates clock wire)

open SerializedSeedNames in
/-- A dynamic template address selects the complete actual source
candidate, including live state from the input's own T bits. -/
theorem addressedTermQuery_matches {n : ℕ} (p : Program (Fin n)) (j : ℕ) (q : Fin n)
    (clock wire template : Query) (pos : ℕ) (r : Fin 234)
    (cx : clock.eval (Input.ofList (encode p).bits) pos = j)
    (wx : wire.eval (Input.ofList (encode p).bits) pos = q.val)
    (rx : template.eval (Input.ofList (encode p).bits) pos = r.val)
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    (addressedTermQuery clock wire template).Matches (Input.ofList (encode p).bits) pos wireName
      (termSlot (ordinaryBlock p j) j (q,axisFromTemplate r) (ordinaryPrevious p j) (r.val%117)) := by
  let t := Input.ofList (encode p).bits
  have lookup : (ordinaryTemplates clock wire)[r.val]? =
      some (sourceTermQuery clock wire (axisFromTemplate r) (leftFromTemplate r) (rightFromTemplate r)) := by
    unfold ordinaryTemplates
    rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact r.isLt), List.getElem_ofFn]
  apply termDispatch_matches t pos wireName template r.val rx
  · intro row hr
    rw [lookup, Option.some.injEq] at hr
    subst row
    have numeric : (leftFromTemplate r).val * 9 + (rightFromTemplate r).val = r.val%117 := by
      obtain ⟨y, hy⟩ := r
      simp [leftFromTemplate, rightFromTemplate]
      have e : y%117%9 = y%9 := Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 117)
      omega
    rw [← numeric]
    exact sourceTermQuery_matches p j q (axisFromTemplate r) clock wire pos cx wx ordinary
      (leftFromTemplate r) (rightFromTemplate r)
  · rw [lookup]
    simp

end DepthReduction.Uniform.TerminalSeedSerialize

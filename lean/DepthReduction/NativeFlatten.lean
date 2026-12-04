module

public import DepthReduction.CoherentWrite
public import DepthReduction.Flatten

/-! # Native synthesis of the triangular coordinate change in a block

Each tapped station supplies its list of quadratic matching-difference edges.
The rows combine exactly those lists selected by the early incidence table.
-/

@[expose] public section

namespace DepthReduction.Flatten.Block
open Bank Circuit

variable {E L V S : Type*} [Fintype E] [Fintype L] [Fintype S] [DecidableEq E] [DecidableEq L]
variable (b : Block E L V S) (edges : S → List (L × L))

def bit (x : Bool) : Bit := if x then 1 else 0

private theorem bit_xor (x y : Bool) : bit (xor x y) = bit x + bit y := by decide +revert
private theorem bit_and (x y : Bool) : bit (x && y) = bit x * bit y := by decide +revert

def coordinates (x : L ⊕ E → Bool) : Word E × Word L :=
  (fun e => bit (x (.inr e)),fun l => bit (x (.inl l)))

def edgeSum (es : List (L × L)) (z : Word L) := (es.map fun ab => z ab.1 * z ab.2).sum

def edgeBank (es : List (L × L)) : Poly L := es.map fun ab => [ab.1,ab.2]

omit [Fintype L] [DecidableEq L] in
private theorem edgeBit (es : List (L × L)) (x : L → Bool) :
    bit (eval (edgeBank es) x) = edgeSum es (bit ∘ x) := by
  induction es with
  | nil => rfl
  | cons ab es ih =>
    change bit (xor ([ab.1,ab.2].all x) (eval (edgeBank es) x)) = bit (x ab.1)*bit (x ab.2) + edgeSum es (bit ∘ x)
    simp [bit_xor,bit_and,ih]

omit [Fintype L] [DecidableEq L] in
private theorem add_rows (xs : List (Poly L)) (x : L → Bool) :
    bit (eval (sum xs) x) = (xs.map (fun p => bit (eval p x))).sum := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    change bit (eval (p ++ sum xs) x) = bit (eval p x) + (xs.map (fun p => bit (eval p x))).sum
    rw [eval_add,bit_xor,ih]

noncomputable def shearRows (e : E) : Poly L :=
  sum ((Finset.univ : Finset S).toList.map fun s =>
    if b.earlyIncidence s e = 1 then edgeBank (edges s) else [])

omit [Fintype E] [Fintype L] [DecidableEq E] [DecidableEq L] in
theorem rows_quadratic (e : E) : degreeLE (shearRows b edges e) 2 := by
  apply degree_sum; intro p hp
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hp
  split
  · intro t ht
    obtain ⟨ab,_,rfl⟩ := List.mem_map.mp ht
    exact le_rfl
  · simp [degreeLE]

omit [Fintype E] [Fintype L] [DecidableEq E] [DecidableEq L] in
theorem rows_value
    (graph : ∀ s z, b.lateDifference s z = edgeSum (edges s) z)
    (e : E) (x : L → Bool) : bit (eval (shearRows b edges e) x) = b.phi (bit ∘ x) e := by
  rw [shearRows,add_rows,List.map_map]
  unfold phi
  rw [← Finset.sum_map_toList]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  change bit (eval (if b.earlyIncidence s e = 1 then _ else []) x) = _ * _
  by_cases h : b.earlyIncidence s e = 1
  · simp [h,edgeBit,graph]
  · have bin (a : Bit) : a ≠ 1 → a = 0 := by decide +revert
    simp [bin _ h,eval,bit]

/-- The declared coordinate permutation of the flattened measurement
kernel is realized on the complete register, including entangled inputs. -/
theorem native_transform
    (graph : ∀ s z, b.lateDifference s z = edgeSum (edges s) z)
    (ψ : Word E × Word L → ℂ) :
    run (CoherentWrite.compile (shearRows b edges)) (cleanInput (ψ ∘ coordinates)) =
      cleanInput (fun x => ψ (b.transform (coordinates x))) := by
  rw [CoherentWrite.write_exact]
  apply congrArg cleanInput
  funext x
  apply congrArg ψ
  refine Prod.ext (funext fun e => ?_) rfl
  change bit (xor (x (.inr e)) (if e ∈ CoherentWrite.controls then _ else false)) = _ + _
  simp only [CoherentWrite.controls,Finset.mem_toList,Finset.mem_univ,ite_true,CoherentWrite.values,bit_xor]
  rw [rows_value b edges graph]
  rfl

/-- Number of private wires is charged to the actual listed edge occurrences. -/
theorem native_transform_resources :
    let ps := shearRows b edges
    depth (CoherentWrite.compile ps) ≤ 236 ∧
      Fintype.card (NativeBank.Work (CoherentWrite.polynomial ps CoherentWrite.controls)) ≤
        (CoherentWrite.controls.map (fun e => (ps e).length)).sum * 7 :=
  CoherentWrite.resources (shearRows b edges) 2 (rows_quadratic b edges)

end DepthReduction.Flatten.Block

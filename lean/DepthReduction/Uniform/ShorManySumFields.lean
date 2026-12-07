module

public import DepthReduction.Uniform.ShorManySumCode
public import DepthReduction.Uniform.ShorCleanAdderEmit

/-! # Fixed rectangles for the numbered many-word sum rows -/

@[expose] public section

namespace DepthReduction.Uniform.ShorManySum

open Circuit CircuitCode
open ShorCleanAdder (Atom template clocksPerSite clocksPerSite_pos template_depth template_slots template_payload_addressed)

def fieldBlock (n : ℕ) := n*441

def phaseSize (copy : Bool) (n : ℕ) := n*(clocksPerSite copy*7)

def phaseAt (copy reverse : Bool) (n i : ℕ) : ℕ :=
  let j := i/7/clocksPerSite copy
  if reverse then n-1-j else j

def phaseField (copy : Bool) (i : ℕ) : Option Atom :=
  ((template copy)[i/7%clocksPerSite copy]?.getD [])[i%7]?

def phaseItem (copy reverse : Bool) (r n j i : ℕ) : Option ℕ :=
  (phaseField copy i).map (fun x => x.addressed (siteAddress r n j) n (phaseAt copy reverse n i))

def stageField (r n j k : ℕ) : Option ℕ :=
  if k < phaseSize false n then phaseItem false false r n j k
  else if k < phaseSize false n + phaseSize true n then
    phaseItem true false r n j (k-phaseSize false n)
  else phaseItem false true r n j (k-(phaseSize false n+phaseSize true n))

/-- The up and down circuits use the same local gate schedule.
Only their input row order differs. -/
def siteAt (reverse : Bool) (r n i : ℕ) :=
  if reverse then r-1-i/fieldBlock n else i/fieldBlock n

def armField (reverse : Bool) (r n i : ℕ) : Option ℕ :=
  stageField r n (siteAt reverse r n i) (i%fieldBlock n)

def gatherField (r n i : ℕ) : ℕ :=
  if i = 0 then n
  else
    let j := (i-1)/4
    match (i-1)%4 with
    | 0 => 4
    | 1 => prefixOffset r n+r*n+j
    | 2 => 1
    | _ => r*n+j

theorem rectangle {α : Type*} (m n : ℕ) (f : ℕ → List α) :
    (List.range (m*n)).flatMap f =
      (List.range m).flatMap (fun i => (List.range n).flatMap (fun j => f (i*n+j))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,List.range_add,List.flatMap_append,List.flatMap_map,ih,
      List.range_succ,List.flatMap_append]
    simp

private theorem paddedRow (xs : List Atom) (le : xs.length ≤ 7) (f : Atom → List Bool) :
    (List.range 7).flatMap (fun i => (xs[i]?.map f).getD []) = xs.flatMap f := by
  have total : List.range 7 = List.range (xs.length+(7-xs.length)) := by rw [Nat.add_sub_of_le le]
  rw [total,List.range_add,List.flatMap_append,List.flatMap_map]
  have empty : (List.range (7-xs.length)).flatMap
      (fun i => (xs[xs.length+i]?.map f).getD []) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro i _
    rw [List.getElem?_eq_none (by omega)]
    rfl
  rw [empty,List.append_nil]
  have same : (List.range xs.length).map (fun i => xs[i]?.getD (Atom.tag 0)) = xs := by
    apply List.ext_getElem (by simp)
    intro i hi hx
    simp [List.getElem?_eq_getElem hx]
  conv_rhs => rw [← same,List.flatMap_map]
  apply List.flatMap_congr
  intro i hi
  rw [List.getElem?_eq_getElem (List.mem_range.mp hi)]
  rfl

private theorem phase_bits (copy reverse : Bool) (r n j : ℕ) :
    (List.range (phaseSize copy n)).flatMap (fun i => ((phaseItem copy reverse r n j i).map putNat).getD []) =
      (List.range n).flatMap (fun a =>
        let a' := if reverse then n-1-a else a
        ((if copy then ShorCleanAdder.copyClocks n a' else ShorCleanAdder.carryClocks n a').map
          (List.map (GateCode.mapWires (siteAddress r n j)))).flatMap (putList putGate)) := by
  unfold phaseSize
  rw [rectangle n (clocksPerSite copy*7)]
  apply List.flatMap_congr
  intro a _
  let C := clocksPerSite copy
  let k := if reverse then n-1-a else a
  rw [rectangle C 7,← template_payload_addressed copy (siteAddress r n j) n k]
  have same : (List.range C).map (fun i => (template copy)[i]?.getD []) = template copy := by
    apply List.ext_getElem (by simp [C,template_depth])
    intro i hi hx
    simp [List.getElem?_eq_getElem hx]
  conv_rhs => rw [← same,List.flatMap_map]
  apply List.flatMap_congr
  intro i hi
  have ilt : i < C := List.mem_range.mp hi
  rw [← paddedRow _ (template_slots i) (fun x => putNat (x.addressed (siteAddress r n j) n k))]
  apply List.flatMap_congr
  intro q hq
  have qlt : q < 7 := List.mem_range.mp hq
  let p := a*(C*7)+(i*7+q)
  have pd : p/7 = a*C+i := by
    rw [show p = 7*(a*C+i)+q from by dsimp [p]; ring,Nat.mul_add_div (by decide),
      Nat.div_eq_of_lt qlt,Nat.add_zero]
  have pm : p%7 = q := by
    rw [show p = 7*(a*C+i)+q from by dsimp [p]; ring,Nat.mul_add_mod,Nat.mod_eq_of_lt qlt]
  have dm : (a*C+i)%C = i := by
    rw [Nat.mul_comm a C,Nat.mul_add_mod,Nat.mod_eq_of_lt ilt]
  have dd : (a*C+i)/C = a := by
    rw [Nat.mul_comm a C,Nat.mul_add_div (clocksPerSite_pos copy),Nat.div_eq_of_lt ilt,Nat.add_zero]
  change ((phaseItem copy reverse r n j p).map putNat).getD [] = _
  simp [phaseItem,phaseField,phaseAt,pd,pm,show clocksPerSite copy = C from rfl,dm,dd,k,Option.map_map,Function.comp_def]

theorem range_reverse_as_map (n : ℕ) :
    (List.range n).reverse = (List.range n).map (fun k => n-1-k) := by
  apply List.ext_getElem (by simp)
  intro k a b
  simp [List.getElem_reverse]

private theorem stage_bits (r n j : ℕ) :
    (List.range (fieldBlock n)).flatMap (fun i => ((stageField r n j i).map putNat).getD []) =
      (siteClocks r n j).flatMap (putList putGate) := by
  have size : fieldBlock n = (phaseSize false n + phaseSize true n) + phaseSize false n := by
    simp [fieldBlock,phaseSize,clocksPerSite]
    omega
  rw [size,List.range_add,List.flatMap_append,List.flatMap_map,
    List.range_add,List.flatMap_append,List.flatMap_map]
  have first : (List.range (phaseSize false n)).flatMap (fun i => ((stageField r n j i).map putNat).getD []) =
      (List.range (phaseSize false n)).flatMap (fun i => ((phaseItem false false r n j i).map putNat).getD []) := by
    apply List.flatMap_congr
    intro i hi
    simp [stageField,List.mem_range.mp hi]
  have second : (List.range (phaseSize true n)).flatMap (fun i => ((stageField r n j (phaseSize false n+i)).map putNat).getD []) =
      (List.range (phaseSize true n)).flatMap (fun i => ((phaseItem true false r n j i).map putNat).getD []) := by
    apply List.flatMap_congr
    intro i hi
    simp [stageField,List.mem_range.mp hi]
  have third : (List.range (phaseSize false n)).flatMap
      (fun i => ((stageField r n j (phaseSize false n+phaseSize true n+i)).map putNat).getD []) =
      (List.range (phaseSize false n)).flatMap (fun i => ((phaseItem false true r n j i).map putNat).getD []) := by
    apply List.flatMap_congr
    intro i hi
    have low : ¬ phaseSize false n + phaseSize true n + i < phaseSize false n := by omega
    simp [stageField,low]
  rw [first,second,third,phase_bits,phase_bits,phase_bits,siteClocks]
  simp only [ShorCleanAdder.code,List.map_append,List.flatMap_append,List.map_flatMap,List.flatMap_assoc,
    range_reverse_as_map,List.flatMap_map,Bool.false_eq_true,ite_true,ite_false,List.append_assoc]

theorem arm_bits (reverse : Bool) (r n : ℕ) :
    (List.range (r*fieldBlock n)).flatMap (fun i => ((armField reverse r n i).map putNat).getD []) =
      ((if reverse then (List.range r).reverse else List.range r).flatMap (siteClocks r n)).flatMap (putList putGate) := by
  by_cases zero : n=0
  · subst n
    cases reverse <;> simp [fieldBlock,siteClocks,ShorCleanAdder.code,range_reverse_as_map]
  · have step : 0 < fieldBlock n := by simp [fieldBlock,Nat.pos_of_ne_zero zero]
    rw [rectangle r (fieldBlock n),List.flatMap_assoc]
    have route : (if reverse then (List.range r).reverse else List.range r) =
        (List.range r).map (fun j => if reverse then r-1-j else j) := by
      cases reverse <;> simp [range_reverse_as_map]
    rw [route,List.flatMap_map]
    apply List.flatMap_congr
    intro j h
    let k := if reverse then r-1-j else j
    rw [← stage_bits r n k]
    apply List.flatMap_congr
    intro f hf
    have fit : f < fieldBlock n := List.mem_range.mp hf
    simp only [armField,siteAt,show (j*fieldBlock n+f)/fieldBlock n = j by
      rw [Nat.mul_comm j _,Nat.mul_add_div step,Nat.div_eq_of_lt fit,Nat.add_zero],
      show (j*fieldBlock n+f)%fieldBlock n = f by rw [Nat.mul_comm j _,Nat.mul_add_mod,Nat.mod_eq_of_lt fit],k]

theorem gather_bits (r n : ℕ) :
    (List.range (1+n*4)).flatMap (fun i => putNat (gatherField r n i)) =
      (gatherClocks r n).flatMap (putList putGate) := by
  rw [List.range_add,List.flatMap_append,List.flatMap_map]
  simp only [show List.range 1 = [0] from rfl, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    show gatherField r n 0 = n from rfl]
  rw [rectangle n 4]
  simp only [gatherClocks,List.flatMap_cons,List.flatMap_nil,List.append_nil,putList,List.length_map,List.length_range]
  congr 1
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro j hj
  have digit (h : ℕ) (small : h < 4) :
      gatherField r n (1+(j*4+h)) =
        match h with
        | 0 => 4
        | 1 => prefixOffset r n+r*n+j
        | 2 => 1
        | _ => r*n+j := by
    have ix : (1+(j*4+h)-1) = j*4+h := by omega
    have pd : (j*4+h)/4 = j := by omega
    have pm : (j*4+h)%4 = h := by omega
    interval_cases h <;> simp [gatherField,ix,pd,pm]
  have zero : gatherField r n (1+j*4) = 4 := by simpa using digit 0 (by decide)
  simp [show List.range 4 = [0,1,2,3] from rfl,zero,digit 1 (by decide),digit 2 (by decide),digit 3 (by decide),putGate,putList,List.append_assoc]

theorem phaseSize_total (n : ℕ) :
    phaseSize false n + phaseSize true n + phaseSize false n = fieldBlock n := by
  simp [phaseSize,clocksPerSite,fieldBlock]
  omega

end DepthReduction.Uniform.ShorManySum

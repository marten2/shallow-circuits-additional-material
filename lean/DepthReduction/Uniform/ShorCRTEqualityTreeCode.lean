module

public import DepthReduction.Uniform.ShorCRTEqualityLeavesEmit
public import DepthReduction.Uniform.ShorIntervalTreeCode

/-! # Exact numbered up and down clocks of the parallel equality trees -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTEqualityTreeCode

open Circuit CircuitCode ShorCountingReadout ShorIntervalTreeClock
open ShorCRTEqualityLeavesEmit (prefixWidth)

set_option backward.isDefEq.respectTransparency false

abbrev width (n h : ℕ) := prefixWidth n+2^n*nodes h

def ports (n h : ℕ) : (Σ _ : Fin (2^n), (shapedTree n h).Wires) ↪ Fin (width n h) where
  toFun j := finSumFinEquiv (.inr (finProdFinEquiv (j.1,numbered (paddedLabel n) h 0 j.2)))
  inj' := by
    rintro ⟨r,a⟩ ⟨s,b⟩ eq
    have same := Sum.inr.inj (finSumFinEquiv.injective eq)
    obtain ⟨rfl,z⟩ := Prod.mk.inj (finProdFinEquiv.injective same)
    have same : a = b := (numbered (paddedLabel n) h 0).injective z
    cases same
    rfl

theorem ports_value (n h : ℕ) (r : Fin (2^n)) (a : (shapedTree n h).Wires) :
    (ports n h ⟨r,a⟩).val = prefixWidth n+
      ((numbered (paddedLabel n) h 0 a).val+nodes h*r.val) := rfl

noncomputable def program (up : Bool) (n h : ℕ) : Program (Fin (width n h)) :=
  FamilyPreparation.program (fun _ => (shapedTree n h).Wires) (ports n h)
    (List.finRange (2^n)) (List.nodup_finRange _) (fun _ => pass up (shapedTree n h))

theorem program_depth (up : Bool) (n h : ℕ) : depth (program up n h) = toffoliDepth*h := by
  have drow : depth (pass up (shapedTree n h)) = toffoliDepth*h := by
    cases up <;> simp [pass,shapedTree,AndTree.depth_down,AndTree.depth_up,full_height]
  have bound : depth (program up n h) ≤ toffoliDepth*h :=
    FamilyPreparation.program_depth _ _ _ _ _ _ (fun _ _ => drow.le)
  apply Nat.le_antisymm bound
  unfold program FamilyPreparation.program
  change _ ≤ ((parallel (FamilyPreparation.runTogether _ _ _) []).map (Layer.rename _)).length
  rw [List.length_map]
  change _ ≤ depth (parallel _ _)
  rw [parallel_depth]
  apply le_trans _ (le_max_left _ _)
  have nonempty : (List.finRange (2^n)).length > 0 := by simp
  generalize List.finRange (2^n) = rs at *
  cases rs with
  | nil => simp at nonempty
  | cons r rs =>
    change _ ≤ depth (parallel (pass up (shapedTree n h)) _)
    rw [parallel_depth,drow]
    exact le_max_left _ _

def clockPort (n d p : ℕ) (r : Fin (2^n)) (j : ℕ) (k : Fin 3) : Fin (width n (d+1+p)) :=
  ports n (d+1+p) ⟨r,ShorIntervalTreeClock.ports (paddedLabel n) d p 0 j k⟩

def clockAddress (n d p r j : ℕ) (k : Fin 3) : ℕ :=
  prefixWidth n + nodes (d+1+p)*r + subtreeOffset d p j + localPort d k

theorem clockPort_value (n d p : ℕ) (r : Fin (2^n)) (j : ℕ) (k : Fin 3) :
    (clockPort n d p r j k).val = clockAddress n d p r.val j k := by
  rw [clockPort,ports_value,ports_numbered,clockAddress]
  omega

private theorem clockPort_injective (n d p : ℕ) (r : Fin (2^n)) (j : ℕ) :
    Function.Injective (clockPort n d p r j) := by
  intro u v eq
  have q := congrArg Fin.val eq
  rw [clockPort_value,clockPort_value,clockAddress,clockAddress] at q
  exact localPort_injective _ (Nat.add_left_cancel q)

private theorem clockPort_order (n d p : ℕ) (r : Fin (2^n)) (j : ℕ) :
    clockPort n d p r j 0 < clockPort n d p r j 2 := by
  change (clockPort n d p r j 0).val < (clockPort n d p r j 2).val
  rw [clockPort_value,clockPort_value,clockAddress,clockAddress]
  change _ + (nodes d-1) < _ + (nodes d+nodes d)
  have pos : 0 < nodes d := by cases d <;> simp [nodes]
  omega

private def clockSite (n d p : ℕ) (r : Fin (2^n)) (j : ℕ) : Program (Fin (width n (d+1+p))) :=
  (site (paddedLabel n) d p 0 j).map (Layer.rename (portEmbedding (ports n (d+1+p)) r))

private theorem clockSite_eq (n d p : ℕ) (r : Fin (2^n)) (j : ℕ) :
    clockSite n d p r j =
      toffoliLayers (clockPort n d p r j 0) (clockPort n d p r j 1) (clockPort n d p r j 2)
        ((clockPort_injective n d p r j).ne (by decide)) ((clockPort_injective n d p r j).ne (by decide))
        ((clockPort_injective n d p r j).ne (by decide)) := by
  rw [clockSite,site,toffoli_rename]
  rfl

private theorem program_clock (up : Bool) (n d p k : ℕ) (fit : k < toffoliDepth) :
    gates (program up n (d+1+p)) (clockNumber up d p k) =
      (List.finRange (2^n)).flatMap (fun r => (List.range (2^p)).flatMap (fun j => gates (clockSite n d p r j) k)) := by
  rw [program,family_gates]
  apply List.flatMap_congr
  intro r _
  have row : gates (pass up (shapedTree n (d+1+p))) (clockNumber up d p k) =
      levelGates (paddedLabel n) d p 0 k := by
    cases up
    · exact down_clock _ _ _ _ _ fit
    · exact up_clock _ _ _ _ _ fit
  rw [row]
  unfold levelGates
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro j _
  exact (rename_gates _ _ _).symm

def rowCode (n d p r k : ℕ) : List GateCode :=
  (List.range (2^p)).flatMap (fun j =>
    (toffoliCode (clockAddress n d p r j 0) (clockAddress n d p r j 1)
      (clockAddress n d p r j 2))[k]?.getD [])

def clockCode (n d p k : ℕ) : List GateCode :=
  (List.finRange (2^n)).flatMap (fun r => rowCode n d p r.val k)

theorem rowCode_length (n d p r k : ℕ) :
    (rowCode n d p r k).length = 2^p*siteClockGateCount k := by
  simp [rowCode,List.length_flatMap,toffoliCode_clock_length,List.map_const']

theorem clockCode_eq (up : Bool) (n d p k : ℕ) (fit : k<toffoliDepth) :
    (gates (program up n (d+1+p)) (clockNumber up d p k)).map GateCode.encode = clockCode n d p k := by
  rw [program_clock _ _ _ _ _ fit]
  unfold clockCode rowCode
  simp only [List.map_flatMap]
  apply List.flatMap_congr
  intro r _
  apply List.flatMap_congr
  intro j _
  rw [clockSite_eq,toffoli_code_clock _ _ _ _ _ _ (clockPort_order n d p r j) fit]
  simp only [clockPort_value]

private theorem specialized (up : Bool) (n h d p k : ℕ) (shape : d+1+p=h) (fit : k<toffoliDepth) :
    (gates (program up n h) (clockNumber up d p k)).map GateCode.encode = clockCode n d p k := by
  subst h
  exact clockCode_eq up n d p k fit

def code (up : Bool) (n h : ℕ) : CircuitCode :=
  ⟨width n h,(List.range (toffoliDepth*h)).map (fun i =>
    let d := if up then i/toffoliDepth else h-1-i/toffoliDepth
    let p := if up then h-1-i/toffoliDepth else i/toffoliDepth
    clockCode n d p (i%toffoliDepth))⟩

theorem code_encode (up : Bool) (n h : ℕ) : code up n h = encode (program up n h) := by
  have dep := program_depth up n h
  unfold code encode
  congr 1
  apply List.ext_getElem (by simpa [depth] using dep.symm)
  intro i left right
  have inside : i<toffoliDepth*h := by simpa using left
  have fit : i < (program up n h).length := by simpa using right
  have step : i/toffoliDepth<h := (Nat.div_lt_iff_lt_mul (by decide : 0<toffoliDepth)).mpr
    (by simpa [Nat.mul_comm] using inside)
  have rem : i%toffoliDepth<toffoliDepth := Nat.mod_lt _ (by decide)
  let d := if up then i/toffoliDepth else h-1-i/toffoliDepth
  let p := if up then h-1-i/toffoliDepth else i/toffoliDepth
  have shape : d+1+p=h := by cases up <;> dsimp [d,p] <;> omega
  have time : clockNumber up d p (i%toffoliDepth) = i := by cases up <;> exact Nat.div_add_mod _ _
  have act := specialized up n h d p (i%toffoliDepth) shape rem
  rw [time] at act
  simp only [List.getElem_map,List.getElem_range]
  refine act.symm.trans ?_
  simp [gates,List.getElem?_eq_getElem fit]

theorem code_decode (up : Bool) (n h : ℕ) : (code up n h).decode = some (program up n h) := by
  change (code up n h).clocks.mapM (decodeClock (width n h)) = _
  rw [code_encode]
  exact decode_encode _

end DepthReduction.Uniform.ShorCRTEqualityTreeCode

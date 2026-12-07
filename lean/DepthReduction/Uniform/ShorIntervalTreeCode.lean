module

public import DepthReduction.Uniform.ShorIntervalTreeFrame

/-! # Exact numeric gate stream of the interval tree arms -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalTreeClock

open Circuit CircuitCode ShorIntervalSource ShorCountingReadout

/-- The exact 10-clock native Toffoli template, with two ascending
fanout targets. -/
def toffoliCode (a b t : ℕ) : List (List GateCode) :=
  [[.H t,.cnot a b],
    [.S a,.cnot t b],
    [.fanout b [a,t]],
    [.T a,.T b,.T t],
    [.S b,.cnot t a],
    [.T a,.cnot b t],
    [.S t,.cnot a b],
    [.S b,.cnot t a],
    [.T a,.T b,.T t],
    [.H t]]

private theorem targets_pair {w : ℕ} (a t : Fin w) (lt : a < t) :
    (List.finRange w).filter (fun i => decide (i = a) || decide (i = t)) = [a,t] := by
  let qs := (List.finRange w).filter (fun i => decide (i = a) || decide (i = t))
  have nd : qs.Nodup := (List.nodup_finRange w).filter _
  have nd' : [a,t].Nodup := by simp [lt.ne]
  have pair : qs.Pairwise (· ≤ ·) := (List.pairwise_lt_finRange w).filter _ |>.imp Fin.le_of_lt
  have pair' : [a,t].Pairwise (· ≤ ·) := by simp [lt.le]
  have seteq : qs.toFinset = [a,t].toFinset := by
    ext j
    simp [qs]
  exact List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ x y => le_antisymm x y)
    pair pair' (List.perm_of_nodup_nodup_toFinset_eq nd nd' seteq)

theorem toffoli_code_clock {w k : ℕ} (a b t : Fin w)
    (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t) (lt : a < t) (fit : k < toffoliDepth) :
    (gates (toffoliLayers a b t ab at' bt) k).map GateCode.encode =
      (toffoliCode a.val b.val t.val)[k]?.getD [] := by
  unfold toffoliDepth at fit
  interval_cases k <;>
    simp [gates,toffoliLayers,cczLayers,cczClocks,GateCode.encode,toffoliCode,targets_pair a t lt]

/-- One physical clock, written in row-major order with no wire identifiers
supplied as input. -/
def frameClockCode (w d p k : ℕ) : List GateCode :=
  (List.finRange (clauseRows w)).flatMap (fun r =>
    (List.range (2^p)).flatMap (fun j =>
    (toffoliCode (portAddress w d p r.val j 0) (portAddress w d p r.val j 1)
      (portAddress w d p r.val j 2))[k]?.getD []))

/-- Gates contributed by one Toffoli site in a selected native clock. -/
def siteClockGateCount (k : ℕ) : ℕ := ((toffoliCode 0 0 0)[k]?.getD []).length

theorem toffoliCode_clock_length (a b c k : ℕ) :
    ((toffoliCode a b c)[k]?.getD []).length = siteClockGateCount k := by
  by_cases h : k < 10
  · interval_cases k <;> rfl
  · have u : (toffoliCode a b c)[k]? = none :=
      List.getElem?_eq_none (by simpa [toffoliCode] using Nat.le_of_not_gt h)
    have v : (toffoliCode 0 0 0)[k]? = none :=
      List.getElem?_eq_none (by simpa [toffoliCode] using Nat.le_of_not_gt h)
    simp [siteClockGateCount,u,v]

theorem frameClockCode_gates (w d p k : ℕ) :
    (frameClockCode w d p k).length = clauseRows w * (2^p * siteClockGateCount k) := by
  simp [frameClockCode,List.length_flatMap,toffoliCode_clock_length,List.map_const']

theorem frameClockCode_eq (up : Bool) (w d p k : ℕ)
    (fit : nodes (d+1+p) = rowNodes w) (sameClock : k < toffoliDepth) :
    (gates (frameTreeProgram up w (d+1+p) fit) (clockNumber up d p k)).map GateCode.encode =
      frameClockCode w d p k := by
  rw [frameTree_clock _ _ _ _ _ fit sameClock]
  unfold frameClockCode
  simp only [List.map_flatMap]
  apply List.flatMap_congr
  intro r _
  apply List.flatMap_congr
  intro j _
  rw [frameSite_eq]
  rw [toffoli_code_clock _ _ _ _ _ _ (framePort_order w d p fit r j) sameClock]
  simp only [framePort_address]

/-- Enumerate actual clock rows, in forward level order for the up arm
and reverse level order for the down arm. -/
def frameTreeCode (up : Bool) (w h : ℕ) : CircuitCode :=
  ⟨frameWidth w,(List.range (toffoliDepth*h)).map (fun i =>
    let d := if up then i/toffoliDepth else h-1-i/toffoliDepth
    let p := if up then h-1-i/toffoliDepth else i/toffoliDepth
    frameClockCode w d p (i%toffoliDepth))⟩

theorem frameTreeCode_encode (up : Bool) (w h : ℕ) (fit : nodes h = rowNodes w) (pos : 0 < w) :
    frameTreeCode up w h = encode (frameTreeProgram up w h fit) := by
  have dep := frameTree_depth up w h fit pos
  unfold frameTreeCode encode
  congr 1
  apply List.ext_getElem (by simpa [depth] using dep.symm)
  intro i left right
  have inside : i < toffoliDepth*h := by simpa using left
  have iright : i < (frameTreeProgram up w h fit).length := by simpa using right
  have step : i/toffoliDepth < h := (Nat.div_lt_iff_lt_mul (by decide : 0 < toffoliDepth)).mpr
    (by simpa [Nat.mul_comm] using inside)
  have rem : i%toffoliDepth < toffoliDepth := Nat.mod_lt _ (by decide)
  let d := if up then i/toffoliDepth else h-1-i/toffoliDepth
  let p := if up then h-1-i/toffoliDepth else i/toffoliDepth
  have shape : d+1+p=h := by cases up <;> dsimp [d,p] <;> omega
  have time : clockNumber up d p (i%toffoliDepth) = i := by
    cases up <;> exact Nat.div_add_mod _ _
  have atClock : (gates (frameTreeProgram up w h fit) i).map GateCode.encode =
      frameClockCode w d p (i%toffoliDepth) := by
    have eq := frameClockCode_eq up w d p (i%toffoliDepth) (shape.symm ▸ fit) rem
    rw [time] at eq
    simpa only [shape] using eq
  simp only [List.getElem_map,List.getElem_range]
  refine atClock.symm.trans ?_
  simp [gates,List.getElem?_eq_getElem iright]

theorem frameTreeCode_decode (up : Bool) (w h : ℕ) (fit : nodes h = rowNodes w) (pos : 0 < w) :
    (frameTreeCode up w h).decode = some (frameTreeProgram up w h fit) := by
  have clocks := congrArg CircuitCode.clocks (frameTreeCode_encode up w h fit pos)
  change ((frameTreeCode up w h).clocks).mapM (decodeClock (frameWidth w)) = _
  rw [clocks]
  exact decode_encode _

end DepthReduction.Uniform.ShorIntervalTreeClock

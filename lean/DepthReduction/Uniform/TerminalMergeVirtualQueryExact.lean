module

public import DepthReduction.Uniform.TerminalMergeVirtualQuery

/-! # Exact bits and lengths of the local query interpreter -/

@[expose] public section

namespace DepthReduction.Uniform.VirtualOperand.Local

open Routine

variable {cap : ℕ}

/-- The state holds ordinary bounded numbers, with the original input available
only via emitted read requests. -/
def QueryRoutine.Realizes (r : QueryRoutine cap) (q : Query) : Prop :=
  ∀ (t : Input) (n i : Fin cap), n.val = t.length → (t.length+2)^q.workDegree < cap →
    ∃ value : Fin cap, r.Runs t (r.start (n,i)) value ∧ value.val = q.eval t i.val

private theorem smallerWork (t : Input) {a b : ℕ} (h : a ≤ b) (fits : (t.length+2)^b < cap) :
    (t.length+2)^a < cap := (Nat.pow_le_pow_right (by omega) h).trans_lt fits

private theorem wrap_val (enough : 2 ≤ cap) {x : ℕ} (fit : x < cap) :
    (wrap enough x).val = x := Nat.mod_eq_of_lt fit

private theorem queryVal_fits (q : Query) (t : Input) (i : ℕ) (fits : (t.length+2)^q.workDegree < cap) :
    q.eval t i < cap := (q.eval_lt t i).trans (smallerWork t (q.outputDegree_le_workDegree) fits)

private theorem virtualWork (t : Input) (len e a : ℕ) (small : len < (t.length+2)^e)
    (fits : (t.length+2)^((e+1)*a) < cap) : (len+2)^a < cap := by
  have higher : len+2 ≤ (t.length+2)^(e+1) := by
    have pos : 0 < (t.length+2)^e := Nat.pow_pos (by omega)
    rw [Nat.pow_succ,Nat.mul_add]
    omega
  rw [Nat.pow_mul] at fits
  exact (Nat.pow_le_pow_left higher _).trans_lt fits

private theorem pullExact (enough : 2 ≤ cap) (mode : PullMode) (a l b : Query)
    (ra rl rb : QueryRoutine cap) (aExact : ra.Realizes a) (lExact : rl.Realizes l) (bExact : rb.Realizes b)
    (t : Input) (n i : Fin cap) (length : n.val = t.length)
    (aRoom : (t.length+2)^((l.outputDegree+1)*a.workDegree) < cap)
    (lRoom : (t.length+2)^l.workDegree < cap) (bRoom : (t.length+2)^b.workDegree < cap)
    (reqRoom : mode.request t.length i.val < cap) (posRoom : mode.position t.length i.val < cap)
    (addrRoom : ∀ j < (t.length+2)^l.outputDegree, mode.address l.outputDegree t.length i.val j < cap) :
    let r := mode.request t.length i.val
    let v : Input := ⟨l.eval t r,fun j => (b.eval t (mode.address l.outputDegree t.length i.val j.val)).testBit 0⟩
    let p := pullRoutine enough mode l.outputDegree ra rl rb
    ∃ value : Fin cap, p.Runs t (p.start (n,i)) value ∧ value.val = a.eval v (mode.position t.length i.val) := by
  let r := mode.request t.length i.val
  let v : Input := ⟨l.eval t r,fun j => (b.eval t (mode.address l.outputDegree t.length i.val j.val)).testBit 0⟩
  let req := wrap enough (mode.request n.val i.val)
  let pos := wrap enough (mode.position n.val i.val)
  have exactReq : req.val = r := by rw [show req = wrap enough (mode.request n.val i.val) from rfl,length,wrap_val enough reqRoom]
  have exactPos : pos.val = mode.position t.length i.val := by
    rw [show pos = wrap enough (mode.position n.val i.val) from rfl,length,wrap_val enough posRoom]
  obtain ⟨len, lenRun, lenValue⟩ := lExact t n req length lRoom
  have exactLen : len.val = v.length := by simpa only [exactReq] using lenValue
  have width : (v.length+2)^a.workDegree < cap := virtualWork t _ _ _ (l.eval_lt t r) aRoom
  obtain ⟨out,outer,exactOut⟩ := aExact v len pos exactLen width
  refine ⟨out,pullRoutine_runs enough mode l.outputDegree ra rl rb t v (n,i) len out exactLen lenRun ?_ outer,?_⟩
  · intro j live
    let address := wrap enough (mode.address l.outputDegree n.val i.val j.val)
    have jFit : j.val < (t.length+2)^l.outputDegree := live.trans (exactLen.symm ▸ l.eval_lt t r)
    have exactAddress : address.val = mode.address l.outputDegree t.length i.val j.val := by
      rw [show address = wrap enough (mode.address l.outputDegree n.val i.val j.val) from rfl,length,wrap_val enough (addrRoom j.val jFit)]
    obtain ⟨value,run,eq⟩ := bExact t n address length bRoom
    refine ⟨value,run,?_⟩
    have inside : j.val < v.length := exactLen ▸ live
    simp only [eq,exactAddress,Input.read,dite_eq_left inside,v]
  · simpa only [exactPos] using exactOut

private theorem indexedRequest (k d n i : ℕ) : (PullMode.indexed k d).request n i < (n+2)^k := by
  unfold PullMode.request
  apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))).mpr
  rw [← Nat.pow_add]
  exact Nat.mod_lt _ (Nat.pow_pos (by omega))

/-- Every fixed query runs through the resumable instruction compiler.
`workDegree` bounds saved numeric fields at all inlined tape scopes. -/
theorem queryRoutine_exact (enough : 2 ≤ cap) (q : Query) : (queryRoutine enough q).Realizes q := by
  induction q with
  | counter m =>
    intro t n i length fits
    have width : m.capacity t.length < cap := smallerWork t (by simp [Query.workDegree]) fits
    exact counterRoutine_exact enough m t n i length width
  | pullback a l b ha hl hb =>
    intro t n i length fits
    have lRoom := smallerWork t (le_max_of_le_right (le_max_left l.workDegree b.workDegree)) fits
    have bRoom := smallerWork t (le_max_of_le_right (le_max_right l.workDegree b.workDegree)) fits
    change (t.length+2)^max ((l.outputDegree+1)*a.workDegree) (max l.workDegree b.workDegree) < cap at fits
    exact pullExact enough .ordinary a l b _ _ _ ha hl hb t n i length
      (smallerWork t (le_max_left ..) fits) lRoom bRoom (by simp [PullMode.request]; omega) i.isLt
      (fun j hj => hj.trans (smallerWork t l.outputDegree_le_workDegree lRoom))
  | pullbackAt k a l b ha hl hb =>
    intro t n i length fits
    change (t.length+2)^max ((l.outputDegree+1)*a.workDegree)
      (max (k+l.outputDegree+1) (max l.workDegree b.workDegree)) < cap at fits
    have packed := smallerWork t (le_max_of_le_right (le_max_left (k+l.outputDegree+1) _)) fits
    have bound : (t.length+2)^(k+l.outputDegree) < cap := smallerWork t (Nat.le_succ _) packed
    have sub : max l.workDegree b.workDegree ≤ max ((l.outputDegree+1)*a.workDegree)
        (max (k+l.outputDegree+1) (max l.workDegree b.workDegree)) := le_max_of_le_right (le_max_right ..)
    exact pullExact enough (.atPos k) a l b _ _ _ ha hl hb t n i length (smallerWork t (le_max_left ..) fits)
      (smallerWork t ((le_max_left ..).trans sub) fits) (smallerWork t ((le_max_right ..).trans sub) fits)
      ((Nat.mod_lt _ (Nat.pow_pos (by omega))).trans (smallerWork t (by omega : k ≤ k+l.outputDegree) bound))
      (by simp [PullMode.position]; omega) (fun j hj => (Query.requestAddress_lt (degree := k) hj).trans bound)
  | pullbackIndexed k d a l b ha hl hb =>
    intro t n i length fits
    change (t.length+2)^max (d+k+1) (max ((l.outputDegree+1)*a.workDegree)
      (max (k+l.outputDegree+1) (max l.workDegree b.workDegree))) < cap at fits
    have h₀ : (t.length+2)^(d+k+1) < cap := smallerWork t (le_max_left ..) fits
    have h₁ : (t.length+2)^(k+l.outputDegree+1) < cap :=
      smallerWork t (le_max_of_le_right (le_max_of_le_right (le_max_left ..))) fits
    have bound : (t.length+2)^(k+l.outputDegree) < cap := smallerWork t (Nat.le_succ _) h₁
    have sub : max l.workDegree b.workDegree ≤ max (d+k+1) (max ((l.outputDegree+1)*a.workDegree)
        (max (k+l.outputDegree+1) (max l.workDegree b.workDegree))) :=
      le_max_of_le_right (le_max_of_le_right (le_max_right ..))
    exact pullExact enough (.indexed k d) a l b _ _ _ ha hl hb t n i length
      (smallerWork t (le_max_of_le_right (le_max_left ..)) fits)
      (smallerWork t ((le_max_left ..).trans sub) fits) (smallerWork t ((le_max_right ..).trans sub) fits)
      ((indexedRequest k d t.length i.val).trans (smallerWork t (by omega : k ≤ d+k+1) h₀))
      ((Nat.mod_lt _ (Nat.pow_pos (by omega))).trans (smallerWork t (by omega : d ≤ d+k+1) h₀))
      (fun j hj => (Query.requestAddress_lt (degree := k) hj).trans bound)
  | reindex a f ha hf =>
    intro t n i length fits
    obtain ⟨j,hj,hExact⟩ := hf t n i length (smallerWork t (le_max_right ..) fits)
    obtain ⟨v,hv,eq⟩ := ha t n j length (smallerWork t (le_max_left ..) fits)
    exact ⟨v,seq_runs enough _ _ t (withInput_runs _ queryArgsLayout t (n,i) j hj) (mapInput_runs _ _ t hv),
      by simpa only [hExact,Query.eval] using eq⟩
  | arithAt op l r hl hr =>
    intro t n i length fits
    have hsmall : max l.workDegree r.workDegree ≤ 2*(max l.workDegree r.workDegree+1) := by omega
    obtain ⟨u,hu,ue⟩ := hl t n i length (smallerWork t ((le_max_left ..).trans hsmall) fits)
    obtain ⟨v,hv,ve⟩ := hr t n i length (smallerWork t ((le_max_right ..).trans hsmall) fits)
    refine ⟨wrap enough (op.eval u.val v.val),mapOutput_runs _ _ t (endpoints_runs enough _ _ t (n,i) u v hu hv),?_⟩
    rw [ue,ve]
    exact wrap_val enough (queryVal_fits (.arithAt op l r) t i.val fits)
  | addLengths l r hl hr =>
    intro t n i length fits
    let z := zeroWord enough
    obtain ⟨u,hu,ue⟩ := hl t n z length (smallerWork t ((le_max_left ..).trans (Nat.le_succ _)) fits)
    obtain ⟨v,hv,ve⟩ := hr t n z length (smallerWork t ((le_max_right ..).trans (Nat.le_succ _)) fits)
    refine ⟨wrap enough (u.val+v.val),mapOutput_runs _ _ t
      (mapInput_runs _ _ t (endpoints_runs enough _ _ t (n,z) u v hu hv)),?_⟩
    rw [ue,ve]
    exact wrap_val enough (queryVal_fits (.addLengths l r) t i.val fits)
  | appendBits l r a b hl hr ha hb =>
    intro t n i length fits
    classical
    let z := zeroWord enough
    have inner : max l.workDegree r.workDegree ≤ max (max l.workDegree r.workDegree+1) (max a.workDegree b.workDegree) :=
      (Nat.le_succ _).trans (le_max_left ..)
    obtain ⟨u,hu,ue⟩ := hl t n z length (smallerWork t ((le_max_left ..).trans inner) fits)
    obtain ⟨v,hv,ve⟩ := hr t n z length (smallerWork t ((le_max_right ..).trans inner) fits)
    have u0 : u.val = l.eval t 0 := ue
    have v0 : v.val = r.eval t 0 := ve
    let ls := (queryRoutine enough l).mapInput fun x : QueryArgs cap => (x.1,z)
    let rs := (queryRoutine enough r).mapInput fun x : QueryArgs cap => (x.1,z)
    let h := endpoints enough ls rs
    have start := endpoints_runs enough ls rs t (n,i) u v (mapInput_runs _ _ t hu) (mapInput_runs _ _ t hv)
    let source := (u,v,(n,i))
    let side := fun x : Fin cap × Fin cap × QueryArgs cap => if x.2.2.2.val < x.1.val then
      (true,x.2.2) else (false,x.2.2.1,wrap enough (x.2.2.2.val-x.1.val))
    let inferSide := select enough (queryRoutine enough a) (queryRoutine enough b)
    let active := inferSide.mapInput side
    let empty : Routine cap (Fin cap × Fin cap × QueryArgs cap) (Fin cap) := Routine.pure (.prod .word (.prod .word queryArgsLayout)) (fun _ => z)
    let next := select enough active empty
    let branch := fun x : Fin cap × Fin cap × QueryArgs cap => (decide (x.2.2.2.val < x.1.val+x.2.1.val),x)
    by_cases inRange : i.val < u.val+v.val
    · have route {w : Fin cap} (run : active.Runs t (active.start source) w) :
          (next.mapInput branch).Runs t ((next.mapInput branch).start source) w := by
        have go := select_true_runs enough active empty t run
        have same : next.start (branch source) = Sum.inl (active.start source) := by simp [next,branch,source,select,inRange]
        exact mapInput_runs next branch t (same.symm ▸ go)
      by_cases left : i.val < u.val
      · obtain ⟨w,hw,eq⟩ := ha t n i length (smallerWork t (le_max_of_le_right (le_max_left ..)) fits)
        have hit : inferSide.start (side source) = Sum.inl ((queryRoutine enough a).start (n,i)) := by
          simp [inferSide,side,source,select,show i < u from left]
        have yes := select_true_runs enough (queryRoutine enough a) (queryRoutine enough b) t hw
        refine ⟨w,seq_runs enough h _ t start (route (mapInput_runs inferSide side t (hit.symm ▸ yes))),?_⟩
        simp only [Query.eval,← u0,← v0,ite_eq_left inRange,ite_eq_left left,eq]
      · let shifted := wrap enough (i.val-u.val)
        obtain ⟨w,hw,eq⟩ := hb t n shifted length (smallerWork t (le_max_of_le_right (le_max_right ..)) fits)
        have hit : inferSide.start (side source) = Sum.inr ((queryRoutine enough b).start (n,shifted)) := by
          simp [inferSide,side,source,select,show ¬ i < u from left,shifted]
        have no := select_false_runs enough (queryRoutine enough a) (queryRoutine enough b) t hw
        refine ⟨w,seq_runs enough h _ t start (route (mapInput_runs inferSide side t (hit.symm ▸ no))),?_⟩
        simp only [Query.eval,← u0,← v0,ite_eq_left inRange,ite_eq_right left,eq,
          show shifted.val = i.val-u.val from wrap_val enough ((Nat.sub_le ..).trans_lt i.isLt)]
    · have go := select_false_runs enough active empty t (pure_runs _ _ t source)
      have same : next.start (branch source) = Sum.inr (empty.start source) := by simp [next,branch,source,select,inRange]
      refine ⟨z,seq_runs enough h _ t start (mapInput_runs next branch t (same.symm ▸ go)),?_⟩
      simp only [Query.eval,← u0,← v0,ite_eq_right inRange,z,zeroWord,Fin.val_mk]

end DepthReduction.Uniform.VirtualOperand.Local

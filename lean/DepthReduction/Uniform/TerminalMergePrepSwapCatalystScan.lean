module

public import DepthReduction.Uniform.TerminalMergePrepSwapCatalystChart

/-! # Exact multiplicity of the source-numbered swap scan -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit Manuscript Merge Manuscript.Pair PairData TerminalMergeRecords TerminalMergeSchedule

noncomputable section

set_option backward.isDefEq.respectTransparency false

def catalystSwapRadix (bound : ℕ) : ℕ := 2^(max bound 5)

/-- A site key, maximum-sized mask and maximum-sized coordinate are the
three fields of a candidate swap address. -/
def catalystSwapAtKey {c : ActiveChain} (old : c.Register → ℕ) (bound : ℕ) (inner : Bool) (n : ℕ) :
    Option (CatalystSwapSite c) :=
  let r := catalystSwapRadix bound
  (catalystSiteAtKey old (n/r^2)).bind fun a =>
    if catalystSwapInner a = inner then catalystSwapAt a (n/r%r) (n%r) else none

def catalystSwapNumber {c : ActiveChain} (old : c.Register → ℕ) (bound : ℕ) (p : CatalystSwapSite c) : ℕ :=
  let r := catalystSwapRadix bound
  r*(r*catalystSiteKey old p.1 + subsetName p.2.1)+p.2.2.val.val

theorem catalystSwapAtKey_decode {c : ActiveChain} (old : c.Register → ℕ) (inj : Function.Injective old)
    (bound : ℕ) (inner : Bool) (n : ℕ) (p : CatalystSwapSite c) (hit : catalystSwapAtKey old bound inner n = some p) :
    n = catalystSwapNumber old bound p := by
  let r := catalystSwapRadix bound
  change ((catalystSiteAtKey old (n/r^2)).bind fun a =>
    if catalystSwapInner a = inner then catalystSwapAt a (n/r%r) (n%r) else none) = some p at hit
  obtain ⟨a,site,swap⟩ := Option.bind_eq_some_iff.mp hit
  split at swap <;> try contradiction
  obtain ⟨loc,mask,lower⟩ := catalystSwapAt_decode a _ _ p swap
  have key := (catalystSiteAtKey_eq_some old inj (n/r^2) a).mp site
  have d : n/r/r = catalystSiteKey old p.1 := by rw [Nat.div_div_eq_div_mul,← pow_two,loc,key]
  have middle : n/r = r*catalystSiteKey old p.1 + subsetName p.2.1 := by
    calc
      _ = r*(n/r/r)+n/r%r := (Nat.div_add_mod (n/r) r).symm
      _ = _ := congrArg₂ (fun q e => r*q+e) d mask.symm
  exact (Nat.div_add_mod n r).symm.trans (congrArg₂ (fun q e => r*q+e) middle lower.symm)

theorem catalystSwapAtKey_encode {c : ActiveChain} (old : c.Register → ℕ) (inj : Function.Injective old)
    (bound : ℕ) (bounded : DegreeLE c bound) (inner : Bool)
    (p : CatalystSwapSite c) (side : catalystSwapInner p.1 = inner)
    (cap : ℕ) (covers : catalystSiteKey old p.1 < cap) :
    catalystSwapAtKey old bound inner (catalystSwapNumber old bound p) = some p ∧
      catalystSwapNumber old bound p < cap*(catalystSwapRadix bound)^2 := by
  let r := catalystSwapRadix bound
  let k := catalystSiteKey old p.1
  let s := subsetName p.2.1
  let u := p.2.2.val.val
  have pos : 0 < r := Nat.two_pow_pos _
  have arity : 2^catalystSiteArity p.1 ≤ r :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (catalystSiteArity_le p.1 bounded)
  have ss : s < r := (subsetName_lt p.2.1).trans_le arity
  have uu : u < r := p.2.2.val.val_lt.trans_le arity
  have div : (r*(r*k+s)+u)/r = r*k+s := by rw [Nat.mul_add_div pos,Nat.div_eq_of_lt uu,Nat.add_zero]
  have key : (r*(r*k+s)+u)/r^2 = k := by
    rw [pow_two,← Nat.div_div_eq_div_mul,div,Nat.mul_add_div pos,Nat.div_eq_of_lt ss,Nat.add_zero]
  have mask : (r*(r*k+s)+u)/r%r = s := by rw [div,Nat.mul_add_mod,Nat.mod_eq_of_lt ss]
  have wire : (r*(r*k+s)+u)%r = u := by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt uu]
  constructor
  · change ((catalystSiteAtKey old ((r*(r*k+s)+u)/r^2)).bind fun a =>
      if catalystSwapInner a = inner then catalystSwapAt a ((r*(r*k+s)+u)/r%r) ((r*(r*k+s)+u)%r)
      else none) = some p
    rw [key,mask,wire,(catalystSiteAtKey_eq_some old inj k p.1).mpr rfl,Option.bind_some,ite_eq_left side]
    exact catalystSwapAt_encode p
  · change r*(r*k+s)+u < cap*r^2
    have step : r*k+s+1 ≤ r*(k+1) := by
      rw [Nat.mul_succ,Nat.add_assoc]
      exact Nat.add_le_add_left (Nat.succ_le_of_lt ss) _
    calc
      _ < r*(r*k+s)+r := Nat.add_lt_add_left uu _
      _ = r*(r*k+s+1) := (Nat.mul_succ _ _).symm
      _ ≤ r*(r*(k+1)) := Nat.mul_le_mul_left _ step
      _ ≤ r*(r*cap) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ covers)
      _ = _ := by ring

def catalystSwapRoster {c : ActiveChain} (old : c.Register → ℕ) (bound cap : ℕ) (inner : Bool) :
    List (CatalystSwapSite c) :=
  (List.range (cap*(catalystSwapRadix bound)^2)).filterMap (catalystSwapAtKey old bound inner)

theorem catalystSwapRoster_nodup {c : ActiveChain} (old : c.Register → ℕ) (inj : Function.Injective old)
    (bound cap : ℕ) (inner : Bool) : (catalystSwapRoster old bound cap inner).Nodup := by
  apply List.nodup_range.filterMap
  intro i j p left right
  exact (catalystSwapAtKey_decode old inj bound inner i p (Option.mem_def.mp left)).trans
    (catalystSwapAtKey_decode old inj bound inner j p (Option.mem_def.mp right)).symm

theorem catalystSwapRoster_mem {c : ActiveChain} (old : c.Register → ℕ) (inj : Function.Injective old)
    (bound cap : ℕ) (bounded : DegreeLE c bound) (inner : Bool)
    (covers : ∀ a : CatalystSite c, catalystSiteKey old a < cap) (p : CatalystSwapSite c) :
    p ∈ catalystSwapRoster old bound cap inner ↔ catalystSwapInner p.1 = inner := by
  constructor
  · intro h
    obtain ⟨n,_,hit⟩ := List.mem_filterMap.mp h
    unfold catalystSwapAtKey at hit
    obtain ⟨a,_,swap⟩ := Option.bind_eq_some_iff.mp hit
    split at swap <;> try contradiction
    rename_i side
    exact (catalystSwapAt_decode a _ _ p swap).1 ▸ side
  · intro side
    obtain ⟨hit,fit⟩ := catalystSwapAtKey_encode old inj bound bounded inner p side cap (covers p.1)
    exact List.mem_filterMap.mpr ⟨catalystSwapNumber old bound p,List.mem_range.mpr fit,hit⟩

def physicalCatalystSwapLinks {c : ActiveChain} {N : ℕ} (place : Res c ↪ Fin N)
    (old : c.Register → ℕ) (inj : Function.Injective old) (bound cap : ℕ) (inner : Bool) : Layer (Fin N) :=
  ⟨(catalystSwapRoster old bound cap inner).map (catalystSwapLink place),List.Pairwise.map _
    (fun _ _ h => catalystSwapLink_disjoint place h) (catalystSwapRoster_nodup old inj bound cap inner)⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver

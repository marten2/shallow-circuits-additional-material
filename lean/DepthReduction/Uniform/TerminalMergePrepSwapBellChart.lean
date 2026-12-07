module

public import DepthReduction.Uniform.TerminalMergePrepSwapEndpoint

/-! # Numbered roster and simultaneous Bell links for the outer₂ swaps -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData CircuitCode
  TerminalMergeSchedule TerminalMergeRecords TerminalNameFlatten

noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev PrepBellSite (c : ActiveChain) := Σ J : Fin (nPairs c), (pairData c J).TauIdx

def prepBellSpan (bound stride : ℕ) : ℕ := stride*(2^bound)^2

abbrev PrepBellSlot (c : ActiveChain) (bound stride : ℕ) := Fin (nPairs c * prepBellSpan bound stride)

def prepBellSlotPair {c : ActiveChain} {bound stride : ℕ} (i : PrepBellSlot c bound stride) : Fin (nPairs c) :=
  ⟨i.val / prepBellSpan bound stride,by
    have pos : 0 < prepBellSpan bound stride := by
      by_contra hn
      have zero := Nat.eq_zero_of_not_pos hn
      exact Nat.not_lt_zero _ (by simpa only [zero,Nat.mul_zero] using i.isLt)
    exact (Nat.div_lt_iff_lt_mul pos).mpr i.isLt⟩

/-- Each slot encodes a pair and an outer₂ local address. Candidates with
fixed-point endpoints or outside the source domain produce no gates. -/
def prepBellSiteAt (c : ActiveChain) (bound stride : ℕ) (i : PrepBellSlot c bound stride) : Option (PrepBellSite c) :=
  let J := prepBellSlotPair i
  (outerFromSlot (pairData c J) bound (i.val % prepBellSpan bound stride)).map (Sigma.mk J)

/-- The arithmetic address of a typed site in the scan rectangle. -/
def prepBellSiteNumber {c : ActiveChain} (bound stride : ℕ) (p : PrepBellSite c) : ℕ :=
  let radix := 2^bound
  p.1.val * prepBellSpan bound stride +
    ((p.2.1.val.val*radix + subsetName p.2.2.1)*radix + p.2.2.2.val.val)

private theorem unpackBellSlot (radix a m s u : ℕ)
    (mono : m = a/radix^2) (mask : s = a/radix%radix) (endpoint : u = a%radix) :
    a = (m*radix+s)*radix+u := by
  have div : a/radix/radix = m := by rw [Nat.div_div_eq_div_mul,← pow_two,← mono]
  have high : a/radix = m*radix+s := by
    calc
      _ = (a/radix/radix)*radix+(a/radix%radix) := by simpa only [Nat.mul_comm] using (Nat.div_add_mod (a/radix) radix).symm
      _ = _ := congrArg₂ (fun d q => d*radix+q) div mask.symm
  calc
    _ = (a/radix)*radix+a%radix := by simpa only [Nat.mul_comm] using (Nat.div_add_mod a radix).symm
    _ = _ := congrArg₂ (fun d q => d*radix+q) high endpoint.symm

theorem prepBellSiteAt_number (c : ActiveChain) (bound stride : ℕ)
    {i : PrepBellSlot c bound stride} {p : PrepBellSite c}
    (hi : prepBellSiteAt c bound stride i = some p) :
    i.val = prepBellSiteNumber bound stride p := by
  let span := prepBellSpan bound stride
  let off := i.val % span
  let J := prepBellSlotPair i
  change (outerFromSlot (pairData c J) bound off).map (Sigma.mk J) = some p at hi
  obtain ⟨w,hit,tag⟩ := Option.map_eq_some_iff.mp hi
  obtain ⟨m,s,u⟩ := nativeOuterAddress_decode (pairData c J) _ _ _ w hit
  have offNumber : off = (w.1.val.val * 2^bound + subsetName w.2.1) * 2^bound + w.2.2.val.val :=
    unpackBellSlot (2^bound) off _ _ _ m s u
  have tagNumber : prepBellSiteNumber bound stride (⟨J,w⟩ : PrepBellSite c) = prepBellSiteNumber bound stride p :=
    congrArg (prepBellSiteNumber bound stride) tag
  refine Eq.trans ?_ tagNumber
  change i.val = (i.val / span)*span+((w.1.val.val * 2^bound + subsetName w.2.1) * 2^bound + w.2.2.val.val)
  have decomp : i.val = (i.val / span)*span + off := by
    simpa only [Nat.mul_comm] using (Nat.div_add_mod i.val span).symm
  exact decomp.trans (congrArg (((i.val / span)*span)+·) offNumber)

theorem prepBellSiteAt_injective (c : ActiveChain) (bound stride : ℕ)
    {i j : PrepBellSlot c bound stride} {p : PrepBellSite c}
    (hi : prepBellSiteAt c bound stride i = some p) (hj : prepBellSiteAt c bound stride j = some p) : i = j :=
  Fin.ext ((prepBellSiteAt_number c bound stride hi).trans (prepBellSiteAt_number c bound stride hj).symm)

def prepBellRoster (c : ActiveChain) (bound stride : ℕ) : List (PrepBellSite c) :=
  (List.finRange _).filterMap (prepBellSiteAt c bound stride)

theorem prepBellRoster_nodup (c : ActiveChain) (bound stride : ℕ) : (prepBellRoster c bound stride).Nodup := by
  apply (List.nodup_finRange _).filterMap
  intro i j p left right
  exact prepBellSiteAt_injective c bound stride (Option.mem_def.mp left) (Option.mem_def.mp right)

def prepBellRes {c : ActiveChain} (p : PrepBellSite c) (second : Bool) : Res c :=
  .inl ⟨p.1,(pairData c p.1).innerCtlRes (p.2,second)⟩

theorem prepBellRes_injective (c : ActiveChain) :
    Function.Injective (fun p : PrepBellSite c × Bool => prepBellRes p.1 p.2) := by
  rintro ⟨⟨J,τ⟩,a⟩ ⟨⟨K,υ⟩,b⟩ same
  have eq := Sum.inl.inj same
  change (⟨J,(pairData c J).innerCtlRes (τ,a)⟩ : PairRes c) = ⟨K,(pairData c K).innerCtlRes (υ,b)⟩ at eq
  obtain ⟨pairs,wire⟩ := Sigma.mk.inj_iff.mp eq
  subst K
  have coord := (pairData c J).innerCtlRes_injective (eq_of_heq wire)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj coord
  rfl

/-- The right-bank scan covers both Bell links and the reverse CNOTs
which surround the outer controlled-swap write. -/
def prepOuterPairGate {c : ActiveChain} {N : ℕ} (place : Res c ↪ Fin N)
    (had reverse : Bool) (p : PrepBellSite c) : Gate (Fin N) :=
  if had then .H (place (prepBellRes p false))
  else .cnot (place (prepBellRes p reverse)) (place (prepBellRes p (!reverse))) (by
    intro eq
    have same : (p,reverse) = (p,!reverse) := (prepBellRes_injective c)
      (a₁ := (p,reverse)) (a₂ := (p,!reverse)) (place.injective eq)
    cases reverse <;> cases congrArg Prod.snd same)

abbrev prepBellGate {c : ActiveChain} {N : ℕ} (place : Res c ↪ Fin N) (had : Bool)
    (p : PrepBellSite c) : Gate (Fin N) := prepOuterPairGate place had false p

theorem prepOuterPairGate_disjoint {c : ActiveChain} {N : ℕ} (place : Res c ↪ Fin N)
    (had reverse : Bool) {p q : PrepBellSite c} (different : p ≠ q) :
    Disjoint (prepOuterPairGate place had reverse p).support (prepOuterPairGate place had reverse q).support := by
  have unequal (b b' : Bool) : place (prepBellRes p b) ≠ place (prepBellRes q b') := fun h =>
    different (congrArg Prod.fst ((prepBellRes_injective c) (a₁ := (p,b)) (a₂ := (q,b')) (place.injective h)))
  cases had
  · simp only [prepOuterPairGate,Bool.false_eq_true,ite_false,Gate.support,Finset.disjoint_left,
      Finset.mem_insert,Finset.mem_singleton]
    intro k pk qk
    rcases pk with rfl | rfl <;> rcases qk with eq | eq <;> exact unequal _ _ eq
  · exact Finset.disjoint_singleton.mpr (unequal false false)

theorem prepBellGate_disjoint {c : ActiveChain} {N : ℕ} (place : Res c ↪ Fin N) (had : Bool)
    {p q : PrepBellSite c} (different : p ≠ q) :
    Disjoint (prepBellGate place had p).support (prepBellGate place had q).support :=
  prepOuterPairGate_disjoint place had false different

def physicalPrepOuterPairLayer {c : ActiveChain} {N : ℕ} (place : Res c ↪ Fin N)
    (bound stride : ℕ) (had reverse : Bool) : Layer (Fin N) :=
  ⟨(prepBellRoster c bound stride).map (prepOuterPairGate place had reverse),List.Pairwise.map _
    (fun _ _ h => prepOuterPairGate_disjoint place had reverse h) (prepBellRoster_nodup c bound stride)⟩

abbrev physicalPrepBellLayer {c : ActiveChain} {N : ℕ} (place : Res c ↪ Fin N)
    (bound stride : ℕ) (had : Bool) : Layer (Fin N) := physicalPrepOuterPairLayer place bound stride had false

end

end DepthReduction.Uniform.TerminalMergeReceiver

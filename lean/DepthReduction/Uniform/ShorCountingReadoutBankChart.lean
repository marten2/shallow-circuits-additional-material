module

public import DepthReduction.Uniform.ShorCountingReadoutEmit
public import DepthReduction.Uniform.SerializedCircuitRoute
public import DepthReduction.Uniform.ShorIntervalTreeFrame

/-! # Numbered ports for the growing-depth parallel count readout -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountingReadoutBankChart

open Circuit CircuitCode
open ShorCountingReadoutEmit (Work separate emitCount emitCount_output)
open ShorManySumRadixFlagScatter (probes)
open ShorManySumRadixFlagReadout (Frame Tests Readout ports probeWire_val targetWire_val)
open ShorManySumRadixFlagBank (rowPorts)
open ShorManySumRadixFlagPrefix (width)
open ShorCRTEqualityLeavesEmit (localWidth)
open ShorCRTEqualityCopyEmit (tailWidth tailChart)
open ShorCRTEqualityComparisonEmit (comparisonChart)
open SerializedCircuitRoute ShorIntervalTreeClock
open ShorWideCorrectionTape (emitUnary emitUnary_output)
open TerminalSeedSerialize ShorCountTree ShorResidueSource
open ShorProductCoefficientStream ShorProductExtensionPacking ShorProductReciprocalRows

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

abbrev frameWidth (u : ℕ) := width u+(u+1)
abbrev bankWidth (u : ℕ) := frameWidth u+(u+1)*tailWidth (probes u)
abbrev SiteWire (u : ℕ) := Fin (localWidth (probes u)+1)

def bankChart (u : ℕ) :
    (Frame u ⊕ (Σ _ : Tests u, Work (probes u))) ≃ Fin (bankWidth u) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sigmaCongrRight (fun _ => tailChart _)).trans
    ((Equiv.sigmaEquivProd _ _).trans finProdFinEquiv))).trans finSumFinEquiv

def embedded (u : ℕ) : (Σ _ : Tests u, SiteWire u) ↪ Fin (bankWidth u) :=
  ((Equiv.sigmaCongrRight (fun _ => (ShorCountingReadoutEmit.chart (probes u)).symm)).toEmbedding.trans
    (rowPorts (A := fun _ => Work (probes u)) (ports u))).trans (bankChart u).toEmbedding

def siteEmbedding (u : ℕ) (s : Tests u) : SiteWire u ↪ Fin (bankWidth u) :=
  ⟨fun j => embedded u ⟨s,j⟩,fun _ _ h => by
    have e := (embedded u).injective h
    cases e
    rfl⟩

/-- Site scratch follows the logical count frame, which retains its original
probe and flag addresses. The local target was the last local wire. -/
def address (u site j : ℕ) : ℕ :=
  if j < probes u then u+site*probes u+j
  else if j = localWidth (probes u) then width u+site
  else frameWidth u+site*tailWidth (probes u)+(j-probes u)

private theorem local_data (m : ℕ) (j : Fin m) :
    (ShorCountingReadoutEmit.chart m (.inl (.inl j))).val = j.val := rfl

private theorem local_target (m : ℕ) :
    (ShorCountingReadoutEmit.chart m (.inl (.inr ()))).val = localWidth m := by
  change localWidth m+0 = _
  omega

private theorem local_work (m : ℕ) (j : Work m) :
    (ShorCountingReadoutEmit.chart m (.inr j)).val = m+(tailChart m j).val := by
  rcases j with j|j <;> rfl

theorem siteEmbedding_address (u : ℕ) (s : Tests u) (j : SiteWire u) :
    (siteEmbedding u s j).val = address u s.val j.val := by
  let m := probes u
  obtain ⟨j,rfl⟩ := (ShorCountingReadoutEmit.chart m).surjective j
  have side (ξ : Readout u ⊕ Work m) :
      siteEmbedding u s (ShorCountingReadoutEmit.chart m ξ) =
        bankChart u (rowPorts (A := fun _ => Work m) (ports u) ⟨s,ξ⟩) := by
    unfold siteEmbedding embedded
    change bankChart u (rowPorts (A := fun _ => Work m) (ports u)
      ⟨s,(ShorCountingReadoutEmit.chart m).symm (ShorCountingReadoutEmit.chart m ξ)⟩) = _
    rw [Equiv.symm_apply_apply]
  rw [side]
  rcases j with (j|j)|j
  · rw [address,local_data,ite_eq_left j.isLt]
    change (ShorManySumRadixFlagReadout.probeWire u s j).val = _
    simpa only [Nat.add_assoc] using probeWire_val u s j
  · cases j
    have bound : ¬ localWidth m < probes u := by
      exact not_lt_of_ge ((Nat.le_add_right m (2^m)).trans
        ((Nat.le_add_right _ (2^m*(m+1))).trans (Nat.le_add_right _ _)))
    rw [address,local_target,ite_eq_right bound,ite_eq_left rfl]
    exact targetWire_val u s
  · rw [address,local_work,ite_eq_right (by omega)]
    have fit := (tailChart m j).isLt
    have same := ShorCRTEqualityComparisonEmit.width_eq m
    change m+tailWidth m = localWidth m at same
    rw [ite_eq_right (show m+(tailChart m j).val ≠ localWidth m by omega),Nat.add_sub_cancel_left]
    change frameWidth u+((tailChart m j).val+tailWidth m*s.val) =
      frameWidth u+s.val*tailWidth m+(tailChart m j).val
    rw [Nat.mul_comm s.val]
    omega

private def N := smallQuery
private def a (op : Arith) := Query.arithAt op
private def one := N 1
private def two := N 2
private def side (u : Query) := a .add u one
private def powTape (u : Query) := Query.reindex
  (Query.pullback ShorWideCorrectionTape.rowCountPower u
    (ShorWideCorrectionTape.blankLength u).bitQuery) (N 0)
private def probeAt (u : Query) := Query.pullback ShorCountingSeed.probeWidthQuery u
  (ShorWideCorrectionTape.blankLength u).bitQuery
private def rowsAt (u : Query) := a .div (powTape u) two
private def tailAt (u : Query) :=
  a .add (rowsAt u) (a .add (a .mul (rowsAt u) (side (probeAt u)))
    (a .mul (rowsAt u) (a .sub (powTape (probeAt u)) one)))
private def localAt (u : Query) := a .add (probeAt u) (tailAt u)
private def siteCountAt (u : Query) := a .mul (side u) (probeAt u)
private def prefixAt (u : Query) :=
  a .add (a .add u (siteCountAt u))
    (a .add (a .mul (a .mul (siteCountAt u) (side u)) two)
      (a .mul (siteCountAt u) (siteCountAt u)))
private def frameAt (u : Query) := a .add (prefixAt u) (side u)
@[no_expose] def totalAt (u : Query) := a .add (frameAt u) (a .mul (side u) (tailAt u))

private theorem probeAt_eval (u : Query) (t : Input) (n i : ℕ) (val : u.eval t 0 = n) :
    (probeAt u).eval t i = probes n := by
  let tape := (ShorWideCorrectionTape.blankLength u).output t
  change ShorCountingSeed.probeWidthQuery.eval tape i = _
  rw [ShorCountingSeed.probeWidthQuery_eval]
  exact congrArg (fun z => Nat.clog 2 (z+1)) val

private theorem powTape_eval (u : Query) (t : Input) (n i : ℕ) (val : u.eval t 0 = n) :
    (powTape u).eval t i = 2^(probes n+1) := by
  let tape := (ShorWideCorrectionTape.blankLength u).output t
  change ShorWideCorrectionTape.rowCountPower.eval tape ((N 0).eval t i) = _
  rw [show (N 0).eval t i = 0 from smallQuery_eval ..,ShorWideCorrectionTape.rowCountPower_eval]
  exact congrArg (fun z => 2^(Nat.clog 2 (z+1)+1)) val

private theorem rowsAt_eval (u : Query) (t : Input) (n i : ℕ) (val : u.eval t 0 = n) :
    (rowsAt u).eval t i = 2^probes n := by
  simp only [rowsAt,a,Query.eval,Arith.eval,two,N,smallQuery_eval,powTape_eval u t n i val,pow_succ]
  exact Nat.mul_div_left _ (by decide)

private theorem side_eval (u : Query) (t : Input) (n i : ℕ) (val : u.eval t i = n) :
    (side u).eval t i = n+1 := by
  simp only [side,a,Query.eval,Arith.eval,one,N,smallQuery_eval,val]

private theorem tailAt_eval (u : Query) (t : Input) (n i : ℕ) (val : u.eval t 0 = n) :
    (tailAt u).eval t i = tailWidth (probes n) := by
  have node := ShorCountingReadout.nodes_formula (ShorCountingReadout.height (probes n))
  simp only [tailAt,a,Query.eval,Arith.eval,rowsAt_eval u t n i val,
    side_eval _ _ _ _ (probeAt_eval u t n i val),
    powTape_eval _ _ _ _ (probeAt_eval u t n 0 val),one,N,smallQuery_eval]
  change 2^probes n + (2^probes n*(probes n+1) +
    2^probes n*(2^(ShorCountingReadout.height (probes n)+1)-1)) = _
  rw [← node,Nat.add_sub_cancel]

private theorem localAt_eval (u : Query) (t : Input) (n i : ℕ) (val : u.eval t 0 = n) :
    (localAt u).eval t i = localWidth (probes n) := by
  simp only [localAt,a,Query.eval,Arith.eval,probeAt_eval u t n i val,tailAt_eval u t n i val]
  exact ShorCRTEqualityComparisonEmit.width_eq _

private theorem prefixAt_eval (u : Query) (t : Input) (n i : ℕ) (val : ∀ i, u.eval t i = n) :
    (prefixAt u).eval t i = width n := by
  simp only [prefixAt,siteCountAt,a,Query.eval,Arith.eval,side_eval u t n i (val i),
    probeAt_eval u t n i (val 0),val,two,N,smallQuery_eval]
  change _ = (n+(n+1)*probes n+(n+1)*probes n*(n+1)*2) +
    ((n+1)*probes n)*((n+1)*probes n)
  ring

theorem totalAt_eval (u : Query) (t : Input) (n i : ℕ) (val : ∀ i, u.eval t i = n) :
    (totalAt u).eval t i = bankWidth n := by
  simp only [totalAt,frameAt,a,Query.eval,Arith.eval,side_eval u t n i (val i),
    prefixAt_eval _ _ _ i val,tailAt_eval _ _ _ i (val 0)]

@[no_expose] def portAt (u site j : Query) : Query :=
  let m := probeAt u
  let c := localAt u
  let scratch := a .add (a .add (frameAt u) (a .mul site (tailAt u))) (a .sub j m)
  chooseQuery (a .less j m) (a .add (a .add u (a .mul site m)) j)
    (chooseQuery (a .less j c) scratch
      (chooseQuery (a .less c j) scratch (a .add (prefixAt u) site)))

private theorem chooseLess_eval (t : Input) (i : ℕ) (g h p q : Query) :
    (chooseQuery (a .less g h) p q).eval t i =
      if g.eval t i < h.eval t i then p.eval t i else q.eval t i := by
  have bit : (a .less g h).eval t i = if g.eval t i < h.eval t i then 1 else 0 := rfl
  rw [chooseQuery_eval _ _ _ _ _ (by rw [bit]; split <;> omega),bit]
  split <;> rfl

theorem portAt_eval (u site j : Query) (t : Input) (n i : ℕ)
    (val : ∀ i, u.eval t i = n) :
    (portAt u site j).eval t i = address n (site.eval t i) (j.eval t i) := by
  unfold portAt address
  simp only [chooseLess_eval,probeAt_eval u t n i (val 0),localAt_eval u t n i (val 0)]
  have q : ∀ s, (frameAt u).eval t s = frameWidth n := by
    intro s
    simp only [frameAt,a,Query.eval,Arith.eval,prefixAt_eval _ _ _ s val,side_eval u t n s (val s)]
  by_cases small : j.eval t i < probes n
  · simp only [small,ite_true,a,Query.eval,Arith.eval,val,probeAt_eval u t n i (val 0)]
  simp only [small,ite_false]
  by_cases target : j.eval t i = localWidth (probes n)
  · simp only [target,Nat.lt_irrefl,ite_false,ite_true,a,Query.eval,Arith.eval,prefixAt_eval _ _ _ i val]
  simp only [target,ite_false]
  obtain below | above := lt_or_gt_of_ne target
  · simp only [below,ite_true,a,Query.eval,Arith.eval,q,tailAt_eval _ _ _ i (val 0),
      probeAt_eval u t n i (val 0)]
  · simp only [not_lt_of_ge above.le,above,ite_true,ite_false,a,Query.eval,Arith.eval,q,
      tailAt_eval _ _ _ i (val 0),probeAt_eval u t n i (val 0)]


/-- Per-site wire records in the same site-major order as the readout bank. -/
@[no_expose] def wireQuery (u : Query) : Query :=
  let stride := a .add (localAt u) one
  let cells := a .mul (side u) stride
  let q := positionQuery cells.outputDegree
  portAt u (a .div q stride) (a .mod q stride)

theorem wireQuery_eval (u : Query) (t : Input) (n : ℕ)
    (val : ∀ i, u.eval t i = n) (site : Tests n) (j : SiteWire n) :
    (wireQuery u).eval t (site.val*(localWidth (probes n)+1)+j.val) =
      (siteEmbedding n site j).val := by
  let L := localWidth (probes n)+1
  let stride := a .add (localAt u) one
  let cells := a .mul (side u) stride
  let q := positionQuery cells.outputDegree
  let k := site.val*L+j.val
  have lu (i : ℕ) : stride.eval t i = L := by
    simp only [stride,a,Query.eval,Arith.eval,one,N,smallQuery_eval,
      localAt_eval _ _ _ i (val 0),L]
  have dims : cells.eval t 0 = (n+1)*L := by
    change (side u).eval t 0*stride.eval t 0 = _
    rw [side_eval u t n 0 (val 0),lu]
  have fit : k < cells.eval t 0 := by
    rw [dims]
    calc
      k < (site.val+1)*L := by dsimp [k]; rw [Nat.succ_mul]; exact Nat.add_lt_add_left j.isLt _
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt site.isLt)
  have read := positionQuery_eval _ t k (fit.trans (cells.eval_lt t 0))
  change (portAt u (a .div q stride) (a .mod q stride)).eval t k = _
  rw [portAt_eval _ _ _ _ _ _ val,siteEmbedding_address]
  have pos : 0 < L := by dsimp [L]; omega
  have hdiv : k/L = site.val := by
    dsimp only [k]
    rw [Nat.mul_comm site.val L,Nat.mul_add_div pos,Nat.div_eq_of_lt j.isLt,Nat.add_zero]
  have hmod : k%L = j.val := by
    dsimp only [k]
    rw [Nat.mul_comm site.val L,Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]
  simp only [a,Query.eval,Arith.eval,lu,show q.eval t k = k from read,hdiv,hmod]

/-- The placed readout on the same numbered frame as the address query. -/
noncomputable def numberedProgram (u : ℕ) : Program (Fin (bankWidth u)) :=
  (ShorCountingReadoutEmit.bank u).map (Layer.rename (bankChart u).toEmbedding)

theorem numberedProgram_depth (u : ℕ) :
    depth (numberedProgram u) ≤ 40*ShorCountingReadout.height (probes u)+59 := by
  simpa only [numberedProgram,depth,List.length_map] using ShorCountingReadoutEmit.bank_depth u

theorem numberedProgram_exact {u : ℕ} (ψ : Ket (Frame u)) (h : ShorManySumRadixFlagSupport.Supported ψ) :
    run (numberedProgram u) (relabel (bankChart u) (cleanInput ψ)) =
      relabel (bankChart u) (cleanInput (ψ ∘ ShorManySumRadixFlagSupport.markWord)) := by
  rw [numberedProgram,rename_run,ShorCountingReadoutEmit.bank_marks_weight ψ h]

end DepthReduction.Uniform.ShorCountingReadoutBankChart

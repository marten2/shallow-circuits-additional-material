module

public import DepthReduction.Uniform.ShorCountTerminalBank

/-! # Place emitted signed children on the exact column resource wires -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountTerminalPlacement

open Circuit NativeBank Exact RadixColumn ShorCountTerminalBank ShorCountBankLayout
open ShorCountBaseEmit ParallelKetFamilies ShorCountSites BigOperators

noncomputable section

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

abbrev Nodes (b h : ℕ) := Fin (SumTree.nodes (2^b) h)
abbrev LocalWork (K b : ℕ) (s : Site b) :=
  Fin (workWidth K b-(Size b+1)*(s.2.val+1))
abbrev Private (K b h : ℕ) := Σ i : Slot b h, LocalWork K b i.2
abbrev ResourceBank {b : ℕ} (h : ℕ) (w : ColumnWork b) := Nodes b h × Resource w
abbrev IdleBank {b : ℕ} (h : ℕ) (w : ColumnWork b) := Nodes b h × Idle w
abbrev Compact (K b h : ℕ) := Σ _ : Slot b h, Fin (workWidth K b)

/-- The order within a child block is the one used by `paddedTarget`. -/
def localChart (K b : ℕ) (two : 2 ≤ K) (s : Site b) :
    WeightProbe.Coset (Size b) s.2.val ⊕ LocalWork K b s ≃ Fin (workWidth K b) :=
  (baseLayout (scale b) (Size b) s.2.val K).trans (finCongr (baseWidth_eq _ _ _ (hasRoom _ _ two _)))

private def childWire {b : ℕ} (K h : ℕ) (two : 2 ≤ K) (w : ColumnWork b) :
    Compact K b h ⊕ IdleBank h w → ResourceBank h w ⊕ Private K b h
  | .inl ⟨(node,s),j⟩ =>
    match (localChart K b two s).symm j with
    | .inl d => .inl (node, siteWire w s d)
    | .inr work => .inr ⟨(node,s),work⟩
  | .inr (node,idle) => .inl (node,idle.val)

private def childWireInv {b : ℕ} (K h : ℕ) (two : 2 ≤ K) (w : ColumnWork b) :
    ResourceBank h w ⊕ Private K b h → Compact K b h ⊕ IdleBank h w
  | .inl (node,r) =>
    match (siteLayout w).symm r with
    | .inl ⟨s,d⟩ => .inl ⟨(node,s),localChart K b two s (.inl d)⟩
    | .inr i => .inr (node,i)
  | .inr ⟨(node,s),work⟩ => .inl ⟨(node,s),localChart K b two s (.inr work)⟩

private theorem siteLayout_site {b : ℕ} (w : ColumnWork b) (s : Site b)
    (d : WeightProbe.Coset (Size b) s.2.val) : (siteLayout w) (.inl ⟨s,d⟩) = siteWire w s d := rfl

private theorem siteLayout_idle {b : ℕ} (w : ColumnWork b) (i : Idle w) :
    siteLayout w (.inr i) = i.val := rfl

/-- The child bank occupies the fixed site blocks. Idle online wires
sit outside those blocks and the child scratch is routed separately
from the live online resource. -/
@[no_expose] def placement {b : ℕ} (K h : ℕ) (two : 2 ≤ K) (w : ColumnWork b) :
    Compact K b h ⊕ IdleBank h w ≃ ResourceBank h w ⊕ Private K b h where
  toFun := childWire K h two w
  invFun := childWireInv K h two w
  left_inv := by
    rintro (⟨⟨node,s⟩,j⟩ | ⟨node,i⟩)
    · unfold childWire
      generalize hd : (localChart K b two s).symm j = slotPort
      have placed := congrArg (localChart K b two s) hd
      rw [Equiv.apply_symm_apply] at placed
      cases slotPort with
      | inl d =>
        simp only [hd,childWireInv,← siteLayout_site w s d,Equiv.symm_apply_apply,← placed]
      | inr d =>
        simp only [hd,childWireInv,← placed]
    · simp only [childWire,childWireInv,← siteLayout_idle w i,Equiv.symm_apply_apply]
  right_inv := by
    rintro (⟨node,r⟩ | ⟨⟨node,s⟩,x⟩)
    · unfold childWireInv
      generalize hs : (siteLayout w).symm r = site
      have restored := congrArg (siteLayout w) hs
      rw [Equiv.apply_symm_apply] at restored
      cases site with
      | inl pair =>
        obtain ⟨s,d⟩ := pair
        simp only [hs,childWire,Equiv.symm_apply_apply,← siteLayout_site w s d,← restored]
      | inr i =>
        simp only [hs,childWire,← siteLayout_idle w i,← restored]
    · simp only [childWireInv,childWire,Equiv.symm_apply_apply]

theorem placement_site {b : ℕ} (K h : ℕ) (two : 2 ≤ K) (w : ColumnWork b)
    (node : Nodes b h) (s : Site b) (d : WeightProbe.Coset (Size b) s.2.val) :
    placement K h two w (.inl ⟨(node,s),localChart K b two s (.inl d)⟩) =
      .inl (node,siteWire w s d) := by
  unfold placement
  simp only [Equiv.coe_fn_mk,childWire,Equiv.symm_apply_apply]

theorem placement_private {b : ℕ} (K h : ℕ) (two : 2 ≤ K) (w : ColumnWork b)
    (node : Nodes b h) (s : Site b) (q : LocalWork K b s) :
    placement K h two w (.inl ⟨(node,s),localChart K b two s (.inr q)⟩) =
      .inr ⟨(node,s),q⟩ := by
  unfold placement
  simp only [Equiv.coe_fn_mk,childWire,Equiv.symm_apply_apply]

theorem placement_idle {b : ℕ} (K h : ℕ) (two : 2 ≤ K) (w : ColumnWork b)
    (node : Nodes b h) (i : Idle w) :
    placement K h two w (.inr (node,i)) = .inl (node,i.val) := by
  unfold placement
  rfl

/-- This coordinate is used on both the emitted child program and the
parent's exact `siteWire` in the supplied resource. -/
theorem localChart_site_val (K b : ℕ) (two : 2 ≤ K) (s : Site b)
    (d : WeightProbe.Coset (Size b) s.2.val) :
    (localChart K b two s (.inl d)).val = (s.2.val+1)*d.1.val+d.2.val := by
  change d.2.val+(s.2.val+1)*d.1.val = _
  rw [Nat.add_comm]

theorem localChart_private_val (K b : ℕ) (two : 2 ≤ K) (s : Site b)
    (q : LocalWork K b s) :
    (localChart K b two s (.inr q)).val = (Size b+1)*(s.2.val+1)+q.val := rfl

/-- The allocated program preserves this numbering when it appends the
idle resource wires after the emitted bank. -/
def chartWithIdle {b : ℕ} (K h : ℕ) (two : 2 ≤ K) (w : ColumnWork b) :
    ResourceBank h w ⊕ Private K b h ≃
      Fin (bankWidth b h (workWidth K b) + Fintype.card (IdleBank h w)) :=
  (placement K h two w).symm.trans
    ((Equiv.sumCongr (chart b h (workWidth K b)) (Fintype.equivFin _)).trans finSumFinEquiv)

theorem chartWithIdle_site_val {b : ℕ} (K h : ℕ) (two : 2 ≤ K) (w : ColumnWork b)
    (node : Nodes b h) (s : Site b) (d : WeightProbe.Coset (Size b) s.2.val) :
    (chartWithIdle K h two w (.inl (node,siteWire w s d))).val =
      (childSites b*workWidth K b)*node.val +
        (workWidth K b*((2*b)*s.1.val+s.2.val)+((s.2.val+1)*d.1.val+d.2.val)) := by
  have atSite := placement_site K h two w node s d
  rw [← atSite]
  change ((Equiv.sumCongr (chart b h (workWidth K b)) (Fintype.equivFin _)).trans
      finSumFinEquiv ((placement K h two w).symm ((placement K h two w)
        (.inl ⟨(node,s),localChart K b two s (.inl d)⟩)))).val = _
  rw [Equiv.symm_apply_apply]
  change (chart b h (workWidth K b) ⟨(node,s),localChart K b two s (.inl d)⟩).val = _
  rw [chart_val,localChart_site_val]

def columnBank {b : ℕ} (h : ℕ) (w : ColumnWork b) : Ket (ResourceBank h w) :=
  fun v => ∏ node, resource w (fun q => v (node,q))

/-- On the exact parent layout all active resources carry the checked
signed cosets. Both the unread online ports and the preparation scratch
remain zero. -/
theorem placement_exact {b : ℕ} (K h : ℕ) (two : 2 ≤ K) (w : ColumnWork b) :
    relabel (placement K h two w)
      (tensor (productKet (fun i : Slot b h => paddedTarget K b two i.2))
        (basis (fun _ : IdleBank h w => false))) =
    tensor (columnBank h w) (basis (fun _ : Private K b h => false)) := by
  classical
  funext v
  let coset (i : Slot b h) := SumCoset.signed (Size b+1) i.2.2.val
    (fun d => v (.inl (i.1,siteWire w i.2 d)))
  let priv (i : Slot b h) := ∀ j : LocalWork K b i.2, v (.inr ⟨i,j⟩) = false
  let idle (node : Nodes b h) := ∀ j : Idle w, v (.inl (node,j.val)) = false
  have lc (i : Slot b h) : paddedTarget K b two i.2
      (fun q => v (placement K h two w (.inl ⟨i,q⟩))) = if priv i then coset i else 0 := by
    change cleanInput (SumCoset.signed (Size b+1) i.2.2.val)
      (fun q => v (placement K h two w (.inl ⟨i,localChart K b two i.2 q⟩))) = _
    obtain ⟨node,s⟩ := i
    simp only [cleanInput,placement_private,placement_site,coset,priv,Function.comp_def]
  have ic : (basis (fun _ : IdleBank h w => false))
      (fun q => v (placement K h two w (.inr q))) = if ∀ n, idle n then 1 else 0 := by
    simp only [basis,funext_iff]
    have eq : (∀ x : IdleBank h w, v (placement K h two w (.inr x)) = false) ↔ ∀ n, idle n :=
      ⟨fun z n j => z (n,j), fun z x => z x.1 x.2⟩
    simp only [eq]
  have pc : (basis (fun _ : Private K b h => false)) (fun q => v (.inr q)) =
      if ∀ i, priv i then 1 else 0 := by
    simp only [basis,funext_iff]
    have eq : (∀ x : Private K b h, v (.inr x) = false) ↔ ∀ i, priv i :=
      ⟨fun z i j => z ⟨i,j⟩, fun z x => z x.1 x.2⟩
    simp only [eq]
  have rc (n : Nodes b h) : resource w (fun q => v (.inl (n,q))) =
      if idle n then (∏ s : Site b, coset (n,s)) else 0 := by
    have check : (∀ q : Resource w, isSite q = false → v (.inl (n,q)) = false) ↔ idle n := by
      constructor
      · intro z j
        apply z
        cases i : isSite j.val
        · rfl
        · exact (j.property ((isSite_iff w j.val).mp i)).elim
      · intro z q hq
        exact z ⟨q,fun m => by have t := (isSite_iff w q).mpr m; simp [hq] at t⟩
    simp only [resource_sites,check,Fintype.prod_prod_type]
    rfl
  simp only [relabel,tensor,productKet,Function.comp_def,columnBank,lc,ic,pc,rc]
  by_cases hIdle : ∀ n, idle n
  · by_cases hPrivate : ∀ i, priv i
    · simp [hIdle,hPrivate,Fintype.prod_prod_type]
    · obtain ⟨i,no⟩ := not_forall.mp hPrivate
      have zero : (∏ x : Slot b h, if priv x then coset x else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right no)
      rw [zero,ite_eq_right hPrivate,zero_mul,mul_zero]
  · simp only [hIdle,ite_false,mul_zero]
    obtain ⟨n,no⟩ := not_forall.mp hIdle
    have zero : (∏ x, if idle x then ∏ s : Site b, coset (x,s) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ n) (ite_eq_right no)
    rw [zero,zero_mul]

/-- Attach the actual emitted child program to its parent's online layout.
The extra idle ports have no gates. -/
def placeEmitted {b : ℕ} (K h : ℕ) (two : 2 ≤ K) (w : ColumnWork b)
    (p : Program (Fin (bankWidth b h (workWidth K b)))) :
    Program (ResourceBank h w ⊕ Private K b h) :=
  let e := (Equiv.sumCongr (chart b h (workWidth K b)).symm (Equiv.refl (IdleBank h w))).trans
    (placement K h two w)
  (parallel p ([] : Program (IdleBank h w))).map (Layer.rename e.toEmbedding)

theorem placeEmitted_depth {b : ℕ} (K h : ℕ) (two : 2 ≤ K) (w : ColumnWork b)
    (p : Program (Fin (bankWidth b h (workWidth K b)))) :
    depth (placeEmitted K h two w p) = depth p := by
  have d : depth (parallel p ([] : Program (IdleBank h w))) = depth p :=
    (parallel_depth _ _).trans (max_zero _)
  simpa only [placeEmitted,depth,List.length_map] using d

/-- The gate list emitted at the terminal edge prepares exactly the
resource consumed by the proven supplied-coset radix column. -/
theorem placeEmitted_exact {b : ℕ} (K h : ℕ) (two : 2 ≤ K) (w : ColumnWork b)
    (p : Program (Fin (bankWidth b h (workWidth K b)))) (z : ℂ)
    (act : run p (basis (fun _ => false)) = z • relabel (chart b h (workWidth K b))
      (productKet (fun i : Slot b h => paddedTarget K b two i.2))) :
    run (placeEmitted K h two w p) (basis (fun _ => false)) =
      z • tensor (columnBank h w) (basis (fun _ : Private K b h => false)) := by
  let c := chart b h (workWidth K b)
  let c' := placement K h two w
  let e := (Equiv.sumCongr c.symm (Equiv.refl (IdleBank h w))).trans c'
  change run ((parallel p ([] : Program (IdleBank h w))).map (Layer.rename e.toEmbedding))
    (basis (fun _ => false)) = _
  rw [← relabel_zero_basis e,rename_run,← tensor_zero_basis,parallel_run,run_nil,act,
    ← placement_exact K h two w]
  funext v
  simp [relabel,tensor,e,c',c,Function.comp_def,Pi.smul_apply,smul_eq_mul,mul_assoc]

/-- The gate bytes selected at the terminal edge supply the proven
online resource after extending the layout with gate-free idle wires. -/
theorem emittedBank_onColumn {b : ℕ} (K h : ℕ) (two : 2 ≤ K) (w : ColumnWork b)
    (machine : Transducer) (t : Input) (ready : EmitsBank machine t K b h two) :
    ∃ (p : Program (Fin (bankWidth b h (workWidth K b)))) (z : ℂ),
      CircuitCode.read (machine.output t).toList = some ⟨_,p⟩ ∧ ‖z‖ = 1 ∧
      depth (placeEmitted K h two w p) ≤ Manuscript.depthBound ∧
      run (placeEmitted K h two w p) (basis (fun _ => false)) =
        z • tensor (columnBank h w) (basis (fun _ : Private K b h => false)) := by
  obtain ⟨p,z,decode,dep,unitPhase,act⟩ := ready
  exact ⟨p,z,decode,unitPhase, by rwa [placeEmitted_depth], placeEmitted_exact K h two w p z act⟩

open ShorCountScale ShorCountFixedWidth in
/-- Read the node, test, probe and word coordinates from source queries.
The level determines the stride and reserved child workspace. -/
@[no_expose] def sitePortQuery (F A E : ℕ) (level node test probe row bit : Query) : Query :=
  let rooms := Query.reindex (childWorkspaceQuery F A E) level
  let siteCount := Query.reindex (siteCountQuery F) level
  let probeCount := Query.reindex (probeCountQuery F) level
  let localOffset := Query.arithAt .add
    (Query.arithAt .mul (Query.arithAt .add probe (ShorProductCandidateTape.smallConstant 1)) row) bit
  .arithAt .add (.arithAt .mul (.arithAt .mul siteCount rooms) node)
    (.arithAt .add (.arithAt .mul rooms (.arithAt .add (.arithAt .mul probeCount test) probe)) localOffset)

open ShorCountScale ShorCountFixedWidth in
/-- The arithmetic source query addresses exactly the semantically live
signed-coset port. The idle numbering is irrelevant to the address. -/
theorem sitePortQuery_eval (F A E h : ℕ) (posF : 0 < F)
    (two : 2 ≤ widthExponent F A E) (level node test probe row bit : Query)
    (t : Input) (large : 2 ≤ t.length) (i : ℕ) (fit : level.eval t i ≤ t.length.log2)
    (w : ColumnWork (radixDigits F t.length (level.eval t i)))
    (p : Nodes (radixDigits F t.length (level.eval t i)) h)
    (s : Site (radixDigits F t.length (level.eval t i)))
    (d : WeightProbe.Coset (Size (radixDigits F t.length (level.eval t i))) s.2.val)
    (pn : node.eval t i = p.val) (sj : test.eval t i = s.1.val) (sk : probe.eval t i = s.2.val)
    (dr : row.eval t i = d.1.val) (db : bit.eval t i = d.2.val) :
    (sitePortQuery F A E level node test probe row bit).eval t i =
      (chartWithIdle (widthExponent F A E) h two w (.inl (p,siteWire w s d))).val := by
  let b := radixDigits F t.length (level.eval t i)
  have width : levelScale F t.length (level.eval t i+1) = scale b := by
    change 2^(2*b) = (2^b)^2
    rw [← pow_mul,Nat.mul_comm]
  rw [chartWithIdle_site_val]
  simp only [sitePortQuery,Query.eval,Arith.eval,pn,sj,sk,dr,db,ShorProductCandidateTape.smallConstant_eval
    1 t i (by decide),siteCountQuery_eval F posF t large _ fit,childWorkspaceQuery_eval F A E posF t large _ fit,
    probeCountQuery_eval F posF t large _ fit,width]
  rfl

end
end DepthReduction.Uniform.ShorCountTerminalPlacement

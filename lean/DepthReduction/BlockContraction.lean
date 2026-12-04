module

public import DepthReduction.ReceiverSupport

/-! # Contracting the native triangular shear against the emitted switch graph

Each switch is counted at its actual occurrence in the block. Its default
graph is prepared once; a selector read from an internal Bell or data-exit
record contributes the matching difference at that occurrence.
-/

@[expose] public section
namespace DepthReduction.Pairing.Preparation
open Bank Circuit Slots Shear SlotSupport
variable {W : Type} [DecidableEq W] (cut : W → Bool) (ls rs : List (OldSite W))

private theorem phase_add (a b : Bool) : phase (xor a b) = phase a * phase b := by
  cases a <;> cases b <;> norm_num [phase]

private theorem delta (a b c : Bool) : phase (xor a b && c) = phase (a && c) * phase (b && c) := by
  cases a <;> cases b <;> cases c <;> norm_num [phase]

private theorem listProd (xs : List α) (f : α → ℂ) :
    (xs.map f).prod = ∏ i : Fin xs.length, f (xs.get i) := by
  rw [← List.prod_ofFn]
  congr 1
  change xs.map f = List.ofFn (f ∘ xs.get)
  rw [← List.map_ofFn,List.ofFn_get]

private theorem selected_product (ss : List Switch) (test : Wire → Bool) (x : Wire → Bool) :
    phase (PreparationGraph.bit (selected ss test) x) =
      ∏ i : Fin ss.length, if test (ss.get i).control then phase (PreparationGraph.bit (ss.get i).difference x) else 1 := by
  rw [← listProd ss (fun sw => if test sw.control then phase (PreparationGraph.bit sw.difference x) else 1)]
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    cases h : test s.control
    · simpa [selected,h] using ih
    · simpa [selected,h,PreparationGraph.bit_append,phase_add] using
        congrArg (phase (PreparationGraph.bit s.difference x) * ·) ih

/-- The part controlled by a post-Hadamard internal record. -/
def tappedSwitch (r : Wire → Bool) (w : Wire) := (tap w).any r

private theorem collect_taps (ss : List Switch) (r x : Wire → Bool) :
    (∏ e : Early ss, phase (PreparationGraph.bit (selected ss (fun w => decide (tap w = some e.val))) x && r e.val)) =
      phase (PreparationGraph.bit (selected ss (tappedSwitch r)) x) := by
  classical
  let f (e : Early ss) (i : Fin ss.length) : ℂ :=
    if tap (ss.get i).control = some e.val ∧ r e.val then phase (PreparationGraph.bit (ss.get i).difference x) else 1
  have row (e : Early ss) : phase (PreparationGraph.bit (selected ss (fun w => decide (tap w = some e.val))) x && r e.val) =
      ∏ i, f e i := by
    cases h : r e.val
    · simp [h,f,phase]
    · simp only [h,Bool.and_true,selected_product,f,and_true]
      simp
  simp only [row,selected_product]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  let sw := ss.get i
  have single (c : Wire) (v : ℂ) (has : ∀ q, tap c = some q → q ∈ earlyNames ss) :
      (∏ e : Early ss, if tap c = some e.val ∧ r e.val then v else 1) =
        if tappedSwitch r c then v else 1 := by
    cases ht : tap c with
    | none => simp [ht,tappedSwitch]
    | some q =>
      let k : Early ss := ⟨q,has q ht⟩
      have eq (e : Early ss) : (q = e.val) ↔ k = e := by simp [k,Subtype.ext_iff]
      have val (e : Early ss) : (if tap c = some e.val ∧ r e.val then v else 1) =
          if e = k then (if r q then v else 1) else 1 := by
        by_cases hit : e=k
        · subst e; simp [ht,k]
        · simp [ht,eq e,Ne.symm hit,hit]
      simp only [ht] at val
      simp only [val]
      simp [tappedSwitch,ht]
  exact single sw.control _ (fun q h => List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨sw,ss.get_mem i,h⟩))

theorem moved_involution (ss : List Switch) (es : PreparationGraph.Edges Wire) (ambient : Finset Wire) :
    Function.Involutive (moved ss es ambient) := by
  intro v; funext q; cases q with
  | inl k => rfl
  | inr e => simp [moved]

/-- The normalized Hadamard kernel changes by exactly the product of the
matching differences switched by the actual internal readouts. -/
theorem shear_coefficient (ss : List Switch) (es : PreparationGraph.Edges Wire) (ambient : Finset Wire)
    (r x : Wire → Bool) :
    let rawName := name ss es ambient
    coefficient (moved ss es ambient (x ∘ rawName)) (r ∘ rawName) =
      coefficient (x ∘ rawName) (r ∘ rawName) * phase (PreparationGraph.bit (selected ss (tappedSwitch r)) x) := by
  dsimp only
  rw [← collect_taps]
  let n := name ss es ambient
  let rest := ∏ q : ReadWire ss es ambient, scale * phase (x (n (.inl q)) && r (n (.inl q)))
  simp only [coefficient]
  conv_lhs => rw [Fintype.prod_sum_type]
  conv_rhs => lhs; rw [Fintype.prod_sum_type]
  change rest * (∏ e : Early ss, scale * phase (xor (x e.val)
    (eval (rows ss e) (x ∘ Subtype.val)) && r e.val)) =
      (rest * (∏ e : Early ss, scale * phase (x e.val && r e.val))) * _
  rw [mul_assoc]
  apply congrArg (rest * ·)
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro e _
  rw [selected_value,delta,mul_assoc]

noncomputable def physicalWord (z : PaperRaw cut ls rs → Bool) (w : Wire) : Bool := by
  classical
  exact if h : ∃ q, paperName cut ls rs q = w then z h.choose else false

theorem physicalWord_named (z : PaperRaw cut ls rs → Bool) :
    physicalWord cut ls rs z ∘ paperName cut ls rs = z := by
  funext q
  have h : ∃ p, paperName cut ls rs p = paperName cut ls rs q := ⟨q,rfl⟩
  simp [physicalWord,h,(raw_injective cut ls rs h.choose_spec)]

noncomputable abbrev movePaper := moved (blockSwitches cut ls rs) (defaultEdges cut ls rs) (readouts cut ls rs)

noncomputable def mergedWord (v : Wire → Bool) : Wire → Bool :=
  let src := fun p : Port cut ls rs => p.1
  physicalWord cut ls rs (movePaper cut ls rs (merge src (v ∘ names cut ls rs)))

private theorem late_merge (v : Wire → Bool) (q : Late (blockSwitches cut ls rs)) :
    merge (fun p : Port cut ls rs => p.1) (v ∘ names cut ls rs) (.inl (.inl q)) = v q.val := by
  have eq := merge_named cut ls rs v (.inl (.inl q))
  change _ = xor (v q.val) (Junction.parity ((recipients cut ls rs q.val).map _)) at eq
  have noTap := late_untapped cut ls rs q
  have empty (w : Wire) (hw : tap w = none) : recipients cut ls rs w = [] := by
    cases w <;> simp_all [tap,recipients]
  rw [empty q.val noTap] at eq
  exact eq.trans (by simp [Junction.parity])

theorem merged_station (v : Wire → Bool) (w : Wire) (hw : w ∈ lateNames (blockSwitches cut ls rs)) :
    mergedWord cut ls rs v w = v w := by
  let q : Late (blockSwitches cut ls rs) := ⟨w,hw⟩
  exact (congrFun (physicalWord_named cut ls rs _) (.inl (.inl q))).trans (late_merge cut ls rs v q)

theorem merged_early (v : Wire → Bool) (s : OldSite W) (hs : s ∈ ls) (nd : (ls.map OldSite.id).Nodup)
    (sub : List (Fin s.axes.length)) (hsub : sub ∈ SiteCompiler.subsets s.axes.length)
    (j : Fin (2^s.axes.length)) :
    mergedWord cut ls rs v (.early s.id (sub.map Fin.val) j none) =
      eval (earlyEndpoint s (blockSwitches cut ls rs) (destinations cut s rs) (sub.map Fin.val) j).expand v := by
  let st := blockSwitches cut ls rs
  let key := Wire.early s.id (sub.map Fin.val) j none
  let src := fun p : Port cut ls rs => p.1
  let base := merge src (v ∘ names cut ls rs)
  obtain ⟨q,hq⟩ := has_early cut ls rs s hs sub hsub j
  have named := congrFun (physicalWord_named cut ls rs (movePaper cut ls rs base)) q
  change mergedWord cut ls rs v (paperName cut ls rs q) = movePaper cut ls rs base q at named
  rw [hq] at named
  rw [named,left_endpoint cut ls rs v s hs nd sub j q hq]
  by_cases he : key ∈ earlyNames st
  · let e : Early st := ⟨key,he⟩
    have same : q = .inr e := raw_injective cut ls rs hq
    subst q
    change xor (base (.inr e)) (eval (rows st e) (fun l => base (.inl (.inl l)))) =
      xor (base (.inr e)) _
    apply congrArg (xor _)
    have late : (fun l : Late st => base (.inl (.inl l))) = v ∘ Subtype.val :=
      funext (fun l => late_merge cut ls rs v l)
    rw [late]
    exact selected_value st e v
  · have none : selected st (fun w => decide (tap w = some key)) = [] := by
      unfold selected
      rw [List.filter_eq_nil_iff.mpr ?_]; rfl
      intro sw hw on
      exact he (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨sw,hw,of_decide_eq_true on⟩))
    have stable : movePaper cut ls rs base q = base q := by
      cases q with
      | inl p => rfl
      | inr e =>
        change e.val = key at hq
        exact False.elim (he (hq ▸ e.property))
    change movePaper cut ls rs base q = xor (base q) (PreparationGraph.bit (selected st _) v)
    rw [stable,none]
    simp [PreparationGraph.bit,Junction.parity]

/-- On an arbitrary raw resource, the normalized native readout equals the
adaptive graph measurement. The external diagonal is given on the graph
coordinates before the shear. -/
theorem graph_contraction (r : Wire → Bool) (external ψ : Ket (PaperRaw cut ls rs)) :
    let ss := blockSwitches cut ls rs
    let nm := paperName cut ls rs
    transform (fun w => external (movePaper cut ls rs w) * blockAmplitude cut ls rs ψ w) (r ∘ nm) =
      ∑ z : PaperRaw cut ls rs → Bool,
        let x := physicalWord cut ls rs z
        external z * phase (PreparationGraph.bit (defaultEdges cut ls rs ++ selected ss (tappedSwitch r)) x) *
          ψ z * coefficient z (r ∘ nm) := by
  dsimp only
  let ss := blockSwitches cut ls rs
  let es := defaultEdges cut ls rs
  let raw := readouts cut ls rs
  let move := movePaper cut ls rs
  let nm := paperName cut ls rs
  let perm := (moved_involution ss es raw).toPerm _
  rw [transform_sum]
  rw [←Equiv.sum_comp perm (fun w => (external (move w) * blockAmplitude cut ls rs ψ w) * coefficient w (r ∘ nm))]
  apply Finset.sum_congr rfl; intro z _
  let x := physicalWord cut ls rs z
  have hx : x ∘ nm = z := physicalWord_named cut ls rs z
  have undo : move (perm z) = z := moved_involution ss es raw z
  have hc := shear_coefficient ss es raw r x
  change coefficient (move (x ∘ nm)) (r ∘ nm) = coefficient (x ∘ nm) (r ∘ nm) * _ at hc
  rw [hx] at hc
  have hg := graph_value ss es raw x
  change GraphPhase.phase _ _ (x ∘ nm) = _ at hg
  rw [hx] at hg
  change (external (move (perm z)) * (GraphPhase.phase _ _ (move (perm z)) * ψ (move (perm z)))) * coefficient (move z) (r ∘ nm) = _
  rw [undo,hc,hg,PreparationGraph.bit_append,phase_add]
  unfold x at *
  ring

set_option synthInstance.maxSize 2048 in
/-- The physical default-CZ/shear/slot circuit, its parity-dependent
diagonal and a native Hadamard clock. The measured slot word must agree on
all receiving copies. In a supported word every tapped switch uses the
measured internal selector to choose its actual graph difference. -/
theorem slotted_contraction (r : Wire → Bool) (external ψ : Ket (PaperRaw cut ls rs)) :
    let src := fun p : Port cut ls rs => p.1
    let obs := r ∘ names cut ls rs
    let ss := blockSwitches cut ls rs
    run (parallel [SignedCube.uniformLayer] []) (fun z =>
      external (movePaper cut ls rs (merge src (z ∘ Sum.inl))) *
        run (slottedPaper cut ls rs) (cleanInput (cleanInput ψ)) z)
      (Sum.elim obs (fun _ => false)) =
      if agrees src obs then
        ∑ z : PaperRaw cut ls rs → Bool,
          let v := physicalWord cut ls rs z
          external z * phase (PreparationGraph.bit (defaultEdges cut ls rs ++ selected ss (tappedSwitch r)) v) *
            ψ z * coefficient z (r ∘ paperName cut ls rs)
      else 0 := by
  dsimp only
  let src := fun p : Port cut ls rs => p.1
  let obs := r ∘ names cut ls rs
  have h := congrFun (prepared_cut cut ls rs ψ (fun w => external (movePaper cut ls rs w)))
    (Sum.elim obs (fun _ => false))
  apply h.trans
  simp only [cleanInput,Sum.elim_inr,implies_true,ite_true,repeated]
  change (if agrees src obs then transform _ (r ∘ paperName cut ls rs) else 0) = _
  rw [graph_contraction]


end DepthReduction.Pairing.Preparation

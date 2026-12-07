module

public import DepthReduction.Uniform.ShorResidueSourceLookup
public import DepthReduction.Uniform.ShorCountTreePorts
public import DepthReduction.Exact.PlacedReversibleRows
public import DepthReduction.Exact.VasconcelosWideFamily

/-! # Phase-one reversible residue site on a fixed balanced-count layout -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open Circuit CircuitCode NativeBank ShorUniform ShorWeightedCopy ShorParityEmit ShorCountTree
open Exact ShorModExp ShorProductExtensionPacking
open Manuscript.Pair (placeProg placeProg_run placeProg_depth placeEquiv)
open VasconcelosWideCircuit (relabel_basis)
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

theorem residuePlaced_basis {A B : Type} [DecidableEq A] [DecidableEq B]
    (e : A ↪ B) (p : Program A) (x y : B → Bool)
    (action : run p (basis (x ∘ e)) = basis (y ∘ e))
    (off : ∀ b, b ∉ Set.range e → y b = x b) :
    run (placeProg e p) (basis x) = basis y := by
  classical
  have lift (z : B → Bool) : relabel (placeEquiv e)
      (tensor (basis (z ∘ e)) (basis (fun b : Manuscript.Pair.PlaceOut e => z b.val))) = basis z := by
    rw [← tensor_basis,relabel_basis]
    congr 1
    funext w
    obtain ⟨b,rfl⟩ := (placeEquiv e).surjective w
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    rcases b with b|b <;> simp
  rw [← lift x,placeProg_run,action,← lift y]
  congr 3
  funext b
  exact (off b.val b.property).symm

theorem residueScatter_basis {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (src : B → Option A) (x : A ⊕ B → Bool) :
    run [Scatter.layer src] (basis x) = basis (Scatter.copyWord src x) := by
  funext y
  have test : Scatter.copyWord src y = x ↔ y = Scatter.copyWord src x :=
    ⟨fun e => by rw [← e,Scatter.copy_twice],fun e => by rw [e,Scatter.copy_twice]⟩
  rw [run_singleton,Scatter.layer_act]
  unfold basis
  rw [test]

abbrev siteOccurrences (src : Source) := src.exponentWidth*occurrenceBlock src
abbrev siteHeight (src : Source) := paddedHeight (siteOccurrences src)
abbrev SiteLogical (src : Source) := Fin src.exponentWidth ⊕ Fin (lookupColumns src)
abbrev SitePrivate (src : Source) := Wires (siteHeight src) ⊕ (Fin (lookupCells src) ⊕ Fin (lookupCells src))
abbrev SiteFrame (src : Source) := SiteLogical src ⊕ SitePrivate src

def siteOrigins (src : Source) (i : Fin (oddBankSize src.crtBound)) :
    Fin (siteOccurrences src) → Option (Fin src.exponentWidth) :=
  rowOrigin (block := occurrenceBlock src) (fun j : Fin src.exponentWidth => sourceWeight src i.val j.val)

def siteOccurrencesWord (src : Source) (i : Fin (oddBankSize src.crtBound)) (x : Fin src.exponentWidth → Bool) :
    Fin (siteOccurrences src) → Bool :=
  fun k => ((siteOrigins src i k).map x).getD false

def siteWeightWire (src : Source) (j : Fin (siteOccurrences src)) : Wires (siteHeight src) :=
  inputWire (siteHeight src) (Fin.castLE (paddedHeight_fits _) j)

theorem siteWeightWire_injective (src : Source) : Function.Injective (siteWeightWire src) :=
  (inputWire_injective _).comp (Fin.castLE_injective _)

def siteScatterPorts (src : Source) :
    (Fin src.exponentWidth ⊕ Fin (siteOccurrences src)) ↪ SiteFrame src where
  toFun := Sum.elim (fun j => .inl (.inl j)) (fun j => .inr (.inl (siteWeightWire src j)))
  inj' := by
    intro a b eq
    rcases a with a|a <;> rcases b with b|b
    · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj eq))
    · cases eq
    · cases eq
    · exact congrArg Sum.inr (siteWeightWire_injective src (Sum.inl.inj (Sum.inr.inj eq)))

noncomputable def siteScatterClock (src : Source) (i : Fin (oddBankSize src.crtBound)) :
    Layer (Fin (copyWidth src)) :=
  Classical.choose (emitSourceScatter_roundtrip src i)

theorem siteScatterClock_emit (src : Source) (i : Fin (oddBankSize src.crtBound)) :
    read (indexedOutput 1 emitSourceScatter src.tape i.val).toList =
      some ⟨copyWidth src,[siteScatterClock src i]⟩ := by
  have dec := (Classical.choose_spec (emitSourceScatter_roundtrip src i)).2.1
  change (layerCode (copyWidth src) (rowRecords (occurrenceBlock src)
    (fun j : Fin src.exponentWidth => sourceWeight src i.val j.val))).decode =
      some [siteScatterClock src i] at dec
  rw [emitSourceScatter_output,Input.toList_ofList,read_bits,dec]
  rfl

noncomputable def siteScatter (src : Source) (i : Fin (oddBankSize src.crtBound)) : Program (SiteFrame src) :=
  placeProg ((finSumFinEquiv : Fin src.exponentWidth ⊕ Fin (siteOccurrences src) ≃
      Fin (copyWidth src)).symm.toEmbedding.trans (siteScatterPorts src)) [siteScatterClock src i]

theorem siteScatter_depth (src : Source) (i : Fin (oddBankSize src.crtBound)) :
    depth (siteScatter src i) = 1 := by rw [siteScatter,placeProg_depth]; rfl

def siteTreePorts (src : Source) : Wires (siteHeight src) ↪ SiteFrame src :=
  Function.Embedding.inl.trans Function.Embedding.inr

noncomputable def siteCounter (src : Source) : Program (SiteFrame src) :=
  placeProg (siteTreePorts src) (ShorCountTree.program (siteHeight src))

theorem siteCounter_depth (src : Source) :
    depth (siteCounter src) ≤ 7+13*siteHeight src := by
  rw [siteCounter,placeProg_depth]
  exact ShorCountTree.program_depth _

def siteRootIndex (src : Source) (r : Fin (lookupRows src)) : Fin (size (siteHeight src)+1) :=
  Fin.castLE (Nat.succ_le_succ (paddedHeight_fits _)) r

def siteBroadcastPorts (src : Source) : (Fin (lookupRows src) ⊕ Fin (lookupCells src)) ↪ SiteFrame src where
  toFun := Sum.elim (fun r => .inr (.inl (.inl (siteRootIndex src r))))
    (fun j => .inr (.inr (.inl j)))
  inj' := by
    intro a b eq
    rcases a with a|a <;> rcases b with b|b
    · exact congrArg Sum.inl (Fin.castLE_injective _ (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj eq))))
    · cases Sum.inr.inj eq
    · cases Sum.inr.inj eq
    · exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj eq)))

def siteBroadcastOrigin (src : Source) : Fin (lookupCells src) → Option (Fin (lookupRows src)) :=
  fun j => some (((finProdFinEquiv : Fin (lookupRows src) × Fin (lookupColumns src) ≃ Fin (lookupCells src)).symm j).1)

noncomputable def siteBroadcast (src : Source) : Program (SiteFrame src) :=
  placeProg (siteBroadcastPorts src) [Scatter.layer (siteBroadcastOrigin src)]

theorem siteBroadcast_depth (src : Source) : depth (siteBroadcast src) = 1 := by
  rw [siteBroadcast,placeProg_depth]
  rfl

def siteLookupPorts (src : Source) : SourceWires (lookupCells src) (lookupRows src) (lookupColumns src) ↪
    SiteFrame src where
  toFun := Sum.elim (fun j => .inr (.inr (.inl j)))
    (Sum.elim (fun j => .inl (.inr j)) (fun j => .inr (.inr (.inr j))))
  inj' := by
    intro a b eq
    rcases a with a|(a|a) <;> rcases b with b|(b|b)
    · exact congrArg Sum.inl (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj eq)))
    · cases eq
    · cases Sum.inr.inj (Sum.inr.inj eq)
    · cases eq
    · exact congrArg (fun x => Sum.inr (Sum.inl x)) (Sum.inr.inj (Sum.inl.inj eq))
    · cases eq
    · cases Sum.inr.inj (Sum.inr.inj eq)
    · cases eq
    · exact congrArg (fun x => Sum.inr (Sum.inr x)) (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj eq)))

noncomputable def siteLookup (src : Source) (i : Fin (oddBankSize src.crtBound)) : Program (SiteFrame src) :=
  placeProg ((layout (lookupCells src) (lookupRows src) (lookupColumns src)).symm.toEmbedding.trans
    (siteLookupPorts src)) (residueLookupProgram src i)

theorem siteLookup_depth (src : Source) (i : Fin (oddBankSize src.crtBound)) : depth (siteLookup src i) = 5 := by
  rw [siteLookup,placeProg_depth]
  exact (emitResidueLookup_roundtrip src i).2.1

def siteWord {src : Source} (x : Fin src.exponentWidth → Bool) (out : Fin (lookupColumns src) → Bool)
    (tree : Wires (siteHeight src) → Bool) (flags : Fin (lookupCells src) → Bool) :
    SiteFrame src → Bool :=
  Sum.elim (Sum.elim x out) (Sum.elim tree (Sum.elim flags (fun _ => false)))

private theorem startWord_off (d : ℕ) (x : Fin (size d) → Bool) (a : Wires d)
    (off : a ∉ Set.range (inputWire d)) :
    startWord d (assignment d x) a = false := by
  induction d with
  | zero =>
    rcases a with q|(q|q)
    · rfl
    · exact False.elim (off ⟨⟨0,by decide⟩,by cases q; rfl⟩)
    · rfl
  | succ d ih =>
    rcases a with q|((q|q)|q)
    · rfl
    · apply ih
      intro h
      obtain ⟨j,rfl⟩ := h
      apply off
      refine ⟨j.castAdd (size d),?_⟩
      simp only [inputWire,Fin.val_castAdd,dite_eq_left j.isLt]
    · apply ih
      intro h
      obtain ⟨j,rfl⟩ := h
      apply off
      refine ⟨j.natAdd (size d),?_⟩
      have outside : ¬size d+j.val < size d := by omega
      simp only [inputWire,Fin.val_natAdd,dite_eq_right outside,Nat.add_sub_cancel_left]
    · rfl

private theorem paddedStart_off {n : ℕ} (x : Fin n → Bool) (w : Wires (paddedHeight n))
    (off : w ∉ Set.range (fun j : Fin n => inputWire (paddedHeight n) (Fin.castLE (paddedHeight_fits n) j))) :
    startWord (paddedHeight n) (paddedAssignment x) w = false := by
  by_cases hit : w ∈ Set.range (inputWire (paddedHeight n))
  · obtain ⟨j,rfl⟩ := hit
    rw [paddedInputWire_value,zeroPad,dite_eq_right]
    intro h
    exact off ⟨⟨j.val,h⟩,rfl⟩
  · exact startWord_off _ _ _ hit

private theorem weightsWord (src : Source) (i : Fin (oddBankSize src.crtBound))
    (x : Fin src.exponentWidth → Bool) :
    Scatter.copyWord (siteOrigins src i) (Sum.elim x (fun _ => false)) =
      Sum.elim x (siteOccurrencesWord src i x) := by
  funext q
  rcases q with q|q
  · rfl
  · change xor false (((siteOrigins src i q).map x).getD false) =
      ((siteOrigins src i q).map x).getD false
    exact Bool.false_xor _

theorem siteScatter_basis (src : Source) (i : Fin (oddBankSize src.crtBound))
    (x : Fin src.exponentWidth → Bool) (y : Fin (lookupColumns src) → Bool) :
    run (siteScatter src i) (basis (siteWord x y (fun _ => false) (fun _ => false))) =
      basis (siteWord x y (startWord _ (paddedAssignment (siteOccurrencesWord src i x))) (fun _ => false)) := by
  let e : Fin src.exponentWidth ⊕ Fin (siteOccurrences src) ≃ Fin (copyWidth src) := finSumFinEquiv
  let z := siteWord x y (fun _ => false) (fun _ => false)
  let v := siteWord x y (startWord _ (paddedAssignment (siteOccurrencesWord src i x))) (fun _ => false)
  change run (placeProg (e.symm.toEmbedding.trans (siteScatterPorts src)) _) (basis z) = basis v
  apply residuePlaced_basis
  · have hin : z ∘ (e.symm.toEmbedding.trans (siteScatterPorts src)) =
        (Sum.elim x (fun _ => false)) ∘ e.symm := by
      funext a
      obtain ⟨q,rfl⟩ := e.surjective a
      rw [Function.comp_apply,Function.comp_apply]
      change z (siteScatterPorts src (e.symm (e q))) = Sum.elim x (fun _ => false) (e.symm (e q))
      rw [Equiv.symm_apply_apply]
      rcases q with q|q <;> rfl
    have hout : v ∘ (e.symm.toEmbedding.trans (siteScatterPorts src)) =
        (Sum.elim x (siteOccurrencesWord src i x)) ∘ e.symm := by
      funext a
      obtain ⟨q,rfl⟩ := e.surjective a
      rw [Function.comp_apply,Function.comp_apply]
      change v (siteScatterPorts src (e.symm (e q))) =
        Sum.elim x (siteOccurrencesWord src i x) (e.symm (e q))
      rw [Equiv.symm_apply_apply]
      rcases q with q|q
      · rfl
      · exact (paddedInputWire_value _ _).trans (dite_eq_left q.isLt)
    rw [hin,hout,← relabel_basis,← relabel_basis]
    have law := (Classical.choose_spec (emitSourceScatter_roundtrip src i)).2.2.2
    change run [siteScatterClock src i] (relabel e (basis (Sum.elim x (fun _ => false)))) = _
    have eq := law (basis (Sum.elim x (fun _ => false)))
    change run [siteScatterClock src i] (relabel e (basis (Sum.elim x (fun _ => false)))) =
      relabel e (run [Scatter.layer (siteOrigins src i)] (basis (Sum.elim x (fun _ => false)))) at eq
    rw [eq,residueScatter_basis,weightsWord]
  · intro j off
    rcases j with (j|j)|(j|(j|j))
    · rfl
    · rfl
    · apply paddedStart_off
      rintro ⟨k,rfl⟩
      exact off ⟨e (.inr k),by change siteScatterPorts src (e.symm (e _)) = _; rw [Equiv.symm_apply_apply]; rfl⟩
    · rfl
    · rfl

theorem siteCounter_basis (src : Source) (u : Assignment (siteHeight src))
    (x : Fin src.exponentWidth → Bool) (y : Fin (lookupColumns src) → Bool) :
    run (siteCounter src) (basis (siteWord x y (startWord _ u) (fun _ => false))) =
      basis (siteWord x y (readyWord _ u) (fun _ => false)) := by
  unfold siteCounter
  apply residuePlaced_basis
  · exact ShorCountTree.program_basis _ _
  · intro j off
    rcases j with (j|j)|(j|(j|j))
    · rfl
    · rfl
    · exact False.elim (off ⟨j,rfl⟩)
    · rfl
    · rfl

def siteFlags {src : Source} (u : Assignment (siteHeight src)) (j : Fin (lookupCells src)) : Bool :=
  (readyWord _ u) (.inl (siteRootIndex src
    ((finProdFinEquiv : Fin (lookupRows src) × Fin (lookupColumns src) ≃ Fin (lookupCells src)).symm j).1))

theorem siteBroadcast_basis (src : Source) (u : Assignment (siteHeight src))
    (x : Fin src.exponentWidth → Bool) (y : Fin (lookupColumns src) → Bool) :
    run (siteBroadcast src) (basis (siteWord x y (readyWord _ u) (fun _ => false))) =
      basis (siteWord x y (readyWord _ u) (siteFlags u)) := by
  unfold siteBroadcast
  apply residuePlaced_basis
  · rw [residueScatter_basis]
    congr 1
    funext q
    rcases q with q|q
    · rfl
    · change xor false ((some ((finProdFinEquiv : Fin (lookupRows src) × Fin (lookupColumns src) ≃
          Fin (lookupCells src)).symm q).1).map _ |>.getD false) = _
      simp [siteFlags, siteWord, siteBroadcastPorts]
  · intro j off
    rcases j with (j|j)|(j|(j|j))
    · rfl
    · rfl
    · rfl
    · exact False.elim (off ⟨.inr j,rfl⟩)
    · rfl

@[no_expose] noncomputable def siteReady (src : Source) (i : Fin (oddBankSize src.crtBound)) :
    Program (SiteFrame src) :=
  siteScatter src i ++ siteCounter src ++ siteBroadcast src

@[no_expose] noncomputable def residueSite (src : Source) (i : Fin (oddBankSize src.crtBound)) :
    Program (SiteFrame src) :=
  siteReady src i ++ siteLookup src i ++ Inverse.compact (siteReady src i)

noncomputable def residueBit (src : Source) (i : Fin (oddBankSize src.crtBound))
    (x : Fin src.exponentWidth → Bool) (j : Fin (lookupColumns src)) : Bool :=
  (selectedProduct src.factor x % oddBankModulus src.crtBound
    (ShorCRTBankRank.sortedPermutation src.crtBound i)).testBit j.val

theorem siteFlags_onExponent (src : Source) (i : Fin (oddBankSize src.crtBound)) (x : Fin src.exponentWidth → Bool) :
    ∃ c : Fin (lookupRows src), c.val = WeightProbe.weight (siteOccurrencesWord src i x) ∧
      ∀ r : Fin (lookupRows src), ∀ j : Fin (lookupColumns src),
        siteFlags (paddedAssignment (siteOccurrencesWord src i x)) (finProdFinEquiv (r,j)) = decide (r = c) := by
  let n := WeightProbe.weight (siteOccurrencesWord src i x)
  have room : n < lookupRows src := by
    unfold n WeightProbe.weight lookupRows
    have le : (∑ j, (siteOccurrencesWord src i x j).toNat) ≤ ∑ j : Fin (siteOccurrences src), 1 :=
      Finset.sum_le_sum (fun j _ => Bool.toNat_le _)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.mul_one] at le
    exact Nat.lt_succ_of_le le
  refine ⟨⟨n,room⟩,rfl,?_⟩
  intro r j
  unfold siteFlags
  rw [Equiv.symm_apply_apply,readyWord_root,Exact.WeightFlagDecoder.oneHot]
  simp only [Fin.ext_iff,siteRootIndex,paddedAssignment_count]
  rfl

theorem siteLookup_basis (src : Source) (i : Fin (oddBankSize src.crtBound)) (x : Fin src.exponentWidth → Bool)
    (y : Fin (lookupColumns src) → Bool) :
    let u := paddedAssignment (siteOccurrencesWord src i x)
    run (siteLookup src i) (basis (siteWord x y (readyWord _ u) (siteFlags u))) =
      basis (siteWord x (fun j => xor (y j) (residueBit src i x j)) (readyWord _ u) (siteFlags u)) := by
  dsimp only
  unfold siteLookup
  apply residuePlaced_basis
  · let u := paddedAssignment (siteOccurrencesWord src i x)
    let e := layout (lookupCells src) (lookupRows src) (lookupColumns src)
    let before := Sum.elim (siteFlags u) y
    let out := fun j => xor (y j) (residueBit src i x j)
    let after := Sum.elim (siteFlags u) out
    let ext := Equiv.sumAssoc (Fin (lookupCells src)) (Fin (lookupColumns src)) (Fin (lookupCells src))
    have pack (b : Fin (lookupColumns src) → Bool) :
        relabel e (cleanOccurrences (basis (Sum.elim (siteFlags u) b))) =
          basis (siteWord x b (readyWord _ u) (siteFlags u) ∘
            (e.symm.toEmbedding.trans (siteLookupPorts src))) := by
      rw [cleanOccurrences_eq,Exact.PlacedReversibleRows.clean_basis,relabel_basis,relabel_basis]
      congr 1
      funext j
      obtain ⟨k,rfl⟩ := e.surjective j
      change ((Exact.PlacedReversibleRows.zeroExtend (Sum.elim (siteFlags u) b)) ∘ ext.symm) (e.symm (e k)) =
        siteWord x b (readyWord _ u) (siteFlags u) (siteLookupPorts src (e.symm (e k)))
      rw [Equiv.symm_apply_apply]
      rcases k with k|(k|k) <;> rfl
    have move := (emitResidueLookup_roundtrip src i).2.2 (basis before)
    rw [← pack y,← pack out, move]
    apply congrArg (fun ψ => relabel e (cleanOccurrences ψ))
    let f := maskedMove (r:=lookupRows src) (c:=lookupColumns src) (lookupMask src i)
    have inv : Function.Involutive f := by
      intro z
      funext q
      rcases q with q|q
      · rfl
      · simp only [f,maskedMove,Sum.elim_inr,Sum.elim_inl,Function.comp_apply]
        cases z (.inr q) <;> cases LinearWriteFast.parityAt (target (lookupRows src) (lookupColumns src))
          (fun j => lookupMask src i j && z (.inl j)) q <;> rfl
    have moved : f before = after := by
      funext q
      rcases q with q|q
      · rfl
      · obtain ⟨c,hc,rep⟩ := siteFlags_onExponent src i x
        exact lookupXor_onExponent src i x c hc before rep q
    funext z
    have claim : f z = before ↔ z = after :=
      ⟨fun h => by rw [← inv z,h,moved],fun h => by rw [h,← moved,inv]⟩
    change basis before (f z) = basis after z
    unfold basis
    rw [claim]
  · intro j off
    rcases j with (j|j)|(j|(j|j))
    · rfl
    · apply False.elim
      apply off
      refine ⟨layout (lookupCells src) (lookupRows src) (lookupColumns src) (.inr (.inl j)),?_⟩
      change siteLookupPorts src ((layout (lookupCells src) (lookupRows src) (lookupColumns src)).symm
        (layout (lookupCells src) (lookupRows src) (lookupColumns src) (.inr (.inl j)))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    · rfl
    · rfl
    · rfl

theorem residueSite_basis (src : Source) (i : Fin (oddBankSize src.crtBound))
    (x : Fin src.exponentWidth → Bool) (y : Fin (lookupColumns src) → Bool) :
    run (residueSite src i) (basis (siteWord x y (fun _ => false) (fun _ => false))) =
      basis (siteWord x (fun j => xor (y j) (residueBit src i x j)) (fun _ => false) (fun _ => false)) := by
  have prepared (z : Fin (lookupColumns src) → Bool) :
      run (siteReady src i) (basis (siteWord x z (fun _ => false) (fun _ => false))) =
        let u := paddedAssignment (siteOccurrencesWord src i x)
        basis (siteWord x z (readyWord _ u) (siteFlags u)) := by
    rw [siteReady,run_append,run_append,siteScatter_basis,siteCounter_basis,siteBroadcast_basis]
  rw [residueSite,run_append,run_append,prepared,siteLookup_basis,← prepared,Inverse.compact_cancel]

theorem residueSite_depth (src : Source) (i : Fin (oddBankSize src.crtBound)) :
    depth (residueSite src i) ≤ 50+65*siteHeight src := by
  have bd := siteCounter_depth src
  have prep : depth (siteReady src i) ≤ 9+13*siteHeight src := by
    have d : depth (siteReady src i) =
        depth (siteScatter src i) + depth (siteCounter src) + depth (siteBroadcast src) := by
      simp [siteReady,depth,Nat.add_assoc]
    rw [d,siteScatter_depth,siteBroadcast_depth]
    omega
  have c := Inverse.compact_depth_le (siteReady src i)
  have d : depth (residueSite src i) =
      depth (siteReady src i)+depth (siteLookup src i)+depth (Inverse.compact (siteReady src i)) := by
    simp [residueSite,depth,Nat.add_assoc]
  rw [d,siteLookup_depth]
  omega

/-- The selected residue is XORed into an arbitrary target, with exact
phase and restoration of all private registers. -/
theorem residueSite_clean (src : Source) (i : Fin (oddBankSize src.crtBound)) (ψ : Ket (SiteLogical src)) :
    run (residueSite src i) (cleanInput ψ) =
      cleanInput (ψ ∘ ThresholdLayer.writeMove (residueBit src i)) := by
  let f := ThresholdLayer.writeMove (residueBit src i)
  have inv : Function.Involutive f := by
    intro z
    funext j
    rcases j with j|j
    · rfl
    · change xor (xor (z (.inr j)) (residueBit src i (z ∘ Sum.inl) j))
        (residueBit src i (z ∘ Sum.inl) j) = _
      cases z (.inr j) <;> cases residueBit src i (z ∘ Sum.inl) j <;> rfl
  let e : Equiv.Perm (SiteLogical src → Bool) := ⟨f,f,inv,inv⟩
  change run (residueSite src i) (cleanInput ψ) = cleanInput (ψ ∘ e.symm)
  apply Exact.PlacedReversibleRows.of_basis
  intro z
  rw [Exact.PlacedReversibleRows.clean_basis,Exact.PlacedReversibleRows.clean_basis]
  have sum : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by
    funext j
    cases j <;> rfl
  have act := residueSite_basis src i (z ∘ Sum.inl) (z ∘ Sum.inr)
  have clear : (Sum.elim (fun _ : Wires (siteHeight src) => false)
      (Sum.elim (fun _ : Fin (lookupCells src) => false) (fun _ : Fin (lookupCells src) => false))) =
      fun _ => false := by
    funext j
    rcases j with j|(j|j) <;> rfl
  change _ = basis (Sum.elim (f z) (fun _ => false))
  simpa only [f,ThresholdLayer.writeMove,siteWord,sum,clear,Exact.PlacedReversibleRows.zeroExtend,Function.comp_apply] using act

theorem residueSite_width (src : Source) :
    Fintype.card (SitePrivate src) ≤ 1601*(src.tape.length+2)^20 := by
  let B := src.tape.length+2
  have wb : siteOccurrences src ≤ B^5 := (Nat.le_add_left _ _).trans (copyWidth_le src)
  have pos : 1 ≤ B^5 := Nat.one_le_pow _ _ (by dsimp [B]; omega)
  have dim : size (siteHeight src) ≤ 2*B^5 :=
    (paddedHeight_size _).trans (Nat.mul_le_mul_left 2 (max_le pos wb))
  have small := residueLookupWidth_le src
  have lookup : lookupCells src+lookupCells src ≤ B^9 := (Nat.le_add_right _ _).trans small
  have compare : B^9 ≤ B^20 := Nat.pow_le_pow_right (by dsimp [B]; omega) (by decide)
  have card : Fintype.card (SitePrivate src) = Fintype.card (Wires (siteHeight src)) +
      (lookupCells src+lookupCells src) := by
    rw [Fintype.card_sum]
    congr 1
    simp only [Fintype.card_sum,Fintype.card_fin]
  rw [card]
  calc
    _ ≤ 100*(size (siteHeight src))^4 + B^9 := Nat.add_le_add (workspace_le _) lookup
    _ ≤ 100*(2*B^5)^4+B^9 := Nat.add_le_add_right
      (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left dim _)) _
    _ ≤ 100*(2*B^5)^4+B^20 := Nat.add_le_add_left compare _
    _ = _ := by ring

end DepthReduction.Uniform.ShorResidueSource

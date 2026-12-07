module

public import DepthReduction.Uniform.TerminalOrdinaryEliminationFrame

/-! # Membership of the emitted private cut entries

The finite predecessor rectangle includes all occupied literal
coordinates. Filtering it marks exactly the read-only literals, one
name for every occurrence (with repetitions harmless for cuts).
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalOrdinaryElimination

open Circuit CircuitCode Manuscript TerminalSourceOrdinaryFrame TerminalSourceNamedFrame TerminalNameFlatten
  TerminalSeedSerialize SerializedSeedNames TerminalMergeRecords ShorProductCoefficientStream
  ShorProductExtensionPacking

open scoped Classical

private def copySourceSite {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (k : ℕ) (b : Fin ((tapeRelayBanks p).length+1))
    (room : b.val < ((encode p).bits.length+2)^k) (j : ℕ)
    (inside : j < (copySlots k).eval (Input.ofList (encode p).bits) b.val) :
    OccurrenceGraph.Site (orderedRelayChain p).banks := by
  have count := copySlots_eval p ordinary k b room
  have bnz : b.val ≠ 0 := fun hz => by rw [count,dite_eq_left hz] at inside; omega
  have pred : b.val-1 < (tapeRelayBanks p).length := by have := b.isLt; omega
  refine ⟨⟨b.val-1,pred⟩,⟨j/12,?_⟩⟩
  change j/12 < ((tapeRelayBanks p)[b.val-1]'pred).length
  rw [count,dite_eq_right bnz] at inside
  omega

theorem emittedPrivateNames_mem {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (k : ℕ) (b : Fin ((tapeRelayBanks p).length+1))
    (room : b.val < ((encode p).bits.length+2)^k)
    (a : Elim.EName (orderedRelayChain p)) :
    let t := Input.ofList (encode p).bits
    eliminatedName wireName a ∈ emittedPrivateNames k t b.val ↔
      ∃ x : Elim.roCopies (orderedRelayChain p), a = .inr x ∧ b.val = x.val.2.1.val+1 := by
  classical
  let t := Input.ofList (encode p).bits
  have roomT : b.val < (t.length+2)^k := room
  let len := copySlots k
  let mask := cutCopyField k true
  let value := cutCopyField k false
  let d := len.outputDegree
  let v := indexedOutput k ⟨len,mask⟩ t b.val
  have length : v.length = len.eval t b.val := by
    change len.eval t (b.val%(t.length+2)^k) = _
    rw [Nat.mod_eq_of_lt roomT]
  have readMask (j : ℕ) (hj : j < len.eval t b.val) :
      v.read j = (mask.eval t (addressOf t d b.val j)).testBit 0 := by
    rw [Input.read,dite_eq_left (length ▸ hj)]
    change (mask.eval t (Query.requestAddress k d t.length b.val j)).testBit 0 = _
    simp only [Query.requestAddress,addressOf,Nat.mod_eq_of_lt roomT]
  let c := orderedRelayChain p
  have cell (j : ℕ) (hj : j < len.eval t b.val) :
      let w := copySourceSite p ordinary k b room j hj
      let term := OccurrenceGraph.term c.banks w
      mask.eval t (addressOf t d b.val j) = (if h : j%12 < term.length then
        (decide (Elim.ReadOnly c term[j%12])).toNat else 0) ∧
        ∀ h : j%12 < term.length, value.eval t (addressOf t d b.val j) =
          eliminatedName wireName (Elim.lit c w ⟨term[j%12],List.getElem_mem h⟩) := by
    exact cutCopyField_eval p ordinary k b room j hj
  unfold emittedPrivateNames
  change _ ∈ ((selected v v.length).map (fun j => value.eval t (addressOf t d b.val j))) ↔ _
  simp only [List.mem_map,selected,List.mem_filter,List.mem_range]
  constructor
  · rintro ⟨j,⟨hj,chosen⟩,identified⟩
    have jFit : j < len.eval t b.val := length ▸ hj
    have valueAt := (cell j jFit).1
    rw [readMask _ jFit,valueAt] at chosen
    let w := copySourceSite p ordinary k b room j jFit
    let term := OccurrenceGraph.term c.banks w
    have h : j%12 < term.length := by
      by_contra! bad
      have bad' : ¬ j%12 < term.length := by omega
      change (if h : j%12 < term.length then (decide (Elim.ReadOnly c term[j%12])).toNat else 0).testBit 0 = true at chosen
      simp [bad'] at chosen
    change (if h : j%12 < term.length then (decide (Elim.ReadOnly c term[j%12])).toNat else 0).testBit 0 = true at chosen
    rw [dite_eq_left h] at chosen
    have ro : Elim.ReadOnly c term[j%12] := by
      by_contra bad
      simp [bad] at chosen
    have found := (cell j jFit).2 h
    have aEq := eliminatedName_injective (c := c) wireName wireName_injective (found.symm.trans identified)
    let x : Elim.roCopies c := ⟨(⟨term[j%12], Elim.wire_of_term (List.getElem_mem h)⟩,w),ro,List.getElem_mem h⟩
    have rwLit : Elim.lit c w ⟨term[j%12],List.getElem_mem h⟩ = .inr x := by
      simp only [Elim.lit,dite_eq_left ro,x]
    refine ⟨x,aEq.symm.trans rwLit,?_⟩
    have nz : b.val ≠ 0 := fun hz => by
      have count := copySlots_eval p ordinary k b room
      change j < (copySlots k).eval t b.val at jFit
      rw [count,dite_eq_left hz] at jFit
      omega
    change b.val = b.val-1+1
    omega
  · rintro ⟨x,rfl,cut⟩
    let w := x.val.2
    let term := OccurrenceGraph.term c.banks w
    obtain ⟨idx,iFit,read⟩ := List.mem_iff_getElem.mp x.property.2
    have termBound : term.length ≤ 12 := by
      let banks := numericSeedBanks (tapeRelayBanks p)
      have bFit : w.1.val < banks.length := by
        simpa only [banks,numericSeedBanks,List.length_map] using w.1.isLt
      have mFit : w.2.val < banks[w.1.val].length := by
        simpa only [banks,numericSeedBanks,List.getElem_map,List.length_map,List.get_eq_getElem] using w.2.isLt
      have deg := tapeRelayBanks_degree p ordinary _ (List.getElem_mem bFit) _ (List.getElem_mem mFit)
      rw [bankCoordinate_equality p w,List.length_map] at deg
      exact deg
    let j := 12*w.2.val+idx
    have idx12 : idx < 12 := by change idx < term.length at iFit; omega
    have quo : j/12 = w.2.val := by
      dsimp only [j]
      rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt idx12,Nat.zero_add]
    have rem : j%12 = idx := by
      dsimp only [j]
      rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt idx12]
    have predecessor : b.val-1 = w.1.val := by change b.val = w.1.val+1 at cut; omega
    have jFit : j < len.eval t b.val := by
      change j < (copySlots k).eval t b.val
      rw [copySlots_eval p ordinary k b room,dite_eq_right (by omega)]
      have mono := w.2.isLt
      change w.2.val < ((tapeRelayBanks p)[w.1.val]'w.1.isLt).length at mono
      simpa only [predecessor] using (show j < ((tapeRelayBanks p)[w.1.val]'w.1.isLt).length*12 by
        dsimp only [j]; omega)
    have site : copySourceSite p ordinary k b room j jFit = w := by
      have first : (copySourceSite p ordinary k b room j jFit).1 = w.1 := Fin.ext predecessor
      apply Sigma.ext first
      exact (Fin.heq_ext_iff (congrArg (fun i => (c.banks.get i).length) first)).mpr quo
    have occupied : j%12 < (OccurrenceGraph.term c.banks (copySourceSite p ordinary k b room j jFit)).length := by
      rw [site,rem]
      exact iFit
    have test := (cell j jFit).1
    have val := (cell j jFit).2 occupied
    have sameRead : (OccurrenceGraph.term c.banks (copySourceSite p ordinary k b room j jFit))[j%12] =
        x.val.1.val := by
      rw [List.getElem_of_eq (congrArg (OccurrenceGraph.term c.banks) site) occupied]
      have same {α : Type} (xs : List α) {u v : ℕ} (eq : u = v)
          (hu : u < xs.length) (hv : v < xs.length) : xs[u] = xs[v] := by
        cases eq
        rfl
      exact (same term rem _ iFit).trans read
    have copy : Elim.lit c (copySourceSite p ordinary k b room j jFit)
        ⟨_,List.getElem_mem occupied⟩ = .inr x := by
      have included : Elim.ReadOnly c
          (OccurrenceGraph.term c.banks (copySourceSite p ordinary k b room j jFit))[j%12] :=
        sameRead.symm ▸ x.property.1
      rw [Elim.lit,dite_eq_left included]
      congr 1
      exact Subtype.ext (Prod.ext (Subtype.ext sameRead) site)
    refine ⟨j,⟨length.symm ▸ jFit,?_⟩,?_⟩
    · rw [readMask _ jFit,test,dite_eq_left occupied]
      have ro : Elim.ReadOnly c
          (OccurrenceGraph.term c.banks (copySourceSite p ordinary k b room j jFit))[j%12] := by
        rw [sameRead]
        exact x.property.1
      simp [ro]
    · exact val.trans (congrArg (eliminatedName wireName) copy)

theorem emittedEliminatedCuts_valid {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    CutTable (Elim.elimChain (orderedRelayChain p)) (eliminatedName wireName)
      (emittedEliminatedCuts p) := by
  classical
  let c := orderedRelayChain p
  let t := Input.ofList (encode p).bits
  let count := ordinaryEliminatedCutCount
  let k := count.outputDegree
  let orig := sourceCuts true n (numericSeedBanks (tapeRelayBanks p))
  let cuts := emittedEliminatedCuts p
  have len : cuts.length = (tapeRelayBanks p).length+1 := by
    simp only [cuts,emittedEliminatedCuts,List.length_map,List.length_range]
  intro i a
  change rawCut cuts i (eliminatedName wireName a.val) = (Elim.elimChain c).cut i a.val
  by_cases hit : i < cuts.length
  · have bFit : i < (tapeRelayBanks p).length+1 := len ▸ hit
    let b : Fin ((tapeRelayBanks p).length+1) := ⟨i,bFit⟩
    have origFit : i < orig.length := by
      simpa only [orig,sourceCuts_length,numericSeedBanks,List.length_map,Bool.toNat_true] using bFit
    have row : cuts[i]? = some (orig[i].map (Nat.pair 0) ++ emittedPrivateNames k t i) := by
      unfold cuts emittedEliminatedCuts
      rw [List.getElem?_map]
      have inRange : i < (List.range ((tapeRelayBanks p).length+1)).length := by
        simpa only [List.length_range] using bFit
      rw [List.getElem?_eq_getElem inRange,List.getElem_range,Option.map_some]
      change some (orig[i]?.getD [] |>.map (Nat.pair 0) |>.append (emittedPrivateNames k t i)) = _
      rw [List.getElem?_eq_getElem origFit,Option.getD_some]
      rfl
    have room : b.val < ((encode p).bits.length+2)^k :=
      bFit.trans (ordinaryEliminatedCutCount_eval p ▸ count.eval_lt t 0)
    have privateMem (name : Elim.EName c) := emittedPrivateNames_mem p ordinary k b room name
    unfold rawCut
    rw [row,Option.getD_some,usesTerm_eq_contains]
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem,List.mem_append]
    have priv := privateMem (show Elim.EName c from a.val)
    change eliminatedName wireName (show Elim.EName c from a.val) ∈ emittedPrivateNames k t i ↔
      ∃ y : Elim.roCopies c, (show Elim.EName c from a.val) = Sum.inr y ∧ i = y.val.2.1.val+1 at priv
    rw [priv]
    rcases a with ⟨a,ha⟩
    rcases a with w|x
    · have accepted : w.val ∈ (relayChain (ofOrdinary p)).wires := by
        rw [← orderedRelay_wires p ordinary]
        exact w.property
      have old := rawCut_relay_perm (ofOrdinary p) (tapeRelayBanks p) (tapeRelayBanks_perm p ordinary)
        i ⟨w.val,accepted⟩
      have oldMem : wireName w.val ∈ orig[i] ↔ c.cut i w.val = true := by
        change rawCut orig i (wireName w.val) = c.cut i w.val at old
        rw [rawCut,List.getElem?_eq_getElem origFit,Option.getD_some,usesTerm_eq_contains] at old
        rw [← old,List.contains_iff_mem]
      change ((eliminatedName wireName (Sum.inl w : Elim.EName c)) ∈ orig[i].map (Nat.pair 0) ∨
        (∃ y : Elim.roCopies c, Sum.inl w = Sum.inr y ∧ i = y.val.2.1.val + 1)) ↔ c.cut i w.val = true
      simpa only [eliminatedName,List.mem_map,Nat.pair_eq_pair,true_and,Sum.inl_ne_inr,false_and,exists_false,
        or_false,exists_eq_right] using oldMem
    · change ((eliminatedName wireName (Sum.inr x : Elim.EName c)) ∈ orig[i].map (Nat.pair 0) ∨
        (∃ y : Elim.roCopies c, Sum.inr x = Sum.inr y ∧ i = y.val.2.1.val+1)) ↔
          (i == x.val.2.1.val+1) = true
      simp [eliminatedName,Nat.pair_eq_pair,beq_iff_eq]
  · have missing : cuts[i]? = none := List.getElem?_eq_none (Nat.le_of_not_gt hit)
    have off : (Elim.elimChain c).cut i a.val = false := by
      cases flag : (Elim.elimChain c).cut i a.val
      · rfl
      · have range := ((orderedEliminated_isHD p ordinary).inRange a.val i flag).2
        simp only [Elim.elim_length] at range
        have tooFar : (tapeRelayBanks p).length+1 ≤ i := len ▸ Nat.le_of_not_gt hit
        change i ≤ (tapeRelayBanks p).length at range
        omega
    simp [rawCut,missing,usesTerm,off]

end DepthReduction.Uniform.TerminalOrdinaryElimination

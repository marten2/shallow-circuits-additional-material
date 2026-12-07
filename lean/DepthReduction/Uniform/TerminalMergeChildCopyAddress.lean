module

public import DepthReduction.Uniform.TerminalMergeChildElimination
public import DepthReduction.Uniform.TerminalMergeAllocationSum

/-! # Number the actual read-only copies of an emitted child

The copy key is the tagged source name and occurrence already used by the
eliminated operand. A bounded scan of that operand's cuts counts its copies
and ranks each key. No extra source register or occurrence table is supplied.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Paper.Composition TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalNamedCut TerminalSerializedChain
  TerminalOrdinaryElimination TerminalMergeChildElimination ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 230000

abbrev eliminationCopyKey {c : ActiveChain} (name : c.Name → ℕ) (x : Elim.roCopies c) :=
  eliminatedName name (.inr x)

/-- The scan ceiling is a bound on all keys appearing in the unary operand. -/
@[no_expose] def eliminationCopyLimit (post : Transducer) : Query :=
  .arithAt .add (.reindex post.lengthQuery (smallQuery 0)) (smallQuery 1)

theorem eliminationCopyLimit_eval (post : Transducer) (t : Input) (r : ℕ) :
    (eliminationCopyLimit post).eval t r = (post.output t).length+1 := by
  change post.lengthQuery.eval t ((smallQuery 0).eval t r) + (smallQuery 1).eval t r = _
  rw [smallQuery_eval,smallQuery_eval]
  rfl

/-- A tagged copy occurs if its key is present in any eliminated cut. -/
@[no_expose] def eliminationCopyFlag (post : Transducer) (key : Query) : Query :=
  andQuery (eqQuery (firstAt key) (smallQuery 1)) (.reindex (queryThrough probeAnyCut post) key)

private theorem cut_key_in_wires (c : ActiveChain) (name : c.Name → ℕ) (i key : ℕ)
    (hit : rawCut (encodedCuts c name) i key = true) : ∃ a : c.Register, name a.val = key := by
  rw [rawCut] at hit
  cases h : (encodedCuts c name)[i]? with
  | none => simp [h,usesTerm] at hit
  | some row =>
    obtain ⟨_,mem⟩ := List.getElem?_eq_some_iff.mp h
    have existsRow : row ∈ encodedCuts c name := mem ▸ List.getElem_mem _
    have inRow : key ∈ row := by
      rw [h] at hit
      simpa only [Option.getD_some,usesTerm_eq_contains,List.contains_iff_mem] using hit
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp existsRow
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp inRow
    exact ⟨⟨a,List.mem_toFinset.mpr (List.mem_of_mem_filter ha)⟩,eq⟩

private theorem copy_key_cut (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (hd : IsHD c) (x : Elim.roCopies c) :
    (encodedCuts (Elim.elimChain c) (eliminatedName name)).any (usesTerm (eliminationCopyKey name x)) = true := by
  let d := Elim.elimChain c
  let a : d.Register := ⟨.inr x,Elim.inr_mem_wires x⟩
  let cuts := encodedCuts d (eliminatedName name)
  have exactCut := encodedCuts_valid d (eliminatedName name) (eliminatedName_injective name inj) (Elim.elim_isHD hd)
  apply (anyCut_iff cuts (eliminationCopyKey name x)).mpr
  refine ⟨x.val.2.1.val+1,?_⟩
  rw [show eliminationCopyKey name x = eliminatedName name a.val from rfl,exactCut]
  simp [d,a,Elim.elimChain,Elim.elimCut]

theorem eliminationCopyFlag_eval (post : Transducer) (key : Query) (t : Input) (r : ℕ)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name) (hd : IsHD c)
    (postEq : post.output t = mergeTape (encodedCuts (Elim.elimChain c) (eliminatedName name))
      (rewrittenBanks c name)) (fits : key.eval t r < (post.output t).length+1) :
    (eliminationCopyFlag post key).eval t r = (decide (∃ x : Elim.roCopies c,
      eliminationCopyKey name x = key.eval t r)).toNat := by
  classical
  let d := Elim.elimChain c
  let cuts := encodedCuts d (eliminatedName name)
  let v := key.eval t r
  let tag := (Nat.unpair v).1
  have atCut : (Query.reindex (queryThrough probeAnyCut post) key).eval t r = (cuts.any (usesTerm v)).toNat := by
    change probeAnyCut.eval (post.output t) v = _
    rw [postEq] at fits
    rw [postEq,probeAnyCut_eval _ _ _ fits]
  have tagVal : (eqQuery (firstAt key) (smallQuery 1)).eval t r = (decide (tag = 1)).toNat := by
    rw [eqQuery_eval,firstAt_eval,smallQuery_eval]
  rw [eliminationCopyFlag,andQuery_eval tagVal atCut]
  have iffCopy : (tag = 1 ∧ cuts.any (usesTerm v) = true) ↔ ∃ x : Elim.roCopies c, eliminationCopyKey name x = v := by
    constructor
    · rintro ⟨tagOne,used⟩
      obtain ⟨i,hi⟩ := (anyCut_iff cuts v).mp used
      obtain ⟨⟨a,ha⟩,eq⟩ := cut_key_in_wires d (eliminatedName name) i v hi
      rcases a with a | x
      · have bad : tag = 0 := by simp [tag,← eq,eliminatedName]
        omega
      · exact ⟨x,eq⟩
    · rintro ⟨x,eq⟩
      exact ⟨by simp [tag,← eq,eliminatedName],eq ▸ copy_key_cut c name inj hd x⟩
  apply congrArg Bool.toNat
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact iffCopy

/-- Mathematical order certified by the scan. Duplicate appearances of a
literal cannot issue a second gate or allocate a second physical address. -/
def eliminationCopyRoster (c : ActiveChain) (name : c.Name → ℕ) (limit : ℕ) : List ℕ := by
  classical
  exact (List.range limit).filter (fun k => decide (∃ x : Elim.roCopies c, eliminationCopyKey name x = k))

theorem eliminationCopyRoster_mem {c : ActiveChain} (name : c.Name → ℕ) (limit key : ℕ) :
    key ∈ eliminationCopyRoster c name limit ↔ key < limit ∧ ∃ x : Elim.roCopies c, eliminationCopyKey name x = key := by
  classical
  simp [eliminationCopyRoster]

theorem eliminationCopyRoster_nodup (c : ActiveChain) (name : c.Name → ℕ) (limit : ℕ) :
    (eliminationCopyRoster c name limit).Nodup := by
  classical
  exact List.Nodup.filter _ List.nodup_range

/-- Exact cardinal chart provided every actual key lies below the scan ceiling. -/
def eliminationCopyNumbering (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name) (limit : ℕ)
    (cover : ∀ x : Elim.roCopies c, eliminationCopyKey name x < limit) :
    Elim.roCopies c ≃ Fin (eliminationCopyRoster c name limit).length := by
  let roster := eliminationCopyRoster c name limit
  let f : Elim.roCopies c → {a // a ∈ roster} := fun x =>
    ⟨eliminationCopyKey name x,(eliminationCopyRoster_mem name limit _).mpr ⟨cover x,x,rfl⟩⟩
  refine (Equiv.ofBijective f ⟨?_,?_⟩).trans ((eliminationCopyRoster_nodup c name limit).getEquiv _).symm
  · intro x y heq
    have same : eliminatedName name (.inr x) = eliminatedName name (.inr y) := congrArg Subtype.val heq
    exact Sum.inr.inj (eliminatedName_injective name inj same)
  · rintro ⟨k,inside⟩
    obtain ⟨x,eq⟩ := ((eliminationCopyRoster_mem name limit k).mp inside).2
    exact ⟨x,Subtype.ext eq⟩

theorem eliminationCopyNumbering_val (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name) (limit : ℕ)
    (cover : ∀ x : Elim.roCopies c, eliminationCopyKey name x < limit) (x : Elim.roCopies c) :
    (eliminationCopyNumbering c name inj limit cover x).val =
      (eliminationCopyRoster c name limit).idxOf (eliminationCopyKey name x) := rfl

theorem eliminationCopyRoster_card (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name) (limit : ℕ)
    (cover : ∀ x : Elim.roCopies c, eliminationCopyKey name x < limit) :
    (eliminationCopyRoster c name limit).length = Fintype.card (Elim.roCopies c) := by
  simpa only [Fintype.card_fin] using (Fintype.card_congr (eliminationCopyNumbering c name inj limit cover)).symm

theorem eliminationCopyCover (c : ActiveChain) (name : c.Name → ℕ) (x : Elim.roCopies c) :
    eliminationCopyKey name x < (mergeTape (encodedCuts (Elim.elimChain c) (eliminatedName name))
      (rewrittenBanks c name)).length+1 :=
  encodedName_fits (Elim.elimChain c) (eliminatedName name) _ ⟨.inr x,Elim.inr_mem_wires x⟩

/-- The append-only copy chart at the semantic cardinality. -/
def eliminationPostCopyNumbering (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name) :
    Elim.roCopies c ≃ Fin (Fintype.card (Elim.roCopies c)) :=
  let lim := (mergeTape (encodedCuts (Elim.elimChain c) (eliminatedName name)) (rewrittenBanks c name)).length+1
  (eliminationCopyNumbering c name inj lim (eliminationCopyCover c name)).trans
    (finCongr (eliminationCopyRoster_card c name inj lim (eliminationCopyCover c name)))

theorem eliminationPostCopyNumbering_val (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (x : Elim.roCopies c) : (eliminationPostCopyNumbering c name inj x).val =
      (eliminationCopyRoster c name ((mergeTape (encodedCuts (Elim.elimChain c) (eliminatedName name))
        (rewrittenBanks c name)).length+1)).idxOf (eliminationCopyKey name x) := rfl

/-- The scan counts each tagged key once, regardless of occurrences in cuts. -/
@[no_expose] def eliminationCopyCount (post : Transducer) : Query :=
  let limit := eliminationCopyLimit post
  allocationSum limit (eliminationCopyFlag post (positionQuery limit.outputDegree))

private theorem eliminationCopyRoster_length (c : ActiveChain) (name : c.Name → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (decide (∃ x : Elim.roCopies c, eliminationCopyKey name x = i)).toNat =
      (eliminationCopyRoster c name n).length := by
  classical
  have binary (i : ℕ) : (decide (∃ x : Elim.roCopies c, eliminationCopyKey name x = i)).toNat =
      if ∃ x : Elim.roCopies c, eliminationCopyKey name x = i then 1 else 0 := by
    by_cases h : ∃ x : Elim.roCopies c, eliminationCopyKey name x = i <;> simp [h]
  let roster := eliminationCopyRoster c name n
  have same : roster.toFinset = (Finset.range n).filter (fun i =>
      ∃ x : Elim.roCopies c, eliminationCopyKey name x = i) := by
    ext i
    simp only [roster,List.mem_toFinset,eliminationCopyRoster_mem,Finset.mem_filter,Finset.mem_range]
  rw [Finset.sum_congr rfl fun i _ => binary i,Finset.sum_boole,← same]
  exact List.toFinset_card_of_nodup (eliminationCopyRoster_nodup c name n)

theorem eliminationCopyCount_eval (post : Transducer) (t : Input)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name) (hd : IsHD c)
    (postEq : post.output t = mergeTape (encodedCuts (Elim.elimChain c) (eliminatedName name))
      (rewrittenBanks c name)) :
    (eliminationCopyCount post).eval t 0 = Fintype.card (Elim.roCopies c) := by
  classical
  let lim := eliminationCopyLimit post
  let n := (post.output t).length+1
  have exactLimit : lim.eval t 0 = n := eliminationCopyLimit_eval ..
  have cap : n < (t.length+2)^lim.outputDegree := exactLimit ▸ lim.eval_lt t 0
  rw [eliminationCopyCount,allocationSum_eval,exactLimit]
  have one (i : ℕ) (hi : i ∈ Finset.range n) :
      (eliminationCopyFlag post (positionQuery lim.outputDegree)).eval t i =
        (decide (∃ x : Elim.roCopies c, eliminationCopyKey name x = i)).toNat := by
    have bound := Finset.mem_range.mp hi
    have p := positionQuery_eval _ t i (bound.trans cap)
    have posFit : (positionQuery lim.outputDegree).eval t i < (post.output t).length+1 := by rw [p]; exact bound
    rw [eliminationCopyFlag_eval post _ t i c name inj hd postEq posFit,p]
  rw [Finset.sum_congr rfl one,eliminationCopyRoster_length]
  exact eliminationCopyRoster_card c name inj n (fun x => by
    change eliminationCopyKey name x < (post.output t).length+1
    rw [postEq]
    exact eliminationCopyCover ..)

/-- Rank a requested copy by counting the strictly smaller admitted keys. -/
@[no_expose] def eliminationCopyRank (k : ℕ) (post : Transducer) (key : Query) : Query :=
  indexedAllocationSum k key (eliminationCopyFlag post (packedOffset k key.outputDegree))

private theorem eliminationCopyRoster_idxOf (c : ActiveChain) (name : c.Name → ℕ) (n key : ℕ)
    (hit : key ∈ eliminationCopyRoster c name n) :
    (eliminationCopyRoster c name n).idxOf key = (eliminationCopyRoster c name key).length := by
  classical
  obtain ⟨le,proof⟩ := (eliminationCopyRoster_mem name n key).mp hit
  have eq : n = key + 1 + (n-(key+1)) := by omega
  conv_lhs => unfold eliminationCopyRoster; rw [eq,List.range_add,List.range_succ]
  simp only [List.filter_append,List.filter_cons]
  simp only [decide_eq_true proof,ite_true,List.filter_nil,List.append_nil,List.append_assoc,List.singleton_append]
  rw [List.idxOf_append_of_notMem]
  · simp [eliminationCopyRoster]
  · intro inside
    exact (Nat.lt_irrefl key) (List.mem_range.mp (List.mem_of_mem_filter inside))

theorem eliminationCopyRank_eval (k : ℕ) (post : Transducer) (key : Query) (t : Input) (r : ℕ)
    (room : r < (t.length+2)^k)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name) (hd : IsHD c)
    (postEq : post.output t = mergeTape (encodedCuts (Elim.elimChain c) (eliminatedName name))
      (rewrittenBanks c name)) (x : Elim.roCopies c) (requested : key.eval t r = eliminationCopyKey name x) :
    (eliminationCopyRank k post key).eval t r =
      (eliminationCopyRoster c name ((post.output t).length+1)).idxOf (eliminationCopyKey name x) := by
  classical
  let v := eliminationCopyKey name x
  let n := (post.output t).length+1
  have vLt : v < n := by simp only [n,postEq]; exact eliminationCopyCover c name x
  have occ : v ∈ eliminationCopyRoster c name n := (eliminationCopyRoster_mem name n v).mpr ⟨vLt,x,rfl⟩
  rw [eliminationCopyRank,indexedAllocationSum_eval _ _ _ _ _ room,requested,eliminationCopyRoster_idxOf _ _ _ _ occ,
    ← eliminationCopyRoster_length]
  apply Finset.sum_congr rfl
  intro i hi
  have bound : i < v := Finset.mem_range.mp hi
  have cap : v < (t.length+2)^key.outputDegree := by
    change eliminationCopyKey name x < _
    rw [← requested]
    exact key.eval_lt t r
  have ix : i < (t.length+2)^key.outputDegree := bound.trans cap
  have split := (packedSplit_eval k key.outputDegree t r i room ix).2
  have splitFit : (packedOffset k key.outputDegree).eval t (addressOf t key.outputDegree r i) <
      (post.output t).length+1 := by rw [split]; exact bound.trans vLt
  rw [eliminationCopyFlag_eval post _ _ _ c name inj hd postEq splitFit,split]

/-- The canonical copy interval starts just beyond the old common chart. -/
@[no_expose] def eliminationCopyAddress (k : ℕ) (post : Transducer) (oldWidth key : Query) : Query :=
  .arithAt .add (.reindex oldWidth (smallQuery 0)) (eliminationCopyRank k post key)

theorem eliminationCopyAddress_eval (k : ℕ) (post : Transducer) (oldWidth key : Query) (t : Input) (r : ℕ)
    (room : r < (t.length+2)^k)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name) (hd : IsHD c)
    (postEq : post.output t = mergeTape (encodedCuts (Elim.elimChain c) (eliminatedName name))
      (rewrittenBanks c name)) (x : Elim.roCopies c) (requested : key.eval t r = eliminationCopyKey name x) :
    (eliminationCopyAddress k post oldWidth key).eval t r = oldWidth.eval t 0 +
      (eliminationCopyRoster c name ((post.output t).length+1)).idxOf (eliminationCopyKey name x) := by
  change oldWidth.eval t ((smallQuery 0).eval t r) + (eliminationCopyRank k post key).eval t r = _
  rw [smallQuery_eval,eliminationCopyRank_eval k post key t r room c name inj hd postEq x requested]

end

end DepthReduction.Uniform.TerminalMergeReceiver

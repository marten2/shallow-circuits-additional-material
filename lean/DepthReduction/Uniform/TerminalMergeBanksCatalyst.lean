module

public import DepthReduction.Uniform.TerminalMergeRetiredRecord
public import DepthReduction.Uniform.TerminalSeedSerializeTerm

/-! # Indexed outer-catalyst terms for the merge

A matching is enumerated by its even endpoints. For a switch, both
matches contribute at an endpoint precisely when their odd endpoints
differ. This comparison also handles the two-wire cancellation.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeBanks

open Bank Manuscript Pair PairData SwitchedReadout TerminalSeedSerialize

noncomputable section

def evenCoords (n : ℕ) : List (ZMod n) :=
  (List.range (n / 2)).map fun j => ((2*j : ℕ) : ZMod n)

theorem oddBit_eq {k : ℕ} (hk : 1 ≤ k) (u : ZMod (2^k)) :
    Popout.oddBit hk u = decide (u.val % 2 = 1) := by
  simp only [Popout.oddBit, ZMod.castHom_apply, ZMod.cast_eq_val]
  congr 1
  apply propext
  constructor
  · intro h
    have e := congrArg ZMod.val h
    simpa only [ZMod.val_natCast, ZMod.val_one 2] using e
  · intro h
    apply ZMod.val_injective 2
    simpa only [ZMod.val_natCast, ZMod.val_one 2] using h

theorem evenCoords_nodup {k : ℕ} : (evenCoords (2^k)).Nodup := by
  rw [evenCoords, List.nodup_map_iff_inj_on List.nodup_range]
  intro x hx y hy e
  have xx := List.mem_range.mp hx
  have yy := List.mem_range.mp hy
  have xbound : 2*x < 2^k := by omega
  have ybound : 2*y < 2^k := by omega
  have vals := congrArg ZMod.val e
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt xbound, Nat.mod_eq_of_lt ybound] at vals
  omega

theorem evenCoords_mem {k : ℕ} (hk : 1 ≤ k) (u : ZMod (2^k)) :
    u ∈ evenCoords (2^k) ↔ Popout.oddBit hk u = false := by
  have hlt : u.val < 2^k := ZMod.val_lt u
  have even : 2^k % 2 = 0 := Nat.mod_eq_zero_of_dvd (Popout.two_dvd_pow hk)
  rw [oddBit_eq, evenCoords, decide_eq_false_iff_not, List.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    have h := List.mem_range.mp hx
    have bound : 2*x < 2^k := by omega
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt bound]
    omega
  · intro h
    refine ⟨u.val / 2,List.mem_range.mpr (by omega),?_⟩
    have e : 2*(u.val / 2) = u.val := by omega
    simpa only [e] using ZMod.natCast_zmod_val u

def bEdges {k : ℕ} (hk : 1 ≤ k) (S : CatalystSplitting.Subsets k) :
    List (ZMod (2^k) × ZMod (2^k)) :=
  (evenCoords (2^k)).map (fun u => (u,(Popout.catReg hk S).B u))

def switchCoords {k : ℕ} (hk : 1 ≤ k) (S : CatalystSplitting.Subsets k) :
    List (ZMod (2^k) × ZMod (2^k)) :=
  let K := Popout.catReg hk S
  (evenCoords (2^k)).flatMap (fun u =>
    let b := K.B u
    let v := (K.A * K.B * K.A) u
    if b = v then [] else [(u,b),(u,v)])

theorem bEdges_perm {k : ℕ} (hk : 1 ≤ k) (S : CatalystSplitting.Subsets k) :
    (bEdges hk S).Perm ((Popout.catReg hk S).matchEdges (Popout.catReg hk S).B).toList := by
  apply (List.perm_ext_iff_of_nodup _ (Finset.nodup_toList _)).2
  · rintro ⟨u,v⟩
    simp only [bEdges, List.mem_map, Finset.mem_toList, Register.matchEdges, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    simp_rw [evenCoords_mem hk]
    rfl
  · exact evenCoords_nodup.map (fun _ _ h => congrArg Prod.fst h)

private theorem distinctEdgeRuns {R : Type} [DecidableEq R] (b v : R → R)
    (xs : List R) (h : xs.Nodup) :
    (xs.flatMap (fun x => if b x = v x then [] else [(x,b x),(x,v x)])).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hm,hn⟩ := List.nodup_cons.mp h
    by_cases he : b x = v x
    · simpa [he] using ih hn
    · rw [List.flatMap_cons, ite_eq_right he]
      simp only [List.cons_append, List.nil_append, List.nodup_cons]
      have avoid (a : R) :
          (x,a) ∉ xs.flatMap (fun y => if b y = v y then [] else [(y,b y),(y,v y)]) := by
        intro hx
        obtain ⟨y,hy,mem⟩ := List.mem_flatMap.mp hx
        split at mem
        · simp at mem
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
          have eq : x = y := mem.elim And.left And.left
          exact hm (eq ▸ hy)
      exact ⟨by simp [he, avoid], avoid _, ih hn⟩

theorem switchCoords_perm {k : ℕ} (hk : 1 ≤ k) (S : CatalystSplitting.Subsets k) :
    (switchCoords hk S).Perm (Popout.switchEdges hk S).toList := by
  let K := Popout.catReg hk S
  apply (List.perm_ext_iff_of_nodup _ (Finset.nodup_toList _)).2
  · rintro ⟨u,v⟩
    have matchMem (M : Equiv.Perm (ZMod (2^k))) :
        (u,v) ∈ K.matchEdges M ↔ u ∈ evenCoords (2^k) ∧ v = M u := by
      simp only [Register.matchEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Prod.mk.injEq]
      change (∃ a, Popout.oddBit hk a = false ∧ a = u ∧ M a = v) ↔ _
      simp_rw [← evenCoords_mem hk]
      constructor
      · rintro ⟨x,hx,rfl,rfl⟩
        exact ⟨hx,rfl⟩
      · rintro ⟨hu,rfl⟩
        exact ⟨u,hu,rfl,rfl⟩
    have edgeMem :
        (u,v) ∈ switchCoords hk S ↔ u ∈ evenCoords (2^k) ∧ K.B u ≠ (K.A*K.B*K.A) u ∧
          (v = K.B u ∨ v = (K.A*K.B*K.A) u) := by
      rw [switchCoords,List.mem_flatMap]
      change (∃ a ∈ evenCoords (2^k), (u,v) ∈
        if K.B a = (K.A*K.B*K.A) a then [] else [(a,K.B a),(a,(K.A*K.B*K.A) a)]) ↔ _
      constructor
      · rintro ⟨a,ha,h⟩
        split at h
        · simp at h
        · rename_i different
          simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
          rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact ⟨ha,different,Or.inl rfl⟩
          · exact ⟨ha,different,Or.inr rfl⟩
      · rintro ⟨hu,ne,eq|eq⟩ <;> exact ⟨u,hu,by rw [ite_eq_right ne,eq]; simp only [List.mem_cons, or_true, true_or]⟩
    change _ ↔ (u,v) ∈ (symmDiff (K.matchEdges K.B) (K.matchEdges (K.A*K.B*K.A))).toList
    rw [Finset.mem_toList,Finset.mem_symmDiff,matchMem,matchMem,edgeMem]
    constructor
    · rintro ⟨hu,ne,h|h⟩
      · exact Or.inl ⟨⟨hu,h⟩,fun p => ne (h.symm.trans p.2)⟩
      · exact Or.inr ⟨⟨hu,h⟩,fun p => ne (p.2.symm.trans h)⟩
    · rintro (⟨⟨hu,h⟩,ne⟩|⟨⟨hu,h⟩,ne⟩)
      · exact ⟨hu,fun e => ne ⟨hu,h.trans e⟩,Or.inl h⟩
      · exact ⟨hu,fun e => ne ⟨hu,h.trans e.symm⟩,Or.inr h⟩
  · exact distinctEdgeRuns (fun u => K.B u) (fun u => (K.A*K.B*K.A) u)
      (evenCoords _) evenCoords_nodup

/-- Actual first-stage singlet polynomial with edges in indexed order. -/
def m1Terms (P : PairData) (i : P.T1) (S : CatalystSplitting.Subsets (P.k1 i)) :
    Poly (PairWire P) :=
  let z := P.k1coord i S
  ((bEdges (P.k1_pos i) S).map fun e => [z e.1,z e.2]) ++
    (S.1.toList.flatMap fun p =>
      (switchCoords (P.k1_pos i) S).map fun e => [P.labelLit1 i p,z e.1,z e.2])

theorem m1Terms_perm (P : PairData) (i : P.T1) (S : CatalystSplitting.Subsets (P.k1 i)) :
    (m1Terms P i S).Perm (P.m1 i S) := by
  rw [m1Terms,PairData.m1]
  apply List.Perm.append
  · simpa only [q0R,edgePoly,quadPoly,List.map_map,Function.comp_def,Prod.map_fst,
      Prod.map_snd] using (bEdges_perm (P.k1_pos i) S).map
        (fun e => [P.k1coord i S e.1,P.k1coord i S e.2])
  · simp only [dqR,dqEdges_catReg,mul,parityPoly,List.flatMap_map]
    apply (List.Perm.refl S.1.toList).flatMap
    intro p _
    simpa only [edgePoly,quadPoly,List.map_map,Function.comp_def,Prod.map_fst,Prod.map_snd,
      List.cons_append,List.nil_append] using (switchCoords_perm (P.k1_pos i) S).map
      (fun e => [P.labelLit1 i p,P.k1coord i S e.1,P.k1coord i S e.2])

end

end DepthReduction.Uniform.TerminalMergeBanks

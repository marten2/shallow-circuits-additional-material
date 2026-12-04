module

public import DepthReduction.Manuscript.MergePassAux0

/-! # What the merged blocks read (support bookkeeping for the merge pass)

Helper for `Manuscript.MergePass` (arXiv v1, counting.tex,
`lem:count`, `lem:pass-compose`
section 10, step 1 "Reorder").

* `noWork_*`: the frame and singlet polynomials of a pair (`m1At`, `m2At`,
  `mIn`, …) read only transcript wires, never a work wire `W_0`, `W_1^{post}`,
  `W_2`.
* `SymRd j`: the symbolic names merged block `j` reads: wires of the pairs
  `K ≤ j` other than work wires (copied wires through their copies), the
  measured inputs of the pairs `K ≤ j` (an original wire, or the output
  `W_2^{(K-1)}` of a two-sided wire), and the terminal targets of the pairs
  `K < j`. `reads_symBank`: every merged bank `j` reads only such names.
* Consequences: block `j` never reads a retiring `W_2` (`symRd_not_retiring`),
  the Bell positions of a later pair (`symRd_not_bell`), or the routing
  Hadamard wires of `C_in` of a pair `J + 1 > j` (`symRd_not_inSet`).
-/

@[expose] public section

namespace DepthReduction.Manuscript.Merge

open Circuit Bank Pair PairData TerminalChain Paper.Composition

noncomputable section

/-! ## Pair polynomials read no work wire -/

theorem reads_rename_of {α β : Type*} {P : β → Prop} {Q : α → Prop} {f : α → β} (p : Poly α)
    (h : ∀ a, Q a → P (f a)) (hp : Reads p Q) : Reads (rename f p) P := by
  intro t ht b hb
  simp only [rename, List.mem_map] at ht
  obtain ⟨t', ht', rfl⟩ := ht
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  exact h a (hp t' ht' a ha)

section NoWork

variable {P : PairData}

/-- `p` reads no work wire. -/
abbrev NoWork (p : Poly (PairWire P)) : Prop := Reads p fun w => w.workY = none

theorem noWork_edgePoly {R : Type} (π : Finset (R × R)) (z : R → PairWire P)
    (hz : ∀ r, (z r).workY = none) : NoWork (edgePoly π z) := by
  intro t ht w hw
  obtain ⟨r, rfl⟩ := mem_edgePoly ht hw
  exact hz r

theorem noWork_labelLit1 (i : P.T1) (p : Fin (P.k1 i)) : (P.labelLit1 i p).workY = none := by
  unfold labelLit1
  split <;> rfl

theorem noWork_m1 (i : P.T1) (T : CatalystSplitting.Subsets (P.k1 i)) : NoWork (P.m1 i T) :=
  reads_add (noWork_edgePoly _ _ fun _ => rfl)
    (reads_mul (reads_parityPoly fun w hw => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hw
        exact noWork_labelLit1 i p)
      (noWork_edgePoly _ _ fun _ => rfl))

theorem noWork_m1At (a : P.Y) : NoWork (P.m1At a) :=
  reads_sum_map fun _ _ => noWork_m1 _ _

theorem noWork_slot (l : Lit P) (q : Fin l.t) : (l.slots q).wire.workY = none := by
  cases l with
  | beta1 a => rfl
  | erase a => rfl
  | alpha2 a => rfl
  | pair i1 T u => fin_cases q <;> rfl
  | edge i1 T u v p =>
    fin_cases q
    · rfl
    · rfl
    · exact noWork_labelLit1 i1 p

theorem noWork_mIn (x : P.InnerIdx) (Sin : CatalystSplitting.Subsets (P.tOf x + 2)) :
    NoWork (P.mIn x Sin) :=
  reads_add (noWork_edgePoly _ _ fun _ => rfl)
    (reads_mul (reads_parityPoly fun w hw => by
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hw
        exact noWork_slot _ q)
      (noWork_edgePoly _ _ fun _ => rfl))

theorem noWork_posShiftPoly (x : P.InnerIdx) (n : Fin (P.tOf x + 2)) :
    NoWork (P.posShiftPoly x n) :=
  reads_sum_map fun _ _ => noWork_mIn _ _

theorem noWork_δa (x : P.TauIdx) : NoWork (P.δa x) :=
  reads_sum_map fun _ _ => noWork_posShiftPoly _ _

theorem noWork_δb (x : P.TauIdx) : NoWork (P.δb x) :=
  reads_sum_map fun _ _ => noWork_posShiftPoly _ _

theorem noWork_m2 (i : P.T2) (S : CatalystSplitting.Subsets (P.k2 i)) : NoWork (P.m2 i S) := by
  have hx : ∀ j, NoWork (P.xsh i S j) := fun j => reads_sum_map fun _ _ => noWork_δa _
  have hz : ∀ j, NoWork (P.zsh i S j) := fun j => reads_sum_map fun _ _ => noWork_δb _
  exact reads_sum_map fun u _ =>
    reads_mul (reads_add (reads_add (reads_lit rfl) (hz _)) (hz _))
      (reads_add (reads_add (reads_lit rfl) (hx _)) (hx _))

theorem noWork_m2At (a : P.Y) : NoWork (P.m2At a) :=
  reads_sum_map fun _ _ => noWork_m2 _ _

theorem noWork_G (i : P.T1) (T : CatalystSplitting.Subsets (P.k1 i)) : NoWork (P.G i T) := by
  refine reads_subst (Q := fun _ => True) (fun t _ a _ => trivial) fun j _ => ?_
  refine reads_add (reads_lit rfl) ?_
  intro t ht v hv
  have := P.Φ_reads _ t ht v hv
  cases v <;> simp_all [PairWire.isInner, PairWire.workY]

end NoWork

/-! ## Pairs holding a wire -/

section Pairs

variable {c : ActiveChain}

/-- Two pairs holding the same wire are adjacent, and the wire is two-sided
for the later one. -/
theorem inPair_adj (h : IsHD c) {K J : ℕ} {a : c.Name} (hK : inPair c K a = true)
    (hJ : inPair c J a = true) (hlt : K < J) : J = K + 1 ∧ isTwoSided c J a = true := by
  simp only [inPair, Bool.or_eq_true, Bool.and_eq_true] at hK hJ
  have u := h.unique a
  rcases hK with (⟨hK, hKu⟩ | hK) | ⟨hK, hKu⟩ <;> rcases hJ with (⟨hJ, hJu⟩ | hJ) | ⟨hJ, hJu⟩ <;>
    have := u _ _ hK hJ <;> try omega
  refine ⟨by omega, ?_⟩
  have e1 : 2 * J - 1 = 2 * K + 1 := by omega
  simp only [isTwoSided, Bool.and_eq_true, decide_eq_true_eq, e1]
  exact ⟨⟨⟨by omega, hJ⟩, hKu⟩, hJu⟩

/-- A two-sided wire of pair `K + 1` is not a retiring `Y_2` wire of pair `K`. -/
theorem retActive_prevY {K : ℕ} (a : ActiveY c (K + 1)) (ht : isTwoSided c (K + 1) a.1.1 = true) :
    retActive c K .w2X (prevY a ht) = false := by
  have := ((isTwoSided_iff K a.1.1).mp ht).2
  rw [route_both_iff] at this
  simp [retActive, prevY, this.2]

end Pairs

/-! ## The names read by a merged block -/

section SymRd

variable {c : ActiveChain}

/-- The names merged block `j` reads: non-work wires of the pairs `K ≤ j`
(directly, through all copies, or through one copy), the measured inputs of
the pairs `K ≤ j`, and the terminal targets of the pairs `K < j`. -/
def SymRd (j : ℕ) : Sym c → Prop
  | .old a => ∃ K ≤ j, ∃ (hK : K < nPairs c) (a' : ActiveY c K), dataPosN c K hK a' = .old a
  | .wire w => (w.1.1 ≤ j ∧ w.2.1.workY = none) ∨
      ∃ K ≤ j, ∃ (hK : K < nPairs c) (a' : ActiveY c K), dataPosN c K hK a' = .wire w
  | .all w => w.1.1 ≤ j ∧ w.2.1.workY = none
  | .recv w _ => w.1.1 ≤ j ∧ w.2.1.workY = none
  | .ret x => x.1.1 < j

theorem symRd_dataPosN {j K : ℕ} (hKj : K ≤ j) (hK : K < nPairs c) (a : ActiveY c K) :
    SymRd j (dataPosN c K hK a) := by
  rcases h : dataPosN c K hK a with b | w | w | w | x
  · exact ⟨K, hKj, hK, a, h⟩
  · exact Or.inr ⟨K, hKj, hK, a, h⟩
  · cases K with
    | zero => simp [dataPosN] at h
    | succ K => simp only [dataPosN] at h; split at h <;> cases h
  · cases K with
    | zero => simp [dataPosN] at h
    | succ K => simp only [dataPosN] at h; split at h <;> cases h
  · cases K with
    | zero => simp [dataPosN] at h
    | succ K => simp only [dataPosN] at h; split at h <;> cases h

theorem symRd_pairPos {j : ℕ} {K : Fin (nPairs c)} (hKj : K.1 ≤ j) (w : PairWire (pairData c K))
    (hw : w.workY = none) : SymRd j (pairPos c K w) := by
  cases w with
  | data a => exact symRd_dataPosN hKj K.2 a
  | work a => simp [PairWire.workY] at hw
  | _ => exact Or.inl ⟨hKj, hw⟩

theorem symRd_recvOr {j : ℕ} {K : Fin (nPairs c)} (hKj : K.1 ≤ j) (d : Receiver c)
    (w : PairWire (pairData c K)) (hw : w.workY = none) : SymRd j (recvOr c K d w) := by
  unfold recvOr
  split
  · exact ⟨hKj, hw⟩
  · exact symRd_pairPos hKj w hw

theorem symRd_ownSym {j : ℕ} {K : Fin (nPairs c)} (hKj : K.1 ≤ j)
    (w : PairWire (pairData c K)) (hw : w.workY = none) : SymRd j (ownSym c K w) := by
  unfold ownSym
  split
  · exact ⟨hKj, hw⟩
  · exact symRd_pairPos hKj w hw

variable (c)

theorem symRd_m2AtR {j : ℕ} (K : Fin (nPairs c)) (hK : K.1 ≤ j) (dOf) (a) :
    Reads (m2AtR c K dOf a) (SymRd j) := by
  have hx : ∀ i S u, Reads (xshR c K i S u) (SymRd j) := fun i S u =>
    reads_sum_map fun _ _ => reads_sum_map fun _ _ => reads_sum_map fun _ _ =>
      reads_rename_of _ (fun w hw => symRd_recvOr hK _ w hw) (noWork_mIn _ _)
  have hz : ∀ i S u, Reads (zshR c K i S u) (SymRd j) := fun i S u =>
    reads_sum_map fun _ _ => reads_sum_map fun _ _ => reads_sum_map fun _ _ =>
      reads_rename_of _ (fun w hw => symRd_recvOr hK _ w hw) (noWork_mIn _ _)
  exact reads_sum_map fun x _ => reads_sum_map fun u _ =>
    reads_mul (reads_add (reads_add (reads_lit (symRd_recvOr hK _ _ rfl)) (hz _ _ _)) (hz _ _ _))
      (reads_add (reads_add (reads_lit (symRd_recvOr hK _ _ rfl)) (hx _ _ _)) (hx _ _ _))

theorem symRd_retWriter {j : ℕ} (K : Fin (nPairs c)) (hK : K.1 < j) :
    Reads (retWriter c K) (SymRd j) := by
  apply reads_sum_map
  intro x _
  refine reads_mul ?_ (reads_lit (show K.1 < j from hK))
  unfold retFrame
  split
  · exact reads_sum_map fun _ _ =>
      reads_rename_of _ (fun w hw => symRd_recvOr (by omega) _ w hw) (noWork_m1 _ _)
  · exact reads_sum_map fun _ _ =>
      reads_rename_of _ (fun w hw => symRd_recvOr (by omega) _ w hw) (noWork_m1 _ _)
  · exact symRd_m2AtR c K (by omega) _ _
  · exact symRd_m2AtR c K (by omega) _ _

theorem symRd_aInSym (J : ℕ) (hJ : J < nPairs c) (a : ActiveY c J) (ctx : LabelCtx) :
    Reads (aInSym c J hJ a ctx) (SymRd J) := by
  cases J with
  | zero => exact reads_nil _
  | succ J =>
    simp only [aInSym]
    split
    · exact reads_add (reads_lit (symRd_pairPos (K := ⟨J, by omega⟩) (by simp) _ rfl))
        (symRd_m2AtR c ⟨J, by omega⟩ (by simp) _ _)
    · exact reads_nil _

theorem symRd_v0Sym (J : Fin (nPairs c)) (a) (ctx) : Reads (v0Sym c J a ctx) (SymRd J.1) :=
  reads_add (reads_lit (symRd_pairPos le_rfl _ rfl)) (symRd_aInSym c J J.2 a ctx)

theorem symRd_labelSym (J : Fin (nPairs c)) (i p) : Reads (labelSym c J i p) (SymRd J.1) := by
  unfold labelSym
  split
  · exact symRd_v0Sym c J _ _
  · exact reads_lit (symRd_pairPos le_rfl _ rfl)

theorem symRd_switchSymL (J : Fin (nPairs c)) (l : Lit (pairData c J)) (q : Fin l.t) :
    Reads (switchSymL c J l q) (SymRd J.1) := by
  cases l with
  | beta1 a => exact reads_lit (symRd_pairPos le_rfl _ rfl)
  | erase a => exact reads_nil _
  | alpha2 a => exact reads_lit (symRd_pairPos le_rfl _ rfl)
  | pair i1 T u => exact reads_nil _
  | edge i1 T u v p =>
    simp only [switchSymL]
    split
    · exact symRd_labelSym c J _ _
    · exact reads_nil _

theorem symRd_dCombSym (J : Fin (nPairs c)) : Reads (dCombSym c J) (SymRd J.1) := by
  apply reads_sum
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact reads_sum_map fun x _ =>
      reads_mul (symRd_labelSym c J _ _) (reads_rename_of _
        (fun w hw => symRd_ownSym le_rfl w hw) (noWork_G _ _))
  · exact reads_sum_map fun z _ =>
      reads_mul (symRd_switchSymL c J _ _)
        (reads_rename_of _ (fun w hw => symRd_pairPos le_rfl w hw) (noWork_edgePoly _ _ fun _ => rfl))
  · exact reads_sum_map fun a _ =>
      reads_mul (symRd_v0Sym c J _ _) (reads_lit (symRd_ownSym le_rfl _ rfl))

theorem symRd_symBanks {j : ℕ} {p : Poly (Sym c)} (hp : (symBanks c)[j]? = some p) :
    Reads p (SymRd j) := by
  rcases Nat.lt_or_ge j (nPairs c) with hj | hj
  · rw [symBanks_getElem_lt c hj] at hp
    cases hp
    apply reads_add (symRd_dCombSym c ⟨j, hj⟩)
    split_ifs with h0
    · exact reads_nil _
    · exact symRd_retWriter c _ (by show j - 1 < j; simp at h0; omega)
  · have hjl : j < (symBanks c).length := by
      by_contra h; rw [List.getElem?_eq_none (by omega)] at hp; cases hp
    rw [symBanks_length] at hjl
    have : j = nPairs c := by omega
    subst this
    rw [symBanks_getElem_last] at hp
    cases hp
    unfold symLast
    split_ifs with h0
    · exact symRd_retWriter c _ (by show nPairs c - 1 < nPairs c; omega)
    · exact reads_nil _

end SymRd

/-! ## Positions read by a merged block -/

section PosRd

variable {c : ActiveChain}

/-- The positions merged block `j` reads (`toPos` of the names `SymRd j`). -/
def PosRd (j : ℕ) : Pos c → Prop
  | .inl a => SymRd j (Sym.old a)
  | .inr (.inl w) => SymRd j (Sym.wire w)
  | .inr (.inr (.inl u)) => u.1.1.1 ≤ j ∧ u.1.2.1.workY = none
  | .inr (.inr (.inr (.inl x))) => x.1.1 < j
  | .inr (.inr (.inr (.inr _))) => False

theorem posRd_toPos {j : ℕ} {s : Sym c} (hs : SymRd j s) : Reads (toPos c s) (PosRd j) := by
  cases s with
  | old a => exact reads_lit hs
  | wire w => exact reads_lit hs
  | all w =>
    apply reads_parityPoly
    intro p hp
    simp only [copyWires, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hp
    rcases hp with rfl | ⟨k, rfl⟩
    · exact Or.inl hs
    · exact hs
  | recv w d =>
    apply reads_lit
    unfold copyPos
    split
    · exact hs
    · exact Or.inl hs
  | ret x => exact reads_lit hs

variable (c) in
/-- **Merged block `j` reads only `PosRd j`.** -/
theorem posRd_mergeBank (j : ℕ) : Reads ((mergeBanks c).getD j []) (PosRd j) := by
  unfold mergeBanks
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases hj : (symBanks c)[j]? with _ | p
  · exact reads_nil _
  · exact reads_subst (symRd_symBanks c hj) fun s hs => posRd_toPos hs

theorem dataPosN_old {K : ℕ} {hK : K < nPairs c} {a : ActiveY c K} {b : c.Register}
    (h : dataPosN c K hK a = .old b) : b = a.1 ∧ isTwoSided c K a.1.1 = false := by
  cases K with
  | zero => simp only [dataPosN, Sym.old.injEq] at h; exact ⟨h.symm, by simp [isTwoSided]⟩
  | succ K =>
    simp only [dataPosN] at h
    split at h
    · cases h
    · next ht => simp only [Sym.old.injEq] at h; exact ⟨h.symm, by simpa using ht⟩

theorem dataPosN_wire {K : ℕ} {hK : K < nPairs c} {a : ActiveY c K} {w : PairRes c}
    (h : dataPosN c K hK a = .wire w) :
    K = w.1.1 + 1 ∧ w.2.1.workY.isSome = true ∧ retiringW2 c (.inr (.inl w)) = false := by
  cases K with
  | zero => simp [dataPosN] at h
  | succ K =>
    simp only [dataPosN] at h
    split at h
    · next ht =>
      simp only [Sym.wire.injEq] at h
      subst h
      exact ⟨rfl, rfl, retActive_prevY a ht⟩
    · cases h

/-- Merged blocks never read a retiring output `W_2`. -/
theorem posRd_not_retiring {j : ℕ} {p : Pos c} (hp : PosRd j p) : retiringW2 c p = false := by
  rcases p with a | w | u | x | q
  · rfl
  · rcases hp with ⟨_, hw⟩ | ⟨K, _, hK, a', h⟩
    · obtain ⟨J, ⟨v, hv⟩⟩ := w
      cases v <;> first | rfl | simp [PairWire.workY] at hw
    · exact (dataPosN_wire h).2.2
  · rfl
  · rfl
  · rfl

/-- A wire of the old register in two pairs `K < J` is two-sided at `J = K + 1`;
`inPair` places the cut of a wire of pair `K` in `2K, 2K+1, 2K+2`. -/
theorem inPair_cut_range (h : IsHD c) {K b : ℕ} {a : c.Name} (hK : inPair c K a = true)
    (hb : c.cut b a = true) : 2 * K ≤ b ∧ b ≤ 2 * K + 2 := by
  simp only [inPair, Bool.or_eq_true, Bool.and_eq_true] at hK
  rcases hK with (⟨hK, _⟩ | hK) | ⟨hK, _⟩ <;> have := h.unique _ _ _ hK hb <;> omega

/-- Merged block `j` never reads the Bell positions of a later pair. -/
theorem posRd_not_bell (h : IsHD c) {j J : ℕ} (hjJ : j < J) (hJ : J < nPairs c) {p : Pos c}
    (hp : PosRd j p) (a : ActiveY c J) :
    p ≠ symHead (dataPosN c J hJ a) ∧ p ≠ headPos ⟨⟨J, hJ⟩, ⟨PairWire.port (P := pairData c J) a, rfl⟩⟩ := by
  constructor
  · intro hpa
    rcases hd : dataPosN c J hJ a with b | w | w | w | x
    · rw [hd] at hpa
      simp only [symHead] at hpa
      subst hpa
      obtain ⟨K, hKj, hK, a', h'⟩ := hp
      obtain ⟨e1, -⟩ := dataPosN_old h'
      obtain ⟨e2, hJt⟩ := dataPosN_old hd
      have e : a'.1 = a.1 := e1.symm.trans e2
      have hK' : inPair c K a.1.1 = true := by rw [← e]; exact a'.2
      obtain ⟨-, ht⟩ := inPair_adj h hK' a.2 (by omega)
      rw [ht] at hJt; cases hJt
    · rw [hd] at hpa
      simp only [symHead] at hpa
      subst hpa
      obtain ⟨e1, e2, -⟩ := dataPosN_wire hd
      rcases hp with ⟨_, hw⟩ | ⟨K, hKj, hK, a', h'⟩
      · rw [hw] at e2; cases e2
      · obtain ⟨e3, -, -⟩ := dataPosN_wire h'
        omega
    all_goals
      exfalso
      cases J with
      | zero => simp [dataPosN] at hd
      | succ J => simp only [dataPosN] at hd; split at hd <;> cases hd
  · intro hpa
    subst hpa
    rcases hp with ⟨hj, _⟩ | ⟨K, hKj, hK, a', h'⟩
    · simp at hj; omega
    · obtain ⟨-, e2, -⟩ := dataPosN_wire h'
      simp [PairWire.workY] at e2

end PosRd

end

end DepthReduction.Manuscript.Merge

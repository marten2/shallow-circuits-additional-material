module

public import DepthReduction.Exact.WeightFlagDecoder
public import DepthReduction.Uniform.ShorParityComposition

/-! # Sparse five-clock decoding of a one-hot weight register -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountDecode

open Circuit CoherentWrite ShorParityEmit Exact.WeightFlagDecoder

abbrev Logical (r c : ℕ) := Fin r ⊕ Fin c
abbrev Wires (r c : ℕ) := SourceWires r r c

def rowDigits {r c : ℕ} (i : Fin (r*c)) : Fin r × Fin c :=
  (finProdFinEquiv : Fin r × Fin c ≃ Fin (r*c)).symm i

def digitOrigin {r c : ℕ} (i : Fin (r*c)) : Option (Fin r) :=
  let p := rowDigits i
  if p.1.val.testBit p.2.val then some p.1 else none

def expanded {r c : ℕ} (x : Fin r → Bool) (i : Fin (r*c)) : Bool :=
  (digitOrigin i |>.map x).getD false

theorem expanded_at {r c : ℕ} (x : Fin r → Bool) (i : Fin r) (j : Fin c) :
    expanded x (finProdFinEquiv (i,j)) = (i.val.testBit j.val && x i) := by
  unfold expanded digitOrigin rowDigits
  rw [Equiv.symm_apply_apply]
  cases h : i.val.testBit j.val <;> simp [h]

def loadChart (r c : ℕ) : ((Fin r ⊕ Fin (r*c)) ⊕ Fin c) ≃ Wires r c :=
  (Equiv.sumAssoc (Fin r) (Fin (r*c)) (Fin c)).trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _))

def loadNumber (r c : ℕ) : ((Fin r ⊕ Fin (r*c)) ⊕ Fin c) ≃ Fin (r+r*c+c) :=
  (loadChart r c).trans (layout r r c)

def loadEmbed (r c : ℕ) : (Fin r ⊕ Fin (r*c)) ↪ Fin (r+r*c+c) :=
  Function.Embedding.inl.trans (loadNumber r c).toEmbedding

theorem loadEmbed_val (r c : ℕ) (i : Fin r ⊕ Fin (r*c)) :
    (loadEmbed r c i).val = (finSumFinEquiv i : Fin (r+r*c)).val := by
  cases i <;> rfl

noncomputable def loadLayer (r c : ℕ) : Layer (Fin (r+r*c+c)) :=
  (TerminalSource.generatedLayer (digitOrigin (r:=r) (c:=c))).rename (loadEmbed r c)

noncomputable def program (r c : ℕ) : Program (Fin (r+r*c+c)) :=
  [loadLayer r c] ++ nativeProgram r r c ++ [loadLayer r c]

def loadWord {r c : ℕ} (v : Bits (Wires r c)) : Bits (Wires r c) :=
  Sum.elim (v ∘ Sum.inl) (Sum.elim (v ∘ Sum.inr ∘ Sum.inl)
    (fun i => xor (v (.inr (.inr i))) (expanded (v ∘ Sum.inl) i)))

theorem loadLayer_action (r c : ℕ) (ψ : Ket (Wires r c)) :
    run [loadLayer r c] (relabel (layout r r c) ψ) =
      relabel (layout r r c) (ψ ∘ loadWord) := by
  let h := loadChart r c
  let e := loadNumber r c
  let l := TerminalSource.generatedLayer (digitOrigin (r:=r) (c:=c))
  let p := parallel [l] ([] : Program (Fin c))
  let φ := relabel h.symm ψ
  have desc : p.map (Layer.rename e.toEmbedding) = [loadLayer r c] := by
    open Manuscript.Pair in
    change ((parallel [l] ([] : Program (Fin c))).map (Layer.rename e.toEmbedding)) = _
    open Manuscript.Pair in
    rw [parallel_nil_eq,map_rename_rename]
    rfl
  have merge (ν : Ket (((Fin r ⊕ Fin (r*c)) ⊕ Fin c))) :
      relabel e ν = relabel (layout r r c) (relabel h ν) := rfl
  have initial : relabel h φ = ψ := by
    funext w
    change ψ ((w ∘ h) ∘ h.symm) = ψ w
    congr 1
    funext i
    simp [Function.comp_def]
  rw [← initial,← merge,← desc,rename_run,merge,initial]
  congr 1
  funext w
  let z := w ∘ h
  let x := z ∘ Sum.inl
  let y := z ∘ Sum.inr
  have join : Sum.elim x y = z := by funext i; cases i <;> rfl
  have slice := congrFun (Spectator.parallel_slice [l] φ y) x
  change run p φ (Sum.elim x y) = run [l] (Spectator.slice φ y) x at slice
  rw [join] at slice
  change run p φ z = ψ (loadWord w)
  rw [slice,show l = TerminalSource.generatedLayer digitOrigin from rfl,
    TerminalSource.generatedLayer_action,run_singleton,Scatter.layer_act]
  change ψ ((Sum.elim (Scatter.copyWord digitOrigin x) y) ∘ h.symm) = _
  congr 1
  funext i
  rcases i with (j|(j|j)) <;> rfl

def column {r c : ℕ} (x : Fin r → Bool) (j : Fin c) : Bool :=
  Nat.bodd (∑ i : Fin r, (i.val.testBit j.val && x i).toNat)

def writeDigits {r c : ℕ} (v : Bits (Logical r c)) : Bits (Logical r c) :=
  Sum.elim (v ∘ Sum.inl) (fun j => xor (v (.inr j)) (column (v ∘ Sum.inl) j))

theorem column_oneHot {u c : ℕ} (count : Fin (u+1)) (j : Fin c) :
    column (oneHot count) j = count.val.testBit j.val := by
  rw [column,Finset.sum_eq_single count]
  · simp only [oneHot,decide_true,Bool.and_true]
    cases count.val.testBit j.val <;> rfl
  · intro i _ h
    simp [oneHot,h]
  · simp

def cleanFlags {r c : ℕ} (ψ : Ket (Logical r c)) : Ket (Wires r c) :=
  relabel (Equiv.sumAssoc (Fin r) (Fin c) (Fin (r*c))) (cleanInput ψ)

theorem cleanFlags_coord {r c : ℕ} (ψ : Ket (Logical r c)) (v : Bits (Wires r c)) :
    cleanFlags ψ v = if ∀ i, v (.inr (.inr i)) = false then
      ψ (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr ∘ Sum.inl)) else 0 := by
  unfold cleanFlags relabel cleanInput
  congr 1
  apply congrArg ψ
  funext i
  cases i <;> rfl

theorem program_clean (r c : ℕ) (ψ : Ket (Logical r c)) :
    run (program r c) (relabel (layout r r c) (cleanFlags ψ)) =
      relabel (layout r r c) (cleanFlags (ψ ∘ writeDigits)) := by
  let gather (x : Bits (Wires r c)) : Bits (Wires r c) :=
    Sum.elim (x ∘ Sum.inl) (LinearWriteFast.faninWord (target r c) (x ∘ Sum.inr))
  rw [program,run_append,run_append,loadLayer_action,nativeProgram_action,loadLayer_action]
  congr 1
  funext v
  let z := loadWord (gather (loadWord v))
  have keeper (i : Fin (r*c)) : z (.inr (.inr i)) = v (.inr (.inr i)) := by
    change xor (xor (v (.inr (.inr i))) (expanded (v ∘ Sum.inl) i))
      (expanded (v ∘ Sum.inl) i) = _
    cases v (.inr (.inr i)) <;> cases expanded (v ∘ Sum.inl) i <;> rfl
  change cleanFlags ψ z = cleanFlags (ψ ∘ writeDigits) v
  rw [cleanFlags_coord,cleanFlags_coord]
  simp only [keeper]
  split
  · rename_i clean
    simp only [Function.comp_apply]
    congr 1
    funext j
    cases j with
    | inl i => rfl
    | inr j =>
      change xor (v (.inr (.inl j))) (LinearWriteFast.parityAt (target r c)
        (fun i => xor (v (.inr (.inr i))) (expanded (v ∘ Sum.inl) i)) j) =
        xor (v (.inr (.inl j))) (column (v ∘ Sum.inl) j)
      simp only [clean,Bool.false_xor,parityAt_column,expanded_at,column]
  · rfl

theorem program_depth (r c : ℕ) : depth (program r c) = 5 := by
  have h := nativeProgram_depth r r c
  simp only [program,depth,List.length_append,List.length_cons,List.length_nil, Nat.zero_add] at h ⊢
  omega

end DepthReduction.Uniform.ShorCountDecode

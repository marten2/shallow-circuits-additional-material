module

public import DepthReduction.Uniform.SerializedScan

/-! # Stream the sorted cut mask from a ranked name list

The input holds a logical width and a unary list of the compact IDs in
the cut. Each mask bit uses a fresh scan. Repeated IDs set the same bit.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalNamedCut

open CircuitCode SerializedScan

def cutMaskInput (width : ℕ) (ranks : List ℕ) : Input :=
  Input.ofList (putNat width++putList putNat ranks)

def cutMask (width : ℕ) (ranks : List ℕ) : Input :=
  ⟨width,fun j => decide (j.val ∈ ranks)⟩

def markCurrentRank : Code 5 :=
  .branch (.arith .less (.reg 3) .position) .skip
    (.branch (.arith .less .position (.reg 3)) .skip (.set 4 (.const 1)))

theorem markCurrentRank_run {cap : ℕ} (input : Input) (pos : ℕ) (large : 1 < cap)
    (fit : pos < cap) (s : Fin 5 → Fin cap) :
    markCurrentRank.run (by omega : 0 < cap) input pos s =
      if (s 3).val = pos then Function.update s 4 ⟨1,large⟩ else s := by
  simp only [markCurrentRank,Code.run,Expr.eval,Arith.eval,Nat.mod_eq_of_lt fit,
    Nat.mod_eq_of_lt large]
  rcases lt_trichotomy (s 3).val pos with low | eq | high
  · simp [low,ne_of_lt low,(show cap ≠ 1 by omega)]
  · simp [eq]
  · simp [high,ne_of_gt high,not_lt_of_gt high,(show cap ≠ 1 by omega)]

def markCutEntry : Code 5 := .seq (unary 0 3) markCurrentRank

theorem markCutEntry_run {cap : ℕ} (input : Input) (pos : ℕ) (large : 1 < cap)
    (fit : input.length < cap) (posFit : pos < cap) (s : Fin 5 → Fin cap)
    (pre post : List Bool) (rank : ℕ) (seen : Bool)
    (tape : input = Input.ofList (pre++putNat rank++post)) (cursor : (s 0).val = pre.length)
    (flag : (s 4).val = seen.toNat) :
    let t := markCutEntry.run (by omega : 0 < cap) input pos s
    (t 0).val = pre.length+(putNat rank).length ∧
      (t 4).val = (decide (rank = pos) || seen).toNat := by
  let hp : 0 < cap := by omega
  let u := (unary 0 3).run hp input pos s
  obtain ⟨cur,value,keep⟩ := unary_correct input pos large s 0 3 (by decide) pre post
    rank tape fit cursor
  have atRank : (u 3).val = rank := value
  have old : (u 4).val = seen.toNat := (congrArg Fin.val (keep 4 (by decide) (by decide))).trans flag
  have cur' : (u 0).val = pre.length+(putNat rank).length := cur
  change (markCurrentRank.run hp input pos u 0).val = _ ∧ (markCurrentRank.run hp input pos u 4).val = _
  rw [markCurrentRank_run input pos large posFit u,atRank]
  by_cases h : rank = pos <;>
    simp [h,cur',old]

theorem markCutEntries_run {cap : ℕ} (input : Input) (pos : ℕ) (large : 1 < cap)
    (fit : input.length < cap) (posFit : pos < cap) (s : Fin 5 → Fin cap)
    (pre post : List Bool) (ranks : List ℕ) (seen : Bool)
    (tape : input = Input.ofList (pre++ranks.flatMap putNat++post)) (cursor : (s 0).val = pre.length)
    (flag : (s 4).val = seen.toNat) :
    let t := (markCutEntry.run (by omega : 0 < cap) input pos)^[ranks.length] s
    (t 0).val = pre.length+(ranks.flatMap putNat).length ∧
      (t 4).val = (decide (pos ∈ ranks) || seen).toNat := by
  induction ranks generalizing pre s seen with
  | nil => simpa using And.intro cursor flag
  | cons a ranks ih =>
    let u := markCutEntry.run (by omega : 0 < cap) input pos s
    have head : input = Input.ofList (pre++putNat a++(ranks.flatMap putNat++post)) := by
      simpa only [List.flatMap_cons,List.append_assoc] using tape
    obtain ⟨uc,uf⟩ := markCutEntry_run input pos large fit posFit s pre (ranks.flatMap putNat++post)
      a seen head cursor flag
    have tail : input = Input.ofList ((pre++putNat a)++ranks.flatMap putNat++post) := by
      simpa only [List.flatMap_cons,List.append_assoc] using tape
    obtain ⟨vc,vf⟩ := ih u (pre++putNat a) (decide (a = pos) || seen) tail
      (by simpa only [List.length_append] using uc) uf
    simp only [List.length_cons,Function.iterate_succ_apply,List.flatMap_cons,List.length_append]
    refine ⟨by simpa only [List.length_append,Nat.add_assoc] using vc,?_⟩
    simpa only [List.mem_cons,Bool.decide_or,Eq.comm (a := a) (b := pos), ← Bool.or_assoc,
      Bool.or_comm (decide (pos ∈ ranks)) (decide (pos = a))] using vf

def cutMaskCode : Code 5 :=
  .seq (unary 0 1) (.seq (unary 0 2) (.seq (.repeat (.reg 2) markCutEntry) (.set 0 (.reg 4))))

def cutWidthQuery : Query := .counter ⟨1,1,.seq (unary 0 1) (.set 0 (.reg 1))⟩

def cutMaskSerializer : Transducer where
  lengthQuery := cutWidthQuery
  bitQuery := .counter ⟨4,2,cutMaskCode⟩

theorem cutWidthQuery_eval (width : ℕ) (ranks : List ℕ) :
    cutWidthQuery.eval (cutMaskInput width ranks) 0 = width := by
  let input := cutMaskInput width ranks
  let cap := (input.length+2)^2
  have grow : input.length+2 ≤ cap := by
    simpa [cap] using Nat.pow_le_pow_right (by omega : 0 < input.length+2) (by decide : 1 ≤ (2:ℕ))
  let hp : 0 < cap := by omega
  let s : Fin 2 → Fin cap := fun _ => ⟨0,hp⟩
  let u := (unary 0 1).run hp input 0 s
  have tape : input = Input.ofList ([]++putNat width++putList putNat ranks) := by
    simp [input,cutMaskInput]
  have h := (unary_correct input 0 (by omega : 1 < cap) s 0 1 (by decide) []
    (putList putNat ranks) width tape (by omega) rfl).2.1
  change (Function.update u 0 (u 1) 0).val = _
  rw [Function.update_self]
  exact h

theorem cutMaskSerializer_output (width : ℕ) (ranks : List ℕ) :
    cutMaskSerializer.output (cutMaskInput width ranks) = cutMask width ranks := by
  let input := cutMaskInput width ranks
  let out := cutMask width ranks
  let cap := (input.length+2)^3
  have grow : input.length+2 ≤ cap := by
    simpa [cap] using Nat.pow_le_pow_right (by omega : 0 < input.length+2) (by decide : 1 ≤ (3:ℕ))
  have large : 1 < cap := by omega
  have fits : input.length < cap := by omega
  have len : (cutMaskSerializer.output input).length = out.length := cutWidthQuery_eval width ranks
  apply Input.eq_of_read len
  intro pos
  by_cases here : pos < width
  · have widthFit : width ≤ input.length := by
      simp [input,cutMaskInput,Input.ofList,putNat]
    have posFit : pos < cap := by omega
    let hp : 0 < cap := by omega
    let s : Fin 5 → Fin cap := fun _ => ⟨0,hp⟩
    let a := (unary 0 1).run hp input pos s
    let b := (unary 0 2).run hp input pos a
    have tape₁ : input = Input.ofList ([]++putNat width++putList putNat ranks) := by
      simp [input,cutMaskInput]
    obtain ⟨ac,_,af⟩ := unary_correct input pos large s 0 1 (by decide) [] (putList putNat ranks)
      width tape₁ fits rfl
    have tape₂ : input = Input.ofList (putNat width++putNat ranks.length++ranks.flatMap putNat) := by
      simp [input,cutMaskInput,putList,List.append_assoc]
    obtain ⟨bc,bn,bf⟩ := unary_correct input pos large a 0 2 (by decide) (putNat width)
      (ranks.flatMap putNat) ranks.length tape₂ fits (by simpa using ac)
    have none : (b 4).val = false.toNat := congrArg Fin.val
      ((bf 4 (by decide) (by decide)).trans (af 4 (by decide) (by decide)))
    have tape : input = Input.ofList ((putNat width++putNat ranks.length)++ranks.flatMap putNat++[]) := by
      simpa only [List.append_nil] using tape₂
    have bCount : (b 2).val = ranks.length := bn
    let t := (markCutEntry.run hp input pos)^[(b 2).val] b
    have result : (t 4).val = (decide (pos ∈ ranks)).toNat := by
      change ((markCutEntry.run hp input pos)^[(b 2).val] b 4).val = _
      rw [bCount]
      simpa only [Bool.or_false] using (markCutEntries_run input pos large fits posFit b
        (putNat width++putNat ranks.length) [] ranks false tape
        (by simpa only [List.length_append] using bc) none).2
    have inside : pos < (cutMaskSerializer.output input).length := by rwa [len]
    have inside' : pos < out.length := here
    simp only [Input.read,dite_eq_left inside,dite_eq_left inside']
    change (Function.update t 0 (t 4) 0).val.testBit 0 = decide (pos ∈ ranks)
    rw [Function.update_self,result]
    cases (decide (pos ∈ ranks)) <;> rfl
  · have outside' : ¬ pos < out.length := here
    have outside : ¬ pos < (cutMaskSerializer.output input).length := by rwa [len]
    simp only [Input.read,dite_eq_right outside,dite_eq_right outside']

end DepthReduction.Uniform.TerminalNamedCut

module

public import DepthReduction.Uniform.TerminalNamedBankEmitPipeline
public import DepthReduction.Uniform.TerminalSerializedChainQueries

/-! # Select bank and cut terms from the nested name tape

The cut lists occupy a before bank in the same grammar that is used
for monomial banks. If all cut names occur in the monomial banks,
putting the cuts first leaves the last-occurrence numbering unchanged.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalNamedCut

open CircuitCode SerializedScan CounterEmission TerminalNameRank TerminalNameFlatten
  TerminalNamedBankEmit TerminalSerializedChain

theorem compactRanks_prefix (cuts : List (List ℕ)) (banks : NamedBanks)
    (known : cuts.flatten ⊆ flatNames banks) :
    compactRanks (cuts::banks) = compactRanks banks := by
  unfold compactRanks
  change ((cuts.flatten++flatNames banks).dedup).idxOf = (flatNames banks).dedup.idxOf
  rw [List.Subset.dedup_append_right known]

theorem rankedBankSerializer_withCuts (cuts : List (List ℕ)) (banks : NamedBanks)
    (known : cuts.flatten ⊆ flatNames banks) :
    rankedBankSerializer.output (nestedNameTape (cuts::banks)) =
      nestedNameTape ((cuts.map (List.map (compactRanks banks))) ::
        rankedBanks (compactRanks banks) banks) := by
  rw [rankedBankSerializer_run,compactRanks_prefix cuts banks known]
  rfl

abbrev ScanFrame (j : Fin 12) : Prop := j ≠ 0 ∧ j ≠ 2 ∧ j ≠ 3 ∧ j ≠ 4

abbrev Scans (put : α → List Bool) (body : Code 12) : Prop :=
  ∀ {cap : ℕ} (input : Input) (pos : ℕ) (large : 1 < cap)
    (s : Fin 12 → Fin cap) (pre post : List Bool) (a : α)
    (tape : input = Input.ofList (pre++put a++post)) (fits : input.length < cap)
    (start : (s 0).val = pre.length),
    let t := body.run (by omega : 0 < cap) input pos s
    (t 0).val = pre.length+(put a).length ∧ ∀ j, ScanFrame j → t j = s j

def walkList (count : Fin 12) (body : Code 12) : Code 12 :=
  .seq (unary 0 count) (.repeat (.reg count) body)

theorem walkList_scans (put : α → List Bool) (body : Code 12) (spec : Scans put body)
    (count : Fin 12) (h0 : count ≠ 0) (outside : ¬ ScanFrame count) :
    Scans (putList put) (walkList count body) := by
  intro cap input pos large s pre post xs tape fits start
  let hp : 0 < cap := by omega
  let u := (unary 0 count).run hp input pos s
  have head : input = Input.ofList (pre++putNat xs.length++(xs.flatMap put++post)) := by
    simpa only [putList,List.append_assoc] using tape
  obtain ⟨uc,un,uf⟩ := unary_correct input pos large s 0 count h0.symm pre
    (xs.flatMap put++post) xs.length head fits start
  have tail : input = Input.ofList ((pre++putNat xs.length)++xs.flatMap put++post) := by
    simpa only [putList,List.append_assoc] using tape
  have repeated := repeat_correct input pos hp body 0 ScanFrame put
    (fun a p q t eq cursor => spec input pos large t p q a eq fits cursor)
    xs (pre++putNat xs.length) post u tail (by simpa only [List.length_append] using uc)
  have width : (u count).val = xs.length := un
  change (((body.run hp input pos)^[(u count).val] u) 0).val = _ ∧
    ∀ j, ScanFrame j → ((body.run hp input pos)^[(u count).val] u) j = s j
  rw [width]
  refine ⟨by simpa only [putList,List.length_append,Nat.add_assoc] using repeated.1,?_⟩
  intro j hj
  exact (repeated.2 j hj).trans (uf j hj.1 (fun e => outside (e ▸ hj)))

def walkLiteral : Code 12 := unary 0 4

theorem walkLiteral_scans : Scans putNat walkLiteral := by
  intro cap input pos large s pre post n tape fits start
  obtain ⟨h,_,frame⟩ := unary_correct input pos large s 0 4 (by decide) pre post n tape fits start
  exact ⟨h,fun j hj => frame j hj.1 hj.2.2.2⟩

def walkTerm : Code 12 := walkList 3 walkLiteral

theorem walkTerm_scans : Scans putTerm walkTerm :=
  walkList_scans putNat walkLiteral walkLiteral_scans 3 (by decide) (by
    intro h; exact h.2.2.1 rfl)

def walkBank : Code 12 := walkList 2 walkTerm

theorem walkBank_scans : Scans putBank walkBank :=
  walkList_scans putTerm walkTerm walkTerm_scans 2 (by decide) (by
    intro h; exact h.2.1 rfl)

/-- Missing record slots emit an empty tape. In range, save the record
start and copy only the cursor-delimited bytes of that record. -/
def selectRecord (index : ℕ) (body : Code 12) : Code 12 :=
  .seq (unary 0 1) (.branch (.arith .less (.const index) (.reg 1))
    (.seq (.repeat (.const index) body)
      (.seq (.set 8 (.reg 0)) (.seq body emitRaw))) .skip)

theorem selectRecord_correct {α : Type} {cap : ℕ} (put : α → List Bool)
    (body : Code 12) (spec : Scans put body)
    (index pos : ℕ) (xs : List α) (large : 1 < cap)
    (fits : (Input.ofList (putList put xs)).length < cap) (indexFit : index < cap) (posFit : pos < cap) :
    let hp : 0 < cap := by omega
    let input := Input.ofList (putList put xs)
    Captured ((xs[index]?.map put).getD []) pos
      ((selectRecord index body).run hp input pos (fun _ => ⟨0,hp⟩)) := by
  let hp : 0 < cap := by omega
  let input := Input.ofList (putList put xs)
  let s : Fin 12 → Fin cap := fun _ => ⟨0,hp⟩
  let u := (unary 0 1).run hp input pos s
  have header : input = Input.ofList ([]++putNat xs.length++xs.flatMap put) := by
    simp [input,putList]
  obtain ⟨cur,total,frame⟩ := unary_correct input pos large s 0 1 (by decide) []
    (xs.flatMap put) xs.length header fits rfl
  have count : (u 1).val = xs.length := total
  let row := ((xs[index]?.map put).getD [])
  have test : ((Expr.arith .less (.const index) (.reg 1)).eval hp input pos u).val =
      if index < xs.length then 1 else 0 := by
    change (Arith.eval .less (index%cap) (u 1).val)%cap = _
    rw [Nat.mod_eq_of_lt indexFit,count]
    simp only [Arith.eval]
    split <;> simp [Nat.mod_eq_of_lt large]
  have run : (selectRecord index body).run hp input pos s =
      if index < xs.length then emitRaw.run hp input pos (body.run hp input pos
        (Function.update ((body.run hp input pos)^[index] u) 8
          (((body.run hp input pos)^[index] u) 0))) else u := by
    change (if ((Expr.arith .less (.const index) (.reg 1)).eval hp input pos u).val = 0 then
      u else emitRaw.run hp input pos (body.run hp input pos
        (Function.update ((body.run hp input pos)^[(index%cap)] u) 8
          (((body.run hp input pos)^[(index%cap)] u) 0)))) = _
    rw [test,Nat.mod_eq_of_lt indexFit]
    by_cases h : index < xs.length <;> simp [h]
  change Captured row pos ((selectRecord index body).run hp input pos s)
  rw [run]
  by_cases present : index < xs.length
  · let pre := xs.take index
    let rest := xs.drop (index+1)
    let a := xs[index]
    let first := putNat xs.length
    let w := (body.run hp input pos)^[index] u
    let v := Function.update w 8 (w 0)
    let t := body.run hp input pos v
    have whole : xs = pre ++ a :: rest := by
      have h := List.take_append_drop index xs
      rw [List.drop_eq_getElem_cons present] at h
      exact h.symm
    have payload : xs.flatMap put = pre.flatMap put ++ (put a ++ rest.flatMap put) := by
      conv_lhs => rw [whole]
      simp only [List.flatMap_append,List.flatMap_cons]
    have tape : input = Input.ofList (first++pre.flatMap put++(put a++rest.flatMap put)) := by
      simp only [input,putList,payload,first,List.append_assoc]
    have loop := repeat_correct input pos hp body 0 ScanFrame put
      (fun a p q start eq cursor => spec input pos large start p q a eq fits cursor)
      pre first (put a++rest.flatMap put) u tape (by simpa [first] using cur)
    have number : pre.length = index := by simp [pre,Nat.min_eq_left present.le]
    rw [number] at loop
    let before := first++pre.flatMap put
    have wCursor : (w 0).val = before.length := by simpa only [before,List.length_append] using loop.1
    have vCursor : (v 0).val = before.length := by simpa [v] using wCursor
    have tail : input = Input.ofList (before++put a++rest.flatMap put) := by
      simpa only [before,List.append_assoc] using tape
    obtain ⟨tCursor,kept⟩ := spec input pos large v before (rest.flatMap put) a tail fits vCursor
    have tStart : (t 8).val = before.length := by
      have k : t 8 = v 8 := kept 8 (by decide)
      rw [k]
      simpa [v] using wCursor
    have tEnd : (t 0).val = before.length+(put a).length := tCursor
    have w5 : w 5 = s 5 := (loop.2 5 (by decide)).trans (frame 5 (by decide) (by decide))
    have capT : Captured [] pos t := by
      refine ⟨?_,fun h => (Nat.not_lt_zero _ h).elim⟩
      have k : t 5 = v 5 := kept 5 (by decide)
      rw [k]
      simp [v,w5,s]
    have size : (put a).length < cap := by
      have tapeFit : input.length < cap := fits
      rw [tail] at tapeFit
      simp only [Input.ofList,List.length_append] at tapeFit
      omega
    have answer := emitRaw_correct_on_append input pos large posFit t [] before (put a)
      (rest.flatMap put) tail capT tStart tEnd (by simpa using size)
    simpa only [present,ite_true,row,List.getElem?_eq_getElem present,Option.map_some,Option.getD_some,
      List.nil_append,w,v,t] using answer.1
  · simp only [present,ite_false]
    have missing : xs[index]? = none := List.getElem?_eq_none (Nat.le_of_not_gt present)
    have len : (u 5).val = 0 := congrArg Fin.val (frame 5 (by decide) (by decide))
    simpa only [row,missing,Option.map_none,Option.getD_none] using
      (show Captured [] pos u from ⟨len,fun h => (Nat.not_lt_zero _ h).elim⟩)

def recordSerializer (index : ℕ) (body : Code 12) : Transducer where
  lengthQuery := .counter ⟨11,2,.seq (selectRecord index body) (.set 0 (.reg 5))⟩
  bitQuery := .counter ⟨11,2,.seq (selectRecord index body) (.set 0 (.reg 7))⟩

theorem recordSerializer_output {α : Type} (put : α → List Bool)
    (body : Code 12) (spec : Scans put body) (xs : List α) (index : ℕ)
    (indexFit : index < ((Input.ofList (putList put xs)).length+2)^3) :
    (recordSerializer index body).output (Input.ofList (putList put xs)) =
      Input.ofList ((xs[index]?.map put).getD []) := by
  let input := Input.ofList (putList put xs)
  let out := Input.ofList ((xs[index]?.map put).getD [])
  let cap := (input.length+2)^3
  have large : 1 < cap := by
    have h : 2^3 ≤ cap := Nat.pow_le_pow_left (by omega) _
    omega
  have fits : input.length < cap := by
    have h : input.length+2 ≤ cap := by
      simpa [cap] using Nat.pow_le_pow_right (by omega : 0 < input.length+2) (by decide : 1 ≤ (3:ℕ))
    omega
  let hp : 0 < cap := by omega
  let s : Fin 12 → Fin cap := fun _ => ⟨0,hp⟩
  have len : ((recordSerializer index body).output input).length = out.length := by
    let t := (selectRecord index body).run hp input 0 s
    change (Function.update t 0 (t 5) 0).val = _
    rw [Function.update_self]
    exact (selectRecord_correct put body spec index 0 xs large fits indexFit hp).1
  have outputFit : out.length < cap := by
    have e := ((recordSerializer index body).lengthQuery.eval_lt input 0)
    change ((recordSerializer index body).output input).length < cap at e
    rwa [len] at e
  apply Input.eq_of_read len
  intro pos
  by_cases here : pos < out.length
  · have inside : pos < ((recordSerializer index body).output input).length := by rwa [len]
    conv_lhs => simp only [Input.read,dite_eq_left inside]
    change ((recordSerializer index body).bitQuery.eval input pos).testBit 0 = _
    let t := (selectRecord index body).run hp input pos s
    change (Function.update t 0 (t 7) 0).val.testBit 0 = _
    rw [Function.update_self]
    have hit := (selectRecord_correct put body spec index pos xs large fits indexFit (here.trans outputFit)).2 here
    change (t 7).val = (out.read pos).toNat at hit
    rw [hit]
    cases out.read pos <;> rfl
  · have outside : ¬ pos < ((recordSerializer index body).output input).length := by rwa [len]
    simp only [Input.read,dite_eq_right outside,dite_eq_right here]

/-- The first record of the ranked tape carries cut terms. -/
def selectRankedBank (index : ℕ) : Transducer := recordSerializer index walkBank

def selectRankedTerm (index : ℕ) : Transducer := recordSerializer index walkTerm

theorem selectRankedBank_output (banks : NamedBanks) (index : ℕ) (small : index ≤ 4) :
    (selectRankedBank index).output (nestedNameTape banks) =
      Input.ofList ((banks[index]?.map putBank).getD []) :=
  recordSerializer_output putBank walkBank walkBank_scans banks index (by
    change index < ((nestedNameTape banks).length+2)^3
    have h : 2^3 ≤ ((nestedNameTape banks).length+2)^3 := Nat.pow_le_pow_left (by omega) _
    omega)

theorem selectRankedTerm_output (bank : List (List ℕ)) (index : ℕ) (small : index ≤ 4) :
    (selectRankedTerm index).output (Input.ofList (putBank bank)) =
      Input.ofList ((bank[index]?.map putTerm).getD []) :=
  recordSerializer_output putTerm walkTerm walkTerm_scans bank index (by
    change index < ((Input.ofList (putBank bank)).length+2)^3
    have h : 2^3 ≤ ((Input.ofList (putBank bank)).length+2)^3 := Nat.pow_le_pow_left (by omega) _
    omega)

end DepthReduction.Uniform.TerminalNamedCut
